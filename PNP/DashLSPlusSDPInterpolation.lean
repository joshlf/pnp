/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PudlakDashLSFeasibleInterpolation
import PNP.LSPlusProtectionAndPHPLowerBound

/-!
# Dash (2002 / 2005; 2010) Split-Local Semidefinite `LS₊` Monotone Real Feasible Interpolation

This module establishes split-local semidefinite Lovász–Schrijver (`LS₊`) monotone real
feasible interpolation in the Pudlák (1999) and Dash (2002 / 2005, 2010) framework:

1. **Split-Local Semidefinite `LS₊` Monotone Real Feasible Interpolation:**
   - Defines block-pure `PureX`/`PureY` line provenance (`lsPlusPureFlagsRun`), block-local
     affine forms (`AffineLocalX`, `AffineLocalY`), and split-local `LS₊` DAG proofs
     (`IsSplitLocalLSPlusProof`) where lifts act on block-pure lines and square cuts stay
     within `X` or `Y` while linear combinations mix `X, Y, Z` freely.
   - Extracts an explicit `WellFormed`, `AllBinaryMRC` fan-in-`2` `MonotoneRealCircuit nZ`
     interpolant (`lsPlusSplitLocal_to_monotone_real_interpolant`) under either polarity regime
     (`S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S`), of size
     `≤ max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * π.wireSize + 1`.
   - Companion module `PNP.LovaszThetaSDPInterpolation` establishes unrestricted `0`- and
     `1`-round `LS` / `LS₊` monotone LP / SDP interpolation via Dash's Product-Matrix Gluing
     and the explicit `O(n²)` Lovász `ϑ` `MonotoneSDPCircuit` separation on `Clique–Coloring`.

## Verified Literature Venues

- **Pavel Pudlák (1999):** *On the complexity of the propositional calculus*, in *Sets and Proofs*
  (London Mathematical Society Lecture Note Series 258), Cambridge University Press, 1999,
  pp. 197–218.
- **Sanjeeb Dash (2002 / 2005):** *An exponential lower bound on the length of some classes of
  branch-and-cut proofs*, *IPCO 2002* / *Mathematics of Operations Research* 30(3):678–700, 2005,
  `doi:10.1287/moor.1050.0151`.
- **Sanjeeb Dash (2010):** *Exponential lower bounds for cutting-plane proofs on restricted
  branching rules*, *Operations Research Letters* 38(2):109–114, 2010.
-/

namespace PNP.DashLSPlusSDPInterpolation

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneUnsatCertificateCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.CuttingPlanesRealInterpolationCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.SheraliAdamsCore (litPoly_eval clausePoly_eval_eq)
open PNP.ChvatalGomoryRankCore (PolySystem InUnitCube FracSol IntSol cpHoldsQ cpLhsQ cnfToPolySystem)
open PNP.SumOfSquaresCoreAndDuality
open PNP.LSAndLSPlusDAGProofCore
open PNP.LovaszSchrijverPSDCore
open PNP.LSPlusProtectionAndPHPLowerBound
open PNP.CliqueCardinalityLSPlusSeparation
open PNP.LSPlusSemidefiniteCore
open PNP.PudlakDashLSFeasibleInterpolation
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval)

section DashLSPlusSDP

/-! ## Local List & Rational Sum Utilities -/

private theorem qSum_nil_l {α : Type} (f : α → ℚ) : qSum [] f = 0 := rfl
private theorem qSum_cons_l {α : Type} (x : α) (xs : List α) (f : α → ℚ) :
    qSum (x :: xs) f = f x + qSum xs f := rfl
private theorem qSum_congr_l {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x = g x) : qSum xs f = qSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [qSum_cons_l, qSum_cons_l, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
private theorem qSum_add_l {α : Type} (xs : List α) (f g : α → ℚ) :
    qSum xs (fun x => f x + g x) = qSum xs f + qSum xs g := by
  induction xs with
  | nil => simp [qSum_nil_l]
  | cons x xs ih => simp only [qSum_cons_l, ih]; ring
private theorem qSum_sub_l {α : Type} (xs : List α) (f g : α → ℚ) :
    qSum xs f - qSum xs g = qSum xs (fun x => f x - g x) := by
  induction xs with
  | nil => simp [qSum_nil_l]
  | cons x xs ih => simp only [qSum_cons_l, ← ih]; ring
private theorem qSum_le_l {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x ≤ g x) : qSum xs f ≤ qSum xs g := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
      rw [qSum_cons_l, qSum_cons_l]
      exact add_le_add (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
private theorem qSum_mul_left_l {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ) :
    qSum xs (fun x => c * f x) = c * qSum xs f := by
  induction xs with
  | nil => simp [qSum_nil_l]
  | cons x xs ih => simp only [qSum_cons_l, ih]; ring
private theorem qSum_zero_l {α : Type} {xs : List α} {f : α → ℚ}
    (h : ∀ x ∈ xs, f x = 0) : qSum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [qSum_cons_l, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
        add_zero]
private theorem qSum_nonneg_l {α : Type} {xs : List α} {f : α → ℚ}
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ qSum xs f := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
      rw [qSum_cons_l]
      exact add_nonneg (hf x List.mem_cons_self)
        (ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)))
private theorem qSum_ite_eq_nodup_l {α : Type} [DecidableEq α] (target : α) (val : ℚ) :
    ∀ {xs : List α}, xs.Nodup → target ∈ xs →
      qSum xs (fun x => if x = target then val else 0) = val
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, hnd, hmem => by
      obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
      rw [qSum_cons_l]
      rcases List.mem_cons.mp hmem with hxt | hmem'
      · subst hxt
        have hz : qSum xs (fun y => if y = target then val else 0) = 0 :=
          qSum_zero_l fun y hy => by
            have hne : y ≠ target := fun h => hx (h ▸ hy)
            simp [hne]
        simp [hz]
      · have hne : x ≠ target := fun h => hx (h ▸ hmem')
        simp [hne, qSum_ite_eq_nodup_l target val hnd' hmem']
private theorem intSum_congr_l {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : intSum xs f = intSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [intSum_cons, intSum_cons, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
private theorem clause_eval_congr_l {n : Nat} {c : Clause n} {a₁ a₂ : Assignment n}
    (h : ∀ l ∈ c, l.eval a₁ = l.eval a₂) : c.eval a₁ = c.eval a₂ := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [Clause.eval, List.any_cons, h l List.mem_cons_self]
      congr 1
      exact ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
private theorem ratSum_eq_qSum_l {α : Type} (xs : List α) (f : α → ℚ) :
    SheraliAdamsCore.ratSum xs f = qSum xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [SheraliAdamsCore.ratSum, qSum_cons_l, ih]
private theorem qSum_append_l {α : Type} (xs ys : List α) (f : α → ℚ) :
    qSum (xs ++ ys) f = qSum xs f + qSum ys f := by
  induction xs with
  | nil => simp [qSum_nil_l]
  | cons x xs ih => simp only [List.cons_append, qSum_cons_l, ih]; ring
private theorem qSum_swap_l {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℚ) :
    qSum xs (fun x => qSum ys (fun y => f x y)) =
      qSum ys (fun y => qSum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [qSum_zero_l]
  | cons x xs ih => simp only [qSum_cons_l, ih, qSum_add_l]
private theorem qSum_finRange_eq_sum_l {m : Nat} (f : Fin m → ℚ) :
    qSum (List.finRange m) f = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp [qSum_nil_l]
  | succ m ih =>
      rw [List.finRange_succ_last, qSum_append_l, qSum_cons_l, qSum_nil_l, add_zero,
        Fin.sum_univ_castSucc]
      congr 1
      have hmap : qSum (List.map Fin.castSucc (List.finRange m)) f =
          qSum (List.finRange m) (fun i => f i.castSucc) := by
        clear ih
        induction List.finRange m with
        | nil => rfl
        | cons a rest ih2 => simp [qSum_cons_l, ih2]
      rw [hmap, ih]
private theorem qSum_finRange_split_l {m k : Nat} (f : Fin (m + k) → ℚ) :
    qSum (List.finRange (m + k)) f =
      qSum (List.finRange m) (fun i => f ⟨i.val, by omega⟩) +
        qSum (List.finRange k) (fun j => f ⟨m + j.val, by omega⟩) := by
  rw [qSum_finRange_eq_sum_l, qSum_finRange_eq_sum_l, qSum_finRange_eq_sum_l, Fin.sum_univ_add]
  rfl
private theorem getD_map_ineq_l {n : Nat} (prev : List (LSPlusDAGLine n)) (i : Nat) :
    (prev.map LSPlusDAGLine.ineq).getD i (.zero n) = (prev.getD i (.zero n)).ineq := by
  induction prev generalizing i with
  | nil => rfl
  | cons p ps ih =>
      cases i with
      | zero => rfl
      | succ k =>
          simp only [List.map_cons, List.getD, List.getElem?_cons_succ]
          exact ih k

/-! ## Section 1: Split-Local `LS₊` Monotone Real Feasible Interpolation -/

/-- Block-`X` locality for an affine form `f` on `nA + nB + nZ`: every coefficient outside
the private `X`-block vanishes. -/
def AffineLocalX {nA nB nZ : Nat} (f : AffineForm (nA + nB + nZ)) : Prop :=
  ∀ w : Fin (nA + nB + nZ), isVarX nA nB nZ w = false → f.coeff w = 0

/-- Block-`Y` locality for an affine form `f` on `nA + nB + nZ`: every coefficient outside
the private `Y`-block vanishes. -/
def AffineLocalY {nA nB nZ : Nat} (f : AffineForm (nA + nB + nZ)) : Prop :=
  ∀ w : Fin (nA + nB + nZ), isVarY nA nB nZ w = false → f.coeff w = 0

/-- Decidable Boolean check for `AffineLocalX f`. -/
def isAffineLocalXBool {nA nB nZ : Nat} (f : AffineForm (nA + nB + nZ)) : Bool :=
  (List.finRange (nA + nB + nZ)).all (fun w => isVarX nA nB nZ w || decide (f.coeff w = 0))

/-- Decidable Boolean check for `AffineLocalY f`. -/
def isAffineLocalYBool {nA nB nZ : Nat} (f : AffineForm (nA + nB + nZ)) : Bool :=
  (List.finRange (nA + nB + nZ)).all (fun w => isVarY nA nB nZ w || decide (f.coeff w = 0))

private theorem isAffineLocalXBool_eq_true_iff {nA nB nZ : Nat}
    (f : AffineForm (nA + nB + nZ)) :
    isAffineLocalXBool f = true ↔ AffineLocalX f := by
  simp only [isAffineLocalXBool, AffineLocalX, List.all_eq_true, List.mem_finRange,
    forall_true_left, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h w hw
    rcases h w with hx | hc
    · rw [hx] at hw; cases hw
    · exact hc
  · intro h w
    by_cases hx : isVarX nA nB nZ w = true
    · exact Or.inl hx
    · exact Or.inr (h w (Bool.eq_false_iff.mpr hx))

private theorem isAffineLocalYBool_eq_true_iff {nA nB nZ : Nat}
    (f : AffineForm (nA + nB + nZ)) :
    isAffineLocalYBool f = true ↔ AffineLocalY f := by
  simp only [isAffineLocalYBool, AffineLocalY, List.all_eq_true, List.mem_finRange,
    forall_true_left, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h w hw
    rcases h w with hy | hc
    · rw [hy] at hw; cases hw
    · exact hc
  · intro h w
    by_cases hy : isVarY nA nB nZ w = true
    · exact Or.inl hy
    · exact Or.inr (h w (Bool.eq_false_iff.mpr hy))

/-- Boolean check that clause `c` mentions only private `X`-variables. -/
def isPureXClause (nA nB nZ : Nat) (c : Clause (nA + nB + nZ)) : Bool :=
  c.all (fun l => isVarX nA nB nZ l.var)

/-- Boolean check that clause `c` mentions only private `Y`-variables. -/
def isPureYClause (nA nB nZ : Nat) (c : Clause (nA + nB + nZ)) : Bool :=
  c.all (fun l => isVarY nA nB nZ l.var)

/-- Single-step provenance update `(isPureX, isPureY)` along an `LSPlusDAGStep`. -/
def lsPlusPureFlagsStep {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (flags : List (Bool × Bool)) : LSPlusDAGStep (nA + nB + nZ) → Bool × Bool
  | .axiomClause c =>
      (decide (c ∈ S.clausesA) && isPureXClause nA nB nZ c,
       decide (c ∈ S.clausesB) && isPureYClause nA nB nZ c)
  | .axiomNonneg v => (isVarX nA nB nZ v, isVarY nA nB nZ v)
  | .axiomUpper v => (isVarX nA nB nZ v, isVarY nA nB nZ v)
  | .axiomOne => (true, true)
  | .combine lin lp ln sq _ =>
      let px :=
        lin.all (fun t => (flags.getD t.2 (false, false)).1) &&
        lp.all (fun t => isVarX nA nB nZ t.2.1 && (flags.getD t.2.2 (false, false)).1) &&
        ln.all (fun t => isVarX nA nB nZ t.2.1 && (flags.getD t.2.2 (false, false)).1) &&
        sq.all (fun t => isAffineLocalXBool t.2)
      let py :=
        lin.all (fun t => (flags.getD t.2 (false, false)).2) &&
        lp.all (fun t => isVarY nA nB nZ t.2.1 && (flags.getD t.2.2 (false, false)).2) &&
        ln.all (fun t => isVarY nA nB nZ t.2.1 && (flags.getD t.2.2 (false, false)).2) &&
        sq.all (fun t => isAffineLocalYBool t.2)
      (px, py)

/-- Sequential provenance trace `(isPureX, isPureY)` over `LSPlusDAGStep`s. -/
def lsPlusPureFlagsRun {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (flags : List (Bool × Bool)) : List (LSPlusDAGStep (nA + nB + nZ)) → List (Bool × Bool)
  | [] => flags
  | s :: ss => lsPlusPureFlagsRun S (flags ++ [lsPlusPureFlagsStep S flags s]) ss

private theorem lsPlusPureFlagsRun_length {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    ∀ (flags : List (Bool × Bool)) (ss : List (LSPlusDAGStep (nA + nB + nZ))),
      (lsPlusPureFlagsRun S flags ss).length = flags.length + ss.length
  | _, [] => by simp [lsPlusPureFlagsRun]
  | flags, s :: ss => by
      rw [lsPlusPureFlagsRun, lsPlusPureFlagsRun_length, List.length_append,
        List.length_singleton, List.length_cons]
      omega

private theorem lsPlusPureFlagsRun_prefix_getD {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    ∀ (ss : List (LSPlusDAGStep (nA + nB + nZ))) (flags : List (Bool × Bool)) {i : Nat},
      i < flags.length →
      (lsPlusPureFlagsRun S flags ss).getD i (false, false) = flags.getD i (false, false)
  | [], _, _, _ => rfl
  | s :: ss, flags, i, hi => by
      have hi1 : i < (flags ++ [lsPlusPureFlagsStep S flags s]).length := by
        simp only [List.length_append]; omega
      rw [lsPlusPureFlagsRun, lsPlusPureFlagsRun_prefix_getD S ss _ hi1]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Split-local validity of an `LSPlusDAGStep` relative to current `flags`: all lifts multiply
only `X`-pure lines by `X`-variables or `Y`-pure lines by `Y`-variables, and all squares are
supported strictly within `X` or `Y`. -/
def IsSplitLocalLSPlusStep {nA nB nZ : Nat} (flags : List (Bool × Bool)) :
    LSPlusDAGStep (nA + nB + nZ) → Prop
  | .combine _ lp ln sq _ =>
      (∀ t ∈ lp,
        (isVarX nA nB nZ t.2.1 = true ∧ (flags.getD t.2.2 (false, false)).1 = true) ∨
        (isVarY nA nB nZ t.2.1 = true ∧ (flags.getD t.2.2 (false, false)).2 = true)) ∧
      (∀ t ∈ ln,
        (isVarX nA nB nZ t.2.1 = true ∧ (flags.getD t.2.2 (false, false)).1 = true) ∨
        (isVarY nA nB nZ t.2.1 = true ∧ (flags.getD t.2.2 (false, false)).2 = true)) ∧
      (∀ t ∈ sq, AffineLocalX t.2 ∨ AffineLocalY t.2)
  | _ => True

/-- Prefix-recursive predicate stating every step of `ss` is split-local given `flags`. -/
def IsSplitLocalLSPlusSteps {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (flags : List (Bool × Bool)) : List (LSPlusDAGStep (nA + nB + nZ)) → Prop
  | [] => True
  | s :: ss =>
      IsSplitLocalLSPlusStep flags s ∧
      IsSplitLocalLSPlusSteps S (flags ++ [lsPlusPureFlagsStep S flags s]) ss

/-- Split-local `LS₊` DAG refutation: every step satisfies `IsSplitLocalLSPlusSteps`. -/
def IsSplitLocalLSPlusProof {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : LSPlusDAGProof S.toCNF) : Prop :=
  IsSplitLocalLSPlusSteps S [] π.steps

private theorem isVarX_splitVarX_local {nA nB nZ : Nat} (i : Fin nA) :
    isVarX nA nB nZ (splitVarX nA nB nZ i) = true := by
  dsimp only [isVarX, splitVarX]; exact decide_eq_true i.isLt

private theorem isVarY_splitVarX_false {nA nB nZ : Nat} (i : Fin nA) :
    isVarY nA nB nZ (splitVarX nA nB nZ i) = false := by
  dsimp only [isVarY, splitVarX]
  have h : ¬ (nA ≤ i.val) := Nat.not_le.mpr i.isLt
  simp [h]

private theorem isVarY_splitVarY_local {nA nB nZ : Nat} (j : Fin nB) :
    isVarY nA nB nZ (splitVarY nA nB nZ j) = true := by
  dsimp only [isVarY, splitVarY]
  have h1 : nA ≤ nA + j.val := Nat.le_add_right _ _
  have h2 : nA + j.val < nA + nB := by omega
  simp [h1, h2]

private theorem isVarX_splitVarY_false {nA nB nZ : Nat} (j : Fin nB) :
    isVarX nA nB nZ (splitVarY nA nB nZ j) = false := by
  dsimp only [isVarX, splitVarY]
  have h : ¬ (nA + j.val < nA) := by omega
  simp [h]

private theorem isVarX_splitVarZ_false {nA nB nZ : Nat} (k : Fin nZ) :
    isVarX nA nB nZ (splitVarZ nA nB nZ k) = false := by
  dsimp only [isVarX, splitVarZ]
  have h : ¬ (nA + nB + k.val < nA) := by omega
  simp [h]

private theorem isVarY_splitVarZ_false {nA nB nZ : Nat} (k : Fin nZ) :
    isVarY nA nB nZ (splitVarZ nA nB nZ k) = false := by
  dsimp only [isVarY, splitVarZ]
  have h : ¬ (nA + nB + k.val < nA + nB) := by omega
  simp [h]

private theorem isVarX_ne_isVarY {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) :
    isVarX nA nB nZ v = true → isVarY nA nB nZ v = false := by
  dsimp only [isVarX, isVarY]
  intro hv
  have hlt : v.val < nA := decide_eq_true_eq.mp hv
  have hle : ¬ (nA ≤ v.val) := Nat.not_le.mpr hlt
  simp [hle]

private theorem qLineq_toQMLPoly_evalQ {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    l.toQMLPoly.evalQ (splitAssign x y z) =
      qLineqX l x + qLineqY l y + qLineqZ l z - l.rhs := by
  rw [QLineq.toQMLPoly_evalQ]
  exact congrArg (· - l.rhs) (qLineq_evalBool_splitAssign l x y z)

private theorem qLineq_evalQ_xPure {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (hy0 : qLineqY l = fun _ => 0) (hz0 : qLineqZ l = fun _ => 0)
    (x x' : Assignment nA) (y y' : Assignment nB) (z z' : Assignment nZ) :
    l.toQMLPoly.evalQ (splitAssign x y z) - l.toQMLPoly.evalQ (splitAssign x' y' z') =
      qLineqX l x - qLineqX l x' := by
  rw [qLineq_toQMLPoly_evalQ, qLineq_toQMLPoly_evalQ, hy0, hz0]
  dsimp only
  ring

private theorem qLineq_evalQ_yPure {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (hx0 : qLineqX l = fun _ => 0) (hz0 : qLineqZ l = fun _ => 0)
    (x x' : Assignment nA) (y y' : Assignment nB) (z z' : Assignment nZ) :
    l.toQMLPoly.evalQ (splitAssign x y z) - l.toQMLPoly.evalQ (splitAssign x' y' z') =
      qLineqY l y - qLineqY l y' := by
  rw [qLineq_toQMLPoly_evalQ, qLineq_toQMLPoly_evalQ, hx0, hz0]
  dsimp only
  ring

private theorem isAffineLocalX_evalQ {nA nB nZ : Nat} {f : AffineForm (nA + nB + nZ)}
    (hf : AffineLocalX f) (x : Assignment nA) (y y' : Assignment nB) (z z' : Assignment nZ) :
    f.evalQ (splitAssign x y z) = f.evalQ (splitAssign x y' z') := by
  dsimp only [AffineForm.evalQ]
  congr 1
  refine SheraliAdamsCore.ratSum_congr fun w _ => ?_
  by_cases hx : isVarX nA nB nZ w = true
  · have hw : w.val < nA := by dsimp only [isVarX] at hx; exact decide_eq_true_eq.mp hx
    simp only [splitAssign, hw, ↓reduceDIte]
  · have hzero := hf w (Bool.eq_false_iff.mpr hx)
    simp [hzero]

private theorem isAffineLocalY_evalQ {nA nB nZ : Nat} {f : AffineForm (nA + nB + nZ)}
    (hf : AffineLocalY f) (x x' : Assignment nA) (y : Assignment nB) (z z' : Assignment nZ) :
    f.evalQ (splitAssign x y z) = f.evalQ (splitAssign x' y z') := by
  dsimp only [AffineForm.evalQ]
  congr 1
  refine SheraliAdamsCore.ratSum_congr fun w _ => ?_
  by_cases hy : isVarY nA nB nZ w = true
  · have hw : nA ≤ w.val ∧ w.val < nA + nB := by
      dsimp only [isVarY] at hy
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hy
      exact hy
    have hnx : ¬ (w.val < nA) := Nat.not_lt.mpr hw.1
    simp only [splitAssign, hnx, ↓reduceDIte, hw.2]
  · have hzero := hf w (Bool.eq_false_iff.mpr hy)
    simp [hzero]

private theorem evalQ_ofLit_varX {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) (sign : Bool)
    (hv : isVarX nA nB nZ v = true) (x : Assignment nA) (y y' : Assignment nB)
    (z z' : Assignment nZ) :
    (QMLPoly.ofLit ⟨v, sign⟩).evalQ (splitAssign x y z) =
      (QMLPoly.ofLit ⟨v, sign⟩).evalQ (splitAssign x y' z') := by
  rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly, litPoly_eval, litPoly_eval]
  have hw : v.val < nA := by dsimp only [isVarX] at hv; exact decide_eq_true_eq.mp hv
  simp only [Lit.eval, splitAssign, hw, ↓reduceDIte]

private theorem evalQ_ofLit_varY {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) (sign : Bool)
    (hv : isVarY nA nB nZ v = true) (x x' : Assignment nA) (y : Assignment nB)
    (z z' : Assignment nZ) :
    (QMLPoly.ofLit ⟨v, sign⟩).evalQ (splitAssign x y z) =
      (QMLPoly.ofLit ⟨v, sign⟩).evalQ (splitAssign x' y z') := by
  rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly, litPoly_eval, litPoly_eval]
  dsimp only [isVarY] at hv
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
  have hnx : ¬ (v.val < nA) := Nat.not_lt.mpr hv.1
  simp only [Lit.eval, splitAssign, hnx, ↓reduceDIte, hv.2]

private theorem qLineq_zero_yz_of_pureEval {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (hind : ∀ x y z, l.toQMLPoly.evalQ (splitAssign x y z) =
      l.toQMLPoly.evalQ (splitAssign x (fun _ => false) (fun _ => false))) :
    (qLineqY l = fun _ => 0) ∧ (qLineqZ l = fun _ => 0) := by
  refine ⟨funext fun y => ?_, funext fun z => ?_⟩
  · have h := hind (fun _ => false) y (fun _ => false)
    rw [qLineq_toQMLPoly_evalQ, qLineq_toQMLPoly_evalQ] at h
    have hy0 : qLineqY l (fun _ => false) = 0 := by
      dsimp only [qLineqY]; exact qSum_zero_l fun _ _ => rfl
    rw [hy0, add_zero] at h
    linarith
  · have h := hind (fun _ => false) (fun _ => false) z
    rw [qLineq_toQMLPoly_evalQ, qLineq_toQMLPoly_evalQ] at h
    have hz0 : qLineqZ l (fun _ => false) = 0 := by
      dsimp only [qLineqZ]; exact qSum_zero_l fun _ _ => rfl
    rw [hz0] at h
    linarith

private theorem qLineq_zero_xz_of_pureEval {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (hind : ∀ x y z, l.toQMLPoly.evalQ (splitAssign x y z) =
      l.toQMLPoly.evalQ (splitAssign (fun _ => false) y (fun _ => false))) :
    (qLineqX l = fun _ => 0) ∧ (qLineqZ l = fun _ => 0) := by
  refine ⟨funext fun x => ?_, funext fun z => ?_⟩
  · have h := hind x (fun _ => false) (fun _ => false)
    rw [qLineq_toQMLPoly_evalQ, qLineq_toQMLPoly_evalQ] at h
    have hx0 : qLineqX l (fun _ => false) = 0 := by
      dsimp only [qLineqX]; exact qSum_zero_l fun _ _ => rfl
    rw [hx0, zero_add] at h
    linarith
  · have h := hind (fun _ => false) (fun _ => false) z
    rw [qLineq_toQMLPoly_evalQ, qLineq_toQMLPoly_evalQ] at h
    have hz0 : qLineqZ l (fun _ => false) = 0 := by
      dsimp only [qLineqZ]; exact qSum_zero_l fun _ _ => rfl
    rw [hz0] at h
    linarith

private theorem qmlPoly_evalQ_ofLit_nonneg {n : Nat} (l : Lit n) (a : Assignment n) :
    0 ≤ (QMLPoly.ofLit l).evalQ a := by
  rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
  cases l.eval a <;> norm_num

private theorem lsPlusPureFlags_sound {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    ∀ (steps : List (LSPlusDAGStep (nA + nB + nZ))) (prev : List (LSPlusDAGLine (nA + nB + nZ)))
      (flags : List (Bool × Bool)),
      lsPlusDAGStepsValid S.toCNF prev steps = true →
      flags.length = prev.length →
      (∀ i < prev.length,
        ((flags.getD i (false, false)).1 = true →
          let l := (prev.getD i (.zero _)).ineq
          qLineqY l = (fun _ => 0) ∧ qLineqZ l = (fun _ => 0) ∧
          ∀ x z, S.evalA x z = true →
            0 ≤ l.toQMLPoly.evalQ (splitAssign x (fun _ => false) (fun _ => false))) ∧
        ((flags.getD i (false, false)).2 = true →
          let l := (prev.getD i (.zero _)).ineq
          qLineqX l = (fun _ => 0) ∧ qLineqZ l = (fun _ => 0) ∧
          ∀ y z, S.evalB y z = true →
            0 ≤ l.toQMLPoly.evalQ (splitAssign (fun _ => false) y (fun _ => false)))) →
      ∀ i < (lsPlusDAGRun prev steps).length,
        (((lsPlusPureFlagsRun S flags steps).getD i (false, false)).1 = true →
          let l := ((lsPlusDAGRun prev steps).getD i (.zero _)).ineq
          qLineqY l = (fun _ => 0) ∧ qLineqZ l = (fun _ => 0) ∧
          ∀ x z, S.evalA x z = true →
            0 ≤ l.toQMLPoly.evalQ (splitAssign x (fun _ => false) (fun _ => false))) ∧
        (((lsPlusPureFlagsRun S flags steps).getD i (false, false)).2 = true →
          let l := ((lsPlusDAGRun prev steps).getD i (.zero _)).ineq
          qLineqX l = (fun _ => 0) ∧ qLineqZ l = (fun _ => 0) ∧
          ∀ y z, S.evalB y z = true →
            0 ≤ l.toQMLPoly.evalQ (splitAssign (fun _ => false) y (fun _ => false))) := by
  intro steps
  induction steps with
  | nil =>
      intro prev flags _ _ hinv i hi
      exact hinv i hi
  | cons s ss ih =>
      intro prev flags hval hflen hinv i hi
      dsimp only [lsPlusDAGStepsValid] at hval; rw [Bool.and_eq_true] at hval
      dsimp only [lsPlusDAGRun, lsPlusPureFlagsRun] at hi ⊢
      refine ih (prev ++ [s.evalLine prev]) (flags ++ [lsPlusPureFlagsStep S flags s])
        hval.2 (by simp [hflen]) (fun idx hidx => ?_) i hi
      rw [List.length_append, List.length_singleton] at hidx
      by_cases hlt : idx < prev.length
      · have hlt' : idx < flags.length := hflen ▸ hlt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
          List.getElem?_append_left hlt']
        exact hinv idx hlt
      · have heq : idx = prev.length := by omega
        subst heq
        have heq' : prev.length = flags.length := hflen.symm
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [heq', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        have hsv := hval.1
        cases s with
        | axiomClause c =>
            dsimp only [lsPlusPureFlagsStep, LSPlusDAGStep.evalLine]
            refine ⟨fun hp => ?_, fun hp => ?_⟩
            · simp only [Bool.and_eq_true, decide_eq_true_eq, isPureXClause,
                List.all_eq_true] at hp
              have hlit_eq : ∀ l ∈ c, ∀ x y z, l.eval (splitAssign x y z) =
                  l.eval (splitAssign x (fun _ => false) (fun _ => false)) := fun l hl x y z => by
                have hx := hp.2 l hl
                have hv : l.var.val < nA := by
                  dsimp only [isVarX] at hx; exact decide_eq_true_eq.mp hx
                simp only [Lit.eval, splitAssign, hv, ↓reduceDIte]
              have hcl_eq : ∀ x y z, c.eval (splitAssign x y z) =
                  c.eval (splitAssign x (fun _ => false) (fun _ => false)) := fun x y z =>
                clause_eval_congr_l fun l hl => hlit_eq l hl x y z
              have hind : ∀ x y z, (QLineq.ofClause c).toQMLPoly.evalQ (splitAssign x y z) =
                  (QLineq.ofClause c).toQMLPoly.evalQ
                    (splitAssign x (fun _ => false) (fun _ => false)) := by
                intro x y z
                rw [QMLPoly.evalQ_eq_of_equiv (QLineq.ofClause_toQMLPoly_equiv c) _,
                  QMLPoly.evalQ_eq_of_equiv (QLineq.ofClause_toQMLPoly_equiv c) _,
                  QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly,
                  clausePoly_eval_eq, clausePoly_eval_eq]
                congr 2
                exact intSum_congr_l fun l hl => by rw [hlit_eq l hl x y z]
              obtain ⟨hy0, hz0⟩ := qLineq_zero_yz_of_pureEval _ hind
              refine ⟨hy0, hz0, fun x z hx => ?_⟩
              have hce : c.eval (splitAssign x (fun _ => false) z) = true := by
                dsimp only [SplitCNF.evalA] at hx
                exact List.all_eq_true.mp hx c hp.1
              have hce1 : c.eval (splitAssign x (fun _ => false) (fun _ => false)) = true := by
                rw [← hcl_eq x (fun _ => false) z]; exact hce
              exact (QLineq.holdsBool_iff_evalQ _ _).mp (QLineq.ofClause_holdsBool c _ hce1)
            · simp only [Bool.and_eq_true, decide_eq_true_eq, isPureYClause,
                List.all_eq_true] at hp
              have hlit_eq : ∀ l ∈ c, ∀ x y z, l.eval (splitAssign x y z) =
                  l.eval (splitAssign (fun _ => false) y (fun _ => false)) := fun l hl x y z => by
                have hy := hp.2 l hl
                dsimp only [isVarY] at hy
                rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hy
                have hnx : ¬ (l.var.val < nA) := Nat.not_lt.mpr hy.1
                simp only [Lit.eval, splitAssign, hnx, ↓reduceDIte, hy.2]
              have hcl_eq : ∀ x y z, c.eval (splitAssign x y z) =
                  c.eval (splitAssign (fun _ => false) y (fun _ => false)) := fun x y z =>
                clause_eval_congr_l fun l hl => hlit_eq l hl x y z
              have hind : ∀ x y z, (QLineq.ofClause c).toQMLPoly.evalQ (splitAssign x y z) =
                  (QLineq.ofClause c).toQMLPoly.evalQ
                    (splitAssign (fun _ => false) y (fun _ => false)) := by
                intro x y z
                rw [QMLPoly.evalQ_eq_of_equiv (QLineq.ofClause_toQMLPoly_equiv c) _,
                  QMLPoly.evalQ_eq_of_equiv (QLineq.ofClause_toQMLPoly_equiv c) _,
                  QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly,
                  clausePoly_eval_eq, clausePoly_eval_eq]
                congr 2
                exact intSum_congr_l fun l hl => by rw [hlit_eq l hl x y z]
              obtain ⟨hx0, hz0⟩ := qLineq_zero_xz_of_pureEval _ hind
              refine ⟨hx0, hz0, fun y z hy => ?_⟩
              have hce : c.eval (splitAssign (fun _ => false) y z) = true := by
                dsimp only [SplitCNF.evalB] at hy
                exact List.all_eq_true.mp hy c hp.1
              have hce1 : c.eval (splitAssign (fun _ => false) y (fun _ => false)) = true := by
                rw [← hcl_eq (fun _ => false) y z]; exact hce
              exact (QLineq.holdsBool_iff_evalQ _ _).mp (QLineq.ofClause_holdsBool c _ hce1)
        | axiomNonneg v =>
            dsimp only [lsPlusPureFlagsStep, LSPlusDAGStep.evalLine]
            refine ⟨fun hx => ?_, fun hy => ?_⟩
            · have hv : v.val < nA := by dsimp only [isVarX] at hx; exact decide_eq_true_eq.mp hx
              have hind : ∀ x y z, (QLineq.varNonneg v).toQMLPoly.evalQ (splitAssign x y z) =
                  (QLineq.varNonneg v).toQMLPoly.evalQ
                    (splitAssign x (fun _ => false) (fun _ => false)) := by
                intro x y z
                rw [QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.evalBool,
                  QLineq.evalBool]
                dsimp only [QLineq.varNonneg]
                rw [qSum_ite_eq_nodup_l_assign v _ (splitAssign x y z),
                  qSum_ite_eq_nodup_l_assign v _ (splitAssign x (fun _ => false) (fun _ => false))]
                simp only [splitAssign, hv, ↓reduceDIte]
              obtain ⟨hy0, hz0⟩ := qLineq_zero_yz_of_pureEval _ hind
              refine ⟨hy0, hz0, fun x _ _ => ?_⟩
              rw [QLineq.toQMLPoly_evalQ, QLineq.evalBool]
              dsimp only [QLineq.varNonneg]
              have hnn : 0 ≤ qSum (List.finRange (nA + nB + nZ)) (fun w =>
                  if splitAssign x (fun _ => false) (fun _ => false) w
                  then (if w = v then (1 : ℚ) else 0) else 0) :=
                qSum_nonneg_l fun w _ => by split_ifs <;> norm_num
              linarith
            · dsimp only [isVarY] at hy
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hy
              have hnx : ¬ (v.val < nA) := Nat.not_lt.mpr hy.1
              have hind : ∀ x y z, (QLineq.varNonneg v).toQMLPoly.evalQ (splitAssign x y z) =
                  (QLineq.varNonneg v).toQMLPoly.evalQ
                    (splitAssign (fun _ => false) y (fun _ => false)) := by
                intro x y z
                rw [QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.evalBool,
                  QLineq.evalBool]
                dsimp only [QLineq.varNonneg]
                rw [qSum_ite_eq_nodup_l_assign v _ (splitAssign x y z),
                  qSum_ite_eq_nodup_l_assign v _ (splitAssign (fun _ => false) y (fun _ => false))]
                simp only [splitAssign, hnx, ↓reduceDIte, hy.2]
              obtain ⟨hx0, hz0⟩ := qLineq_zero_xz_of_pureEval _ hind
              refine ⟨hx0, hz0, fun y _ _ => ?_⟩
              rw [QLineq.toQMLPoly_evalQ, QLineq.evalBool]
              dsimp only [QLineq.varNonneg]
              have hnn : 0 ≤ qSum (List.finRange (nA + nB + nZ)) (fun w =>
                  if splitAssign (fun _ => false) y (fun _ => false) w
                  then (if w = v then (1 : ℚ) else 0) else 0) :=
                qSum_nonneg_l fun w _ => by split_ifs <;> norm_num
              linarith
        | axiomUpper v =>
            dsimp only [lsPlusPureFlagsStep, LSPlusDAGStep.evalLine]
            refine ⟨fun hx => ?_, fun hy => ?_⟩
            · have hv : v.val < nA := by dsimp only [isVarX] at hx; exact decide_eq_true_eq.mp hx
              have hind : ∀ x y z, (QLineq.varUpper v).toQMLPoly.evalQ (splitAssign x y z) =
                  (QLineq.varUpper v).toQMLPoly.evalQ
                    (splitAssign x (fun _ => false) (fun _ => false)) := by
                intro x y z
                rw [QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.evalBool,
                  QLineq.evalBool]
                dsimp only [QLineq.varUpper]
                rw [qSum_ite_eq_nodup_l_assign v _ (splitAssign x y z),
                  qSum_ite_eq_nodup_l_assign v _ (splitAssign x (fun _ => false) (fun _ => false))]
                simp only [splitAssign, hv, ↓reduceDIte]
              obtain ⟨hy0, hz0⟩ := qLineq_zero_yz_of_pureEval _ hind
              refine ⟨hy0, hz0, fun x _ _ => ?_⟩
              rw [QLineq.toQMLPoly_evalQ, QLineq.evalBool]
              dsimp only [QLineq.varUpper]
              rw [qSum_ite_eq_nodup_l_assign v (-1)
                (splitAssign x (fun _ => false) (fun _ => false))]
              cases (splitAssign x (fun _ => false) (fun _ => false) v) <;> norm_num
            · dsimp only [isVarY] at hy
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hy
              have hnx : ¬ (v.val < nA) := Nat.not_lt.mpr hy.1
              have hind : ∀ x y z, (QLineq.varUpper v).toQMLPoly.evalQ (splitAssign x y z) =
                  (QLineq.varUpper v).toQMLPoly.evalQ
                    (splitAssign (fun _ => false) y (fun _ => false)) := by
                intro x y z
                rw [QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.evalBool,
                  QLineq.evalBool]
                dsimp only [QLineq.varUpper]
                rw [qSum_ite_eq_nodup_l_assign v _ (splitAssign x y z),
                  qSum_ite_eq_nodup_l_assign v _ (splitAssign (fun _ => false) y (fun _ => false))]
                simp only [splitAssign, hnx, ↓reduceDIte, hy.2]
              obtain ⟨hx0, hz0⟩ := qLineq_zero_xz_of_pureEval _ hind
              refine ⟨hx0, hz0, fun y _ _ => ?_⟩
              rw [QLineq.toQMLPoly_evalQ, QLineq.evalBool]
              dsimp only [QLineq.varUpper]
              rw [qSum_ite_eq_nodup_l_assign v (-1)
                (splitAssign (fun _ => false) y (fun _ => false))]
              cases (splitAssign (fun _ => false) y (fun _ => false) v) <;> norm_num
        | axiomOne =>
            dsimp only [lsPlusPureFlagsStep, LSPlusDAGStep.evalLine]
            have h1ev : ∀ a : Assignment (nA + nB + nZ),
                (QLineq.one (nA + nB + nZ)).toQMLPoly.evalQ a = 1 := fun a => by
              rw [QLineq.toQMLPoly_evalQ, QLineq.evalBool]
              dsimp only [QLineq.one]
              rw [qSum_zero_l (fun _ _ => by simp)]
              norm_num
            have hindX : ∀ x y z, (QLineq.one (nA + nB + nZ)).toQMLPoly.evalQ (splitAssign x y z) =
                (QLineq.one (nA + nB + nZ)).toQMLPoly.evalQ
                  (splitAssign x (fun _ => false) (fun _ => false)) := fun _ _ _ => by
              rw [h1ev, h1ev]
            have hindY : ∀ x y z, (QLineq.one (nA + nB + nZ)).toQMLPoly.evalQ (splitAssign x y z) =
                (QLineq.one (nA + nB + nZ)).toQMLPoly.evalQ
                  (splitAssign (fun _ => false) y (fun _ => false)) := fun _ _ _ => by
              rw [h1ev, h1ev]
            exact ⟨fun _ => ⟨(qLineq_zero_yz_of_pureEval _ hindX).1,
              (qLineq_zero_yz_of_pureEval _ hindX).2, fun _ _ _ => by rw [h1ev]; exact zero_le_one⟩,
              fun _ => ⟨(qLineq_zero_xz_of_pureEval _ hindY).1,
                (qLineq_zero_xz_of_pureEval _ hindY).2, fun _ _ _ => by
                  rw [h1ev]; exact zero_le_one⟩⟩
        | combine lin lp ln sq target =>
            dsimp only [LSPlusDAGStep.isValid] at hsv
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsv
            have heqv := QMLPoly.evalQ_eq_of_equiv ((QMLPoly.equivBool_eq_true_iff _ _).mp hsv.2)
            dsimp only [lsPlusPureFlagsStep, LSPlusDAGStep.evalLine]
            refine ⟨fun hpx => ?_, fun hpy => ?_⟩
            · simp only [Bool.and_eq_true, List.all_eq_true] at hpx
              have hlin := hpx.1.1.1
              have hlp := hpx.1.1.2
              have hln := hpx.1.2
              have hsq := hpx.2
              have hind : ∀ x y z, target.toQMLPoly.evalQ (splitAssign x y z) =
                  target.toQMLPoly.evalQ (splitAssign x (fun _ => false) (fun _ => false)) := by
                intro x y z
                rw [← heqv (splitAssign x y z), ← heqv (splitAssign x (fun _ => false)
                  (fun _ => false))]
                dsimp only [LSPlusDAGStep.combinePoly]
                rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
                  QMLPoly.evalQ_add, QMLPoly.evalQ_add, linTermsPoly_evalQ, linTermsPoly_evalQ,
                  liftTermsPoly_evalQ, liftTermsPoly_evalQ, liftTermsPoly_evalQ,
                  liftTermsPoly_evalQ, sqTermsPoly_evalQ, sqTermsPoly_evalQ]
                have eLin : qSum lin (fun t => t.1 * ((prev.map LSPlusDAGLine.ineq).getD t.2
                      (.zero _)).toQMLPoly.evalQ (splitAssign x y z)) =
                    qSum lin (fun t => t.1 * ((prev.map LSPlusDAGLine.ineq).getD t.2
                      (.zero _)).toQMLPoly.evalQ
                        (splitAssign x (fun _ => false) (fun _ => false))) := by
                  refine qSum_congr_l fun t ht => ?_
                  congr 1
                  have ht_lt : t.2 < prev.length := (hsv.1.1.1.1 t ht).2
                  have hp_t := (hinv t.2 ht_lt).1 (hlin t ht)
                  rw [getD_map_ineq_l]
                  have hsub := qLineq_evalQ_xPure (prev.getD t.2 (.zero _)).ineq
                    hp_t.1 hp_t.2.1 x x y (fun _ => false) z (fun _ => false)
                  linarith
                have eLp : qSum lp (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, true⟩).evalQ
                      (splitAssign x y z) * ((prev.map LSPlusDAGLine.ineq).getD t.2.2
                      (.zero _)).toQMLPoly.evalQ (splitAssign x y z))) =
                    qSum lp (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, true⟩).evalQ
                      (splitAssign x (fun _ => false) (fun _ => false)) *
                      ((prev.map LSPlusDAGLine.ineq).getD t.2.2 (.zero _)).toQMLPoly.evalQ
                        (splitAssign x (fun _ => false) (fun _ => false)))) := by
                  refine qSum_congr_l fun t ht => ?_
                  have htf := hlp t ht
                  have ht_lt : t.2.2 < prev.length := (hsv.1.1.1.2 t ht).2
                  have hp_t := (hinv t.2.2 ht_lt).1 htf.2
                  rw [evalQ_ofLit_varX t.2.1 true htf.1 x y (fun _ => false) z (fun _ => false),
                    getD_map_ineq_l]
                  have hsub := qLineq_evalQ_xPure (prev.getD t.2.2 (.zero _)).ineq
                    hp_t.1 hp_t.2.1 x x y (fun _ => false) z (fun _ => false)
                  have heq_p : (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ (splitAssign x y z) =
                      (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ
                        (splitAssign x (fun _ => false) (fun _ => false)) := by linarith
                  rw [heq_p]
                have eLn : qSum ln (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, false⟩).evalQ
                      (splitAssign x y z) * ((prev.map LSPlusDAGLine.ineq).getD t.2.2
                      (.zero _)).toQMLPoly.evalQ (splitAssign x y z))) =
                    qSum ln (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, false⟩).evalQ
                      (splitAssign x (fun _ => false) (fun _ => false)) *
                      ((prev.map LSPlusDAGLine.ineq).getD t.2.2 (.zero _)).toQMLPoly.evalQ
                        (splitAssign x (fun _ => false) (fun _ => false)))) := by
                  refine qSum_congr_l fun t ht => ?_
                  have htf := hln t ht
                  have ht_lt : t.2.2 < prev.length := (hsv.1.1.2 t ht).2
                  have hp_t := (hinv t.2.2 ht_lt).1 htf.2
                  rw [evalQ_ofLit_varX t.2.1 false htf.1 x y (fun _ => false) z (fun _ => false),
                    getD_map_ineq_l]
                  have hsub := qLineq_evalQ_xPure (prev.getD t.2.2 (.zero _)).ineq
                    hp_t.1 hp_t.2.1 x x y (fun _ => false) z (fun _ => false)
                  have heq_p : (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ (splitAssign x y z) =
                      (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ
                        (splitAssign x (fun _ => false) (fun _ => false)) := by linarith
                  rw [heq_p]
                have eSq : qSum sq (fun t => t.1 * (t.2.evalQ (splitAssign x y z) *
                      t.2.evalQ (splitAssign x y z))) =
                    qSum sq (fun t => t.1 * (t.2.evalQ
                      (splitAssign x (fun _ => false) (fun _ => false)) *
                      t.2.evalQ (splitAssign x (fun _ => false) (fun _ => false)))) := by
                  refine qSum_congr_l fun t ht => ?_
                  have htx := (isAffineLocalXBool_eq_true_iff t.2).mp (hsq t ht)
                  rw [isAffineLocalX_evalQ htx x y (fun _ => false) z (fun _ => false)]
                rw [eLin, eLp, eLn, eSq]
              obtain ⟨hy0, hz0⟩ := qLineq_zero_yz_of_pureEval _ hind
              refine ⟨hy0, hz0, fun x z hx => ?_⟩
              rw [← heqv (splitAssign x (fun _ => false) (fun _ => false))]
              dsimp only [LSPlusDAGStep.combinePoly]
              rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
                linTermsPoly_evalQ, liftTermsPoly_evalQ, liftTermsPoly_evalQ, sqTermsPoly_evalQ]
              refine add_nonneg (add_nonneg ?_ ?_) (add_nonneg ?_ ?_)
              · refine qSum_nonneg_l fun t ht => mul_nonneg (hsv.1.1.1.1 t ht).1 ?_
                rw [getD_map_ineq_l]
                exact (hinv t.2 (hsv.1.1.1.1 t ht).2).1 (hlin t ht) |>.2.2 x z hx
              · refine qSum_nonneg_l fun t ht => mul_nonneg (hsv.1.1.1.2 t ht).1
                  (mul_nonneg (qmlPoly_evalQ_ofLit_nonneg _ _) ?_)
                rw [getD_map_ineq_l]
                have htf := hlp t ht
                exact (hinv t.2.2 (hsv.1.1.1.2 t ht).2).1 htf.2 |>.2.2 x z hx
              · refine qSum_nonneg_l fun t ht => mul_nonneg (hsv.1.1.2 t ht).1
                  (mul_nonneg (qmlPoly_evalQ_ofLit_nonneg _ _) ?_)
                rw [getD_map_ineq_l]
                have htf := hln t ht
                exact (hinv t.2.2 (hsv.1.1.2 t ht).2).1 htf.2 |>.2.2 x z hx
              · exact qSum_nonneg_l fun t ht => mul_nonneg (hsv.1.2 t ht) (mul_self_nonneg _)
            · simp only [Bool.and_eq_true, List.all_eq_true] at hpy
              have hlin := hpy.1.1.1
              have hlp := hpy.1.1.2
              have hln := hpy.1.2
              have hsq := hpy.2
              have hind : ∀ x y z, target.toQMLPoly.evalQ (splitAssign x y z) =
                  target.toQMLPoly.evalQ (splitAssign (fun _ => false) y (fun _ => false)) := by
                intro x y z
                rw [← heqv (splitAssign x y z), ← heqv (splitAssign (fun _ => false) y
                  (fun _ => false))]
                dsimp only [LSPlusDAGStep.combinePoly]
                rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
                  QMLPoly.evalQ_add, QMLPoly.evalQ_add, linTermsPoly_evalQ, linTermsPoly_evalQ,
                  liftTermsPoly_evalQ, liftTermsPoly_evalQ, liftTermsPoly_evalQ,
                  liftTermsPoly_evalQ, sqTermsPoly_evalQ, sqTermsPoly_evalQ]
                have eLin : qSum lin (fun t => t.1 * ((prev.map LSPlusDAGLine.ineq).getD t.2
                      (.zero _)).toQMLPoly.evalQ (splitAssign x y z)) =
                    qSum lin (fun t => t.1 * ((prev.map LSPlusDAGLine.ineq).getD t.2
                      (.zero _)).toQMLPoly.evalQ
                        (splitAssign (fun _ => false) y (fun _ => false))) := by
                  refine qSum_congr_l fun t ht => ?_
                  congr 1
                  have ht_lt : t.2 < prev.length := (hsv.1.1.1.1 t ht).2
                  have hp_t := (hinv t.2 ht_lt).2 (hlin t ht)
                  rw [getD_map_ineq_l]
                  have hsub := qLineq_evalQ_yPure (prev.getD t.2 (.zero _)).ineq
                    hp_t.1 hp_t.2.1 x (fun _ => false) y y z (fun _ => false)
                  linarith
                have eLp : qSum lp (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, true⟩).evalQ
                      (splitAssign x y z) * ((prev.map LSPlusDAGLine.ineq).getD t.2.2
                      (.zero _)).toQMLPoly.evalQ (splitAssign x y z))) =
                    qSum lp (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, true⟩).evalQ
                      (splitAssign (fun _ => false) y (fun _ => false)) *
                      ((prev.map LSPlusDAGLine.ineq).getD t.2.2 (.zero _)).toQMLPoly.evalQ
                        (splitAssign (fun _ => false) y (fun _ => false)))) := by
                  refine qSum_congr_l fun t ht => ?_
                  have htf := hlp t ht
                  have ht_lt : t.2.2 < prev.length := (hsv.1.1.1.2 t ht).2
                  have hp_t := (hinv t.2.2 ht_lt).2 htf.2
                  rw [evalQ_ofLit_varY t.2.1 true htf.1 x (fun _ => false) y z (fun _ => false),
                    getD_map_ineq_l]
                  have hsub := qLineq_evalQ_yPure (prev.getD t.2.2 (.zero _)).ineq
                    hp_t.1 hp_t.2.1 x (fun _ => false) y y z (fun _ => false)
                  have heq_p : (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ (splitAssign x y z) =
                      (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ
                        (splitAssign (fun _ => false) y (fun _ => false)) := by linarith
                  rw [heq_p]
                have eLn : qSum ln (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, false⟩).evalQ
                      (splitAssign x y z) * ((prev.map LSPlusDAGLine.ineq).getD t.2.2
                      (.zero _)).toQMLPoly.evalQ (splitAssign x y z))) =
                    qSum ln (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, false⟩).evalQ
                      (splitAssign (fun _ => false) y (fun _ => false)) *
                      ((prev.map LSPlusDAGLine.ineq).getD t.2.2 (.zero _)).toQMLPoly.evalQ
                        (splitAssign (fun _ => false) y (fun _ => false)))) := by
                  refine qSum_congr_l fun t ht => ?_
                  have htf := hln t ht
                  have ht_lt : t.2.2 < prev.length := (hsv.1.1.2 t ht).2
                  have hp_t := (hinv t.2.2 ht_lt).2 htf.2
                  rw [evalQ_ofLit_varY t.2.1 false htf.1 x (fun _ => false) y z (fun _ => false),
                    getD_map_ineq_l]
                  have hsub := qLineq_evalQ_yPure (prev.getD t.2.2 (.zero _)).ineq
                    hp_t.1 hp_t.2.1 x (fun _ => false) y y z (fun _ => false)
                  have heq_p : (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ (splitAssign x y z) =
                      (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ
                        (splitAssign (fun _ => false) y (fun _ => false)) := by linarith
                  rw [heq_p]
                have eSq : qSum sq (fun t => t.1 * (t.2.evalQ (splitAssign x y z) *
                      t.2.evalQ (splitAssign x y z))) =
                    qSum sq (fun t => t.1 * (t.2.evalQ
                      (splitAssign (fun _ => false) y (fun _ => false)) *
                      t.2.evalQ (splitAssign (fun _ => false) y (fun _ => false)))) := by
                  refine qSum_congr_l fun t ht => ?_
                  have hty := (isAffineLocalYBool_eq_true_iff t.2).mp (hsq t ht)
                  rw [isAffineLocalY_evalQ hty x (fun _ => false) y z (fun _ => false)]
                rw [eLin, eLp, eLn, eSq]
              obtain ⟨hx0, hz0⟩ := qLineq_zero_xz_of_pureEval _ hind
              refine ⟨hx0, hz0, fun y z hy => ?_⟩
              rw [← heqv (splitAssign (fun _ => false) y (fun _ => false))]
              dsimp only [LSPlusDAGStep.combinePoly]
              rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
                linTermsPoly_evalQ, liftTermsPoly_evalQ, liftTermsPoly_evalQ, sqTermsPoly_evalQ]
              refine add_nonneg (add_nonneg ?_ ?_) (add_nonneg ?_ ?_)
              · refine qSum_nonneg_l fun t ht => mul_nonneg (hsv.1.1.1.1 t ht).1 ?_
                rw [getD_map_ineq_l]
                exact (hinv t.2 (hsv.1.1.1.1 t ht).2).2 (hlin t ht) |>.2.2 y z hy
              · refine qSum_nonneg_l fun t ht => mul_nonneg (hsv.1.1.1.2 t ht).1
                  (mul_nonneg (qmlPoly_evalQ_ofLit_nonneg _ _) ?_)
                rw [getD_map_ineq_l]
                have htf := hlp t ht
                exact (hinv t.2.2 (hsv.1.1.1.2 t ht).2).2 htf.2 |>.2.2 y z hy
              · refine qSum_nonneg_l fun t ht => mul_nonneg (hsv.1.1.2 t ht).1
                  (mul_nonneg (qmlPoly_evalQ_ofLit_nonneg _ _) ?_)
                rw [getD_map_ineq_l]
                have htf := hln t ht
                exact (hinv t.2.2 (hsv.1.1.2 t ht).2).2 htf.2 |>.2.2 y z hy
              · exact qSum_nonneg_l fun t ht => mul_nonneg (hsv.1.2 t ht) (mul_self_nonneg _)
where
  qSum_ite_eq_nodup_l_assign (v : Fin (nA + nB + nZ)) (val : ℚ)
      (a : Assignment (nA + nB + nZ)) :
      qSum (List.finRange (nA + nB + nZ))
        (fun w => if a w then (if w = v then val else 0) else 0) =
      if a v then val else 0 := by
    have heq : qSum (List.finRange (nA + nB + nZ))
        (fun w => if a w then (if w = v then val else 0) else 0) =
        qSum (List.finRange (nA + nB + nZ))
          (fun w => if w = v then (if a v then val else 0) else 0) :=
      qSum_congr_l fun w _ => by
        by_cases hw : w = v
        · subst hw; cases a w <;> simp
        · simp [hw]
    rw [heq]
    exact qSum_ite_eq_nodup_l v (if a v then val else 0)
      (List.nodup_finRange _) (List.mem_finRange v)

private theorem qLineqZ_ofClause_posZ_l {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (hpos : ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true)
    (z : Assignment nZ) :
    qLineqZ (QLineq.ofClause c) z =
      qSum (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c) (fun k => boolToRat (z k)) := by
  dsimp only [qLineqZ, QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq]
  induction c with
  | nil =>
      simp only [zVarsOfClause, qSum_nil_l]
      exact qSum_zero_l fun k _ => by cases z k <;> simp [intSum_nil]
  | cons lt ls ih =>
      have hls : ∀ l ∈ ls, isVarZ nA nB nZ l.var = true → l.sign = true := fun l hl =>
        hpos l (List.mem_cons_of_mem _ hl)
      have ih' := ih hls
      have hstep : qSum (List.finRange nZ) (fun k =>
          if z k then ((intSum (lt :: ls) (fun l =>
            if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0) : Int) : ℚ)
          else 0) =
          qSum (List.finRange nZ) (fun k =>
            (if z k then ((intSum ls (fun l =>
              if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0) : Int) : ℚ)
            else 0) +
            (if nA + nB ≤ lt.var.val then
              (if splitVarZ nA nB nZ k = lt.var then boolToRat (z k) else 0)
            else 0)) := by
        refine qSum_congr_l fun k _ => ?_
        rw [intSum_cons, Int.cast_add]
        by_cases hZ : nA + nB ≤ lt.var.val
        · have hsign : lt.sign = true := hpos lt List.mem_cons_self (decide_eq_true hZ)
          by_cases hkv : splitVarZ nA nB nZ k = lt.var
          · simp only [hZ, ↓reduceIte, hkv, hsign]
            cases z k
            · simp [boolToRat]
            · simp [boolToRat]; ring
          · have hneq : (lt.var == splitVarZ nA nB nZ k) = false :=
              beq_false_of_ne (fun h => hkv h.symm)
            simp only [hZ, ↓reduceIte, hkv, hneq]
            cases z k <;> simp
        · have hkv : ∀ k' : Fin nZ, splitVarZ nA nB nZ k' ≠ lt.var := fun k' h => by
            apply hZ
            have hv : (splitVarZ nA nB nZ k').val = lt.var.val := congrArg Fin.val h
            dsimp only [splitVarZ] at hv; omega
          have hneq : (lt.var == splitVarZ nA nB nZ k) = false :=
            beq_false_of_ne (fun h => hkv k h.symm)
          simp only [hZ, ↓reduceIte, hneq, Bool.false_eq_true]
          cases z k <;> simp
      rw [hstep, qSum_add_l, ih']
      dsimp only [zVarsOfClause]
      by_cases hZ : nA + nB ≤ lt.var.val
      · simp only [hZ, ↓reduceIte, ↓reduceDIte, qSum_cons_l]
        let k₀ : Fin nZ := ⟨lt.var.val - (nA + nB), by omega⟩
        have hk₀ : splitVarZ nA nB nZ k₀ = lt.var := by
          apply Fin.ext; dsimp only [splitVarZ, k₀]; omega
        have hsum_k : qSum (List.finRange nZ) (fun k =>
            if splitVarZ nA nB nZ k = lt.var then boolToRat (z k) else 0) =
            boolToRat (z k₀) := by
          have heq : qSum (List.finRange nZ) (fun k =>
              if splitVarZ nA nB nZ k = lt.var then boolToRat (z k) else 0) =
              qSum (List.finRange nZ) (fun k => if k = k₀ then boolToRat (z k₀) else 0) :=
            qSum_congr_l fun k _ => by
              by_cases hk : k = k₀
              · subst hk; simp [hk₀]
              · have hne : splitVarZ nA nB nZ k ≠ lt.var := fun h => by
                  apply hk; apply Fin.ext
                  have hv : (splitVarZ nA nB nZ k).val = lt.var.val := congrArg Fin.val h
                  dsimp only [splitVarZ] at hv; dsimp only [k₀]; omega
                simp [hk, hne]
          rw [heq]
          exact qSum_ite_eq_nodup_l k₀ (boolToRat (z k₀)) (List.nodup_finRange nZ)
            (List.mem_finRange k₀)
        rw [hsum_k]; ring
      · simp only [hZ, ↓reduceIte, ↓reduceDIte]
        have hz0 : qSum (List.finRange nZ) (fun _ => (0 : ℚ)) = 0 := qSum_zero_l fun _ _ => rfl
        rw [hz0, add_zero]

private theorem buildQZSumGates_spec_l {nZ : Nat} (zs : List (Fin nZ)) :
    ∀ (gs : List (MRCGate nZ)) (w0 : MRCWire nZ) (base : Assignment nZ → ℚ),
      w0.valid gs.length = true →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
      (∀ z : Assignment nZ, w0.eval z (evalMRCGates z gs []) = base z) →
      let res := buildQZSumGates gs w0 zs
      (∃ extra : List (MRCGate nZ), res.1 = gs ++ extra ∧ extra.length = zs.length) ∧
      res.2.valid res.1.length = true ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ z : Assignment nZ,
        res.2.eval z (evalMRCGates z res.1 []) =
          base z + qSum zs (fun k => boolToRat (z k))) := by
  induction zs with
  | nil =>
      intro gs w0 base hw0 hgs hev
      refine ⟨⟨[], by simp [buildQZSumGates], rfl⟩, hw0, hgs, fun z => ?_⟩
      change w0.eval z (evalMRCGates z gs []) = base z + qSum [] _
      rw [hev z, qSum_nil_l, add_zero]
  | cons k ks ih =>
      intro gs w0 base hw0 hgs hev
      let g : MRCGate nZ := .binary (· + ·) (fun _ _ _ _ ha hb => add_le_add ha hb) w0 (.var k)
      have hg_val : g.valid gs.length = true := by dsimp only [g, MRCGate.valid]; rw [hw0]; rfl
      let gs1 := gs ++ [g]
      have hgs' : ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true := by
        intro i hi
        dsimp only [gs1] at hi ⊢
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < gs.length
        · rw [List.getElem_append_left hlt]; exact hgs i hlt
        · have heq : i = gs.length := by omega
          subst heq; simp [hg_val]
      have hw'_val : (MRCWire.gate gs.length : MRCWire nZ).valid gs1.length = true := by
        simp [gs1, MRCWire.valid]
      have hw'_ev : ∀ z : Assignment nZ,
          (MRCWire.gate gs.length : MRCWire nZ).eval z (evalMRCGates z gs1 []) =
            base z + boolToRat (z k) := fun z => by
        dsimp only [gs1, MRCWire.eval]
        rw [evalMRCGates_snoc_getD]
        dsimp only [g, MRCGate.eval]
        rw [hev z]; rfl
      have hrec := ih gs1 (.gate gs.length) (fun z => base z + boolToRat (z k))
        hw'_val hgs' hw'_ev
      rcases hrec with ⟨⟨extra, hex, hex_len⟩, hw_out, hgs_out, hev_out⟩
      refine ⟨⟨g :: extra, ?_, ?_⟩, hw_out, hgs_out, fun z => ?_⟩
      · dsimp only [buildQZSumGates]
        have h1 : (buildQZSumGates gs1 (.gate gs.length) ks).1 = gs1 ++ extra := hex
        simpa [gs1, List.append_assoc] using h1
      · simp [hex_len]
      · dsimp only [buildQZSumGates]
        rw [hev_out z, qSum_cons_l]; ring

private theorem compileAClauseGates_spec_l {nA nB nZ : Nat}
    (gs : List (MRCGate nZ)) (c : Clause (nA + nB + nZ))
    (hgs : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true)
    (hpos : ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true) :
    let res := compileAClauseGates (nA := nA) (nB := nB) (nZ := nZ) gs c
    (∃ extra : List (MRCGate nZ), res.1 = gs ++ extra ∧
      extra.length ≤ (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length) ∧
    res.2.valid res.1.length = true ∧
    (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
    (∀ z : Assignment nZ,
      res.2.eval z (evalMRCGates z res.1 []) =
        qLineqZ (QLineq.ofClause c) z - (QLineq.ofClause c).rhs) := by
  dsimp only [compileAClauseGates]
  cases hz : zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c with
  | nil =>
      refine ⟨⟨[], by simp, by simp⟩, rfl, hgs, fun z => ?_⟩
      rw [qLineqZ_ofClause_posZ_l c hpos z, hz, qSum_nil_l]
      simp [MRCWire.eval]
  | cons k ks =>
      have hw0_val : (MRCWire.var k : MRCWire nZ).valid gs.length = true := rfl
      have hw0_ev : ∀ z : Assignment nZ,
          (MRCWire.var k : MRCWire nZ).eval z (evalMRCGates z gs []) = boolToRat (z k) :=
        fun _ => rfl
      have hbz := buildQZSumGates_spec_l ks gs (.var k) (fun z => boolToRat (z k))
        hw0_val hgs hw0_ev
      rcases hbz with ⟨⟨extra, hex, hex_len⟩, hres2_val, hres1_val, hres_ev⟩
      let res := buildQZSumGates gs (.var k) ks
      let rhs : ℚ := (QLineq.ofClause c).rhs
      let g : MRCGate nZ := .unary (fun a => a - rhs) (fun _ _ h => sub_le_sub_right h rhs) res.2
      have hg_val : g.valid res.1.length = true := hres2_val
      let gs1 := res.1 ++ [g]
      have hgs' : ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true := by
        intro i hi
        dsimp only [gs1] at hi ⊢
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < res.1.length
        · rw [List.getElem_append_left hlt]; exact hres1_val i hlt
        · have heq : i = res.1.length := by omega
          subst heq; simp [hg_val]
      refine ⟨⟨extra ++ [g], ?_, ?_⟩, ?_, hgs', fun z => ?_⟩
      · change res.1 ++ [g] = gs ++ (extra ++ [g])
        rw [hex, List.append_assoc]
      · simp [hex_len]
      · simp [MRCWire.valid]
      · dsimp only [MRCWire.eval]
        rw [evalMRCGates_snoc_getD]
        dsimp only [g, MRCGate.eval]
        rw [hres_ev z, qLineqZ_ofClause_posZ_l c hpos z, hz, qSum_cons_l]

/-- Build monotone real-circuit gates computing the nonnegative linear combination
`∑ (c, i) ∈ lin, max 0 c * ws[i]`. -/
def buildScaledSumGates {nZ : Nat} (gs : List (MRCGate nZ)) (ws : List (MRCWire nZ)) :
    List (ℚ × Nat) → List (MRCGate nZ) × MRCWire nZ
  | [] => (gs, .const 0)
  | (c, i) :: rest =>
      let res := buildScaledSumGates gs ws rest
      let c' := max 0 c
      let gScale : MRCGate nZ := .unary (fun r => c' * r)
        (fun _ _ h => mul_le_mul_of_nonneg_left h (le_max_left 0 c)) (ws.getD i (.const 0))
      let gAdd : MRCGate nZ := .binary (· + ·) (fun _ _ _ _ ha hb => add_le_add ha hb)
        (.gate res.1.length) res.2
      (res.1 ++ [gScale, gAdd], .gate (res.1.length + 1))

private theorem buildScaledSumGates_spec {nZ : Nat} (gs : List (MRCGate nZ))
    (ws : List (MRCWire nZ))
    (hws : ∀ i < ws.length, (ws.getD i (.const 0)).valid gs.length = true)
    (hgs : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) :
    ∀ lin : List (ℚ × Nat),
      let res := buildScaledSumGates gs ws lin
      (∃ extra : List (MRCGate nZ), res.1 = gs ++ extra ∧ extra.length = 2 * lin.length) ∧
      res.2.valid res.1.length = true ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ z : Assignment nZ,
        res.2.eval z (evalMRCGates z res.1 []) =
          qSum lin (fun t => max 0 t.1 * (ws.getD t.2 (.const 0)).eval z (evalMRCGates z gs []))) := by
  intro lin
  induction lin with
  | nil =>
      refine ⟨⟨[], by simp [buildScaledSumGates], rfl⟩, rfl, hgs, fun z => ?_⟩
      simp [buildScaledSumGates, MRCWire.eval, qSum_nil_l]
  | cons p rest ih =>
      rcases p with ⟨c, idx⟩
      rcases ih with ⟨⟨extra, hex, hex_len⟩, hres2_val, hres1_val, hres_ev⟩
      let res := buildScaledSumGates gs ws rest
      let c' := max 0 c
      let wIdx := ws.getD idx (.const 0)
      have hwIdx_gs : wIdx.valid gs.length = true := by
        dsimp only [wIdx]
        by_cases hlt : idx < ws.length
        · exact hws idx hlt
        · have hge : ws.length ≤ idx := Nat.le_of_not_lt hlt
          have hnone : ws[idx]? = none := List.getElem?_eq_none hge
          simp [List.getD, hnone, MRCWire.valid]
      have hlen_le : gs.length ≤ res.1.length := by
        rw [show res.1 = gs ++ extra from hex, List.length_append]; omega
      have hwIdx_res : wIdx.valid res.1.length = true := MRCWire.valid_mono hlen_le hwIdx_gs
      let gScale : MRCGate nZ := .unary (fun r => c' * r)
        (fun _ _ h => mul_le_mul_of_nonneg_left h (le_max_left 0 c)) wIdx
      let gAdd : MRCGate nZ := .binary (· + ·) (fun _ _ _ _ ha hb => add_le_add ha hb)
        (.gate res.1.length) res.2
      have hgScale_val : gScale.valid res.1.length = true := hwIdx_res
      have hgAdd_val : gAdd.valid (res.1.length + 1) = true := by
        dsimp only [gAdd, MRCGate.valid]
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true (Nat.lt_succ_self _),
          MRCWire.valid_mono (Nat.le_succ _) hres2_val⟩
      let gs1 := res.1 ++ [gScale, gAdd]
      have hgs1 : ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true := by
        intro i hi
        dsimp only [gs1] at hi ⊢
        rw [List.length_append, List.length_cons, List.length_singleton] at hi
        by_cases h1 : i < res.1.length
        · rw [List.getElem_append_left h1]; exact hres1_val i h1
        · by_cases h2 : i = res.1.length
          · subst h2
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp [hgScale_val]
          · have h3 : i = res.1.length + 1 := by omega
            subst h3
            rw [List.getElem_append_right (Nat.le_succ _)]
            simp [hgAdd_val]
      refine ⟨⟨extra ++ [gScale, gAdd], ?_, ?_⟩, ?_, hgs1, fun z => ?_⟩
      · change res.1 ++ [gScale, gAdd] = gs ++ (extra ++ [gScale, gAdd])
        rw [hex, List.append_assoc]
      · simp [hex_len, List.length_cons]; omega
      · dsimp only [buildScaledSumGates, MRCWire.valid]
        rw [List.length_append, List.length_cons, List.length_singleton]
        exact decide_eq_true (by omega)
      · dsimp only [buildScaledSumGates]
        change (MRCWire.gate (res.1.length + 1)).eval z
          (evalMRCGates z (res.1 ++ [gScale, gAdd]) []) = _
        rw [show res.1 ++ [gScale, gAdd] = (res.1 ++ [gScale]) ++ [gAdd] from by
          simp [List.append_assoc]]
        have hlen1 : (res.1 ++ [gScale]).length = res.1.length + 1 := by
          rw [List.length_append, List.length_singleton]
        dsimp only [MRCWire.eval]
        rw [← hlen1, evalMRCGates_snoc_getD]
        dsimp only [gAdd, MRCGate.eval]
        have hgs_eval_add : ((MRCWire.gate res.1.length : MRCWire nZ).eval z
            (evalMRCGates z (res.1 ++ [gScale]) [])) =
            c' * wIdx.eval z (evalMRCGates z gs []) := by
          dsimp only [MRCWire.eval]
          rw [evalMRCGates_snoc_getD]
          dsimp only [gScale, MRCGate.eval]
          congr 1
          rw [show res.1 = gs ++ extra from hex]
          exact MRCWire.eval_append z gs extra hwIdx_gs
        have hres_eval_add : res.2.eval z (evalMRCGates z (res.1 ++ [gScale]) []) =
            res.2.eval z (evalMRCGates z res.1 []) :=
          MRCWire.eval_append z res.1 [gScale] hres2_val
        rw [hgs_eval_add, hres_eval_add, hres_ev z, qSum_cons_l]
        dsimp only [c', wIdx]
        rfl

/-- Step compiler building `L_t(z) : MRCWire nZ` for split-local `LSPlusDAGStep`s. -/
def lsPlusSplitInterpStep {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (st : List (MRCGate nZ) × List (MRCWire nZ) × List (QLineq (nA + nB + nZ)))
    (s : LSPlusDAGStep (nA + nB + nZ)) :
    List (MRCGate nZ) × List (MRCWire nZ) × List (QLineq (nA + nB + nZ)) :=
  let gs := st.1
  let ws := st.2.1
  let prev := st.2.2
  let lOut := (s.evalLine (prev.map fun l => ⟨l, 0⟩)).ineq
  match s with
  | .axiomClause c =>
      if c ∈ S.clausesA then
        let res := compileAClauseGates (nA := nA) (nB := nB) (nZ := nZ) gs c
        (res.1, ws ++ [res.2], prev ++ [lOut])
      else
        (gs, ws ++ [.const 0], prev ++ [lOut])
  | .axiomNonneg v =>
      if hZ : nA + nB ≤ v.val then
        (gs, ws ++ [.var ⟨v.val - (nA + nB), by omega⟩], prev ++ [lOut])
      else
        (gs, ws ++ [.const 0], prev ++ [lOut])
  | .axiomUpper v =>
      if v.val < nA then (gs, ws ++ [.const 1], prev ++ [lOut])
      else (gs, ws ++ [.const 0], prev ++ [lOut])
  | .axiomOne => (gs, ws ++ [.const 0], prev ++ [lOut])
  | .combine lin lp ln sq _ =>
      let lpX := lp.filter (fun t => isVarX nA nB nZ t.2.1)
      let lnX := ln.filter (fun t => isVarX nA nB nZ t.2.1)
      let sqX := sq.filter (fun t => isAffineLocalXBool t.2)
      let cX0 : ℚ :=
        ((liftTermsPoly prev true lpX).add
          ((liftTermsPoly prev false lnX).add (sqTermsPoly sqX))).evalQ (fun _ => false)
      let res := buildScaledSumGates gs ws lin
      let gFinal : MRCGate nZ := .unary (fun r => r + cX0) (fun _ _ h => by linarith) res.2
      (res.1 ++ [gFinal], ws ++ [.gate res.1.length], prev ++ [lOut])

/-- Sequential execution of `lsPlusSplitInterpStep`. -/
def lsPlusSplitInterpRun {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (st : List (MRCGate nZ) × List (MRCWire nZ) × List (QLineq (nA + nB + nZ))) :
    List (LSPlusDAGStep (nA + nB + nZ)) →
      List (MRCGate nZ) × List (MRCWire nZ) × List (QLineq (nA + nB + nZ))
  | [] => st
  | s :: ss => lsPlusSplitInterpRun S (lsPlusSplitInterpStep S st s) ss

/-- Extract a monotone real circuit interpolant `MonotoneRealCircuit nZ` from a split-local
`LSPlusDAGProof S.toCNF`. -/
def extractLSPlusSplitRealInterpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : LSPlusDAGProof S.toCNF) : MonotoneRealCircuit nZ :=
  let st := lsPlusSplitInterpRun S ([], [], []) π.steps
  let lines := lsPlusDAGRun [] π.steps
  let lastLine := (lines.getD (π.steps.length - 1) (.zero (nA + nB + nZ))).ineq
  let lastWire := st.2.1.getD (π.steps.length - 1) (.const 0)
  let slope : ℚ := if 0 < lastLine.rhs then 1 / lastLine.rhs else 0
  let hslope : 0 ≤ slope := by
    dsimp only [slope]
    split_ifs with h
    · exact div_nonneg zero_le_one (le_of_lt h)
    · exact le_refl 0
  let gFinal : MRCGate nZ := .unary (fun r => slope * (r + lastLine.rhs))
    (fun _ _ h => mul_le_mul_of_nonneg_left (by linarith) hslope)
    lastWire
  ⟨st.1 ++ [gFinal], .gate st.1.length⟩

/-- Mirror `M_t(z)` evaluator for split-local `LSPlusDAGStep`s. -/
def lsPlusSplitMStep {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ)
    (prev : List (QLineq (nA + nB + nZ))) (prevM : List ℚ)
    (s : LSPlusDAGStep (nA + nB + nZ)) : ℚ :=
  match s with
  | .axiomClause c =>
      if c ∈ S.clausesA then 0
      else (QLineq.ofClause c).rhs - qLineqZ (QLineq.ofClause c) z
  | .axiomNonneg _ => 0
  | .axiomUpper v =>
      if _h1 : v.val < nA then 0
      else if _h2 : v.val < nA + nB then -1
      else boolToRat (z ⟨v.val - (nA + nB), by omega⟩) - 1
  | .axiomOne => -1
  | .combine lin lp ln sq _ =>
      let lpY := lp.filter (fun t => !isVarX nA nB nZ t.2.1)
      let lnY := ln.filter (fun t => !isVarX nA nB nZ t.2.1)
      let sqY := sq.filter (fun t => !isAffineLocalXBool t.2)
      let cY0 : ℚ :=
        ((liftTermsPoly prev true lpY).add
          ((liftTermsPoly prev false lnY).add (sqTermsPoly sqY))).evalQ (fun _ => false)
      qSum lin (fun t => max 0 t.1 * prevM.getD t.2 0) - cY0

/-- Sequential evaluation of `M_t(z)` along `LSPlusDAGStep`s. -/
def lsPlusSplitMRun {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ)
    (prev : List (QLineq (nA + nB + nZ))) (prevM : List ℚ) :
    List (LSPlusDAGStep (nA + nB + nZ)) → List ℚ
  | [] => prevM
  | s :: ss =>
      let mOut := lsPlusSplitMStep S z prev prevM s
      let lOut := (s.evalLine (prev.map fun l => ⟨l, 0⟩)).ineq
      lsPlusSplitMRun S z (prev ++ [lOut]) (prevM ++ [mOut]) ss

private theorem qSum_filter_partition_l {α : Type} (xs : List α) (p : α → Bool)
    (f : α → ℚ) :
    qSum xs f = qSum (xs.filter p) f + qSum (xs.filter fun a => !p a) f := by
  induction xs with
  | nil => simp [qSum_nil_l]
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases hp : p x <;> simp [qSum_cons_l, ih] <;> ring

private theorem lsPlusDAGStep_evalLine_ineq_map {n : Nat}
    (prev : List (LSPlusDAGLine n)) (s : LSPlusDAGStep n) :
    (s.evalLine prev).ineq = (s.evalLine ((prev.map LSPlusDAGLine.ineq).map fun l => ⟨l, 0⟩)).ineq := by
  cases s <;> rfl

private theorem lsPlusInterp_step_extend {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (prev : List (LSPlusDAGLine (nA + nB + nZ)))
    (gs gs1 : List (MRCGate nZ)) (extra : List (MRCGate nZ))
    (ws : List (MRCWire nZ)) (wNew : MRCWire nZ)
    (prevM : Assignment nZ → List ℚ) (mNew : Assignment nZ → ℚ)
    (lNew : LSPlusDAGLine (nA + nB + nZ))
    (hex : gs1 = gs ++ extra)
    (hwl : ws.length = prev.length) (hml : ∀ z, (prevM z).length = prev.length)
    (hwfW : ∀ i < ws.length, (ws.getD i (.const 0)).valid gs.length = true)
    (hwNew : wNew.valid gs1.length = true)
    (hinv : ∀ z i, i < prev.length →
      let l := (prev.getD i (.zero _)).ineq
      let Lz := (ws.getD i (.const 0)).eval z (evalMRCGates z gs [])
      let Mz := (prevM z).getD i 0
      (∀ x, S.evalA x z = true → 0 ≤ qLineqX l x + Lz) ∧
      (∀ y, S.evalB y z = true → 0 ≤ qLineqY l y - Mz) ∧
      (Lz - Mz ≤ qLineqZ l z - l.rhs))
    (hlast : ∀ z,
      let l := lNew.ineq
      let Lz := wNew.eval z (evalMRCGates z gs1 [])
      let Mz := mNew z
      (∀ x, S.evalA x z = true → 0 ≤ qLineqX l x + Lz) ∧
      (∀ y, S.evalB y z = true → 0 ≤ qLineqY l y - Mz) ∧
      (Lz - Mz ≤ qLineqZ l z - l.rhs)) :
    (ws ++ [wNew]).length = (prev ++ [lNew]).length ∧
    (∀ i < (ws ++ [wNew]).length, ((ws ++ [wNew]).getD i (.const 0)).valid gs1.length = true) ∧
    (∀ z i, i < (prev ++ [lNew]).length →
      let l := ((prev ++ [lNew]).getD i (.zero _)).ineq
      let Lz := ((ws ++ [wNew]).getD i (.const 0)).eval z (evalMRCGates z gs1 [])
      let Mz := (prevM z ++ [mNew z]).getD i 0
      (∀ x, S.evalA x z = true → 0 ≤ qLineqX l x + Lz) ∧
      (∀ y, S.evalB y z = true → 0 ≤ qLineqY l y - Mz) ∧
      (Lz - Mz ≤ qLineqZ l z - l.rhs)) := by
  refine ⟨by simp [hwl], fun i hi => ?_, fun z i hi => ?_⟩
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < ws.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      have hle : gs.length ≤ gs1.length := by rw [hex, List.length_append]; omega
      exact MRCWire.valid_mono hle (hwfW i hlt)
    · have heq : i = ws.length := by omega
      subst heq
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      exact hwNew
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < prev.length
    · have hltw : i < ws.length := hwl ▸ hlt
      have hltm : i < (prevM z).length := (hml z) ▸ hlt
      have hev : (ws.getD i (.const 0)).eval z (evalMRCGates z gs1 []) =
          (ws.getD i (.const 0)).eval z (evalMRCGates z gs []) := by
        rw [hex]; exact MRCWire.eval_append z gs extra (hwfW i hltw)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        List.getElem?_append_left hltw, List.getElem?_append_left hltm]
      have ho := hinv z i hlt
      simp only [List.getD_eq_getElem?_getD] at hev ho ⊢
      rw [hev]
      exact ho
    · have heq : i = prev.length := by omega
      subst heq
      have hp_eq : (prev ++ [lNew]).getD prev.length (.zero _) = lNew := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hw_eq : (ws ++ [wNew]).getD prev.length (.const 0) = wNew := by
        rw [← hwl]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hm_eq : (prevM z ++ [mNew z]).getD prev.length 0 = mNew z := by
        rw [← hml z]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      dsimp only
      rw [hp_eq, hw_eq, hm_eq]
      exact hlast z

private theorem lsPlusInterp_max_step_bound {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    ∀ (steps : List (LSPlusDAGStep (nA + nB + nZ)))
      (prev : List (LSPlusDAGLine (nA + nB + nZ))) (flags : List (Bool × Bool))
      (gs : List (MRCGate nZ)) (ws : List (MRCWire nZ))
      (prevQ : List (QLineq (nA + nB + nZ))) (prevM : Assignment nZ → List ℚ),
      S.zPosOnlyInA →
      lsPlusDAGStepsValid S.toCNF prev steps = true →
      IsSplitLocalLSPlusSteps S flags steps →
      prevQ = prev.map LSPlusDAGLine.ineq →
      flags.length = prev.length →
      ws.length = prev.length →
      (∀ z, (prevM z).length = prev.length) →
      (∀ i, i < ws.length → (ws.getD i (.const 0)).valid gs.length = true) →
      (∀ i (hi : i < gs.length), gs[i].valid i = true) →
      (∀ i < prev.length,
        ((flags.getD i (false, false)).1 = true →
          let l := (prev.getD i (.zero _)).ineq
          qLineqY l = (fun _ => 0) ∧ qLineqZ l = (fun _ => 0) ∧
          ∀ x z, S.evalA x z = true →
            0 ≤ l.toQMLPoly.evalQ (splitAssign x (fun _ => false) (fun _ => false))) ∧
        ((flags.getD i (false, false)).2 = true →
          let l := (prev.getD i (.zero _)).ineq
          qLineqX l = (fun _ => 0) ∧ qLineqZ l = (fun _ => 0) ∧
          ∀ y z, S.evalB y z = true →
            0 ≤ l.toQMLPoly.evalQ (splitAssign (fun _ => false) y (fun _ => false)))) →
      (∀ z i, i < prev.length →
        let l := (prev.getD i (.zero _)).ineq
        let Lz := (ws.getD i (.const 0)).eval z (evalMRCGates z gs [])
        let Mz := (prevM z).getD i 0
        (∀ x, S.evalA x z = true → 0 ≤ qLineqX l x + Lz) ∧
        (∀ y, S.evalB y z = true → 0 ≤ qLineqY l y - Mz) ∧
        (Lz - Mz ≤ qLineqZ l z - l.rhs)) →
      let st' := lsPlusSplitInterpRun S (gs, ws, prevQ) steps
      let lines' := lsPlusDAGRun prev steps
      st'.1.length ≤ gs.length +
        max 2 (maxZLiterals S.clausesA) * (steps.map LSPlusDAGStep.wireCost).sum ∧
      st'.2.1.length = lines'.length ∧
      st'.2.2 = lines'.map LSPlusDAGLine.ineq ∧
      (∀ i, i < st'.2.1.length → (st'.2.1.getD i (.const 0)).valid st'.1.length = true) ∧
      (∀ i (hi : i < st'.1.length), st'.1[i].valid i = true) ∧
      (∀ z i, i < lines'.length →
        let l := (lines'.getD i (.zero _)).ineq
        let Lz := (st'.2.1.getD i (.const 0)).eval z (evalMRCGates z st'.1 [])
        let Mz := (lsPlusSplitMRun S z prevQ (prevM z) steps).getD i 0
        (∀ x, S.evalA x z = true → 0 ≤ qLineqX l x + Lz) ∧
        (∀ y, S.evalB y z = true → 0 ≤ qLineqY l y - Mz) ∧
        (Lz - Mz ≤ qLineqZ l z - l.rhs)) := by
  intro steps
  induction steps with
  | nil =>
      intro prev flags gs ws prevQ prevM _ _ _ hpQ _ hwl _ hwfW hwfG _ hinv
      refine ⟨by simp [lsPlusSplitInterpRun], hwl, hpQ, hwfW, hwfG, hinv⟩
  | cons s ss ih =>
      intro prev flags gs ws prevQ prevM hposA hval hloc hpQ hflen hwl hml hwfW hwfG hpure hinv
      subst hpQ
      dsimp only [lsPlusDAGStepsValid] at hval; rw [Bool.and_eq_true] at hval
      dsimp only [IsSplitLocalLSPlusSteps] at hloc
      let st1 := lsPlusSplitInterpStep S (gs, ws, prev.map LSPlusDAGLine.ineq) s
      let flags1 := flags ++ [lsPlusPureFlagsStep S flags s]
      let prev1 := prev ++ [s.evalLine prev]
      have hlOut : (s.evalLine ((prev.map LSPlusDAGLine.ineq).map fun l => ⟨l, 0⟩)).ineq =
          (s.evalLine prev).ineq := (lsPlusDAGStep_evalLine_ineq_map prev s).symm
      have hst1_22 : st1.2.2 = prev1.map LSPlusDAGLine.ineq := by
        dsimp only [st1, prev1, List.map_append, List.map_singleton]
        cases s <;> (simp [lsPlusSplitInterpStep]; try split_ifs) <;> rfl
      have hstep :
          st1.1.length ≤ gs.length + max 2 (maxZLiterals S.clausesA) * s.wireCost ∧
          st1.2.1.length = prev1.length ∧
          (∀ i, i < st1.2.1.length → (st1.2.1.getD i (.const 0)).valid st1.1.length = true) ∧
          (∀ i (hi : i < st1.1.length), st1.1[i].valid i = true) ∧
          (∃ extra, st1.1 = gs ++ extra) ∧
          (∀ z i, i < prev1.length →
            let l := (prev1.getD i (.zero _)).ineq
            let Lz := (st1.2.1.getD i (.const 0)).eval z (evalMRCGates z st1.1 [])
            let Mz := (prevM z ++ [lsPlusSplitMStep S z (prev.map LSPlusDAGLine.ineq)
              (prevM z) s]).getD i 0
            (∀ x, S.evalA x z = true → 0 ≤ qLineqX l x + Lz) ∧
            (∀ y, S.evalB y z = true → 0 ≤ qLineqY l y - Mz) ∧
            (Lz - Mz ≤ qLineqZ l z - l.rhs)) := by
        cases s with
        | axiomClause c =>
            dsimp only [LSPlusDAGStep.isValid] at hval
            have hc_mem : c ∈ S.toCNF := decide_eq_true_eq.mp hval.1
            dsimp only [st1, lsPlusSplitInterpStep, LSPlusDAGStep.wireCost]
            by_cases hcA : c ∈ S.clausesA
            · simp only [hcA, ↓reduceIte]
              have hposC : ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true :=
                fun l hl hz => hposA c hcA l hl hz
              have hcomp := compileAClauseGates_spec_l gs c hwfG hposC
              rcases hcomp with ⟨⟨extra, hex, hex_len⟩, hw_val, hgs_val, hw_ev⟩
              have hmaxZ : (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length ≤
                  maxZLiterals S.clausesA := by
                dsimp only [maxZLiterals]
                suffices hfold : ∀ (cs : CNF (nA + nB + nZ)) (init : Nat),
                    c ∈ cs ∨ (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length ≤ init →
                    (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length ≤
                      cs.foldl (fun m cl => max m (zVarsOfClause (nA := nA) (nB := nB)
                        (nZ := nZ) cl).length) init from
                  hfold S.clausesA 0 (Or.inl hcA)
                intro cs
                induction cs with
                | nil => intro init h0; rcases h0 with hm | hle; exact absurd hm List.not_mem_nil; exact hle
                | cons d ds ihs =>
                    intro init h0
                    simp only [List.foldl_cons]
                    apply ihs
                    rcases h0 with hcd | hle
                    · rcases List.mem_cons.mp hcd with rfl | hds
                      · exact Or.inr (le_max_right _ _)
                      · exact Or.inl hds
                    · exact Or.inr (le_trans hle (le_max_left _ _))
              let res := compileAClauseGates (nA := nA) (nB := nB) (nZ := nZ) gs c
              obtain ⟨hwl1, hwfW1, hinv1⟩ := lsPlusInterp_step_extend S prev gs res.1 extra ws res.2
                prevM (fun z => lsPlusSplitMStep S z (prev.map LSPlusDAGLine.ineq) (prevM z)
                  (.axiomClause c))
                ((LSPlusDAGStep.axiomClause c).evalLine prev) hex hwl hml hwfW hw_val hinv
                (fun z => by
                  dsimp only [LSPlusDAGStep.evalLine, lsPlusSplitMStep]
                  simp only [hcA, ↓reduceIte, sub_zero]
                  rw [hw_ev z]
                  refine ⟨fun x hx => ?_, fun y _ => ?_, le_refl _⟩
                  · have hce : c.eval (splitAssign x (fun _ => false) z) = true := by
                      dsimp only [SplitCNF.evalA] at hx; exact List.all_eq_true.mp hx c hcA
                    have hholds := (QLineq.holdsBool_iff_evalQ _ _).mp
                      (QLineq.ofClause_holdsBool c _ hce)
                    rw [qLineq_toQMLPoly_evalQ] at hholds
                    have hy0 : qLineqY (QLineq.ofClause c) (fun _ => false) = 0 := by
                      dsimp only [qLineqY]; exact qSum_zero_l fun _ _ => rfl
                    rw [hy0, add_zero] at hholds
                    linarith
                  · have hyz : ∀ j : Fin nB, (QLineq.ofClause c).coeffs (splitVarY nA nB nZ j) = 0 := by
                      intro j
                      dsimp only [QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq]
                      have hnd_gen : ∀ c' : Clause (nA + nB + nZ), isAClause nA nB nZ c' = true →
                          intSum c' (fun l =>
                            if l.var == splitVarY nA nB nZ j then
                              if l.sign then 1 else -1 else 0) = 0 := by
                        intro c' hc0
                        induction c' with
                        | nil => rfl
                        | cons l ls ihl =>
                            rw [intSum_cons]
                            simp only [isAClause, List.all_cons, Bool.and_eq_true,
                              Bool.not_eq_true'] at hc0
                            have hnl : l.var ≠ splitVarY nA nB nZ j := fun h => by
                              have hb : isVarY nA nB nZ l.var = false := hc0.1
                              rw [h, isVarY_splitVarY_local] at hb; cases hb
                            have hbeq : (l.var == splitVarY nA nB nZ j) = false :=
                              beq_false_of_ne hnl
                            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, zero_add]
                            exact ihl hc0.2
                      have hnd := hnd_gen c (S.onlyXZ c hcA)
                      rw [hnd]; rfl
                    have hqy : qLineqY (QLineq.ofClause c) y = 0 := by
                      dsimp only [qLineqY]
                      exact qSum_zero_l fun j _ => by simp [hyz j]
                    rw [hqy])
              refine ⟨?_, hwl1, hwfW1, hgs_val, ⟨extra, hex⟩, hinv1⟩
              rw [hex, List.length_append, Nat.mul_one]
              have h2 : extra.length ≤ max 2 (maxZLiterals S.clausesA) :=
                le_trans hex_len (le_trans hmaxZ (le_max_right _ _))
              omega
            · simp only [hcA, ↓reduceIte]
              have hcB : c ∈ S.clausesB := by
                rw [SplitCNF.toCNF, List.mem_append] at hc_mem
                exact hc_mem.resolve_left hcA
              obtain ⟨hwl1, hwfW1, hinv1⟩ := lsPlusInterp_step_extend S prev gs gs [] ws (.const 0)
                prevM (fun z => lsPlusSplitMStep S z (prev.map LSPlusDAGLine.ineq) (prevM z)
                  (.axiomClause c))
                ((LSPlusDAGStep.axiomClause c).evalLine prev) (by simp) hwl hml hwfW rfl hinv
                (fun z => by
                  dsimp only [LSPlusDAGStep.evalLine, lsPlusSplitMStep, MRCWire.eval]
                  simp only [hcA, ↓reduceIte]
                  refine ⟨fun x _ => ?_, fun y hy => ?_, by ring_nf; exact le_refl _⟩
                  · have hxz : ∀ i' : Fin nA, (QLineq.ofClause c).coeffs (splitVarX nA nB nZ i') = 0 := by
                      intro i'
                      dsimp only [QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq]
                      have hc0 : isBClause nA nB nZ c = true := S.onlyYZ c hcB
                      have hnd_gen : ∀ c' : Clause (nA + nB + nZ), isBClause nA nB nZ c' = true →
                          intSum c' (fun l =>
                            if l.var == splitVarX nA nB nZ i' then
                              if l.sign then 1 else -1 else 0) = 0 := by
                        intro c' hc0
                        induction c' with
                        | nil => rfl
                        | cons l ls ihl =>
                            rw [intSum_cons]
                            simp only [isBClause, List.all_cons, Bool.and_eq_true,
                              Bool.not_eq_true'] at hc0
                            have hnl : l.var ≠ splitVarX nA nB nZ i' := fun h => by
                              have hb : isVarX nA nB nZ l.var = false := hc0.1
                              rw [h, isVarX_splitVarX_local] at hb; cases hb
                            have hbeq : (l.var == splitVarX nA nB nZ i') = false :=
                              beq_false_of_ne hnl
                            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, zero_add]
                            exact ihl hc0.2
                      have hnd := hnd_gen c (S.onlyYZ c hcB)
                      rw [hnd]; rfl
                    have hqx : qLineqX (QLineq.ofClause c) x = 0 := by
                      dsimp only [qLineqX]; exact qSum_zero_l fun j _ => by simp [hxz j]
                    rw [hqx]; norm_num
                  · have hce : c.eval (splitAssign (fun _ => false) y z) = true := by
                      dsimp only [SplitCNF.evalB] at hy; exact List.all_eq_true.mp hy c hcB
                    have hholds := (QLineq.holdsBool_iff_evalQ _ _).mp
                      (QLineq.ofClause_holdsBool c _ hce)
                    rw [qLineq_toQMLPoly_evalQ] at hholds
                    have hx0 : qLineqX (QLineq.ofClause c) (fun _ => false) = 0 := by
                      dsimp only [qLineqX]; exact qSum_zero_l fun _ _ => rfl
                    rw [hx0, zero_add] at hholds
                    linarith)
              exact ⟨Nat.le_add_right _ _, hwl1, hwfW1, hwfG, ⟨[], by simp⟩, hinv1⟩
        | axiomNonneg v =>
            dsimp only [st1, lsPlusSplitInterpStep, LSPlusDAGStep.wireCost]
            split_ifs with hZ
            · let k₀ : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
              obtain ⟨hwl1, hwfW1, hinv1⟩ := lsPlusInterp_step_extend S prev gs gs [] ws (.var k₀)
                prevM (fun z => lsPlusSplitMStep S z (prev.map LSPlusDAGLine.ineq) (prevM z)
                  (.axiomNonneg v))
                ((LSPlusDAGStep.axiomNonneg v).evalLine prev) (by simp) hwl hml hwfW rfl hinv
                (fun z => by
                  dsimp only [LSPlusDAGStep.evalLine, lsPlusSplitMStep, MRCWire.eval]
                  have hv_eq : splitVarZ nA nB nZ k₀ = v := by
                    apply Fin.ext; dsimp only [splitVarZ, k₀]; omega
                  have hqx : ∀ x, qLineqX (QLineq.varNonneg v) x = 0 := fun x => by
                    dsimp only [qLineqX, QLineq.varNonneg]
                    exact qSum_zero_l fun i' _ => by
                      have hne : splitVarX nA nB nZ i' ≠ v := fun h => by
                        have := congrArg Fin.val h; dsimp only [splitVarX] at this; omega
                      simp [hne]
                  have hqy : ∀ y, qLineqY (QLineq.varNonneg v) y = 0 := fun y => by
                    dsimp only [qLineqY, QLineq.varNonneg]
                    exact qSum_zero_l fun j' _ => by
                      have hne : splitVarY nA nB nZ j' ≠ v := fun h => by
                        have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega
                      simp [hne]
                  have hqz : qLineqZ (QLineq.varNonneg v) z = boolToRat (z k₀) := by
                    dsimp only [qLineqZ, QLineq.varNonneg]
                    rw [qSum_congr_l fun k _ => ?_]
                    · rw [qSum_ite_eq_nodup_l k₀ (boolToRat (z k₀)) (List.nodup_finRange _)
                        (List.mem_finRange k₀)]
                    · by_cases hk : k = k₀
                      · subst hk
                        simp only [hv_eq, ↓reduceIte, boolToRat]
                      · have hne : splitVarZ nA nB nZ k ≠ v := fun h => by
                          apply hk; apply Fin.ext
                          have := congrArg Fin.val h
                          dsimp only [splitVarZ] at this; dsimp only [k₀]; omega
                        simp [hk, hne]
                  refine ⟨fun x _ => ?_, fun y _ => ?_, ?_⟩
                  · rw [hqx x, zero_add]; cases z k₀ <;> norm_num [boolToRat]
                  · rw [hqy y]; norm_num
                  · rw [hqz]; dsimp only [QLineq.varNonneg]; ring_nf; exact le_refl _)
              exact ⟨Nat.le_add_right _ _, hwl1, hwfW1, hwfG, ⟨[], by simp⟩, hinv1⟩
            · obtain ⟨hwl1, hwfW1, hinv1⟩ := lsPlusInterp_step_extend S prev gs gs [] ws (.const 0)
                prevM (fun z => lsPlusSplitMStep S z (prev.map LSPlusDAGLine.ineq) (prevM z)
                  (.axiomNonneg v))
                ((LSPlusDAGStep.axiomNonneg v).evalLine prev) (by simp) hwl hml hwfW rfl hinv
                (fun z => by
                  dsimp only [LSPlusDAGStep.evalLine, lsPlusSplitMStep, MRCWire.eval]
                  have hqz : qLineqZ (QLineq.varNonneg v) z = 0 := by
                    dsimp only [qLineqZ, QLineq.varNonneg]
                    exact qSum_zero_l fun k _ => by
                      have hne : splitVarZ nA nB nZ k ≠ v := fun h => by
                        apply hZ; have := congrArg Fin.val h; dsimp only [splitVarZ] at this; omega
                      simp [hne]
                  refine ⟨fun x _ => ?_, fun y _ => ?_, ?_⟩
                  · dsimp only [qLineqX, QLineq.varNonneg]
                    rw [add_zero]
                    exact qSum_nonneg_l fun _ _ => by split_ifs <;> norm_num
                  · dsimp only [qLineqY, QLineq.varNonneg]
                    rw [sub_zero]
                    exact qSum_nonneg_l fun _ _ => by split_ifs <;> norm_num
                  · rw [hqz]; dsimp only [QLineq.varNonneg]; norm_num)
              exact ⟨Nat.le_add_right _ _, hwl1, hwfW1, hwfG, ⟨[], by simp⟩, hinv1⟩
        | axiomUpper v =>
            dsimp only [st1, lsPlusSplitInterpStep, LSPlusDAGStep.wireCost]
            split_ifs with hA
            · obtain ⟨hwl1, hwfW1, hinv1⟩ := lsPlusInterp_step_extend S prev gs gs [] ws (.const 1)
                prevM (fun z => lsPlusSplitMStep S z (prev.map LSPlusDAGLine.ineq) (prevM z)
                  (.axiomUpper v))
                ((LSPlusDAGStep.axiomUpper v).evalLine prev) (by simp) hwl hml hwfW rfl hinv
                (fun z => by
                  dsimp only [LSPlusDAGStep.evalLine, lsPlusSplitMStep, MRCWire.eval]
                  simp only [hA, ↓reduceDIte]
                  let i₀ : Fin nA := ⟨v.val, hA⟩
                  have hv_eq : splitVarX nA nB nZ i₀ = v := by apply Fin.ext; rfl
                  have hqy : ∀ y, qLineqY (QLineq.varUpper v) y = 0 := fun y => by
                    dsimp only [qLineqY, QLineq.varUpper]
                    exact qSum_zero_l fun j' _ => by
                      have hne : splitVarY nA nB nZ j' ≠ v := fun h => by
                        have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega
                      simp [hne]
                  have hqz : qLineqZ (QLineq.varUpper v) z = 0 := by
                    dsimp only [qLineqZ, QLineq.varUpper]
                    exact qSum_zero_l fun k' _ => by
                      have hne : splitVarZ nA nB nZ k' ≠ v := fun h => by
                        have := congrArg Fin.val h; dsimp only [splitVarZ] at this; omega
                      simp [hne]
                  refine ⟨fun x _ => ?_, fun y _ => by rw [hqy y]; norm_num, ?_⟩
                  · dsimp only [qLineqX, QLineq.varUpper]
                    have heq_sum : qSum (List.finRange nA) (fun i' =>
                        if x i' then (if splitVarX nA nB nZ i' = v then (-1 : ℚ) else 0) else 0) =
                        qSum (List.finRange nA) (fun i' =>
                          if i' = i₀ then (if x i₀ then (-1 : ℚ) else 0) else 0) :=
                      qSum_congr_l fun i' _ => by
                        by_cases hi' : i' = i₀
                        · subst hi'; simp [hv_eq]
                        · have hne : splitVarX nA nB nZ i' ≠ v := fun h => by
                            apply hi'; apply Fin.ext
                            have := congrArg Fin.val h
                            dsimp only [splitVarX] at this; dsimp only [i₀]; omega
                          simp [hi', hne]
                    rw [heq_sum, qSum_ite_eq_nodup_l i₀ _ (List.nodup_finRange _)
                      (List.mem_finRange i₀)]
                    cases x i₀ <;> norm_num
                  · rw [hqz]; dsimp only [QLineq.varUpper]; norm_num)
              exact ⟨Nat.le_add_right _ _, hwl1, hwfW1, hwfG, ⟨[], by simp⟩, hinv1⟩
            · obtain ⟨hwl1, hwfW1, hinv1⟩ := lsPlusInterp_step_extend S prev gs gs [] ws (.const 0)
                prevM (fun z => lsPlusSplitMStep S z (prev.map LSPlusDAGLine.ineq) (prevM z)
                  (.axiomUpper v))
                ((LSPlusDAGStep.axiomUpper v).evalLine prev) (by simp) hwl hml hwfW rfl hinv
                (fun z => by
                  dsimp only [LSPlusDAGStep.evalLine, lsPlusSplitMStep, MRCWire.eval]
                  have hqx : ∀ x, qLineqX (QLineq.varUpper v) x = 0 := fun x => by
                    dsimp only [qLineqX, QLineq.varUpper]
                    exact qSum_zero_l fun i' _ => by
                      have hne : splitVarX nA nB nZ i' ≠ v := fun h => by
                        apply hA; have := congrArg Fin.val h; dsimp only [splitVarX] at this; omega
                      simp [hne]
                  by_cases hB : v.val < nA + nB
                  · simp only [hA, ↓reduceDIte, hB]
                    let j₀ : Fin nB := ⟨v.val - nA, by omega⟩
                    have hv_eq : splitVarY nA nB nZ j₀ = v := by
                      apply Fin.ext; dsimp only [splitVarY, j₀]; omega
                    have hqz : qLineqZ (QLineq.varUpper v) z = 0 := by
                      dsimp only [qLineqZ, QLineq.varUpper]
                      exact qSum_zero_l fun k' _ => by
                        have hne : splitVarZ nA nB nZ k' ≠ v := fun h => by
                          have := congrArg Fin.val h; dsimp only [splitVarZ] at this; omega
                        simp [hne]
                    refine ⟨fun x _ => by rw [hqx x]; norm_num, fun y _ => ?_, ?_⟩
                    · dsimp only [qLineqY, QLineq.varUpper]
                      have heq_sum : qSum (List.finRange nB) (fun j' =>
                          if y j' then (if splitVarY nA nB nZ j' = v then (-1 : ℚ) else 0) else 0) =
                          qSum (List.finRange nB) (fun j' =>
                            if j' = j₀ then (if y j₀ then (-1 : ℚ) else 0) else 0) :=
                        qSum_congr_l fun j' _ => by
                          by_cases hj' : j' = j₀
                          · subst hj'; simp [hv_eq]
                          · have hne : splitVarY nA nB nZ j' ≠ v := fun h => by
                              apply hj'; apply Fin.ext
                              have := congrArg Fin.val h
                              dsimp only [splitVarY] at this; dsimp only [j₀]; omega
                            simp [hj', hne]
                      rw [heq_sum, qSum_ite_eq_nodup_l j₀ _ (List.nodup_finRange _)
                        (List.mem_finRange j₀)]
                      cases y j₀ <;> norm_num
                    · rw [hqz]; dsimp only [QLineq.varUpper]; norm_num
                  · simp only [hA, ↓reduceDIte, hB]
                    let k₀ : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
                    have hv_eq : splitVarZ nA nB nZ k₀ = v := by
                      apply Fin.ext; dsimp only [splitVarZ, k₀]; omega
                    have hqy : ∀ y, qLineqY (QLineq.varUpper v) y = 0 := fun y => by
                      dsimp only [qLineqY, QLineq.varUpper]
                      exact qSum_zero_l fun j' _ => by
                        have hne : splitVarY nA nB nZ j' ≠ v := fun h => by
                          apply hB; have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega
                        simp [hne]
                    have hqz : qLineqZ (QLineq.varUpper v) z = -boolToRat (z k₀) := by
                      dsimp only [qLineqZ, QLineq.varUpper]
                      have heq_sum : qSum (List.finRange nZ) (fun k' =>
                          if z k' then (if splitVarZ nA nB nZ k' = v then (-1 : ℚ) else 0) else 0) =
                          qSum (List.finRange nZ) (fun k' =>
                            if k' = k₀ then -boolToRat (z k₀) else 0) :=
                        qSum_congr_l fun k' _ => by
                          by_cases hk' : k' = k₀
                          · subst hk'
                            simp only [hv_eq, ↓reduceIte, boolToRat]
                            split_ifs <;> norm_num
                          · have hne : splitVarZ nA nB nZ k' ≠ v := fun h => by
                              apply hk'; apply Fin.ext
                              have := congrArg Fin.val h
                              dsimp only [splitVarZ] at this; dsimp only [k₀]; omega
                            simp [hk', hne]
                      rw [heq_sum, qSum_ite_eq_nodup_l k₀ _ (List.nodup_finRange _)
                        (List.mem_finRange k₀)]
                    refine ⟨fun x _ => by rw [hqx x]; norm_num, fun y _ => ?_, ?_⟩
                    · rw [hqy y]; cases z k₀ <;> norm_num [boolToRat]
                    · rw [hqz]; dsimp only [QLineq.varUpper]; linarith)
              exact ⟨Nat.le_add_right _ _, hwl1, hwfW1, hwfG, ⟨[], by simp⟩, hinv1⟩
        | axiomOne =>
            dsimp only [st1, lsPlusSplitInterpStep, LSPlusDAGStep.wireCost]
            obtain ⟨hwl1, hwfW1, hinv1⟩ := lsPlusInterp_step_extend S prev gs gs [] ws (.const 0)
              prevM (fun z => lsPlusSplitMStep S z (prev.map LSPlusDAGLine.ineq) (prevM z)
                (.axiomOne))
              ((LSPlusDAGStep.axiomOne).evalLine prev) (by simp) hwl hml hwfW rfl hinv
              (fun z => by
                dsimp only [LSPlusDAGStep.evalLine, lsPlusSplitMStep, MRCWire.eval]
                have hqx : ∀ x, qLineqX (QLineq.one (nA + nB + nZ)) x = 0 := fun _ =>
                  qSum_zero_l fun _ _ => by simp [QLineq.one]
                have hqy : ∀ y, qLineqY (QLineq.one (nA + nB + nZ)) y = 0 := fun _ =>
                  qSum_zero_l fun _ _ => by simp [QLineq.one]
                have hqz : ∀ z, qLineqZ (QLineq.one (nA + nB + nZ)) z = 0 := fun _ =>
                  qSum_zero_l fun _ _ => by simp [QLineq.one]
                refine ⟨fun x _ => by rw [hqx x]; norm_num,
                  fun y _ => by rw [hqy y]; norm_num, ?_⟩
                rw [hqz z]; dsimp only [QLineq.one]; norm_num)
            exact ⟨Nat.le_add_right _ _, hwl1, hwfW1, hwfG, ⟨[], by simp⟩, hinv1⟩
        | combine lin lp ln sq target =>
            have hsv := hval.1
            dsimp only [LSPlusDAGStep.isValid] at hsv
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsv
            have hsl := hloc.1
            dsimp only [IsSplitLocalLSPlusStep] at hsl
            have heqv := QMLPoly.evalQ_eq_of_equiv ((QMLPoly.equivBool_eq_true_iff _ _).mp hsv.2)
            let prevQ := prev.map LSPlusDAGLine.ineq
            let lpX := lp.filter (fun t => isVarX nA nB nZ t.2.1)
            let lpY := lp.filter (fun t => !isVarX nA nB nZ t.2.1)
            let lnX := ln.filter (fun t => isVarX nA nB nZ t.2.1)
            let lnY := ln.filter (fun t => !isVarX nA nB nZ t.2.1)
            let sqX := sq.filter (fun t => isAffineLocalXBool t.2)
            let sqY := sq.filter (fun t => !isAffineLocalXBool t.2)
            let pX : QMLPoly (nA + nB + nZ) :=
              (liftTermsPoly prevQ true lpX).add
                ((liftTermsPoly prevQ false lnX).add (sqTermsPoly sqX))
            let pY : QMLPoly (nA + nB + nZ) :=
              (liftTermsPoly prevQ true lpY).add
                ((liftTermsPoly prevQ false lnY).add (sqTermsPoly sqY))
            let cX0 : ℚ := pX.evalQ (fun _ => false)
            let cY0 : ℚ := pY.evalQ (fun _ => false)
            have hpX_eq : ∀ x y z, pX.evalQ (splitAssign x y z) =
                pX.evalQ (splitAssign x (fun _ => false) (fun _ => false)) := by
              intro x y z
              dsimp only [pX]
              rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
                liftTermsPoly_evalQ, liftTermsPoly_evalQ, liftTermsPoly_evalQ,
                liftTermsPoly_evalQ, sqTermsPoly_evalQ, sqTermsPoly_evalQ]
              have eLp : qSum lpX (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, true⟩).evalQ
                    (splitAssign x y z) * (prevQ.getD t.2.2 (.zero _)).toQMLPoly.evalQ
                    (splitAssign x y z))) =
                  qSum lpX (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, true⟩).evalQ
                    (splitAssign x (fun _ => false) (fun _ => false)) *
                    (prevQ.getD t.2.2 (.zero _)).toQMLPoly.evalQ
                      (splitAssign x (fun _ => false) (fun _ => false)))) := by
                refine qSum_congr_l fun t ht => ?_
                have htf := List.mem_filter.mp ht
                have hlt : t.2.2 < prev.length := (hsv.1.1.1.2 t htf.1).2
                have hpx : (flags.getD t.2.2 (false, false)).1 = true := by
                  rcases hsl.1 t htf.1 with ⟨_, hpx⟩ | ⟨hy, _⟩
                  · exact hpx
                  · have hf := isVarX_ne_isVarY t.2.1
                    have hxy : isVarX nA nB nZ t.2.1 = true := htf.2
                    rw [hf hxy] at hy; cases hy
                have hp_t := (hpure t.2.2 hlt).1 hpx
                rw [evalQ_ofLit_varX t.2.1 true htf.2 x y (fun _ => false) z (fun _ => false)]
                dsimp only [prevQ]; rw [getD_map_ineq_l]
                have hsub := qLineq_evalQ_xPure (prev.getD t.2.2 (.zero _)).ineq
                  hp_t.1 hp_t.2.1 x x y (fun _ => false) z (fun _ => false)
                have heqp : (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ (splitAssign x y z) =
                    (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ
                      (splitAssign x (fun _ => false) (fun _ => false)) := by linarith
                rw [heqp]
              have eLn : qSum lnX (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, false⟩).evalQ
                    (splitAssign x y z) * (prevQ.getD t.2.2 (.zero _)).toQMLPoly.evalQ
                    (splitAssign x y z))) =
                  qSum lnX (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, false⟩).evalQ
                    (splitAssign x (fun _ => false) (fun _ => false)) *
                    (prevQ.getD t.2.2 (.zero _)).toQMLPoly.evalQ
                      (splitAssign x (fun _ => false) (fun _ => false)))) := by
                refine qSum_congr_l fun t ht => ?_
                have htf := List.mem_filter.mp ht
                have hlt : t.2.2 < prev.length := (hsv.1.1.2 t htf.1).2
                have hpx : (flags.getD t.2.2 (false, false)).1 = true := by
                  rcases hsl.2.1 t htf.1 with ⟨_, hpx⟩ | ⟨hy, _⟩
                  · exact hpx
                  · rw [isVarX_ne_isVarY t.2.1 htf.2] at hy; cases hy
                have hp_t := (hpure t.2.2 hlt).1 hpx
                rw [evalQ_ofLit_varX t.2.1 false htf.2 x y (fun _ => false) z (fun _ => false)]
                dsimp only [prevQ]; rw [getD_map_ineq_l]
                have hsub := qLineq_evalQ_xPure (prev.getD t.2.2 (.zero _)).ineq
                  hp_t.1 hp_t.2.1 x x y (fun _ => false) z (fun _ => false)
                have heqp : (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ (splitAssign x y z) =
                    (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ
                      (splitAssign x (fun _ => false) (fun _ => false)) := by linarith
                rw [heqp]
              have eSq : qSum sqX (fun t => t.1 * (t.2.evalQ (splitAssign x y z) *
                    t.2.evalQ (splitAssign x y z))) =
                  qSum sqX (fun t => t.1 * (t.2.evalQ
                    (splitAssign x (fun _ => false) (fun _ => false)) *
                    t.2.evalQ (splitAssign x (fun _ => false) (fun _ => false)))) := by
                refine qSum_congr_l fun t ht => ?_
                have htf := List.mem_filter.mp ht
                have hax := (isAffineLocalXBool_eq_true_iff t.2).mp htf.2
                rw [isAffineLocalX_evalQ hax x y (fun _ => false) z (fun _ => false)]
              rw [eLp, eLn, eSq]
            have hpY_eq : ∀ x y z, pY.evalQ (splitAssign x y z) =
                pY.evalQ (splitAssign (fun _ => false) y (fun _ => false)) := by
              intro x y z
              dsimp only [pY]
              rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
                liftTermsPoly_evalQ, liftTermsPoly_evalQ, liftTermsPoly_evalQ,
                liftTermsPoly_evalQ, sqTermsPoly_evalQ, sqTermsPoly_evalQ]
              have eLp : qSum lpY (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, true⟩).evalQ
                    (splitAssign x y z) * (prevQ.getD t.2.2 (.zero _)).toQMLPoly.evalQ
                    (splitAssign x y z))) =
                  qSum lpY (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, true⟩).evalQ
                    (splitAssign (fun _ => false) y (fun _ => false)) *
                    (prevQ.getD t.2.2 (.zero _)).toQMLPoly.evalQ
                      (splitAssign (fun _ => false) y (fun _ => false)))) := by
                refine qSum_congr_l fun t ht => ?_
                have htf := List.mem_filter.mp ht
                have hlt : t.2.2 < prev.length := (hsv.1.1.1.2 t htf.1).2
                have hnx : isVarX nA nB nZ t.2.1 = false := by
                  simpa using htf.2
                have hvy : isVarY nA nB nZ t.2.1 = true ∧ (flags.getD t.2.2 (false, false)).2 = true := by
                  rcases hsl.1 t htf.1 with ⟨hx, _⟩ | hpy
                  · rw [hx] at hnx; cases hnx
                  · exact hpy
                have hp_t := (hpure t.2.2 hlt).2 hvy.2
                rw [evalQ_ofLit_varY t.2.1 true hvy.1 x (fun _ => false) y z (fun _ => false)]
                dsimp only [prevQ]; rw [getD_map_ineq_l]
                have hsub := qLineq_evalQ_yPure (prev.getD t.2.2 (.zero _)).ineq
                  hp_t.1 hp_t.2.1 x (fun _ => false) y y z (fun _ => false)
                have heqp : (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ (splitAssign x y z) =
                    (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ
                      (splitAssign (fun _ => false) y (fun _ => false)) := by linarith
                rw [heqp]
              have eLn : qSum lnY (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, false⟩).evalQ
                    (splitAssign x y z) * (prevQ.getD t.2.2 (.zero _)).toQMLPoly.evalQ
                    (splitAssign x y z))) =
                  qSum lnY (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, false⟩).evalQ
                    (splitAssign (fun _ => false) y (fun _ => false)) *
                    (prevQ.getD t.2.2 (.zero _)).toQMLPoly.evalQ
                      (splitAssign (fun _ => false) y (fun _ => false)))) := by
                refine qSum_congr_l fun t ht => ?_
                have htf := List.mem_filter.mp ht
                have hlt : t.2.2 < prev.length := (hsv.1.1.2 t htf.1).2
                have hnx : isVarX nA nB nZ t.2.1 = false := by simpa using htf.2
                have hvy : isVarY nA nB nZ t.2.1 = true ∧ (flags.getD t.2.2 (false, false)).2 = true := by
                  rcases hsl.2.1 t htf.1 with ⟨hx, _⟩ | hpy
                  · rw [hx] at hnx; cases hnx
                  · exact hpy
                have hp_t := (hpure t.2.2 hlt).2 hvy.2
                rw [evalQ_ofLit_varY t.2.1 false hvy.1 x (fun _ => false) y z (fun _ => false)]
                dsimp only [prevQ]; rw [getD_map_ineq_l]
                have hsub := qLineq_evalQ_yPure (prev.getD t.2.2 (.zero _)).ineq
                  hp_t.1 hp_t.2.1 x (fun _ => false) y y z (fun _ => false)
                have heqp : (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ (splitAssign x y z) =
                    (prev.getD t.2.2 (.zero _)).ineq.toQMLPoly.evalQ
                      (splitAssign (fun _ => false) y (fun _ => false)) := by linarith
                rw [heqp]
              have eSq : qSum sqY (fun t => t.1 * (t.2.evalQ (splitAssign x y z) *
                    t.2.evalQ (splitAssign x y z))) =
                  qSum sqY (fun t => t.1 * (t.2.evalQ
                    (splitAssign (fun _ => false) y (fun _ => false)) *
                    t.2.evalQ (splitAssign (fun _ => false) y (fun _ => false)))) := by
                refine qSum_congr_l fun t ht => ?_
                have htf := List.mem_filter.mp ht
                have hnx : isAffineLocalXBool t.2 = false := by simpa using htf.2
                have hay : AffineLocalY t.2 := by
                  rcases hsl.2.2 t htf.1 with hax | hay
                  · rw [(isAffineLocalXBool_eq_true_iff t.2).mpr hax] at hnx; cases hnx
                  · exact hay
                rw [isAffineLocalY_evalQ hay x (fun _ => false) y z (fun _ => false)]
              rw [eLp, eLn, eSq]
            have hpX_nn : ∀ x z, S.evalA x z = true →
                0 ≤ pX.evalQ (splitAssign x (fun _ => false) (fun _ => false)) := by
              intro x z hx
              dsimp only [pX]
              rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, liftTermsPoly_evalQ, liftTermsPoly_evalQ,
                sqTermsPoly_evalQ]
              refine add_nonneg ?_ (add_nonneg ?_ ?_)
              · refine qSum_nonneg_l fun t ht => ?_
                have htf := List.mem_filter.mp ht
                have hlt : t.2.2 < prev.length := (hsv.1.1.1.2 t htf.1).2
                have hpx : (flags.getD t.2.2 (false, false)).1 = true := by
                  rcases hsl.1 t htf.1 with ⟨_, hpx⟩ | ⟨hy, _⟩
                  · exact hpx
                  · rw [isVarX_ne_isVarY t.2.1 htf.2] at hy; cases hy
                refine mul_nonneg (hsv.1.1.1.2 t htf.1).1
                  (mul_nonneg (qmlPoly_evalQ_ofLit_nonneg _ _) ?_)
                dsimp only [prevQ]; rw [getD_map_ineq_l]
                exact (hpure t.2.2 hlt).1 hpx |>.2.2 x z hx
              · refine qSum_nonneg_l fun t ht => ?_
                have htf := List.mem_filter.mp ht
                have hlt : t.2.2 < prev.length := (hsv.1.1.2 t htf.1).2
                have hpx : (flags.getD t.2.2 (false, false)).1 = true := by
                  rcases hsl.2.1 t htf.1 with ⟨_, hpx⟩ | ⟨hy, _⟩
                  · exact hpx
                  · rw [isVarX_ne_isVarY t.2.1 htf.2] at hy; cases hy
                refine mul_nonneg (hsv.1.1.2 t htf.1).1
                  (mul_nonneg (qmlPoly_evalQ_ofLit_nonneg _ _) ?_)
                dsimp only [prevQ]; rw [getD_map_ineq_l]
                exact (hpure t.2.2 hlt).1 hpx |>.2.2 x z hx
              · refine qSum_nonneg_l fun t ht => ?_
                have htf := List.mem_filter.mp ht
                exact mul_nonneg (hsv.1.2 t htf.1) (mul_self_nonneg _)
            have hpY_nn : ∀ y z, S.evalB y z = true →
                0 ≤ pY.evalQ (splitAssign (fun _ => false) y (fun _ => false)) := by
              intro y z hy
              dsimp only [pY]
              rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, liftTermsPoly_evalQ, liftTermsPoly_evalQ,
                sqTermsPoly_evalQ]
              refine add_nonneg ?_ (add_nonneg ?_ ?_)
              · refine qSum_nonneg_l fun t ht => ?_
                have htf := List.mem_filter.mp ht
                have hlt : t.2.2 < prev.length := (hsv.1.1.1.2 t htf.1).2
                have hnx : isVarX nA nB nZ t.2.1 = false := by simpa using htf.2
                have hpy : (flags.getD t.2.2 (false, false)).2 = true := by
                  rcases hsl.1 t htf.1 with ⟨hx, _⟩ | ⟨_, hpy⟩
                  · rw [hx] at hnx; cases hnx
                  · exact hpy
                refine mul_nonneg (hsv.1.1.1.2 t htf.1).1
                  (mul_nonneg (qmlPoly_evalQ_ofLit_nonneg _ _) ?_)
                dsimp only [prevQ]; rw [getD_map_ineq_l]
                exact (hpure t.2.2 hlt).2 hpy |>.2.2 y z hy
              · refine qSum_nonneg_l fun t ht => ?_
                have htf := List.mem_filter.mp ht
                have hlt : t.2.2 < prev.length := (hsv.1.1.2 t htf.1).2
                have hnx : isVarX nA nB nZ t.2.1 = false := by simpa using htf.2
                have hpy : (flags.getD t.2.2 (false, false)).2 = true := by
                  rcases hsl.2.1 t htf.1 with ⟨hx, _⟩ | ⟨_, hpy⟩
                  · rw [hx] at hnx; cases hnx
                  · exact hpy
                refine mul_nonneg (hsv.1.1.2 t htf.1).1
                  (mul_nonneg (qmlPoly_evalQ_ofLit_nonneg _ _) ?_)
                dsimp only [prevQ]; rw [getD_map_ineq_l]
                exact (hpure t.2.2 hlt).2 hpy |>.2.2 y z hy
              · refine qSum_nonneg_l fun t ht => ?_
                have htf := List.mem_filter.mp ht
                exact mul_nonneg (hsv.1.2 t htf.1) (mul_self_nonneg _)
            have hpart : ∀ a : Assignment (nA + nB + nZ),
                target.toQMLPoly.evalQ a =
                  (linTermsPoly prevQ lin).evalQ a + pX.evalQ a + pY.evalQ a := by
              intro a
              rw [← heqv a]
              dsimp only [LSPlusDAGStep.combinePoly, pX, pY]
              rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
                QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
                liftTermsPoly_evalQ, liftTermsPoly_evalQ, liftTermsPoly_evalQ,
                liftTermsPoly_evalQ, liftTermsPoly_evalQ, liftTermsPoly_evalQ,
                sqTermsPoly_evalQ, sqTermsPoly_evalQ, sqTermsPoly_evalQ]
              rw [qSum_filter_partition_l lp (fun t => isVarX nA nB nZ t.2.1),
                qSum_filter_partition_l ln (fun t => isVarX nA nB nZ t.2.1),
                qSum_filter_partition_l sq (fun t => isAffineLocalXBool t.2)]
              ring
            have hresSum := buildScaledSumGates_spec gs ws hwfW hwfG lin
            rcases hresSum with ⟨⟨extraSum, hexSum, hexSum_len⟩, hsum_val, hsum_gs, hsum_ev⟩
            let resSum := buildScaledSumGates gs ws lin
            let gFinal : MRCGate nZ := .unary (fun r => r + cX0)
              (fun _ _ h => by linarith) resSum.2
            have hgF_val : gFinal.valid resSum.1.length = true := hsum_val
            let gs1 := resSum.1 ++ [gFinal]
            have hgs1 : ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true := by
              intro i hi
              dsimp only [gs1] at hi ⊢
              rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < resSum.1.length
              · rw [List.getElem_append_left hlt]; exact hsum_gs i hlt
              · have heq : i = resSum.1.length := by omega
                subst heq; simp [hgF_val]
            have hex1 : gs1 = gs ++ (extraSum ++ [gFinal]) := by
              dsimp only [gs1]; rw [show resSum.1 = gs ++ extraSum from hexSum, List.append_assoc]
            dsimp only [st1, lsPlusSplitInterpStep, LSPlusDAGStep.wireCost]
            have hex1' : resSum.1 ++ [gFinal] = gs ++ (extraSum ++ [gFinal]) := hex1
            refine ⟨?_, by simp [prev1, hwl], fun i hi => ?_, hgs1, ⟨extraSum ++ [gFinal], hex1⟩,
              fun z i hi => ?_⟩
            · have hsz_eq : st1.1.length = gs1.length := rfl
              change gs1.length ≤ _
              rw [hex1, List.length_append, List.length_append, List.length_singleton, hexSum_len]
              have h2 : 2 ≤ max 2 (maxZLiterals S.clausesA) := le_max_left _ _
              have hmul : 2 * lin.length + 1 ≤
                  max 2 (maxZLiterals S.clausesA) * (1 + lin.length + lp.length + ln.length + sq.length) := by
                calc 2 * lin.length + 1 ≤ 2 * (1 + lin.length + lp.length + ln.length + sq.length) := by omega
                  _ ≤ _ := Nat.mul_le_mul_right _ h2
              omega
            · rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < ws.length
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
                have hle : gs.length ≤ gs1.length := by
                  change gs.length ≤ (resSum.1 ++ [gFinal]).length
                  rw [hex1', List.length_append]; omega
                exact MRCWire.valid_mono hle (hwfW i hlt)
              · have heq : i = ws.length := by omega
                subst heq
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some, MRCWire.valid]
                change decide ((buildScaledSumGates gs ws lin).1.length <
                  (resSum.1 ++ [gFinal]).length) = true
                rw [List.length_append, List.length_singleton]
                exact decide_eq_true (Nat.lt_succ_self _)
            · rw [show prev1.length = prev.length + 1 by simp [prev1]] at hi
              by_cases hlt : i < prev.length
              · have hltw : i < ws.length := hwl ▸ hlt
                have hltm : i < (prevM z).length := (hml z) ▸ hlt
                simp only [prev1, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                  List.getElem?_append_left hltw, List.getElem?_append_left hltm]
                have hev : (ws.getD i (.const 0)).eval z (evalMRCGates z gs1 []) =
                    (ws.getD i (.const 0)).eval z (evalMRCGates z gs []) := by
                  change (ws.getD i (.const 0)).eval z (evalMRCGates z (resSum.1 ++ [gFinal]) []) = _
                  rw [hex1']
                  exact MRCWire.eval_append z gs (extraSum ++ [gFinal]) (hwfW i hltw)
                have ho := hinv z i hlt
                simp only [List.getD_eq_getElem?_getD] at hev ho ⊢
                rw [hev]; exact ho
              · have heq : i = prev.length := by omega
                subst heq
                have hp_eq : (prev1.getD prev.length (.zero _)) =
                    (LSPlusDAGStep.combine lin lp ln sq target).evalLine prev := by
                  simp only [prev1, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                have hw_eq : (ws ++ [MRCWire.gate (buildScaledSumGates gs ws lin).1.length]).getD
                      prev.length (.const 0) =
                    MRCWire.gate (buildScaledSumGates gs ws lin).1.length := by
                  rw [← hwl]
                  simp only [List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                have hm_eq : (prevM z ++ [lsPlusSplitMStep S z (prev.map LSPlusDAGLine.ineq)
                      (prevM z) (.combine lin lp ln sq target)]).getD prev.length 0 =
                    lsPlusSplitMStep S z (prev.map LSPlusDAGLine.ineq) (prevM z)
                      (.combine lin lp ln sq target) := by
                  rw [← hml z]
                  simp only [List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                rw [hp_eq, hw_eq, hm_eq]
                dsimp only [LSPlusDAGStep.evalLine, lsPlusSplitMStep]
                have hev_final : (MRCWire.gate resSum.1.length : MRCWire nZ).eval z
                    (evalMRCGates z gs1 []) =
                    qSum lin (fun t => max 0 t.1 *
                      (ws.getD t.2 (.const 0)).eval z (evalMRCGates z gs [])) + cX0 := by
                  dsimp only [MRCWire.eval, gs1]
                  rw [evalMRCGates_snoc_getD]
                  dsimp only [gFinal, MRCGate.eval]
                  rw [hsum_ev z]
                  dsimp only [MRCWire.eval]
                rw [hev_final]
                have hsplit0 : splitAssign (fun _ : Fin nA => false) (fun _ : Fin nB => false)
                    (fun _ : Fin nZ => false) = (fun _ => false) := by
                  funext w; dsimp only [splitAssign]; split_ifs <;> rfl
                have hcX0_eq : cX0 = pX.evalQ (splitAssign (fun _ => false)
                    (fun _ => false) (fun _ => false)) := congrArg pX.evalQ hsplit0.symm
                have hcY0_eq : cY0 = pY.evalQ (splitAssign (fun _ => false)
                    (fun _ => false) (fun _ => false)) := congrArg pY.evalQ hsplit0.symm
                have hsum_lin_eval : ∀ (x : Assignment nA) (y : Assignment nB) (z' : Assignment nZ),
                    (linTermsPoly prevQ lin).evalQ (splitAssign x y z') =
                      qSum lin (fun t => t.1 * (qLineqX (prev.getD t.2 (.zero _)).ineq x +
                        qLineqY (prev.getD t.2 (.zero _)).ineq y +
                        qLineqZ (prev.getD t.2 (.zero _)).ineq z' -
                        (prev.getD t.2 (.zero _)).ineq.rhs)) := fun x y z' => by
                  rw [linTermsPoly_evalQ]
                  refine qSum_congr_l fun t _ => ?_
                  dsimp only [prevQ]; rw [getD_map_ineq_l, qLineq_toQMLPoly_evalQ]
                have hq_max : ∀ f : ℚ × Nat → ℚ,
                    qSum lin (fun t => max 0 t.1 * f t) = qSum lin (fun t => t.1 * f t) := fun f =>
                  qSum_congr_l fun t ht => by rw [max_eq_right (hsv.1.1.1.1 t ht).1]
                rw [hq_max, hq_max]
                have hzX0 : qLineqX target (fun _ => false) = 0 := by
                  dsimp only [qLineqX]; exact qSum_zero_l fun _ _ => rfl
                have hzY0 : qLineqY target (fun _ => false) = 0 := by
                  dsimp only [qLineqY]; exact qSum_zero_l fun _ _ => rfl
                have hzZ0 : qLineqZ target (fun _ => false) = 0 := by
                  dsimp only [qLineqZ]; exact qSum_zero_l fun _ _ => rfl
                have hqx0_prev : ∀ i, qLineqX (prev.getD i (.zero _)).ineq (fun _ => false) = 0 :=
                  fun _ => by dsimp only [qLineqX]; exact qSum_zero_l fun _ _ => rfl
                have hqy0_prev : ∀ i, qLineqY (prev.getD i (.zero _)).ineq (fun _ => false) = 0 :=
                  fun _ => by dsimp only [qLineqY]; exact qSum_zero_l fun _ _ => rfl
                have hqz0_prev : ∀ i, qLineqZ (prev.getD i (.zero _)).ineq (fun _ => false) = 0 :=
                  fun _ => by dsimp only [qLineqZ]; exact qSum_zero_l fun _ _ => rfl
                refine ⟨fun x hx => ?_, fun y hy => ?_, ?_⟩
                · have e1 := hpart (splitAssign x (fun _ => false) (fun _ => false))
                  have e0 := hpart (splitAssign (fun _ => false) (fun _ => false) (fun _ => false))
                  rw [qLineq_toQMLPoly_evalQ, hzY0, hzZ0, add_zero, add_zero] at e1
                  rw [qLineq_toQMLPoly_evalQ, hzX0, hzY0, hzZ0, zero_add, zero_add] at e0
                  rw [hsum_lin_eval] at e1 e0
                  have hy_eq : pY.evalQ (splitAssign x (fun _ => false) (fun _ => false)) =
                      pY.evalQ (splitAssign (fun _ => false) (fun _ => false) (fun _ => false)) := by
                    rw [hpY_eq, hpY_eq]
                  have hlinX : 0 ≤ qSum lin (fun t => t.1 *
                      (qLineqX (prev.getD t.2 (.zero _)).ineq x +
                        (ws.getD t.2 (.const 0)).eval z (evalMRCGates z gs []))) := by
                    refine qSum_nonneg_l fun t ht => ?_
                    exact mul_nonneg (hsv.1.1.1.1 t ht).1
                      ((hinv z t.2 (hsv.1.1.1.1 t ht).2).1 x hx)
                  have hsub : qSum lin (fun t => t.1 * (qLineqX (prev.getD t.2 (.zero _)).ineq x +
                        qLineqY (prev.getD t.2 (.zero _)).ineq (fun _ => false) +
                        qLineqZ (prev.getD t.2 (.zero _)).ineq (fun _ => false) -
                        (prev.getD t.2 (.zero _)).ineq.rhs)) -
                      qSum lin (fun t => t.1 * (qLineqX (prev.getD t.2 (.zero _)).ineq (fun _ => false) +
                        qLineqY (prev.getD t.2 (.zero _)).ineq (fun _ => false) +
                        qLineqZ (prev.getD t.2 (.zero _)).ineq (fun _ => false) -
                        (prev.getD t.2 (.zero _)).ineq.rhs)) =
                      qSum lin (fun t => t.1 * qLineqX (prev.getD t.2 (.zero _)).ineq x) := by
                    rw [qSum_sub_l]
                    exact qSum_congr_l fun t _ => by rw [hqx0_prev]; ring
                  have hcomb : qSum lin (fun t => t.1 * qLineqX (prev.getD t.2 (.zero _)).ineq x) +
                      qSum lin (fun t => t.1 * (ws.getD t.2 (.const 0)).eval z (evalMRCGates z gs [])) =
                      qSum lin (fun t => t.1 * (qLineqX (prev.getD t.2 (.zero _)).ineq x +
                        (ws.getD t.2 (.const 0)).eval z (evalMRCGates z gs []))) := by
                    rw [← qSum_add_l]
                    exact qSum_congr_l fun t _ => by ring
                  have hpx_pos := hpX_nn x z hx
                  linarith
                · have e1 := hpart (splitAssign (fun _ => false) y (fun _ => false))
                  have e0 := hpart (splitAssign (fun _ => false) (fun _ => false) (fun _ => false))
                  rw [qLineq_toQMLPoly_evalQ, hzX0, hzZ0, zero_add, add_zero] at e1
                  rw [qLineq_toQMLPoly_evalQ, hzX0, hzY0, hzZ0, zero_add, zero_add] at e0
                  rw [hsum_lin_eval] at e1 e0
                  have hx_eq : pX.evalQ (splitAssign (fun _ => false) y (fun _ => false)) =
                      pX.evalQ (splitAssign (fun _ => false) (fun _ => false) (fun _ => false)) := by
                    rw [hpX_eq, hpX_eq]
                  have hlinY : 0 ≤ qSum lin (fun t => t.1 *
                      (qLineqY (prev.getD t.2 (.zero _)).ineq y - (prevM z).getD t.2 0)) := by
                    refine qSum_nonneg_l fun t ht => ?_
                    exact mul_nonneg (hsv.1.1.1.1 t ht).1
                      ((hinv z t.2 (hsv.1.1.1.1 t ht).2).2.1 y hy)
                  have hsub : qSum lin (fun t => t.1 * (qLineqX (prev.getD t.2 (.zero _)).ineq (fun _ => false) +
                        qLineqY (prev.getD t.2 (.zero _)).ineq y +
                        qLineqZ (prev.getD t.2 (.zero _)).ineq (fun _ => false) -
                        (prev.getD t.2 (.zero _)).ineq.rhs)) -
                      qSum lin (fun t => t.1 * (qLineqX (prev.getD t.2 (.zero _)).ineq (fun _ => false) +
                        qLineqY (prev.getD t.2 (.zero _)).ineq (fun _ => false) +
                        qLineqZ (prev.getD t.2 (.zero _)).ineq (fun _ => false) -
                        (prev.getD t.2 (.zero _)).ineq.rhs)) =
                      qSum lin (fun t => t.1 * qLineqY (prev.getD t.2 (.zero _)).ineq y) := by
                    rw [qSum_sub_l]
                    exact qSum_congr_l fun t _ => by rw [hqy0_prev]; ring
                  have hcomb : qSum lin (fun t => t.1 * qLineqY (prev.getD t.2 (.zero _)).ineq y) -
                      qSum lin (fun t => t.1 * (prevM z).getD t.2 0) =
                      qSum lin (fun t => t.1 * (qLineqY (prev.getD t.2 (.zero _)).ineq y -
                        (prevM z).getD t.2 0)) := by
                    rw [qSum_sub_l]
                    exact qSum_congr_l fun t _ => by ring
                  have hpy_pos := hpY_nn y z hy
                  linarith
                · have ez := hpart (splitAssign (fun _ => false) (fun _ => false) z)
                  rw [qLineq_toQMLPoly_evalQ, hzX0, hzY0, zero_add, zero_add, hsum_lin_eval] at ez
                  have hx_eq : pX.evalQ (splitAssign (fun _ => false) (fun _ => false) z) =
                      pX.evalQ (splitAssign (fun _ => false) (fun _ => false) (fun _ => false)) := by
                    rw [hpX_eq, hpX_eq]
                  have hy_eq : pY.evalQ (splitAssign (fun _ => false) (fun _ => false) z) =
                      pY.evalQ (splitAssign (fun _ => false) (fun _ => false) (fun _ => false)) := by
                    rw [hpY_eq, hpY_eq]
                  have hlin_z : qSum lin (fun t => t.1 *
                      ((ws.getD t.2 (.const 0)).eval z (evalMRCGates z gs []) -
                        (prevM z).getD t.2 0)) ≤
                      qSum lin (fun t => t.1 * (qLineqZ (prev.getD t.2 (.zero _)).ineq z -
                        (prev.getD t.2 (.zero _)).ineq.rhs)) :=
                    qSum_le_l fun t ht => mul_le_mul_of_nonneg_left
                      (hinv z t.2 (hsv.1.1.1.1 t ht).2).2.2 (hsv.1.1.1.1 t ht).1
                  have hsub_sum : qSum lin (fun t => t.1 * (ws.getD t.2 (.const 0)).eval z
                        (evalMRCGates z gs [])) -
                      qSum lin (fun t => t.1 * (prevM z).getD t.2 0) =
                      qSum lin (fun t => t.1 *
                        ((ws.getD t.2 (.const 0)).eval z (evalMRCGates z gs []) -
                          (prevM z).getD t.2 0)) := by
                    rw [qSum_sub_l]
                    exact qSum_congr_l fun t _ => by ring
                  have hlin_z_eq : qSum lin (fun t => t.1 * (qLineqX (prev.getD t.2 (.zero _)).ineq
                        (fun _ => false) + qLineqY (prev.getD t.2 (.zero _)).ineq (fun _ => false) +
                        qLineqZ (prev.getD t.2 (.zero _)).ineq z -
                        (prev.getD t.2 (.zero _)).ineq.rhs)) =
                      qSum lin (fun t => t.1 * (qLineqZ (prev.getD t.2 (.zero _)).ineq z -
                        (prev.getD t.2 (.zero _)).ineq.rhs)) :=
                    qSum_congr_l fun t _ => by rw [hqx0_prev, hqy0_prev, zero_add, zero_add]
                  linarith
      rcases hstep with ⟨hsz1, hwl1, hwfW1, hwfG1, _, hinv1⟩
      have hlen_p1 : prev1.length = prev.length + 1 := by simp [prev1]
      have hpure1 : ∀ i < prev1.length,
          ((flags1.getD i (false, false)).1 = true →
            let l := (prev1.getD i (.zero _)).ineq
            qLineqY l = (fun _ => 0) ∧ qLineqZ l = (fun _ => 0) ∧
            ∀ x z, S.evalA x z = true →
              0 ≤ l.toQMLPoly.evalQ (splitAssign x (fun _ => false) (fun _ => false))) ∧
          ((flags1.getD i (false, false)).2 = true →
            let l := (prev1.getD i (.zero _)).ineq
            qLineqX l = (fun _ => 0) ∧ qLineqZ l = (fun _ => 0) ∧
            ∀ y z, S.evalB y z = true →
              0 ≤ l.toQMLPoly.evalQ (splitAssign (fun _ => false) y (fun _ => false))) := by
        have hstepV : lsPlusDAGStepsValid S.toCNF prev [s] = true := by
          simp [lsPlusDAGStepsValid, hval.1]
        have hrun := lsPlusPureFlags_sound S [s] prev flags hstepV hflen hpure
        simpa [lsPlusDAGRun, lsPlusPureFlagsRun, prev1, flags1] using hrun
      have hrec := ih prev1 flags1 st1.1 st1.2.1 st1.2.2
        (fun z => prevM z ++ [lsPlusSplitMStep S z (prev.map LSPlusDAGLine.ineq) (prevM z) s])
        hposA hval.2 hloc.2 hst1_22 (by simp [flags1, prev1, hflen]) hwl1
        (fun z => by simp [prev1, hml z]) hwfW1 hwfG1 hpure1 hinv1
      rcases hrec with ⟨hsz2, hwl2, hmap2, hwfW2, hwfG2, hinv2⟩
      refine ⟨?_, hwl2, hmap2, hwfW2, hwfG2, ?_⟩
      · dsimp only [lsPlusSplitInterpRun]
        have hm : (List.map LSPlusDAGStep.wireCost (s :: ss)).sum =
            s.wireCost + (ss.map LSPlusDAGStep.wireCost).sum := by simp
        calc (lsPlusSplitInterpRun S st1 ss).1.length
            ≤ st1.1.length + max 2 (maxZLiterals S.clausesA) * (ss.map LSPlusDAGStep.wireCost).sum :=
              hsz2
          _ ≤ (gs.length + max 2 (maxZLiterals S.clausesA) * s.wireCost) +
                max 2 (maxZLiterals S.clausesA) * (ss.map LSPlusDAGStep.wireCost).sum :=
              Nat.add_le_add_right hsz1 _
          _ = gs.length + max 2 (maxZLiterals S.clausesA) *
                ((s :: ss).map LSPlusDAGStep.wireCost).sum := by
              rw [hm, Nat.mul_add, Nat.add_assoc]
      · intro z i hi
        dsimp only [lsPlusSplitMRun]
        have hst_eq : lsPlusSplitInterpRun S (gs, ws, prev.map LSPlusDAGLine.ineq) (s :: ss) =
            lsPlusSplitInterpRun S (st1.1, st1.2.1, st1.2.2) ss := rfl
        rw [hst_eq, hlOut, ← List.map_singleton, ← List.map_append, ← hst1_22]
        exact hinv2 z i hi

/-- Positive-`Z` split-local `LS₊` DAG refutation extracts an explicit `WellFormed`
`MonotoneRealCircuit nZ` of size `≤ max 2 (maxZLiterals S.clausesA) * π.wireSize + 1`. -/
theorem lsPlusSplit_extracts_monotone_real_interpolant {nA nB nZ : Nat}
    (S : SplitCNF nA nB nZ) (hposA : S.zPosOnlyInA)
    (π : LSPlusDAGProof S.toCNF) (hloc : IsSplitLocalLSPlusProof S π) :
    let I := extractLSPlusSplitRealInterpolant S π
    I.WellFormed ∧
    I.size ≤ max 2 (maxZLiterals S.clausesA) * π.wireSize + 1 ∧
    SeparatesMRC I
      (fun z => ∃ x : Assignment nA, S.evalA x z = true)
      (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  have hinv := lsPlusInterp_max_step_bound S π.steps [] [] [] [] [] (fun _ => [])
    hposA π.valid hloc rfl rfl rfl (fun _ => rfl)
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun _ _ h => False.elim (Nat.not_lt_zero _ h))
  simp only [List.length_nil, Nat.zero_add] at hinv
  rcases hinv with ⟨hsz, hwl, _, hwfW, hwfG, hsound⟩
  let st := lsPlusSplitInterpRun S ([], [], []) π.steps
  let lines := lsPlusDAGRun [] π.steps
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlen_lines : lines.length = π.steps.length := by
    dsimp only [lines]; rw [lsPlusDAGRun_length, List.length_nil, Nat.zero_add]
  have hlast_lt : π.steps.length - 1 < lines.length := by omega
  have hlast_wlt : π.steps.length - 1 < st.2.1.length := by rw [hwl]; exact hlast_lt
  let lastLine := (lines.getD (π.steps.length - 1) (.zero (nA + nB + nZ))).ineq
  let lastWire := st.2.1.getD (π.steps.length - 1) (.const 0)
  have hcontr := π.last_contra
  change lastLine.isContradiction = true at hcontr
  dsimp only [QLineq.isContradiction] at hcontr
  rw [Bool.and_eq_true, List.all_eq_true] at hcontr
  have hcoeffs_zero : ∀ v : Fin (nA + nB + nZ), lastLine.coeffs v = 0 := fun v =>
    decide_eq_true_eq.mp (hcontr.1 v (List.mem_finRange v))
  have hrhs_pos : 0 < lastLine.rhs := decide_eq_true_eq.mp hcontr.2
  have hlast_wire_val : lastWire.valid st.1.length = true := hwfW _ hlast_wlt
  let slope : ℚ := if 0 < lastLine.rhs then 1 / lastLine.rhs else 0
  have hslope_eq : slope = 1 / lastLine.rhs := by dsimp only [slope]; simp [hrhs_pos]
  have hslope_nn : 0 ≤ slope := by rw [hslope_eq]; exact div_nonneg zero_le_one (le_of_lt hrhs_pos)
  let gFinal : MRCGate nZ := .unary (fun r => slope * (r + lastLine.rhs))
    (fun _ _ h => mul_le_mul_of_nonneg_left (by linarith) hslope_nn)
    lastWire
  have hgates_eq : (extractLSPlusSplitRealInterpolant S π).gates = st.1 ++ [gFinal] := rfl
  have hout_eq : (extractLSPlusSplitRealInterpolant S π).output = .gate st.1.length := rfl
  have hwf : (extractLSPlusSplitRealInterpolant S π).WellFormed := by
    refine ⟨?_, ?_⟩
    · rw [hout_eq, hgates_eq]
      dsimp only [MRCWire.valid]
      rw [List.length_append, List.length_singleton]
      exact decide_eq_true (Nat.lt_succ_self _)
    · intro i hi
      revert hi
      rw [hgates_eq]
      intro hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < st.1.length
      · rw [List.getElem_append_left hlt]; exact hwfG i hlt
      · have heq : i = st.1.length := by omega
        subst heq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
        exact hlast_wire_val
  refine ⟨hwf, ?_, ?_⟩
  · dsimp only [MonotoneRealCircuit.size]
    rw [hgates_eq, List.length_append, List.length_singleton]
    exact Nat.add_le_add_right hsz 1
  · have hqX0 : ∀ x : Assignment nA, qLineqX lastLine x = 0 := fun x =>
      qSum_zero_l fun i _ => by simp [hcoeffs_zero _]
    have hqY0 : ∀ y : Assignment nB, qLineqY lastLine y = 0 := fun y =>
      qSum_zero_l fun j _ => by simp [hcoeffs_zero _]
    have hqZ0 : ∀ z : Assignment nZ, qLineqZ lastLine z = 0 := fun z =>
      qSum_zero_l fun k _ => by simp [hcoeffs_zero _]
    have hev_final : ∀ z : Assignment nZ,
        (extractLSPlusSplitRealInterpolant S π).eval z =
          (lastWire.eval z (evalMRCGates z st.1 []) + lastLine.rhs) / lastLine.rhs := fun z => by
      dsimp only [MonotoneRealCircuit.eval]
      rw [hout_eq, hgates_eq]
      dsimp only [MRCWire.eval]
      rw [evalMRCGates_snoc_getD]
      dsimp only [gFinal, MRCGate.eval]
      rw [hslope_eq, one_div, inv_mul_eq_div]
      dsimp only [MRCWire.eval]
    refine ⟨fun z ⟨x, hx⟩ => ?_, fun z ⟨y, hy⟩ => ?_⟩
    · rw [hev_final z]
      have hA := (hsound z (π.steps.length - 1) hlast_lt).1 x hx
      change 0 ≤ qLineqX lastLine x + lastWire.eval z (evalMRCGates z st.1 []) at hA
      rw [hqX0 x, zero_add] at hA
      have hle : lastLine.rhs ≤ lastWire.eval z (evalMRCGates z st.1 []) + lastLine.rhs := by
        linarith
      exact (le_div_iff₀ hrhs_pos).mpr (by simpa [one_mul] using hle)
    · rw [hev_final z]
      have hs := hsound z (π.steps.length - 1) hlast_lt
      have hB := hs.2.1 y hy
      have hZ := hs.2.2
      change 0 ≤ qLineqY lastLine y - (lsPlusSplitMRun S z [] [] π.steps).getD
        (π.steps.length - 1) 0 at hB
      change lastWire.eval z (evalMRCGates z st.1 []) -
        (lsPlusSplitMRun S z [] [] π.steps).getD (π.steps.length - 1) 0 ≤
        qLineqZ lastLine z - lastLine.rhs at hZ
      rw [hqY0 y] at hB
      rw [hqZ0 z] at hZ
      have hle : lastWire.eval z (evalMRCGates z st.1 []) + lastLine.rhs ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hrhs_pos)

/-- Dual affine form swapping private `X`/`Y` coordinates and replacing `z_k ↦ 1 - z'_k`. -/
def flipDualAffineForm {nA nB nZ : Nat} (f : AffineForm (nA + nB + nZ)) :
    AffineForm (nB + nA + nZ) where
  const := f.const + SheraliAdamsCore.ratSum (List.finRange nZ)
    (fun k => f.coeff (splitVarZ nA nB nZ k))
  coeff := fun w =>
    let w' := flipDualVar w
    if isVarZ nA nB nZ w' then -(f.coeff w') else f.coeff w'

private def flipOrigAssign {nA nB nZ : Nat} (a : Assignment (nB + nA + nZ)) :
    Assignment (nA + nB + nZ) := fun u =>
  let w := flipDualVar (nA := nA) (nB := nB) (nZ := nZ) u
  if isVarZ nA nB nZ u then !(a w) else a w

private theorem flipDualVar_invol_l {nA nB nZ : Nat} (w : Fin (nA + nB + nZ)) :
    flipDualVar (nA := nB) (nB := nA) (nZ := nZ) (flipDualVar w) = w := by
  apply Fin.ext
  dsimp only [flipDualVar]
  by_cases h1 : w.val < nA
  · simp only [h1, ↓reduceDIte]
    have hn1 : ¬ (nB + w.val < nB) := by omega
    have hn2 : nB + w.val < nB + nA := by omega
    simp only [hn1, ↓reduceDIte, hn2]; omega
  · by_cases h2 : w.val < nA + nB
    · simp only [h1, ↓reduceDIte, h2]
      have hy : w.val - nA < nB := by omega
      simp only [hy, ↓reduceDIte]; omega
    · simp only [h1, ↓reduceDIte, h2]
      have hn1 : ¬ (w.val < nB) := by omega
      have hn2 : ¬ (w.val < nB + nA) := by omega
      simp only [hn1, ↓reduceDIte, hn2]

private theorem isVarZ_flipDualVar_l {nA nB nZ : Nat} (w : Fin (nB + nA + nZ)) :
    isVarZ nA nB nZ (flipDualVar w) = isVarZ nB nA nZ w := by
  dsimp only [isVarZ, flipDualVar]
  by_cases h1 : w.val < nB
  · have hn : ¬ (nA + w.val ≥ nA + nB) := by omega
    have hm : ¬ (w.val ≥ nB + nA) := by omega
    simp [h1, hn, hm]
  · by_cases h2 : w.val < nB + nA
    · have hn : ¬ (w.val - nB ≥ nA + nB) := by omega
      have hm : ¬ (w.val ≥ nB + nA) := by omega
      simp [h1, h2, hn, hm]
    · have ha : nA + nB ≤ w.val := by omega
      have hb : nB + nA ≤ w.val := by omega
      simp [h1, h2, ha, hb]

private theorem isVarX_flipDualVar_iff {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) :
    isVarY nB nA nZ (flipDualVar v) = isVarX nA nB nZ v := by
  dsimp only [isVarY, isVarX, flipDualVar]
  by_cases h1 : v.val < nA
  · have hb1 : nB ≤ nB + v.val := Nat.le_add_right _ _
    have hb2 : nB + v.val < nB + nA := by omega
    simp [h1, hb1, hb2]
  · by_cases h2 : v.val < nA + nB
    · have hlt : ¬ (nB ≤ v.val - nA) := by omega
      simp [h1, h2, hlt]
    · have hge : ¬ (v.val < nB + nA) := by omega
      simp [h1, h2, hge]

private theorem isVarY_flipDualVar_iff {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) :
    isVarX nB nA nZ (flipDualVar v) = isVarY nA nB nZ v := by
  dsimp only [isVarX, isVarY, flipDualVar]
  by_cases h1 : v.val < nA
  · have hnb : ¬ (nB + v.val < nB) := by omega
    have hna : ¬ (nA ≤ v.val) := by omega
    simp [h1, hnb, hna]
  · by_cases h2 : v.val < nA + nB
    · have ha : nA ≤ v.val := by omega
      have hb : v.val - nA < nB := by omega
      simp [h1, h2, ha, hb]
    · have ha : ¬ (v.val < nA + nB) := h2
      have hnb : ¬ (v.val < nB) := by omega
      simp [h1, h2, hnb]

private theorem isVarZ_flipDualVar_orig {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) :
    isVarZ nB nA nZ (flipDualVar v) = isVarZ nA nB nZ v := by
  have h := isVarZ_flipDualVar_l (nA := nA) (nB := nB) (nZ := nZ) (flipDualVar v)
  rw [flipDualVar_invol_l] at h
  exact h.symm

private theorem flipDualVar_splitVarZ_l {nA nB nZ : Nat} (k : Fin nZ) :
    flipDualVar (splitVarZ nB nA nZ k) = splitVarZ nA nB nZ k := by
  apply Fin.ext
  dsimp only [flipDualVar, splitVarZ]
  have h1 : ¬ (nB + nA + k.val < nB) := by omega
  have h2 : ¬ (nB + nA + k.val < nB + nA) := by omega
  simp only [h1, ↓reduceDIte, h2]; omega

private theorem qSum_finRange_flipDualVar_eq {nA nB nZ : Nat}
    (g : Fin (nA + nB + nZ) → ℚ) :
    qSum (List.finRange (nB + nA + nZ)) (fun w => g (flipDualVar w)) =
      qSum (List.finRange (nA + nB + nZ)) g := by
  have heq : ∀ u : Fin (nA + nB + nZ),
      qSum (List.finRange (nB + nA + nZ))
        (fun w => if flipDualVar w = u then g u else 0) = g u := fun u => by
    let w₀ : Fin (nB + nA + nZ) := flipDualVar u
    have hw₀ : flipDualVar w₀ = u := flipDualVar_invol_l u
    have hc : qSum (List.finRange (nB + nA + nZ))
        (fun w => if flipDualVar w = u then g u else 0) =
        qSum (List.finRange (nB + nA + nZ))
          (fun w => if w = w₀ then g u else 0) :=
      qSum_congr_l fun w _ => by
        by_cases hw : w = w₀
        · subst hw; simp [hw₀]
        · have hne : flipDualVar w ≠ u := fun h => by
            apply hw
            calc w = flipDualVar (flipDualVar w) := (flipDualVar_invol_l w).symm
              _ = flipDualVar u := by rw [h]
          simp [hw, hne]
    rw [hc]
    exact qSum_ite_eq_nodup_l w₀ (g u) (List.nodup_finRange _) (List.mem_finRange w₀)
  calc qSum (List.finRange (nB + nA + nZ)) (fun w => g (flipDualVar w))
      = qSum (List.finRange (nB + nA + nZ)) (fun w =>
          qSum (List.finRange (nA + nB + nZ))
            (fun u => if flipDualVar w = u then g u else 0)) := by
        refine qSum_congr_l fun w _ => ?_
        have hs : qSum (List.finRange (nA + nB + nZ))
            (fun u => if u = flipDualVar w then g u else 0) = g (flipDualVar w) := by
          have hc' : qSum (List.finRange (nA + nB + nZ))
              (fun u => if u = flipDualVar w then g u else 0) =
              qSum (List.finRange (nA + nB + nZ))
                (fun u => if u = flipDualVar w then g (flipDualVar w) else 0) :=
            qSum_congr_l fun u _ => by by_cases hu : u = flipDualVar w <;> simp [hu]
          rw [hc']
          exact qSum_ite_eq_nodup_l (flipDualVar w) (g (flipDualVar w))
            (List.nodup_finRange _) (List.mem_finRange _)
        rw [← hs]
        exact qSum_congr_l fun u _ => by simp only [eq_comm]
    _ = qSum (List.finRange (nA + nB + nZ)) (fun u =>
          qSum (List.finRange (nB + nA + nZ))
            (fun w => if flipDualVar w = u then g u else 0)) := qSum_swap_l _ _ _
    _ = qSum (List.finRange (nA + nB + nZ)) g := qSum_congr_l fun u _ => heq u

private theorem qSum_splitVarZ_extract_l {nA nB nZ : Nat}
    (c : Fin (nA + nB + nZ) → ℚ) :
    qSum (List.finRange nZ) (fun k => c (splitVarZ nA nB nZ k)) =
      qSum (List.finRange (nA + nB + nZ)) (fun u => if isVarZ nA nB nZ u then c u else 0) := by
  let g := fun u : Fin (nA + nB + nZ) => if isVarZ nA nB nZ u then c u else 0
  have hsplit : qSum (List.finRange (nA + nB + nZ)) g =
      qSum (List.finRange nA) (fun i => g (splitVarX nA nB nZ i)) +
      qSum (List.finRange nB) (fun j => g (splitVarY nA nB nZ j)) +
      qSum (List.finRange nZ) (fun k => g (splitVarZ nA nB nZ k)) := by
    rw [qSum_finRange_split_l, qSum_finRange_split_l]; rfl
  have hx0 : qSum (List.finRange nA) (fun i => g (splitVarX nA nB nZ i)) = 0 :=
    qSum_zero_l fun i _ => by
      dsimp only [g, isVarZ, splitVarX]
      have hi := i.isLt
      have hnot : ¬ (nA + nB ≤ i.val) := by omega
      simp [hnot]
  have hy0 : qSum (List.finRange nB) (fun j => g (splitVarY nA nB nZ j)) = 0 :=
    qSum_zero_l fun j _ => by
      dsimp only [g, isVarZ, splitVarY]
      have hj := j.isLt
      have hnot : ¬ (nA + nB ≤ nA + j.val) := by omega
      simp [hnot]
  have hzk : qSum (List.finRange nZ) (fun k => g (splitVarZ nA nB nZ k)) =
      qSum (List.finRange nZ) (fun k => c (splitVarZ nA nB nZ k)) :=
    qSum_congr_l fun k _ => by
      dsimp only [g, isVarZ, splitVarZ]
      have hle : nA + nB ≤ nA + nB + k.val := Nat.le_add_right _ _
      simp [hle]
  rw [hsplit, hx0, hy0, hzk]; ring

private theorem flipDualQLineq_evalQ_eq {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (a : Assignment (nB + nA + nZ)) :
    (flipDualQLineq l).toQMLPoly.evalQ a = l.toQMLPoly.evalQ (flipOrigAssign a) := by
  rw [QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.evalBool, QLineq.evalBool]
  dsimp only [flipDualQLineq]
  have h1 : qSum (List.finRange (nB + nA + nZ)) (fun w =>
      if a w then
        if isVarZ nA nB nZ (flipDualVar w) then -(l.coeffs (flipDualVar w))
        else l.coeffs (flipDualVar w)
      else 0) =
      qSum (List.finRange (nA + nB + nZ)) (fun u =>
        if a (flipDualVar u) then
          if isVarZ nA nB nZ u then -(l.coeffs u) else l.coeffs u
        else 0) := by
    have hswap := qSum_finRange_flipDualVar_eq (fun u =>
      if a (flipDualVar u) then
        if isVarZ nA nB nZ u then -(l.coeffs u) else l.coeffs u
      else 0)
    rw [← hswap]
    refine qSum_congr_l fun w _ => ?_
    rw [flipDualVar_invol_l]
  have h2 := qSum_splitVarZ_extract_l l.coeffs
  rw [h1, h2]
  have hsum : qSum (List.finRange (nA + nB + nZ)) (fun u =>
      if a (flipDualVar u) then
        if isVarZ nA nB nZ u then -(l.coeffs u) else l.coeffs u
      else 0) +
      qSum (List.finRange (nA + nB + nZ)) (fun u =>
        if isVarZ nA nB nZ u then l.coeffs u else 0) =
      qSum (List.finRange (nA + nB + nZ)) (fun u =>
        if flipOrigAssign a u then l.coeffs u else 0) := by
    rw [← qSum_add_l]
    refine qSum_congr_l fun u _ => ?_
    by_cases hz : isVarZ nA nB nZ u = true <;> by_cases ha : a (flipDualVar u) = true <;>
      simp [flipOrigAssign, hz, ha]
  linarith

private theorem flipDualAffineForm_evalQ_eq {nA nB nZ : Nat} (f : AffineForm (nA + nB + nZ))
    (a : Assignment (nB + nA + nZ)) :
    (flipDualAffineForm f).evalQ a = f.evalQ (flipOrigAssign a) := by
  dsimp only [AffineForm.evalQ, flipDualAffineForm]
  rw [ratSum_eq_qSum_l, ratSum_eq_qSum_l, ratSum_eq_qSum_l]
  have hswap := qSum_finRange_flipDualVar_eq (fun u =>
    if a (flipDualVar u) then
      if isVarZ nA nB nZ u then -(f.coeff u) else f.coeff u
    else 0)
  have h1 : qSum (List.finRange (nB + nA + nZ)) (fun w =>
      if a w then
        if isVarZ nA nB nZ (flipDualVar w) then -(f.coeff (flipDualVar w))
        else f.coeff (flipDualVar w)
      else 0) =
      qSum (List.finRange (nA + nB + nZ)) (fun u =>
        if a (flipDualVar u) then
          if isVarZ nA nB nZ u then -(f.coeff u) else f.coeff u
        else 0) := by
    rw [← hswap]
    refine qSum_congr_l fun w _ => ?_
    rw [flipDualVar_invol_l]
  have h2 := qSum_splitVarZ_extract_l f.coeff
  rw [h1, h2]
  have hsum : qSum (List.finRange (nA + nB + nZ)) (fun u =>
      if a (flipDualVar u) then
        if isVarZ nA nB nZ u then -(f.coeff u) else f.coeff u
      else 0) +
      qSum (List.finRange (nA + nB + nZ)) (fun u =>
        if isVarZ nA nB nZ u then f.coeff u else 0) =
      qSum (List.finRange (nA + nB + nZ)) (fun u =>
        if flipOrigAssign a u then f.coeff u else 0) := by
    rw [← qSum_add_l]
    refine qSum_congr_l fun u _ => ?_
    by_cases hz : isVarZ nA nB nZ u = true <;> by_cases ha : a (flipDualVar u) = true <;>
      simp [flipOrigAssign, hz, ha]
  linarith

/-- Dualize an `LSPlusDAGStep` under `flipDualSplitCNF` (swapping `X ↔ Y` and `z_k ↦ 1 - z'_k`). -/
def flipDualLSPlusDAGStep {nA nB nZ : Nat} :
    LSPlusDAGStep (nA + nB + nZ) → LSPlusDAGStep (nB + nA + nZ)
  | .axiomClause c => .axiomClause (flipDualClause c)
  | .axiomNonneg v =>
      if isVarZ nA nB nZ v then .axiomUpper (flipDualVar v) else .axiomNonneg (flipDualVar v)
  | .axiomUpper v =>
      if isVarZ nA nB nZ v then .axiomNonneg (flipDualVar v) else .axiomUpper (flipDualVar v)
  | .axiomOne => .axiomOne
  | .combine lin lp ln sq target =>
      .combine lin
        (lp.map fun t => (t.1, flipDualVar t.2.1, t.2.2))
        (ln.map fun t => (t.1, flipDualVar t.2.1, t.2.2))
        (sq.map fun t => (t.1, flipDualAffineForm t.2))
        (flipDualQLineq target)

private theorem flipDualLSPlusDAGStep_evalQ_axiom {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) :
    (flipDualQLineq (QLineq.varNonneg v) =
      if isVarZ nA nB nZ v then QLineq.varUpper (flipDualVar v)
      else QLineq.varNonneg (flipDualVar v)) ∧
    (flipDualQLineq (QLineq.varUpper v) =
      if isVarZ nA nB nZ v then QLineq.varNonneg (flipDualVar v)
      else QLineq.varUpper (flipDualVar v)) ∧
    (flipDualQLineq (QLineq.one (nA + nB + nZ)) = QLineq.one (nB + nA + nZ)) := by
  have hext : ∀ {l₁ l₂ : QLineq (nB + nA + nZ)},
      (∀ w, l₁.coeffs w = l₂.coeffs w) → l₁.rhs = l₂.rhs → l₁ = l₂ := by
    intro l₁ l₂ hc hr; cases l₁; cases l₂; congr 1; funext w; exact hc w
  have hz_sum : ∀ (val : ℚ),
      qSum (List.finRange nZ) (fun k => if splitVarZ nA nB nZ k = v then val else 0) =
        if isVarZ nA nB nZ v then val else 0 := by
    intro val
    by_cases hZ : isVarZ nA nB nZ v = true
    · simp only [hZ, ↓reduceIte]
      have hge : nA + nB ≤ v.val := by dsimp only [isVarZ] at hZ; exact decide_eq_true_eq.mp hZ
      let k₀ : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
      have hk₀ : splitVarZ nA nB nZ k₀ = v := by
        apply Fin.ext; dsimp only [splitVarZ, k₀]; omega
      have heq : qSum (List.finRange nZ) (fun k => if splitVarZ nA nB nZ k = v then val else 0) =
          qSum (List.finRange nZ) (fun k => if k = k₀ then val else 0) :=
        qSum_congr_l fun k _ => by
          by_cases hk : k = k₀
          · subst hk; simp [hk₀]
          · have hne : splitVarZ nA nB nZ k ≠ v := fun h => by
              apply hk; apply Fin.ext
              have := congrArg Fin.val h; dsimp only [splitVarZ] at this; dsimp only [k₀]; omega
            simp [hk, hne]
      rw [heq]
      exact qSum_ite_eq_nodup_l k₀ val (List.nodup_finRange _) (List.mem_finRange k₀)
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
      have hlt : v.val < nA + nB := by
        dsimp only [isVarZ] at hZ; rw [Bool.not_eq_true] at hZ; exact Nat.lt_of_not_le (of_decide_eq_false hZ)
      exact qSum_zero_l fun k _ => by
        have hne : splitVarZ nA nB nZ k ≠ v := fun h => by
          have := congrArg Fin.val h; dsimp only [splitVarZ] at this; omega
        simp [hne]
  refine ⟨?_, ?_, ?_⟩
  · split_ifs with hZ
    · refine hext (fun w => ?_) ?_
      · dsimp only [flipDualQLineq, QLineq.varNonneg, QLineq.varUpper]
        by_cases hw : w = flipDualVar v
        · subst hw; rw [flipDualVar_invol_l, hZ]; simp
        · have hne : flipDualVar w ≠ v := fun h => by
            apply hw
            calc w = flipDualVar (flipDualVar w) := (flipDualVar_invol_l w).symm
              _ = flipDualVar v := by rw [h]
          simp [hw, hne]
      · dsimp only [flipDualQLineq, QLineq.varNonneg, QLineq.varUpper]
        rw [hz_sum 1, hZ]; norm_num
    · have hzf : isVarZ nA nB nZ v = false := Bool.eq_false_iff.mpr hZ
      refine hext (fun w => ?_) ?_
      · dsimp only [flipDualQLineq, QLineq.varNonneg]
        by_cases hw : w = flipDualVar v
        · subst hw; rw [flipDualVar_invol_l, hzf]; simp
        · have hne : flipDualVar w ≠ v := fun h => by
            apply hw
            calc w = flipDualVar (flipDualVar w) := (flipDualVar_invol_l w).symm
              _ = flipDualVar v := by rw [h]
          simp [hw, hne]
      · dsimp only [flipDualQLineq, QLineq.varNonneg]
        rw [hz_sum 1, hzf]; norm_num
  · split_ifs with hZ
    · refine hext (fun w => ?_) ?_
      · dsimp only [flipDualQLineq, QLineq.varUpper, QLineq.varNonneg]
        by_cases hw : w = flipDualVar v
        · subst hw; rw [flipDualVar_invol_l, hZ]; simp
        · have hne : flipDualVar w ≠ v := fun h => by
            apply hw
            calc w = flipDualVar (flipDualVar w) := (flipDualVar_invol_l w).symm
              _ = flipDualVar v := by rw [h]
          simp [hw, hne]
      · dsimp only [flipDualQLineq, QLineq.varUpper, QLineq.varNonneg]
        rw [hz_sum (-1), hZ]; norm_num
    · have hzf : isVarZ nA nB nZ v = false := Bool.eq_false_iff.mpr hZ
      refine hext (fun w => ?_) ?_
      · dsimp only [flipDualQLineq, QLineq.varUpper]
        by_cases hw : w = flipDualVar v
        · subst hw; rw [flipDualVar_invol_l, hzf]; simp
        · have hne : flipDualVar w ≠ v := fun h => by
            apply hw
            calc w = flipDualVar (flipDualVar w) := (flipDualVar_invol_l w).symm
              _ = flipDualVar v := by rw [h]
          simp [hw, hne]
      · dsimp only [flipDualQLineq, QLineq.varUpper]
        rw [hz_sum (-1), hzf]; norm_num
  · refine hext (fun w => ?_) ?_
    · dsimp only [flipDualQLineq, QLineq.one]; split_ifs <;> rfl
    · dsimp only [flipDualQLineq, QLineq.one]
      have hz0 : qSum (List.finRange nZ) (fun _ => (0 : ℚ)) = 0 := qSum_zero_l fun _ _ => rfl
      rw [hz0]; norm_num

private theorem flipDualQLineq_one_eq_l (nA nB nZ : Nat) :
    flipDualQLineq (QLineq.one (nA + nB + nZ)) = QLineq.one (nB + nA + nZ) := by
  cases h : QLineq.one (nA + nB + nZ)
  have hext : ∀ {l₁ l₂ : QLineq (nB + nA + nZ)},
      (∀ w, l₁.coeffs w = l₂.coeffs w) → l₁.rhs = l₂.rhs → l₁ = l₂ := by
    intro l₁ l₂ hc hr; cases l₁; cases l₂; congr 1; funext w; exact hc w
  rw [← h]
  refine hext (fun w => ?_) ?_
  · dsimp only [flipDualQLineq, QLineq.one]; split_ifs <;> rfl
  · dsimp only [flipDualQLineq, QLineq.one]
    have hz0 : qSum (List.finRange nZ) (fun _ => (0 : ℚ)) = 0 := qSum_zero_l fun _ _ => rfl
    rw [hz0]; norm_num

private theorem flipDualQLineq_ofClause_eq_l {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) :
    flipDualQLineq (QLineq.ofClause c) = QLineq.ofClause (flipDualClause c) := by
  apply QLineq.beq_iff.mp
  rw [QLineq.beq_iff]
  have heq : ∀ a : Assignment (nB + nA + nZ),
      (flipDualQLineq (QLineq.ofClause c)).toQMLPoly.evalQ a =
        (QLineq.ofClause (flipDualClause c)).toQMLPoly.evalQ a := fun a => by
    rw [flipDualQLineq_evalQ_eq]
    rw [QMLPoly.evalQ_eq_of_equiv (QLineq.ofClause_toQMLPoly_equiv c) _,
      QMLPoly.evalQ_eq_of_equiv (QLineq.ofClause_toQMLPoly_equiv (flipDualClause c)) _,
      QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly,
      clausePoly_eval_eq, clausePoly_eval_eq]
    congr 2
    dsimp only [flipDualClause]
    rw [intSum_map_list]
    refine intSum_congr_l fun l _ => ?_
    dsimp only [flipDualLit]
    by_cases hzv : isVarZ nA nB nZ l.var = true
    · simp only [Lit.eval, flipOrigAssign, hzv, ↓reduceIte]
      cases a (flipDualVar l.var) <;> cases l.sign <;> rfl
    · simp only [Lit.eval, flipOrigAssign, hzv, Bool.false_eq_true, ↓reduceIte]
  have hext : ∀ {l₁ l₂ : QLineq (nB + nA + nZ)},
      (∀ a, l₁.toQMLPoly.evalQ a = l₂.toQMLPoly.evalQ a) → l₁ = l₂ := by
    intro l₁ l₂ ha
    have hc : ∀ w, l₁.coeffs w = l₂.coeffs w := fun w => by
      have h0 := ha (fun _ => false)
      have hw := ha (fun u => decide (u = w))
      rw [QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.evalBool, QLineq.evalBool] at h0 hw
      have h0z : qSum (List.finRange (nB + nA + nZ)) (fun _ => (0 : ℚ)) = 0 :=
        qSum_zero_l fun _ _ => rfl
      simp only [Bool.false_eq_true, ↓reduceIte, h0z, zero_sub] at h0
      have hw1 : qSum (List.finRange (nB + nA + nZ))
          (fun v => if decide (v = w) = true then l₁.coeffs v else 0) = l₁.coeffs w := by
        have := qSum_congr_l (xs := List.finRange (nB + nA + nZ))
          (f := fun v => if decide (v = w) = true then l₁.coeffs v else 0)
          (g := fun v => if v = w then l₁.coeffs w else 0)
          (fun v _ => by by_cases hv : v = w <;> simp [hv])
        rw [this]
        exact qSum_ite_eq_nodup_l w (l₁.coeffs w) (List.nodup_finRange _) (List.mem_finRange w)
      have hw2 : qSum (List.finRange (nB + nA + nZ))
          (fun v => if decide (v = w) = true then l₂.coeffs v else 0) = l₂.coeffs w := by
        have := qSum_congr_l (xs := List.finRange (nB + nA + nZ))
          (f := fun v => if decide (v = w) = true then l₂.coeffs v else 0)
          (g := fun v => if v = w then l₂.coeffs w else 0)
          (fun v _ => by by_cases hv : v = w <;> simp [hv])
        rw [this]
        exact qSum_ite_eq_nodup_l w (l₂.coeffs w) (List.nodup_finRange _) (List.mem_finRange w)
      rw [hw1, hw2] at hw
      linarith
    have hr : l₁.rhs = l₂.rhs := by
      have h0 := ha (fun _ => false)
      rw [QLineq.toQMLPoly_evalQ, QLineq.toQMLPoly_evalQ, QLineq.evalBool, QLineq.evalBool] at h0
      have h0z : qSum (List.finRange (nB + nA + nZ)) (fun _ => (0 : ℚ)) = 0 :=
        qSum_zero_l fun _ _ => rfl
      simp only [Bool.false_eq_true, ↓reduceIte, h0z, zero_sub] at h0
      linarith
    cases l₁; cases l₂; congr 1; funext w; exact hc w
  exact hext heq
where
  intSum_map_list {α β : Type} (xs : List α) (f : α → β) (g : β → Int) :
      intSum (xs.map f) g = intSum xs (fun x => g (f x)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, intSum_cons, ih]

private theorem lsPlusDual_sim {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    ∀ (steps : List (LSPlusDAGStep (nA + nB + nZ)))
      (prev : List (LSPlusDAGLine (nA + nB + nZ)))
      (prev' : List (LSPlusDAGLine (nB + nA + nZ)))
      (flags : List (Bool × Bool)) (flags' : List (Bool × Bool)),
      lsPlusDAGStepsValid S.toCNF prev steps = true →
      IsSplitLocalLSPlusSteps S flags steps →
      prev'.length = prev.length →
      flags.length = prev.length →
      flags'.length = prev.length →
      (∀ i < prev.length,
        (prev'.getD i (.zero _)).ineq = flipDualQLineq (prev.getD i (.zero _)).ineq ∧
        flags'.getD i (false, false) = ((flags.getD i (false, false)).2,
          (flags.getD i (false, false)).1)) →
      let steps' := steps.map flipDualLSPlusDAGStep
      lsPlusDAGStepsValid (flipDualSplitCNF S).toCNF prev' steps' = true ∧
      IsSplitLocalLSPlusSteps (flipDualSplitCNF S) flags' steps' ∧
      ∀ i < prev.length + steps.length,
        ((lsPlusDAGRun prev' steps').getD i (.zero _)).ineq =
          flipDualQLineq ((lsPlusDAGRun prev steps).getD i (.zero _)).ineq := by
  intro steps
  induction steps with
  | nil =>
      intro prev prev' flags flags' _ _ hplen _ _ hinv
      refine ⟨rfl, trivial, fun i hi => (hinv i (by simpa using hi)).1⟩
  | cons s ss ih =>
      intro prev prev' flags flags' hval hloc hplen hflen hflen' hinv
      dsimp only [lsPlusDAGStepsValid] at hval; rw [Bool.and_eq_true] at hval
      dsimp only [IsSplitLocalLSPlusSteps] at hloc
      let s' := flipDualLSPlusDAGStep s
      have hs_v' : s'.isValid (flipDualSplitCNF S).toCNF prev' = true := by
        have hsv := hval.1
        cases s with
        | axiomClause c =>
            dsimp only [LSPlusDAGStep.isValid, s', flipDualLSPlusDAGStep] at hsv ⊢
            rw [decide_eq_true_eq] at hsv ⊢
            rw [SplitCNF.toCNF, List.mem_append] at hsv ⊢
            rcases hsv with hcA | hcB
            · right; dsimp only [flipDualSplitCNF]; exact List.mem_map.mpr ⟨c, hcA, rfl⟩
            · left; dsimp only [flipDualSplitCNF]; exact List.mem_map.mpr ⟨c, hcB, rfl⟩
        | axiomNonneg v =>
            dsimp only [s', flipDualLSPlusDAGStep]; split_ifs <;> rfl
        | axiomUpper v =>
            dsimp only [s', flipDualLSPlusDAGStep]; split_ifs <;> rfl
        | axiomOne => rfl
        | combine lin lp ln sq target =>
            dsimp only [LSPlusDAGStep.isValid, s', flipDualLSPlusDAGStep] at hsv ⊢
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_map,
              forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hplen] at hsv ⊢
            refine ⟨⟨⟨⟨hsv.1.1.1.1, fun t ht => hsv.1.1.1.2 t ht⟩,
              fun t ht => hsv.1.1.2 t ht⟩, fun t ht => hsv.1.2 t ht⟩, ?_⟩
            have heqv := QMLPoly.evalQ_eq_of_equiv ((QMLPoly.equivBool_eq_true_iff _ _).mp hsv.2)
            rw [QMLPoly.equivBool_eq_true_iff]
            refine qmlPoly_equiv_of_forall_eval fun a => ?_
            dsimp only [LSPlusDAGStep.combinePoly]
            rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
              linTermsPoly_evalQ, liftTermsPoly_evalQ, liftTermsPoly_evalQ, sqTermsPoly_evalQ,
              flipDualQLineq_evalQ_eq, ← heqv (flipOrigAssign a)]
            dsimp only [LSPlusDAGStep.combinePoly]
            rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
              linTermsPoly_evalQ, liftTermsPoly_evalQ, liftTermsPoly_evalQ, sqTermsPoly_evalQ]
            have eLin : qSum lin (fun t => t.1 * ((prev'.map LSPlusDAGLine.ineq).getD t.2
                  (.zero _)).toQMLPoly.evalQ a) =
                qSum lin (fun t => t.1 * ((prev.map LSPlusDAGLine.ineq).getD t.2
                  (.zero _)).toQMLPoly.evalQ (flipOrigAssign a)) := by
              refine qSum_congr_l fun t ht => ?_
              rw [getD_map_ineq_l, getD_map_ineq_l,
                (hinv t.2 (hsv.1.1.1.1 t ht).2).1, flipDualQLineq_evalQ_eq]
            have eLp : qSum (lp.map fun t => (t.1, flipDualVar t.2.1, t.2.2))
                (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, true⟩).evalQ a *
                  ((prev'.map LSPlusDAGLine.ineq).getD t.2.2 (.zero _)).toQMLPoly.evalQ a)) =
                qSum lp (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, true⟩).evalQ (flipOrigAssign a) *
                  ((prev.map LSPlusDAGLine.ineq).getD t.2.2 (.zero _)).toQMLPoly.evalQ
                    (flipOrigAssign a))) := by
              rw [qSum_map_list_l]
              refine qSum_congr_l fun t ht => ?_
              have hlit : (QMLPoly.ofLit ⟨flipDualVar t.2.1, true⟩).evalQ a =
                  (QMLPoly.ofLit ⟨t.2.1, true⟩).evalQ (flipOrigAssign a) := by
                rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly,
                  litPoly_eval, litPoly_eval]
                have hnz : isVarZ nA nB nZ t.2.1 = false := by
                  rcases hloc.1.1 t ht with ⟨hx, _⟩ | ⟨hy, _⟩
                  · dsimp only [isVarX, isVarZ] at hx ⊢
                    have hlt := decide_eq_true_eq.mp hx
                    have hnot : ¬ (nA + nB ≤ t.2.1.val) := by omega
                    simp [hnot]
                  · dsimp only [isVarY, isVarZ] at hy ⊢
                    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hy
                    simp [Nat.not_le.mpr hy.2]
                dsimp only [Lit.eval, flipOrigAssign]
                simp [hnz]
              rw [hlit, getD_map_ineq_l, getD_map_ineq_l,
                (hinv t.2.2 (hsv.1.1.1.2 t ht).2).1, flipDualQLineq_evalQ_eq]
            have eLn : qSum (ln.map fun t => (t.1, flipDualVar t.2.1, t.2.2))
                (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, false⟩).evalQ a *
                  ((prev'.map LSPlusDAGLine.ineq).getD t.2.2 (.zero _)).toQMLPoly.evalQ a)) =
                qSum ln (fun t => t.1 * ((QMLPoly.ofLit ⟨t.2.1, false⟩).evalQ (flipOrigAssign a) *
                  ((prev.map LSPlusDAGLine.ineq).getD t.2.2 (.zero _)).toQMLPoly.evalQ
                    (flipOrigAssign a))) := by
              rw [qSum_map_list_l]
              refine qSum_congr_l fun t ht => ?_
              have hlit : (QMLPoly.ofLit ⟨flipDualVar t.2.1, false⟩).evalQ a =
                  (QMLPoly.ofLit ⟨t.2.1, false⟩).evalQ (flipOrigAssign a) := by
                rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly,
                  litPoly_eval, litPoly_eval]
                have hnz : isVarZ nA nB nZ t.2.1 = false := by
                  rcases hloc.1.2.1 t ht with ⟨hx, _⟩ | ⟨hy, _⟩
                  · dsimp only [isVarX, isVarZ] at hx ⊢
                    have hlt := decide_eq_true_eq.mp hx
                    have hnot : ¬ (nA + nB ≤ t.2.1.val) := by omega
                    simp [hnot]
                  · dsimp only [isVarY, isVarZ] at hy ⊢
                    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hy
                    simp [Nat.not_le.mpr hy.2]
                dsimp only [Lit.eval, flipOrigAssign]
                simp [hnz]
              rw [hlit, getD_map_ineq_l, getD_map_ineq_l,
                (hinv t.2.2 (hsv.1.1.2 t ht).2).1, flipDualQLineq_evalQ_eq]
            have eSq : qSum (sq.map fun t => (t.1, flipDualAffineForm t.2))
                (fun t => t.1 * (t.2.evalQ a * t.2.evalQ a)) =
                qSum sq (fun t => t.1 * (t.2.evalQ (flipOrigAssign a) *
                  t.2.evalQ (flipOrigAssign a))) := by
              rw [qSum_map_list_l]
              refine qSum_congr_l fun t _ => ?_
              rw [flipDualAffineForm_evalQ_eq]
            rw [eLin, eLp, eLn, eSq]
      have hs_loc' : IsSplitLocalLSPlusStep flags' s' := by
        cases s with
        | axiomClause _ => trivial
        | axiomNonneg _ => dsimp only [s', flipDualLSPlusDAGStep]; split_ifs <;> trivial
        | axiomUpper _ => dsimp only [s', flipDualLSPlusDAGStep]; split_ifs <;> trivial
        | axiomOne => trivial
        | combine lin lp ln sq target =>
            dsimp only [IsSplitLocalLSPlusStep, s', flipDualLSPlusDAGStep] at hloc ⊢
            refine ⟨?_, ?_, ?_⟩
            · intro t ht
              obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
              rcases hloc.1.1 t₀ ht₀ with ⟨hx, hpx⟩ | ⟨hy, hpy⟩
              · right
                refine ⟨by rw [isVarX_flipDualVar_iff, hx], ?_⟩
                by_cases hlt : t₀.2.2 < prev.length
                · rw [(hinv t₀.2.2 hlt).2, hpx]
                · have hge : flags'.length ≤ t₀.2.2 := by omega
                  have hge0 : flags.length ≤ t₀.2.2 := by omega
                  simp [List.getD, List.getElem?_eq_none hge0] at hpx
              · left
                refine ⟨by rw [isVarY_flipDualVar_iff, hy], ?_⟩
                by_cases hlt : t₀.2.2 < prev.length
                · rw [(hinv t₀.2.2 hlt).2, hpy]
                · have hge0 : flags.length ≤ t₀.2.2 := by omega
                  simp [List.getD, List.getElem?_eq_none hge0] at hpy
            · intro t ht
              obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
              rcases hloc.1.2.1 t₀ ht₀ with ⟨hx, hpx⟩ | ⟨hy, hpy⟩
              · right
                refine ⟨by rw [isVarX_flipDualVar_iff, hx], ?_⟩
                by_cases hlt : t₀.2.2 < prev.length
                · rw [(hinv t₀.2.2 hlt).2, hpx]
                · have hge0 : flags.length ≤ t₀.2.2 := by omega
                  simp [List.getD, List.getElem?_eq_none hge0] at hpx
              · left
                refine ⟨by rw [isVarY_flipDualVar_iff, hy], ?_⟩
                by_cases hlt : t₀.2.2 < prev.length
                · rw [(hinv t₀.2.2 hlt).2, hpy]
                · have hge0 : flags.length ≤ t₀.2.2 := by omega
                  simp [List.getD, List.getElem?_eq_none hge0] at hpy
            · intro t ht
              obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
              rcases hloc.1.2.2 t₀ ht₀ with hx | hy
              · right
                intro w hw
                dsimp only [flipDualAffineForm]
                have hfx : isVarX nA nB nZ (flipDualVar w) = false := by
                  have := isVarX_flipDualVar_iff (flipDualVar w)
                  rw [flipDualVar_invol_l] at this
                  rw [← this]; exact hw
                have hzero := hx (flipDualVar w) hfx
                split_ifs <;> simp [hzero]
              · left
                intro w hw
                dsimp only [flipDualAffineForm]
                have hfy : isVarY nA nB nZ (flipDualVar w) = false := by
                  have := isVarY_flipDualVar_iff (flipDualVar w)
                  rw [flipDualVar_invol_l] at this
                  rw [← this]; exact hw
                have hzero := hy (flipDualVar w) hfy
                split_ifs <;> simp [hzero]
      have hs_ineq : (s'.evalLine prev').ineq = flipDualQLineq (s.evalLine prev).ineq := by
        cases s with
        | axiomClause c => exact (flipDualQLineq_ofClause_eq_l c).symm
        | axiomNonneg v =>
            dsimp only [s', flipDualLSPlusDAGStep, LSPlusDAGStep.evalLine]
            have ha := (flipDualLSPlusDAGStep_evalQ_axiom v).1
            rw [ha]; split_ifs <;> rfl
        | axiomUpper v =>
            dsimp only [s', flipDualLSPlusDAGStep, LSPlusDAGStep.evalLine]
            have ha := (flipDualLSPlusDAGStep_evalQ_axiom v).2.1
            rw [ha]; split_ifs <;> rfl
        | axiomOne =>
            exact (flipDualQLineq_one_eq_l nA nB nZ).symm
        | combine _ _ _ _ _ => rfl
      have hflag_step : lsPlusPureFlagsStep (flipDualSplitCNF S) flags' s' =
          ((lsPlusPureFlagsStep S flags s).2, (lsPlusPureFlagsStep S flags s).1) := by
        cases s with
        | axiomClause c =>
            dsimp only [s', flipDualLSPlusDAGStep, lsPlusPureFlagsStep, flipDualSplitCNF,
              isPureXClause, isPureYClause]
            have hmemA : (flipDualClause c ∈ S.clausesB.map flipDualClause) ↔ c ∈ S.clausesB := by
              constructor
              · intro hm
                obtain ⟨d, hd, heq⟩ := List.mem_map.mp hm
                have hcd : d = c := by
                  have : flipDualClause (flipDualClause d) = flipDualClause (flipDualClause c) := by
                    rw [heq]
                  simpa [flipDualClause_invol_l] using this
                exact hcd ▸ hd
              · intro hm; exact List.mem_map.mpr ⟨c, hm, rfl⟩
            have hmemB : (flipDualClause c ∈ S.clausesA.map flipDualClause) ↔ c ∈ S.clausesA := by
              constructor
              · intro hm
                obtain ⟨d, hd, heq⟩ := List.mem_map.mp hm
                have hcd : d = c := by
                  have : flipDualClause (flipDualClause d) = flipDualClause (flipDualClause c) := by
                    rw [heq]
                  simpa [flipDualClause_invol_l] using this
                exact hcd ▸ hd
              · intro hm; exact List.mem_map.mpr ⟨c, hm, rfl⟩
            have hdA : decide (flipDualClause c ∈ S.clausesB.map flipDualClause) =
                decide (c ∈ S.clausesB) :=
              Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hmemA)
            have hdB : decide (flipDualClause c ∈ S.clausesA.map flipDualClause) =
                decide (c ∈ S.clausesA) :=
              Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hmemB)
            have hpx : (flipDualClause c).all (fun l => isVarX nB nA nZ l.var) =
                c.all (fun l => isVarY nA nB nZ l.var) := by
              dsimp only [flipDualClause]; rw [List.all_map]
              congr 1; funext l; dsimp only [Function.comp_def, flipDualLit]
              exact isVarY_flipDualVar_iff l.var
            have hpy : (flipDualClause c).all (fun l => isVarY nB nA nZ l.var) =
                c.all (fun l => isVarX nA nB nZ l.var) := by
              dsimp only [flipDualClause]; rw [List.all_map]
              congr 1; funext l; dsimp only [Function.comp_def, flipDualLit]
              exact isVarX_flipDualVar_iff l.var
            rw [hdA, hdB, hpx, hpy]
        | axiomNonneg v =>
            dsimp only [s', flipDualLSPlusDAGStep, lsPlusPureFlagsStep]
            by_cases hZ : isVarZ nA nB nZ v = true
            · simp only [hZ, ↓reduceIte]
              have hfx : isVarX nB nA nZ (flipDualVar v) = false := by
                rw [isVarY_flipDualVar_iff]
                dsimp only [isVarZ, isVarY] at hZ ⊢
                have hv := decide_eq_true_eq.mp hZ
                exact Bool.and_eq_false_iff.mpr (Or.inr (decide_eq_false (Nat.not_lt.mpr hv)))
              have hfy : isVarY nB nA nZ (flipDualVar v) = false := by
                rw [isVarX_flipDualVar_iff]
                dsimp only [isVarZ, isVarX] at hZ ⊢
                have hv := decide_eq_true_eq.mp hZ
                exact decide_eq_false (by omega)
              have hx0 : isVarX nA nB nZ v = false := by
                dsimp only [isVarZ, isVarX] at hZ ⊢
                have hv := decide_eq_true_eq.mp hZ
                exact decide_eq_false (by omega)
              have hy0 : isVarY nA nB nZ v = false := by
                dsimp only [isVarZ, isVarY] at hZ ⊢
                have hv := decide_eq_true_eq.mp hZ
                exact Bool.and_eq_false_iff.mpr (Or.inr (decide_eq_false (Nat.not_lt.mpr hv)))
              simp [hfx, hfy, hx0, hy0]
            · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
              rw [isVarX_flipDualVar_iff, isVarY_flipDualVar_iff]
        | axiomUpper v =>
            dsimp only [s', flipDualLSPlusDAGStep, lsPlusPureFlagsStep]
            by_cases hZ : isVarZ nA nB nZ v = true
            · simp only [hZ, ↓reduceIte]
              have hfx : isVarX nB nA nZ (flipDualVar v) = false := by
                rw [isVarY_flipDualVar_iff]
                dsimp only [isVarZ, isVarY] at hZ ⊢
                have hv := decide_eq_true_eq.mp hZ
                exact Bool.and_eq_false_iff.mpr (Or.inr (decide_eq_false (Nat.not_lt.mpr hv)))
              have hfy : isVarY nB nA nZ (flipDualVar v) = false := by
                rw [isVarX_flipDualVar_iff]
                dsimp only [isVarZ, isVarX] at hZ ⊢
                have hv := decide_eq_true_eq.mp hZ
                exact decide_eq_false (by omega)
              have hx0 : isVarX nA nB nZ v = false := by
                dsimp only [isVarZ, isVarX] at hZ ⊢
                have hv := decide_eq_true_eq.mp hZ
                exact decide_eq_false (by omega)
              have hy0 : isVarY nA nB nZ v = false := by
                dsimp only [isVarZ, isVarY] at hZ ⊢
                have hv := decide_eq_true_eq.mp hZ
                exact Bool.and_eq_false_iff.mpr (Or.inr (decide_eq_false (Nat.not_lt.mpr hv)))
              simp [hfx, hfy, hx0, hy0]
            · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
              rw [isVarX_flipDualVar_iff, isVarY_flipDualVar_iff]
        | axiomOne => rfl
        | combine lin lp ln sq target =>
            dsimp only [s', flipDualLSPlusDAGStep, lsPlusPureFlagsStep]
            have hlin1 : lin.all (fun t => (flags'.getD t.2 (false, false)).1) =
                lin.all (fun t => (flags.getD t.2 (false, false)).2) := by
              congr 1; funext t
              by_cases hlt : t.2 < prev.length
              · rw [(hinv t.2 hlt).2]
              · have hge1 : flags'.length ≤ t.2 := by omega
                have hge2 : flags.length ≤ t.2 := by omega
                simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
            have hlin2 : lin.all (fun t => (flags'.getD t.2 (false, false)).2) =
                lin.all (fun t => (flags.getD t.2 (false, false)).1) := by
              congr 1; funext t
              by_cases hlt : t.2 < prev.length
              · rw [(hinv t.2 hlt).2]
              · have hge1 : flags'.length ≤ t.2 := by omega
                have hge2 : flags.length ≤ t.2 := by omega
                simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
            have hlp1 : (lp.map fun t => (t.1, flipDualVar t.2.1, t.2.2)).all
                (fun t => isVarX nB nA nZ t.2.1 && (flags'.getD t.2.2 (false, false)).1) =
                lp.all (fun t => isVarY nA nB nZ t.2.1 && (flags.getD t.2.2 (false, false)).2) := by
              rw [List.all_map]; congr 1; funext t; dsimp only [Function.comp_def]
              rw [isVarY_flipDualVar_iff]
              by_cases hlt : t.2.2 < prev.length
              · rw [(hinv t.2.2 hlt).2]
              · have hge1 : flags'.length ≤ t.2.2 := by omega
                have hge2 : flags.length ≤ t.2.2 := by omega
                simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
            have hlp2 : (lp.map fun t => (t.1, flipDualVar t.2.1, t.2.2)).all
                (fun t => isVarY nB nA nZ t.2.1 && (flags'.getD t.2.2 (false, false)).2) =
                lp.all (fun t => isVarX nA nB nZ t.2.1 && (flags.getD t.2.2 (false, false)).1) := by
              rw [List.all_map]; congr 1; funext t; dsimp only [Function.comp_def]
              rw [isVarX_flipDualVar_iff]
              by_cases hlt : t.2.2 < prev.length
              · rw [(hinv t.2.2 hlt).2]
              · have hge1 : flags'.length ≤ t.2.2 := by omega
                have hge2 : flags.length ≤ t.2.2 := by omega
                simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
            have hln1 : (ln.map fun t => (t.1, flipDualVar t.2.1, t.2.2)).all
                (fun t => isVarX nB nA nZ t.2.1 && (flags'.getD t.2.2 (false, false)).1) =
                ln.all (fun t => isVarY nA nB nZ t.2.1 && (flags.getD t.2.2 (false, false)).2) := by
              rw [List.all_map]; congr 1; funext t; dsimp only [Function.comp_def]
              rw [isVarY_flipDualVar_iff]
              by_cases hlt : t.2.2 < prev.length
              · rw [(hinv t.2.2 hlt).2]
              · have hge1 : flags'.length ≤ t.2.2 := by omega
                have hge2 : flags.length ≤ t.2.2 := by omega
                simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
            have hln2 : (ln.map fun t => (t.1, flipDualVar t.2.1, t.2.2)).all
                (fun t => isVarY nB nA nZ t.2.1 && (flags'.getD t.2.2 (false, false)).2) =
                ln.all (fun t => isVarX nA nB nZ t.2.1 && (flags.getD t.2.2 (false, false)).1) := by
              rw [List.all_map]; congr 1; funext t; dsimp only [Function.comp_def]
              rw [isVarX_flipDualVar_iff]
              by_cases hlt : t.2.2 < prev.length
              · rw [(hinv t.2.2 hlt).2]
              · have hge1 : flags'.length ≤ t.2.2 := by omega
                have hge2 : flags.length ≤ t.2.2 := by omega
                simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
            have hsq1 : (sq.map fun t => (t.1, flipDualAffineForm t.2)).all
                (fun t => isAffineLocalXBool t.2) =
                sq.all (fun t => isAffineLocalYBool t.2) := by
              rw [List.all_map]
              refine List.all_congr_l fun t _ => ?_
              dsimp only [Function.comp_def]
              apply Bool.eq_iff_iff.mpr
              rw [isAffineLocalXBool_eq_true_iff, isAffineLocalYBool_eq_true_iff]
              constructor
              · intro hx w hw
                have hfy : isVarX nB nA nZ (flipDualVar w) = false := by
                  rw [isVarY_flipDualVar_iff]; exact hw
                have h0 := hx (flipDualVar w) hfy
                dsimp only [flipDualAffineForm] at h0
                rw [flipDualVar_invol_l] at h0
                by_cases hzw : isVarZ nA nB nZ w = true
                · simp only [hzw, ↓reduceIte] at h0; linarith
                · simp only [hzw, Bool.false_eq_true, ↓reduceIte] at h0; exact h0
              · intro hy w hw
                dsimp only [flipDualAffineForm]
                have hfx : isVarY nA nB nZ (flipDualVar w) = false := by
                  have := isVarY_flipDualVar_iff (flipDualVar w)
                  rw [flipDualVar_invol_l] at this
                  rw [← this]; exact hw
                have h0 := hy (flipDualVar w) hfx
                split_ifs <;> simp [h0]
            have hsq2 : (sq.map fun t => (t.1, flipDualAffineForm t.2)).all
                (fun t => isAffineLocalYBool t.2) =
                sq.all (fun t => isAffineLocalXBool t.2) := by
              rw [List.all_map]
              refine List.all_congr_l fun t _ => ?_
              dsimp only [Function.comp_def]
              apply Bool.eq_iff_iff.mpr
              rw [isAffineLocalYBool_eq_true_iff, isAffineLocalXBool_eq_true_iff]
              constructor
              · intro hy w hw
                have hfx : isVarY nB nA nZ (flipDualVar w) = false := by
                  rw [isVarX_flipDualVar_iff]; exact hw
                have h0 := hy (flipDualVar w) hfx
                dsimp only [flipDualAffineForm] at h0
                rw [flipDualVar_invol_l] at h0
                by_cases hzw : isVarZ nA nB nZ w = true
                · simp only [hzw, ↓reduceIte] at h0; linarith
                · simp only [hzw, Bool.false_eq_true, ↓reduceIte] at h0; exact h0
              · intro hx w hw
                dsimp only [flipDualAffineForm]
                have hfy : isVarX nA nB nZ (flipDualVar w) = false := by
                  have := isVarX_flipDualVar_iff (flipDualVar w)
                  rw [flipDualVar_invol_l] at this
                  rw [← this]; exact hw
                have h0 := hx (flipDualVar w) hfy
                split_ifs <;> simp [h0]
            rw [hlin1, hlin2, hlp1, hlp2, hln1, hln2, hsq1, hsq2]
      have hrec := ih (prev ++ [s.evalLine prev]) (prev' ++ [s'.evalLine prev'])
        (flags ++ [lsPlusPureFlagsStep S flags s])
        (flags' ++ [lsPlusPureFlagsStep (flipDualSplitCNF S) flags' s'])
        hval.2 hloc.2 (by simp [hplen]) (by simp [hflen]) (by simp [hflen'])
        (fun idx hidx => ?_)
      · rcases hrec with ⟨hv_rec, hl_rec, hrun_rec⟩
        refine ⟨?_, ⟨hs_loc', hl_rec⟩, fun i hi => ?_⟩
        · simp only [List.map_cons, lsPlusDAGStepsValid, Bool.and_eq_true]
          exact ⟨hs_v', hv_rec⟩
        · dsimp only [List.map_cons, lsPlusDAGRun]
          rw [show prev.length + (s :: ss).length = (prev ++ [s.evalLine prev]).length + ss.length by
            simp; omega] at hi
          exact hrun_rec i hi
      · rw [List.length_append, List.length_singleton] at hidx
        by_cases hlt : idx < prev.length
        · have hlt' : idx < prev'.length := hplen ▸ hlt
          have hltf : idx < flags.length := hflen ▸ hlt
          have hltf' : idx < flags'.length := hflen' ▸ hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left hlt', List.getElem?_append_left hltf,
            List.getElem?_append_left hltf']
          exact hinv idx hlt
        · have heq : idx = prev.length := by omega
          subst heq
          have h1 : (prev' ++ [s'.evalLine prev']).getD prev.length (.zero _) =
              s'.evalLine prev' := by
            rw [← hplen]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          have h2 : (prev ++ [s.evalLine prev]).getD prev.length (.zero _) =
              s.evalLine prev := by
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          have h3 : (flags ++ [lsPlusPureFlagsStep S flags s]).getD
                prev.length (false, false) = lsPlusPureFlagsStep S flags s := by
            rw [← hflen]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          have h4 : (flags' ++ [lsPlusPureFlagsStep (flipDualSplitCNF S) flags' s']).getD
                prev.length (false, false) =
              lsPlusPureFlagsStep (flipDualSplitCNF S) flags' s' := by
            rw [← hflen']
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          rw [h1, h2, h3, h4]
          exact ⟨hs_ineq, hflag_step⟩
where
  qSum_map_list_l {α β : Type} (xs : List α) (f : α → β) (g : β → ℚ) :
      qSum (xs.map f) g = qSum xs (fun x => g (f x)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, qSum_cons_l, ih]
  List.all_congr_l {α : Type} {xs : List α} {p q : α → Bool}
      (h : ∀ x ∈ xs, p x = q x) : xs.all p = xs.all q := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.all_cons, h x List.mem_cons_self,
          ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
  flipDualClause_invol_l (c : Clause (nA + nB + nZ)) :
      flipDualClause (nA := nB) (nB := nA) (nZ := nZ) (flipDualClause c) = c := by
    dsimp only [flipDualClause]
    rw [List.map_map]
    induction c with
    | nil => rfl
    | cons l ls ih =>
        simp only [List.map_cons, Function.comp_def] at ih ⊢
        rw [List.cons.injEq]
        refine ⟨?_, ih⟩
        dsimp only [flipDualLit]
        cases l with | mk v s =>
          simp only [flipDualVar_invol_l, isVarZ_flipDualVar_orig]
          cases isVarZ nA nB nZ v <;> cases s <;> rfl
  decide_eq_true_iff_local {P : Prop} [Decidable P] : decide P = decide P := rfl

/-- Dualize a split-local `LSPlusDAGProof S.toCNF` into a split-local
`LSPlusDAGProof (flipDualSplitCNF S).toCNF` with identical wire size. -/
def flipDualLSPlusDAGProof {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : LSPlusDAGProof S.toCNF) (hloc : IsSplitLocalLSPlusProof S π) :
    LSPlusDAGProof (flipDualSplitCNF S).toCNF where
  steps := π.steps.map flipDualLSPlusDAGStep
  valid := (lsPlusDual_sim S π.steps [] [] [] [] π.valid hloc rfl rfl rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))).1
  nonempty := by simp [π.nonempty]
  last_contra := by
    have hsim := (lsPlusDual_sim S π.steps [] [] [] [] π.valid hloc rfl rfl rfl
      (fun _ h => False.elim (Nat.not_lt_zero _ h))).2.2
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlast := hsim (π.steps.length - 1) (by omega)
    simp only [List.length_map]
    rw [hlast]
    have hc := π.last_contra
    dsimp only [QLineq.isContradiction] at hc ⊢
    rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc ⊢
    refine ⟨fun w _ => ?_, ?_⟩
    · dsimp only [flipDualQLineq]
      have hz := decide_eq_true_eq.mp (hc.1 (flipDualVar w) (List.mem_finRange _))
      refine decide_eq_true ?_
      split_ifs
      · rw [hz]; norm_num
      · exact hz
    · dsimp only [flipDualQLineq]
      have hz0 : qSum (List.finRange nZ) (fun k =>
          ((lsPlusDAGRun [] π.steps).getD (π.steps.length - 1)
            (LSPlusDAGLine.zero (nA + nB + nZ))).ineq.coeffs (splitVarZ nA nB nZ k)) = 0 :=
        qSum_zero_l fun k _ => decide_eq_true_eq.mp (hc.1 _ (List.mem_finRange _))
      rw [hz0, sub_zero]
      exact hc.2

/-- **Pudlák (1999) + Dash (2002 / 2005 *MOR*) Unified Split-Local `LS₊` → All-Binary Monotone
Real Interpolant (`zPosOnlyInA ∨ zNegOnlyInB`):**
Every split-local `LS₊` DAG refutation `π : LSPlusDAGProof S.toCNF` yields an explicit
`WellFormed`, `AllBinaryMRC` fan-in-`2` `MonotoneRealCircuit nZ` of size
`≤ max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * π.wireSize + 1`
separating `Sat(A)` from `Sat(B)`. -/
theorem lsPlusSplitLocal_to_monotone_real_interpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hmono : S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S)
    (π : LSPlusDAGProof S.toCNF) (hloc : IsSplitLocalLSPlusProof S π) :
    ∃ I : MonotoneRealCircuit nZ,
      I.WellFormed ∧
      AllBinaryMRC I ∧
      I.size ≤ max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * π.wireSize + 1 ∧
      SeparatesMRC I
        (fun z => ∃ x : Assignment nA, S.evalA x z = true)
        (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  rcases hmono with hposA | hnegB
  · obtain ⟨hwf, hsz, hsep⟩ := lsPlusSplit_extracts_monotone_real_interpolant S hposA π hloc
    let I0 := extractLSPlusSplitRealInterpolant S π
    have hnorm := normalizeToBinaryMRC_spec I0
    refine ⟨normalizeToBinaryMRC I0, hnorm.2.2.1 hwf, hnorm.2.1, ?_, ?_⟩
    · rw [hnorm.1]
      have hm : max 2 (maxZLiterals S.clausesA) ≤
          max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) :=
        max_le_max_left 2 (le_max_left _ _)
      exact le_trans hsz (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1)
    · refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · rw [hnorm.2.2.2 z]; exact hsep.1 z hz
      · rw [hnorm.2.2.2 z]; exact hsep.2 z hz
  · let S' := flipDualSplitCNF S
    have hposA' : S'.zPosOnlyInA := flipDualSplitCNF_zPosOnlyInA hnegB
    let π' := flipDualLSPlusDAGProof S π hloc
    have hloc' : IsSplitLocalLSPlusProof S' π' :=
      (lsPlusDual_sim S π.steps [] [] [] [] π.valid hloc rfl rfl rfl
        (fun _ h => False.elim (Nat.not_lt_zero _ h))).2.1
    obtain ⟨hwf', hsz', hsep'⟩ := lsPlusSplit_extracts_monotone_real_interpolant S' hposA' π' hloc'
    let I0' := extractLSPlusSplitRealInterpolant S' π'
    let I1 := normalizeToBinaryMRC I0'
    have hnorm := normalizeToBinaryMRC_spec I0'
    let I := dualMRC I1
    have hdual := dualMRC_spec I1
    have hwf1 : I1.WellFormed := hnorm.2.2.1 hwf'
    refine ⟨I, hdual.2.1 hwf1, hdual.2.2.1 hnorm.2.1, ?_, ?_⟩
    · rw [hdual.1, hnorm.1]
      have hπ : π'.wireSize = π.wireSize := by
        dsimp only [LSPlusDAGProof.wireSize, π', flipDualLSPlusDAGProof]
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun s _ => ?_
        dsimp only [Function.comp_def, flipDualLSPlusDAGStep]
        cases s with
        | axiomClause _ => rfl
        | axiomNonneg _ => dsimp only [LSPlusDAGStep.wireCost]; split_ifs <;> rfl
        | axiomUpper _ => dsimp only [LSPlusDAGStep.wireCost]; split_ifs <;> rfl
        | axiomOne => rfl
        | combine _ _ _ _ _ => simp [LSPlusDAGStep.wireCost]
      have hmaxA' : maxZLiterals S'.clausesA = maxZLiterals S.clausesB := by
        dsimp only [S', flipDualSplitCNF, maxZLiterals]
        suffices hz : ∀ cs : CNF (nA + nB + nZ), ∀ init : Nat,
            ((cs.map flipDualClause).foldl (fun m c =>
              max m (zVarsOfClause (nA := nB) (nB := nA) (nZ := nZ) c).length) init) =
            (cs.foldl (fun m c =>
              max m (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length) init) from
          hz S.clausesB 0
        intro cs
        induction cs with
        | nil => intro init; rfl
        | cons c cs ihc =>
            intro init
            simp only [List.map_cons, List.foldl_cons]
            have hzlen : (zVarsOfClause (nA := nB) (nB := nA) (nZ := nZ) (flipDualClause c)).length =
                (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length := by
              clear ihc
              induction c with
              | nil => rfl
              | cons l ls ihl =>
                  simp only [flipDualClause, List.map_cons, zVarsOfClause]
                  have hz_eq : (nB + nA ≤ (flipDualLit l).var.val) ↔ (nA + nB ≤ l.var.val) := by
                    have hzv := isVarZ_flipDualVar_orig l.var
                    dsimp only [isVarZ] at hzv
                    dsimp only [flipDualLit]
                    simpa [decide_eq_true_eq] using congrArg (· = true) hzv
                  by_cases h1 : nA + nB ≤ l.var.val
                  · have h2 : nB + nA ≤ (flipDualLit l).var.val := hz_eq.mpr h1
                    simp only [h1, h2, ↓reduceDIte, List.length_cons]
                    change (zVarsOfClause (flipDualClause ls)).length + 1 =
                      (zVarsOfClause ls).length + 1
                    rw [ihl]
                  · have h2 : ¬ (nB + nA ≤ (flipDualLit l).var.val) := fun h => h1 (hz_eq.mp h)
                    simp only [h1, h2, ↓reduceDIte]
                    exact ihl
            rw [hzlen]
            exact ihc _
      rw [hmaxA', hπ] at hsz'
      have hm : max 2 (maxZLiterals S.clausesB) ≤
          max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) :=
        max_le_max_left 2 (le_max_right _ _)
      exact le_trans hsz' (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1)
    · refine ⟨fun z ⟨x, hx⟩ => ?_, fun z ⟨y, hy⟩ => ?_⟩
      · rw [hdual.2.2.2 hwf1 z, hnorm.2.2.2 (flipAssign z)]
        have hB' : S'.evalB x (flipAssign z) = true := by
          dsimp only [S']; rw [flipDualSplitCNF_evalB]; exact hx
        have hle := hsep'.2 (flipAssign z) ⟨x, hB'⟩
        change I0'.eval (flipAssign z) ≤ 0 at hle
        linarith
      · rw [hdual.2.2.2 hwf1 z, hnorm.2.2.2 (flipAssign z)]
        have hA' : S'.evalA y (flipAssign z) = true := by
          dsimp only [S']; rw [flipDualSplitCNF_evalA]; exact hy
        have hge := hsep'.1 (flipAssign z) ⟨y, hA'⟩
        change 1 ≤ I0'.eval (flipAssign z) at hge
        linarith

end DashLSPlusSDP

end PNP.DashLSPlusSDPInterpolation

