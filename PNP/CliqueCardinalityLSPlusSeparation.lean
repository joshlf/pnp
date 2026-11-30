/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LovaszSchrijverPSDCore
import PNP.ChvatalGomoryRankBounds
import PNP.SheraliAdamsPHPLowerBound
import PNP.SoSAndSheraliAdamsAtlas

/-!
# Round-`1` `LS₊` Clique Cuts & `O(n³)` Refutation of `PHP_n` (`LS` / `TreeSA` ⊊_p `LS₊`)

This module formalizes the two flagship upper bounds of semidefinite Lovász–Schrijver (`LS₊`)
alongside the matching lower bounds against linear Lovász–Schrijver (`LS`) and Tree Sherali–Adams
(`TreeSA`):

1. **Clique / Independent-Set Polytope `IS(K_n)` (`cliquePolytope n`)**:
   - **Upper bound (`cliquePolytope_lsPlus_cliqueIneq_round1`)**: Using the PSD square cut
     `sqCutMod01 (1 - ∑_i x_i)` summed with `∑_{i < j} 2 x_i (1 - x_i - x_j)`, `LS₊` derives the
     valid integer-hull clique inequality `1 - ∑_i x_i ≥ 0` in **`1` round** and **`≤ 4n² + 8` steps**
     (consequently refuting both `clique2Axioms n` and `clique2ClausalCNF n` in Round `1`,
     size `O(n²)`).
   - **Lower bound (`clique_linear_ls_round_lb`)**: Defining the inductive linear Lovász–Schrijver
     matrix operator `LSPolytope r P` (via symmetric moment matrices `LSProtected` without PSD)
     and proving soundness for linear `LS` derivations (`lspsDeriv_sound_lsPolytope`), we show that
     `(1/(r+2), ..., 1/(r+2)) ∈ LSPolytope r (cliquePolytope n)` for all `n, r`, forcing **`n - 2`**
     rounds for linear `LS` to derive `cliqueIneq n` (separating `1` round in `LS₊` from `n - 2`
     rounds in linear `LS` and `Ω(log n)` rounds in Chvátal–Gomory).

2. **Pigeonhole Principle `PHP_n` (`phpCNF n`)**:
   - **Upper bound (`php_lsPlus_round1_poly_refutation`)**: Reusing the unified ordered-pair PSD cut
     identity `(1 - ∑_i x_{i,j})² + ∑_{i₁ < i₂} 2 x_{i₁,j} (1 - x_{i₁,j} - x_{i₂,j}) = 1 - ∑_i x_{i,j}`,
     `LS₊` refutes `phpCNF n` in **`1` round** and **`≤ 6(n + 1)³ + 20` steps** (Grigoriev–Hirsch–Pasechnik).
   - **Separations (`ls_vs_lsPlus_clique_and_php_separation`, `treeSA_strictly_p_dominated_by_lsPlus`)**:
     Contrasting this `1`-round `O(n³)` `LS₊` refutation with the `Ω(n)`-round linear `LS` lower bound
     (`php_lovasz_schrijver_rounds_lower_bound`) and `2^{n - 1}`-size `TreeSA` lower bound
     (`php_tree_sa_exp_lower_bound`) establishes both the `1` vs `Ω(n)` round separation between `LS₊`
     and linear `LS` on `Clique_n` and `PHP_n`, and the strict polynomial separation `TreeSA ⊊_p LS₊`.

## Literature & Prior-Art Context

- **Lovász–Schrijver `LS` vs `LS₊` on `K_n`:** Lovász & Schrijver (1991) introduced `N(K)` and `N_+(K)`
  and observed the `n - 2` vs `1` round separation on the fractional clique polytope `IS(K_n)`.
- **Round-`1` `O(n³)` `LS₊` on `PHP_n`:** Grigoriev, Hirsch & Pasechnik (2002) proved that `PHP_n`
  admits a constant-round (`1`-round) polynomial-size `LS₊` refutation, exponentially separating `LS₊`
  from `TreeSA` (`2^{Ω(n)}`) and linear `LS` (`Ω(n)` rounds).
- **Lean 4 semidefinite and proof-complexity context:** Builds directly on `PNP.LovaszSchrijverPSDCore`,
  `PNP.ChvatalGomoryRankBounds`, `PNP.SheraliAdamsPHPLowerBound`, and `PNP.SoSAndSheraliAdamsAtlas`,
  alongside open-source Lean 4 prior art including `cslib-community/cslib-frontier`
  (`LovaszTheta.lean` and `SumOfSquares/*`) and `open-goat/pequalnp-proofs` (`Defs/SearchSoS.lean`).
-/

namespace PNP.CliqueCardinalityLSPlusSeparation

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Classical
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval qmlBool)
open PNP.ChvatalGomoryRankCore hiding ratSum ratSum_nil ratSum_cons ratSum_append ratSum_map
  ratSum_congr ratSum_add ratSum_mul_left ratSum_mul_right ratSum_const ratSum_zero ratSum_comm
open PNP.ChvatalGomoryRankBounds
open PNP.LovaszSchrijverPSDCore
open PNP.SheraliAdamsPHPLowerBound

/-! ## Section 1: Shared Ordered-Pair Semidefinite Cut Identity & Step-Size Helper -/

private theorem cgRatSum_eq_ratSum {α : Type} (xs : List α) (f : α → ℚ) :
    PNP.ChvatalGomoryRankCore.ratSum xs f = ratSum xs f := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [PNP.ChvatalGomoryRankCore.ratSum_cons, ratSum_cons, ih]

private theorem ratSum_neg {α : Type} (xs : List α) (f : α → ℚ) :
    ratSum xs (fun x => -f x) = -ratSum xs f := by
  induction xs with
  | nil => simp
  | cons x rest ih => rw [ratSum_cons, ratSum_cons, ih]; ring

private theorem ratSum_ite_eq_of_nodup {α : Type} [DecidableEq α]
    {xs : List α} (hnd : xs.Nodup) {u : α} (hm : u ∈ xs) (g : α → ℚ) :
    ratSum xs (fun v => if v = u then g v else 0) = g u := by
  induction xs with
  | nil => cases hm
  | cons y ys ih =>
      obtain ⟨hyn, hys⟩ := List.nodup_cons.mp hnd
      rw [ratSum_cons]
      rcases List.mem_cons.mp hm with rfl | hmy
      · have hz : ratSum ys (fun v => if v = u then g v else 0) = 0 :=
          ratSum_zero_of_all fun w hw => by have hne : w ≠ u := fun e => hyn (e ▸ hw); simp [hne]
        rw [hz, add_zero]
        simp
      · have hne : y ≠ u := fun e => hyn (e ▸ hmy)
        simp [hne, ih hys hmy]

private theorem qmlSemDeg_one_le {n : Nat} : qmlSemDeg (QMLPoly.one n) ≤ 1 := by
  rw [qmlSemDeg_le_iff]
  intro m hm
  unfold QMLPoly.one QMLPoly.coeff at hm
  simp only [ratSum_cons, ratSum_nil, add_zero] at hm
  split_ifs at hm with heq
  · subst heq; simp [Monomial.one, Monomial.deg]
  · contradiction

private theorem qmlSemDeg_add_le {n : Nat} (p q : QMLPoly n) :
    qmlSemDeg (p.add q) ≤ max (qmlSemDeg p) (qmlSemDeg q) := by
  rw [qmlSemDeg_le_iff]
  intro m hm
  rw [QMLPoly.coeff_add] at hm
  by_cases hp : p.coeff m = 0
  · rw [hp, zero_add] at hm
    exact le_trans ((qmlSemDeg_le_iff q _).mp le_rfl m hm) (le_max_right _ _)
  · exact le_trans ((qmlSemDeg_le_iff p _).mp le_rfl m hp) (le_max_left _ _)

private theorem qmlSemDeg_scale_le {n : Nat} (c : ℚ) (p : QMLPoly n) :
    qmlSemDeg (p.scale c) ≤ qmlSemDeg p := by
  rw [qmlSemDeg_le_iff]
  intro m hm
  rw [QMLPoly.coeff_scale] at hm
  have hp : p.coeff m ≠ 0 := fun e => hm (by simp [e])
  exact (qmlSemDeg_le_iff p _).mp le_rfl m hp

private theorem qmlPoly_scale_one_equiv {n : Nat} (p : QMLPoly n) : (p.scale 1).Equiv p :=
  qmlPoly_equiv_of_forall_eval fun a => by simp

private theorem lsPlusStepsValid_mono {n : Nat} {axioms₁ axioms₂ : List (QMLPoly n)}
    (hsub : ∀ p, p ∈ axioms₁ → p ∈ axioms₂) :
    ∀ (prev : List (LSPlusLine n)) (steps : List (LSPlusStep n)),
      lsPlusStepsValid axioms₁ prev steps = true →
      lsPlusStepsValid axioms₂ prev steps = true := by
  intro prev steps hv
  induction steps generalizing prev with
  | nil => exact hv
  | cons s rest ih =>
      simp only [lsPlusStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, ih _ hv.2⟩
      have hs := hv.1
      cases s with
      | axiomPoly p =>
          simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
          exact ⟨hsub p hs.1, hs.2⟩
      | axiomLit _ => exact hs
      | axiomOne => exact hs
      | add _ _ => exact hs
      | scale _ _ => exact hs
      | liftLit _ _ => exact hs
      | sqCut _ _ => exact hs
      | projectLinear _ => exact hs

private theorem ratSum_map_const_add {α : Type} (xs : List α) (f : α → ℚ) :
    ratSum xs f = xs.foldr (fun x acc => f x + acc) 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [ratSum_cons, List.foldr_cons, ih]

/-- Ordered pairs `(x, y)` extracted from a list `xs` preserving relative list order. -/
def listOrderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: rest => rest.map (fun y => (x, y)) ++ listOrderedPairs rest

/-- Membership characterization for `listOrderedPairs`. -/
theorem mem_listOrderedPairs_of_pairwise {α : Type} {R : α → α → Prop} {xs : List α}
    (hpw : xs.Pairwise R) {a b : α} (hm : (a, b) ∈ listOrderedPairs xs) : R a b := by
  induction xs with
  | nil => cases hm
  | cons x rest ih =>
      simp only [listOrderedPairs, List.mem_append, List.mem_map] at hm
      obtain ⟨hx, hr⟩ := List.pairwise_cons.mp hpw
      rcases hm with ⟨y, hy, heq⟩ | hm'
      · cases heq
        exact hx b hy
      · exact ih hr hm'

/-- Length bound `listOrderedPairs xs | ≤ xs.length * xs.length`. -/
theorem listOrderedPairs_length_le {α : Type} (xs : List α) :
    (listOrderedPairs xs).length ≤ xs.length * xs.length := by
  induction xs with
  | nil => simp [listOrderedPairs]
  | cons x rest ih =>
      dsimp only [listOrderedPairs]
      rw [List.length_append, List.length_map, List.length_cons]
      have h1 : rest.length + rest.length * rest.length ≤ (rest.length + 1) * (rest.length + 1) := by
        nlinarith
      exact le_trans (Nat.add_le_add_left ih rest.length) h1

/-- `(List.finRange n).Pairwise (·.val < ·.val)`. -/
theorem pairwise_lt_finRange (n : Nat) :
    (List.finRange n).Pairwise (fun i j : Fin n => i.val < j.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

private def sumVarsAffine {α : Type} {n : Nat} (idx : α → Fin n) (xs : List α) : AffineForm n :=
  ⟨1, fun v => -((xs.countP (fun x => idx x == v) : Nat) : ℚ)⟩

private theorem sumVarsAffine_evalQ {α : Type} {n : Nat} (idx : α → Fin n) (xs : List α)
    (a : Assignment n) :
    (sumVarsAffine idx xs).evalQ a = 1 - ratSum xs (fun x => if a (idx x) then 1 else 0) := by
  dsimp only [sumVarsAffine, AffineForm.evalQ]
  have hsum : ratSum (List.finRange n)
      (fun i => if a i then -((xs.countP (fun x => idx x == i) : Nat) : ℚ) else 0) =
      -ratSum xs (fun x => if a (idx x) then 1 else 0) := by
    induction xs with
    | nil =>
        simp only [List.countP_nil, Nat.cast_zero, neg_zero, ratSum_nil]
        have hz : ratSum (List.finRange n) (fun i => if a i then (0 : ℚ) else 0) = 0 :=
          ratSum_zero_of_all (fun i _ => by split_ifs <;> rfl)
        simpa using hz
    | cons x rest ih =>
        rw [ratSum_cons]
        have hsplit : ratSum (List.finRange n)
            (fun i => if a i then -(((x :: rest).countP (fun y => idx y == i) : Nat) : ℚ) else 0) =
            ratSum (List.finRange n)
              (fun i => (if a i then -((rest.countP (fun y => idx y == i) : Nat) : ℚ) else 0) +
                (if a i ∧ idx x = i then -1 else 0)) := by
          refine ratSum_congr fun i _ => ?_
          rw [List.countP_cons]
          by_cases hx : idx x = i
          · have hbeq : (idx x == i) = true := beq_iff_eq.mpr hx
            simp only [hbeq, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            by_cases ha : a i = true <;> (simp [ha, hx]; try ring)
          · have hbeq : (idx x == i) = false := beq_eq_false_iff_ne.mpr hx
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            by_cases ha : a i = true <;> simp [ha, hx]
        rw [hsplit, ratSum_add, ih]
        have hsingle : ratSum (List.finRange n) (fun i => if a i ∧ idx x = i then (-1 : ℚ) else 0) =
            -(if a (idx x) then 1 else 0) := by
          have hmem : ∀ (l : List (Fin n)), l.Nodup → idx x ∈ l →
              ratSum l (fun i => if a i ∧ idx x = i then (-1 : ℚ) else 0) =
                -(if a (idx x) then 1 else 0) := by
            intro l hnd hm
            induction l with
            | nil => cases hm
            | cons y ys ihl =>
                obtain ⟨hyn, hys⟩ := List.nodup_cons.mp hnd
                rw [ratSum_cons]
                rcases List.mem_cons.mp hm with rfl | hmem_ys
                · have hrest0 : ratSum ys (fun i => if a i ∧ idx x = i then (-1 : ℚ) else 0) = 0 :=
                    ratSum_zero_of_all fun z hz => by
                      have hne : idx x ≠ z := fun h => hyn (h ▸ hz)
                      simp [hne]
                  rw [hrest0, add_zero]
                  by_cases ha : a (idx x) = true <;> simp [ha]
                · have hne : idx x ≠ y := fun h => hyn (h ▸ hmem_ys)
                  rw [ihl hys hmem_ys]
                  simp [hne]
          exact hmem (List.finRange n) (List.nodup_finRange n) (List.mem_finRange _)
        rw [hsingle]
        ring
  rw [hsum]
  ring

private def pairCutPoly {n : Nat} (u v : Fin n) : QMLPoly n :=
  ((QMLPoly.ofLit ⟨u, true⟩).mul
    (((QMLPoly.const n 1).add ((QMLPoly.ofLit ⟨u, true⟩).scale (-1))).add
      ((QMLPoly.ofLit ⟨v, true⟩).scale (-1)))).scale 2

private theorem pairCutPoly_evalQ {n : Nat} (u v : Fin n) (a : Assignment n) :
    (pairCutPoly u v).evalQ a =
      2 * (if a u then 1 else 0) * (1 - (if a u then 1 else 0) - (if a v then 1 else 0)) := by
  dsimp only [pairCutPoly]
  rw [QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, QMLPoly.evalQ_add, QMLPoly.evalQ_add,
    QMLPoly.evalQ_const, QMLPoly.evalQ_scale, QMLPoly.evalQ_scale]
  have hu : (QMLPoly.ofLit ⟨u, true⟩).evalQ a = if a u then 1 else 0 := by
    rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
    by_cases h : a u = true <;> simp [Lit.eval, h]
  have hv : (QMLPoly.ofLit ⟨v, true⟩).evalQ a = if a v then 1 else 0 := by
    rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
    by_cases h : a v = true <;> simp [Lit.eval, h]
  rw [hu, hv]
  ring

/-- Algebraic round-`1` PSD cut identity for any list of indexed variables:
`(1 - ∑_{x ∈ xs} x_{idx x})² + ∑_{(x,y) ∈ pairs xs} 2 x_{idx x} (1 - x_{idx x} - x_{idx y})
= 1 - ∑_{x ∈ xs} x_{idx x}` on `{0, 1}^n`. -/
theorem orderedPairs_psd_cut_equiv {α : Type} {n : Nat} (idx : α → Fin n) (xs : List α) :
    ((sqCutMod01 (sumVarsAffine idx xs)).add
      ((listOrderedPairs xs).foldr
        (fun p acc => (pairCutPoly (idx p.1) (idx p.2)).add acc)
        (QMLPoly.zero n))).Equiv
      (sumVarsAffine idx xs).toQMLPoly := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QMLPoly.evalQ_add, eval_sqCutMod01, (sumVarsAffine idx xs).toQMLPoly_evalQ]
  have hfold_append : ∀ (l₁ l₂ : List (α × α)),
      ((l₁ ++ l₂).foldr (fun p acc => (pairCutPoly (idx p.1) (idx p.2)).add acc)
        (QMLPoly.zero n)).evalQ a =
      (l₁.foldr (fun p acc => (pairCutPoly (idx p.1) (idx p.2)).add acc)
        (QMLPoly.zero n)).evalQ a +
      (l₂.foldr (fun p acc => (pairCutPoly (idx p.1) (idx p.2)).add acc)
        (QMLPoly.zero n)).evalQ a := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp
    | cons p rest ih => simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add, ih]; ring
  have hgen : ∀ (ys : List α),
      (1 - ratSum ys (fun x => if a (idx x) then 1 else 0)) *
        (1 - ratSum ys (fun x => if a (idx x) then 1 else 0)) +
      ((listOrderedPairs ys).foldr
        (fun p acc => (pairCutPoly (idx p.1) (idx p.2)).add acc)
        (QMLPoly.zero n)).evalQ a =
      1 - ratSum ys (fun x => if a (idx x) then 1 else 0) := by
    intro ys
    induction ys with
    | nil => simp [listOrderedPairs]
    | cons y rest ih =>
        dsimp only [listOrderedPairs]
        rw [hfold_append, ratSum_cons]
        have hmap : (((rest.map (fun z => (y, z))).foldr
            (fun p acc => (pairCutPoly (idx p.1) (idx p.2)).add acc)
            (QMLPoly.zero n)).evalQ a) =
            (2 * (if a (idx y) then 1 else 0)) *
              ((rest.length : ℚ) * (1 - (if a (idx y) then 1 else 0)) -
                ratSum rest (fun z => if a (idx z) then 1 else 0)) := by
          clear ih
          induction rest with
          | nil => simp
          | cons z zs ihr =>
              simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, pairCutPoly_evalQ,
                ratSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ihr]
              ring
        rw [hmap]
        by_cases hy : a (idx y) = true
        · simp only [hy, ↓reduceIte]
          have hp : ((listOrderedPairs rest).foldr
              (fun p acc => (pairCutPoly (idx p.1) (idx p.2)).add acc)
              (QMLPoly.zero n)).evalQ a =
              (1 - ratSum rest (fun x => if a (idx x) then 1 else 0)) -
              (1 - ratSum rest (fun x => if a (idx x) then 1 else 0)) *
                (1 - ratSum rest (fun x => if a (idx x) then 1 else 0)) := by
            linarith [ih]
          rw [hp]
          ring
        · simp only [hy, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, zero_add]
          exact ih
  rw [sumVarsAffine_evalQ]
  exact hgen xs

private theorem sumList_steps_length_le {α : Type} {n d r : Nat} {axioms : List (QMLPoly n)}
    (xs : List α) (f : α → QMLPoly n) (h : ∀ x ∈ xs, LSPlusDeriv axioms d r (f x))
    {B : Nat} (hb : ∀ x (hx : x ∈ xs), (h x hx).steps.length ≤ B) :
    (LSPlusDeriv.sumList xs f h).steps.length ≤ (B + 1) * xs.length + 2 := by
  induction xs with
  | nil =>
      dsimp only [LSPlusDeriv.sumList, LSPlusDeriv.mono, LSPlusDeriv.zero]
      simp
  | cons x rest ih =>
      dsimp only [LSPlusDeriv.sumList, LSPlusDeriv.mono, LSPlusDeriv.add]
      rw [List.length_append, List.length_append, List.length_singleton, List.length_map,
        List.length_cons]
      have hhead := hb x List.mem_cons_self
      have htail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        (fun y hy => hb y (List.mem_cons_of_mem _ hy))
      have hmul : (B + 1) * (rest.length + 1) = B + (B + 1) * rest.length + 1 := by ring
      omega

/-! ## Section 2: `LS₊` `1`-Round `O(n²)` Clique Cuts & Refutations of `clique2` -/

/-- The integer-hull clique inequality `1 - ∑_i x_i ≥ 0` encoded as `QMLPoly n`. -/
def cliqueIneqQ (n : Nat) : QMLPoly n :=
  cpLineqToQMLPoly (cliqueIneq n)

/-- Equivalence between `cliqueIneqQ n` and `(sumVarsAffine id (List.finRange n)).toQMLPoly`. -/
theorem cliqueIneqQ_equiv_sumVarsAffine (n : Nat) :
    (cliqueIneqQ n).Equiv (sumVarsAffine id (List.finRange n)).toQMLPoly := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  dsimp only [cliqueIneqQ]
  rw [← evalPointQ_assignToRat a
    (Nat.le_trans (qmlSemDeg_le_maxDeg _) (cpLineqToQMLPoly_maxDeg_le _)),
    evalPointQ_cpLineqToQMLPoly, (sumVarsAffine id (List.finRange n)).toQMLPoly_evalQ,
    sumVarsAffine_evalQ]
  dsimp only [cpLhsQ, cliqueIneq, assignToRat]
  rw [cgRatSum_eq_ratSum]
  have hsum : ratSum (List.finRange n)
      (fun i => ((-1 : Int) : ℚ) * (if a i then 1 else 0)) =
      -ratSum (List.finRange n) (fun x => if a x then 1 else 0) := by
    rw [← ratSum_neg]
    refine ratSum_congr fun i _ => ?_
    by_cases hai : a i = true <;> simp [hai]
  rw [hsum]
  norm_num
  ring

private theorem cliquePairExclusion_eq_qml (n : Nat) {i j : Fin n} (_hne : i ≠ j) :
    (cpLineqToQMLPoly (pairExclusion i j)).Equiv
      (((QMLPoly.const n 1).add ((QMLPoly.ofLit ⟨i, true⟩).scale (-1))).add
        ((QMLPoly.ofLit ⟨j, true⟩).scale (-1))) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [← evalPointQ_assignToRat a
    (Nat.le_trans (qmlSemDeg_le_maxDeg _) (cpLineqToQMLPoly_maxDeg_le _)),
    evalPointQ_cpLineqToQMLPoly, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_const,
    QMLPoly.evalQ_scale, QMLPoly.evalQ_scale]
  dsimp only [cpLhsQ, pairExclusion, assignToRat]
  rw [cgRatSum_eq_ratSum]
  have hi : (QMLPoly.ofLit ⟨i, true⟩).evalQ a = if a i then 1 else 0 := by
    rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
    by_cases h : a i = true <;> simp [Lit.eval, h]
  have hj : (QMLPoly.ofLit ⟨j, true⟩).evalQ a = if a j then 1 else 0 := by
    rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
    by_cases h : a j = true <;> simp [Lit.eval, h]
  rw [hi, hj]
  have hterm : ratSum (List.finRange n)
      (fun v => (((if v == i then (-1 : Int) else 0) +
          (if v == j then -1 else 0) : Int) : ℚ) * (if a v then 1 else 0)) =
      -(if a i then 1 else 0) - (if a j then 1 else 0) := by
    have hadd : ratSum (List.finRange n)
        (fun v => (((if v == i then (-1 : Int) else 0) +
            (if v == j then -1 else 0) : Int) : ℚ) * (if a v then 1 else 0)) =
        ratSum (List.finRange n) (fun v => if v = i then -(if a v then 1 else 0) else 0) +
        ratSum (List.finRange n) (fun v => if v = j then -(if a v then 1 else 0) else 0) := by
      rw [← ratSum_add]
      refine ratSum_congr fun v _ => ?_
      by_cases hvi : v = i
      · subst hvi
        by_cases hvj : v = j
        · subst hvj
          by_cases ha : a v = true <;> (simp [ha]; try norm_num)
        · by_cases ha : a v = true <;> simp [hvj, ha]
      · by_cases hvj : v = j
        · subst hvj
          by_cases ha : a v = true <;> simp [hvi, ha]
        · by_cases ha : a v = true <;> simp [hvi, hvj, ha]
    rw [hadd,
      ratSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange i)
        (fun v => -(if a v then (1 : ℚ) else 0)),
      ratSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange j)
        (fun v => -(if a v then (1 : ℚ) else 0))]
    ring
  rw [hterm]
  by_cases ha_i : a i = true <;> by_cases ha_j : a j = true <;> simp [ha_i, ha_j]

private def cliquePairsDeriv (n : Nat) :
    LSPlusDeriv (polySystemToQMLAxioms (cliquePolytope n)) 2 1
      ((listOrderedPairs (List.finRange n)).foldr
        (fun p acc => (pairCutPoly p.1 p.2).add acc) (QMLPoly.zero n)) :=
  LSPlusDeriv.sumList (d := 2) (r := 1) (listOrderedPairs (List.finRange n))
    (fun p => pairCutPoly p.1 p.2)
    (fun p hp =>
      let i := p.1
      let j := p.2
      have hlt : i.val < j.val :=
        mem_listOrderedPairs_of_pairwise (pairwise_lt_finRange n) hp
      have hne : i ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp only [i, j] at hv; omega
      have hmem_poly : pairExclusion i j ∈ cliquePolytope n := by
        dsimp only [cliquePolytope]
        refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
        refine List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hlt⟩, rfl⟩
      have hax : cpLineqToQMLPoly (pairExclusion i j) ∈ polySystemToQMLAxioms (cliquePolytope n) :=
        List.mem_map.mpr ⟨pairExclusion i j, hmem_poly, rfl⟩
      have d0 : LSPlusDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 0
          (cpLineqToQMLPoly (pairExclusion i j)) :=
        LSPlusDeriv.axiomPoly hax (cpLineqToQMLPoly_maxDeg_le _)
      have d1 := d0.castEq (cliquePairExclusion_eq_qml n hne)
      ((d1.liftLit ⟨i, true⟩).scale 2 (by norm_num)).castEq
        (by dsimp only [pairCutPoly]; exact QMLPoly.Equiv.refl _))

/-- **`1`-Round `O(n²)` `LS₊` Clique-Cut Derivation (`cliquePolytope_lsPlus_cliqueIneq_round1`):**
from the edge polytope `cliquePolytope n` (`x_i + x_j ≤ 1` for `i < j`), dynamic `LS₊` derives the
valid clique inequality `cliqueIneqQ n` (`1 - ∑_i x_i ≥ 0`) in **`1` round** and **`≤ 4n² + 8` steps**. -/
noncomputable def cliquePolytope_lsPlus_cliqueIneq_deriv (n : Nat) :
    LSPlusDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 1 (cliqueIneqQ n) :=
  let dSq := (LSPlusDeriv.ofAffineSq (polySystemToQMLAxioms (cliquePolytope n)) 1 zero_le_one
    (sumVarsAffine id (List.finRange n))).castEq (qmlPoly_scale_one_equiv _)
  let dPairs := cliquePairsDeriv n
  let dSum := ((dSq.add dPairs).mono (d₂ := 2) (r₂ := 1) (by decide) (by omega)).castEq
    ((orderedPairs_psd_cut_equiv id (List.finRange n)).trans (cliqueIneqQ_equiv_sumVarsAffine n).symm)
  dSum.projectLinear (le_trans (qmlSemDeg_le_maxDeg _) (cpLineqToQMLPoly_maxDeg_le _))

/-- Round-`1` `LSPlusRoundDeriv` wrapper for `cliqueIneqQ n` with explicit `4n² + 8` step bound. -/
theorem cliquePolytope_lsPlus_cliqueIneq_round1 (n : Nat) :
    ∃ D : LSPlusRoundDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 (cliqueIneqQ n),
      D.steps.length ≤ 4 * n * n + 8 := by
  refine ⟨(cliquePolytope_lsPlus_cliqueIneq_deriv n).toLSPlusRoundDeriv, ?_⟩
  dsimp only [cliquePolytope_lsPlus_cliqueIneq_deriv, LSPlusDeriv.toLSPlusRoundDeriv,
    LSPlusDeriv.projectLinear, LSPlusDeriv.castEq, LSPlusDeriv.mono, LSPlusDeriv.add,
    LSPlusDeriv.ofAffineSq, LSPlusDeriv.sqCut]
  have hp_len : (cliquePairsDeriv n).steps.length ≤ 4 * (listOrderedPairs (List.finRange n)).length + 2 := by
    refine sumList_steps_length_le _ _ _ fun p hp => ?_
    dsimp only [LSPlusDeriv.castEq, LSPlusDeriv.scale, LSPlusDeriv.liftLit, LSPlusDeriv.axiomPoly]
    simp
  have hord := listOrderedPairs_length_le (List.finRange n)
  rw [List.length_finRange] at hord
  have hmul4 : 4 * (listOrderedPairs (List.finRange n)).length ≤ 4 * n * n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 hord
  simp only [List.length_append, List.length_singleton, List.length_map,
    LSPlusDeriv.castEq, LSPlusDeriv.ofAffineSq, LSPlusDeriv.sqCut]
  omega

/-- Linear inequality `∑_i x_i ≥ 2` (`clique2` constraint) paired with `cliquePolytope n`. -/
def clique2Axioms (n : Nat) : PolySystem n :=
  ⟨fun _ => 1, 2⟩ :: cliquePolytope n

/-- **`1`-Round `O(n²)` Refutation of `clique2Axioms n`:** `LSPlusProof` in `≤ 1` round and
`≤ 4n² + 12` steps. -/
theorem clique2Axioms_lsPlus_round1_refutation (n : Nat) :
    ∃ π : LSPlusProof (polySystemToQMLAxioms (clique2Axioms n)),
      π.rounds ≤ 1 ∧ π.size ≤ 4 * n * n + 12 := by
  obtain ⟨D0, hlen0⟩ := cliquePolytope_lsPlus_cliqueIneq_round1 n
  have hsub : ∀ p, p ∈ polySystemToQMLAxioms (cliquePolytope n) →
      p ∈ polySystemToQMLAxioms (clique2Axioms n) := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨l, List.mem_cons_of_mem _ hl, rfl⟩
  let D1 : LSPlusDeriv (polySystemToQMLAxioms (clique2Axioms n)) 1 1 (cliqueIneqQ n) :=
    { steps := D0.steps
      valid := lsPlusStepsValid_mono hsub [] D0.steps D0.valid
      nonempty := D0.nonempty
      last_deg := D0.last_linear
      last_round := D0.last_round_le
      derives_target := D0.derives_target }
  have hmem_ge2 : cpLineqToQMLPoly ⟨fun _ => 1, 2⟩ ∈ polySystemToQMLAxioms (clique2Axioms n) :=
    List.mem_map.mpr ⟨⟨fun _ => 1, 2⟩, List.mem_cons_self, rfl⟩
  let Dge2 := (LSPlusDeriv.axiomPoly hmem_ge2 (cpLineqToQMLPoly_maxDeg_le _)).mono
    (le_refl 1) (Nat.zero_le 1)
  have heq_ref : ((cliqueIneqQ n).add (cpLineqToQMLPoly ⟨fun _ => 1, 2⟩)).Equiv
      (QMLPoly.const n (-1)) := by
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [QMLPoly.evalQ_add, QMLPoly.evalQ_const, cliqueIneqQ]
    rw [← evalPointQ_assignToRat a
      (Nat.le_trans (qmlSemDeg_le_maxDeg _) (cpLineqToQMLPoly_maxDeg_le _)),
      ← evalPointQ_assignToRat a
        (Nat.le_trans (qmlSemDeg_le_maxDeg _) (cpLineqToQMLPoly_maxDeg_le _)),
      evalPointQ_cpLineqToQMLPoly, evalPointQ_cpLineqToQMLPoly]
    dsimp only [cpLhsQ, cliqueIneq]
    rw [cgRatSum_eq_ratSum, cgRatSum_eq_ratSum]
    have hadd : ratSum (List.finRange n) (fun i => ((-1 : Int) : ℚ) * assignToRat a i) +
        ratSum (List.finRange n) (fun i => ((1 : Int) : ℚ) * assignToRat a i) = 0 := by
      rw [← ratSum_add]
      exact ratSum_zero_of_all fun i _ => by norm_num
    norm_num at hadd ⊢
    linarith [hadd]
  let dFinal : LSPlusDeriv (polySystemToQMLAxioms (clique2Axioms n)) 1 1 (QMLPoly.const n (-1)) :=
    ((D1.add Dge2).mono (by decide) (by omega)).castEq heq_ref
  refine ⟨dFinal.toLSPlusProof zero_lt_one, dFinal.toLSPlusProof_rounds_le zero_lt_one, ?_⟩
  rw [LSPlusDeriv.toLSPlusProof_size]
  dsimp only [dFinal, LSPlusDeriv.castEq, LSPlusDeriv.mono, LSPlusDeriv.add, Dge2,
    LSPlusDeriv.axiomPoly]
  rw [List.length_append, List.length_append, List.length_singleton, List.length_map]
  simp only [List.length_singleton]
  have hd0 : D1.steps.length = D0.steps.length := rfl
  have hlen_bound : D0.steps.length ≤ 4 * n * n + 8 := hlen0
  linarith

/-- `clique2Axioms n` has no `{0, 1}^n` solution (`∀ a, ¬ IntSol (clique2Axioms n) a`). -/
theorem clique2Axioms_no_intSol (n : Nat) :
    ∀ a : Assignment n, ¬ IntSol (clique2Axioms n) a := by
  intro a ha
  obtain ⟨π, _⟩ := clique2Axioms_lsPlus_round1_refutation n
  obtain ⟨ax, hax, hneg⟩ := lsPlusProof_sound π a
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hax
  have hnn : 0 ≤ (cpLineqToQMLPoly l).evalQ a :=
    (cpLineqToQMLPoly_evalQ_nonneg_iff l a).mpr (ha l hl)
  linarith

/-- Clausal CNF encoding `clique2`: pairwise exclusions `¬x_i ∨ ¬x_j` (`i < j`) together with
the `n` clauses `⋁_{j ≠ i} x_j` enforcing `∑ x_j ≥ 2` over `{0, 1}^n` (`n ≥ 2`). -/
def clique2ClausalCNF (n : Nat) : CNF n :=
  ((listOrderedPairs (List.finRange n)).map fun p => [⟨p.1, false⟩, ⟨p.2, false⟩]) ++
    ((List.finRange n).map fun i =>
      ((List.finRange n).filter (fun j => j != i)).map fun j => ⟨j, true⟩)

/-- `clique2ClausalCNF n` is unsatisfiable for every `n ≥ 2`. -/
theorem clique2ClausalCNF_unsat (n : Nat) (hn : 2 ≤ n) : (clique2ClausalCNF n).Unsatisfiable := by
  intro a
  cases hev : (clique2ClausalCNF n).eval a with
  | false => rfl
  | true =>
      exfalso
      have hsat := (CNF.eval_eq_true_iff _ _).mp hev
      have hi0 : ∃ i : Fin n, a i = true := by
        let v0 : Fin n := ⟨0, by omega⟩
        have hc0 : ((List.finRange n).filter (fun j => j != v0)).map (fun j => ⟨j, true⟩) ∈
            clique2ClausalCNF n :=
          List.mem_append_right _ (List.mem_map.mpr ⟨v0, List.mem_finRange v0, rfl⟩)
        obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff _ _).mp (hsat _ hc0)
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
        exact ⟨j, by simpa [Lit.eval] using hlt⟩
      obtain ⟨i, hai⟩ := hi0
      have hci : ((List.finRange n).filter (fun j => j != i)).map (fun j => ⟨j, true⟩) ∈
          clique2ClausalCNF n :=
        List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff _ _).mp (hsat _ hci)
      obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hl
      have hjne : j ≠ i := by
        have hne_b := (List.mem_filter.mp hjf).2
        exact fun h => by subst h; simp at hne_b
      have haj : a j = true := by simpa [Lit.eval] using hlt
      have hpair_mem : ∀ (xs : List (Fin n)) (u v : Fin n),
          xs.Pairwise (·.val < ·.val) → u ∈ xs → v ∈ xs → u.val < v.val →
          (u, v) ∈ listOrderedPairs xs := by
        intro xs u v hpw hu hv huv
        induction xs with
        | nil => cases hu
        | cons x rest ih =>
            obtain ⟨hx, hr⟩ := List.pairwise_cons.mp hpw
            simp only [listOrderedPairs, List.mem_append, List.mem_map]
            rcases List.mem_cons.mp hu with rfl | hu'
            · left
              rcases List.mem_cons.mp hv with hve | hv'
              · subst hve; omega
              · exact ⟨v, hv', rfl⟩
            · right
              rcases List.mem_cons.mp hv with hve | hv'
              · subst hve; have hlt' := hx u hu'; omega
              · exact ih hr hu' hv'
      have hlt_cases : i.val < j.val ∨ j.val < i.val :=
        lt_or_gt_of_ne (fun h => hjne (Fin.ext h).symm)
      rcases hlt_cases with h | h
      · have hp : (i, j) ∈ listOrderedPairs (List.finRange n) :=
          hpair_mem (List.finRange n) i j (pairwise_lt_finRange n)
            (List.mem_finRange i) (List.mem_finRange j) h
        have hcp : [⟨i, false⟩, ⟨j, false⟩] ∈ clique2ClausalCNF n :=
          List.mem_append_left _ (List.mem_map.mpr ⟨(i, j), hp, rfl⟩)
        have he := hsat _ hcp
        simp [Clause.eval, Lit.eval, hai, haj] at he
      · have hp : (j, i) ∈ listOrderedPairs (List.finRange n) :=
          hpair_mem (List.finRange n) j i (pairwise_lt_finRange n)
            (List.mem_finRange j) (List.mem_finRange i) h
        have hcp : [⟨j, false⟩, ⟨i, false⟩] ∈ clique2ClausalCNF n :=
          List.mem_append_left _ (List.mem_map.mpr ⟨(j, i), hp, rfl⟩)
        have he := hsat _ hcp
        simp [Clause.eval, Lit.eval, hai, haj] at he

/-- **`1`-Round `O(n²)` Clausal `LS₊` Refutation of `clique2ClausalCNF n` (`n ≥ 2`):**
refutes `clique2ClausalCNF n` in Round `1` and `≤ 5n² + 12` steps. -/
theorem clique2ClausalCNF_lsPlus_round1_refutation (n : Nat) (hn : 2 ≤ n) :
    ∃ π : LSPlusCNFProof (clique2ClausalCNF n),
      π.rounds ≤ 1 ∧ π.size ≤ 5 * n * n + 12 := by
  let ax := cnfToQMLAxioms (clique2ClausalCNF n)
  let mkPair : (p : Fin n × Fin n) → p ∈ listOrderedPairs (List.finRange n) →
      LSPlusDeriv ax 2 1 (pairCutPoly p.1 p.2) := fun p hp =>
    let c : Clause n := [⟨p.1, false⟩, ⟨p.2, false⟩]
    have hcm : c ∈ clique2ClausalCNF n :=
      List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have haxm : QMLPoly.ofClause c ∈ ax := List.mem_map.mpr ⟨c, hcm, rfl⟩
    have hcd : (QMLPoly.ofClause c).maxDeg ≤ 1 := by
      have h1 := QMLPoly.maxDeg_ofClause_le c
      have h2 : clauseAxDeg c ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
      omega
    have heq_c : (QMLPoly.ofClause c).Equiv
        (((QMLPoly.const n 1).add ((QMLPoly.ofLit ⟨p.1, true⟩).scale (-1))).add
          ((QMLPoly.ofLit ⟨p.2, true⟩).scale (-1))) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      rw [QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq, intSum_cons, intSum_cons,
        intSum_nil, Int.add_zero]
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_const, QMLPoly.evalQ_scale,
        QMLPoly.evalQ_scale]
      have h1 : (QMLPoly.ofLit ⟨p.1, true⟩).evalQ a = if a p.1 then 1 else 0 := by
        rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
        by_cases h : a p.1 = true <;> simp [Lit.eval, h]
      have h2 : (QMLPoly.ofLit ⟨p.2, true⟩).evalQ a = if a p.2 then 1 else 0 := by
        rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
        by_cases h : a p.2 = true <;> simp [Lit.eval, h]
      rw [h1, h2]
      by_cases ha1 : a p.1 = true <;> by_cases ha2 : a p.2 = true <;>
        (simp [Lit.eval, ha1, ha2]; try ring)
    let d0 := (LSPlusDeriv.axiomPoly haxm hcd).castEq heq_c
    ((d0.liftLit ⟨p.1, true⟩).scale 2 (by norm_num)).castEq
      (by dsimp only [pairCutPoly]; exact QMLPoly.Equiv.refl _)
  let dPairs : LSPlusDeriv ax 2 1
      ((listOrderedPairs (List.finRange n)).foldr
        (fun p acc => (pairCutPoly p.1 p.2).add acc) (QMLPoly.zero n)) :=
    LSPlusDeriv.sumList (d := 2) (r := 1) (listOrderedPairs (List.finRange n))
      (fun p => pairCutPoly p.1 p.2) mkPair
  let dSq := (LSPlusDeriv.ofAffineSq ax 1 zero_le_one
    (sumVarsAffine id (List.finRange n))).castEq (qmlPoly_scale_one_equiv _)
  let dCliq1 : LSPlusDeriv ax 1 1 (sumVarsAffine id (List.finRange n)).toQMLPoly :=
    (((dSq.add dPairs).mono (d₂ := 2) (r₂ := 1) (by decide) (by omega)).castEq
      (orderedPairs_psd_cut_equiv id (List.finRange n))).projectLinear
        (le_trans (qmlSemDeg_le_maxDeg _) (AffineForm.toQMLPoly_maxDeg_le _))
  let dCliqScaled := dCliq1.scale ((n - 1 : Nat) : ℚ) (Nat.cast_nonneg _)
  let atLeastClause : Fin n → Clause n :=
    fun i => ((List.finRange n).filter (fun j => j != i)).map fun j => ⟨j, true⟩
  let mkAtLeast : (i : Fin n) → LSPlusDeriv ax 1 0 (QMLPoly.ofClause (atLeastClause i)) :=
    fun i =>
      have hcm : atLeastClause i ∈ clique2ClausalCNF n :=
        List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      have haxm : QMLPoly.ofClause (atLeastClause i) ∈ ax := List.mem_map.mpr ⟨_, hcm, rfl⟩
      have hcd : (QMLPoly.ofClause (atLeastClause i)).maxDeg ≤ 1 := by
        have h1 := QMLPoly.maxDeg_ofClause_le (atLeastClause i)
        have h2 : clauseAxDeg (atLeastClause i) ≤ 1 := by
          dsimp only [clauseAxDeg]; split_ifs <;> omega
        omega
      LSPlusDeriv.axiomPoly haxm hcd
  let dAtLeast : LSPlusDeriv ax 1 0
      ((List.finRange n).foldr (fun i acc => (QMLPoly.ofClause (atLeastClause i)).add acc)
        (QMLPoly.zero n)) :=
    LSPlusDeriv.sumList (d := 1) (r := 0) (List.finRange n)
      (fun i => QMLPoly.ofClause (atLeastClause i))
      (fun i _ => mkAtLeast i)
  have heq_final : ((((sumVarsAffine id (List.finRange n)).toQMLPoly.scale ((n - 1 : Nat) : ℚ)).add
      ((List.finRange n).foldr (fun i acc => (QMLPoly.ofClause (atLeastClause i)).add acc)
        (QMLPoly.zero n)))).Equiv (QMLPoly.const n (-1)) := by
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, (sumVarsAffine id (List.finRange n)).toQMLPoly_evalQ,
      sumVarsAffine_evalQ, QMLPoly.evalQ_const]
    have hfold_at : ((List.finRange n).foldr
        (fun i acc => (QMLPoly.ofClause (atLeastClause i)).add acc) (QMLPoly.zero n)).evalQ a =
        ((n - 1 : Nat) : ℚ) * ratSum (List.finRange n) (fun x => if a x then 1 else 0) -
          (n : ℚ) := by
      have hclause_eval : ∀ i : Fin n, (QMLPoly.ofClause (atLeastClause i)).evalQ a =
          ratSum (List.finRange n) (fun j => if a j then 1 else 0) -
            (if a i then 1 else 0) - 1 := by
        intro i
        rw [QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
        dsimp only [atLeastClause]
        have hsub : ((intSum (((List.finRange n).filter (fun j => j != i)).map fun j =>
            (⟨j, true⟩ : Lit n)) (fun l => if l.eval a then (1 : Int) else 0) : Int) : ℚ) =
            ratSum (List.finRange n) (fun j => if a j then 1 else 0) -
              (if a i then 1 else 0) := by
          have hmap : ∀ (xs : List (Fin n)), xs.Nodup → i ∈ xs →
              ((intSum ((xs.filter (fun j => j != i)).map fun j => (⟨j, true⟩ : Lit n))
                (fun l => if l.eval a then (1 : Int) else 0) : Int) : ℚ) =
                ratSum xs (fun j => if a j then 1 else 0) - (if a i then 1 else 0) := by
            intro xs hnd hm
            induction xs with
            | nil => cases hm
            | cons x rest ih =>
                obtain ⟨hxn, hrs⟩ := List.nodup_cons.mp hnd
                rw [List.filter_cons, ratSum_cons]
                by_cases hxi : x = i
                · subst hxi
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  have hfilt : rest.filter (fun j => j != x) = rest :=
                    List.filter_eq_self.mpr fun z hz => by
                      have hne : z ≠ x := fun h => hxn (h ▸ hz)
                      exact bne_iff_ne.mpr hne
                  rw [hfilt]
                  have hrest_eq : ∀ (zs : List (Fin n)),
                      ((intSum (zs.map fun j => (⟨j, true⟩ : Lit n))
                        (fun l => if l.eval a then (1 : Int) else 0) : Int) : ℚ) =
                      ratSum zs (fun j => if a j then 1 else 0) := by
                    intro zs
                    induction zs with
                    | nil => simp [intSum_nil]
                    | cons z ws ihz =>
                        simp only [List.map_cons, intSum_cons, Int.cast_add, ratSum_cons, ihz]
                        by_cases hz : a z = true <;> simp [Lit.eval, hz]
                  rw [hrest_eq]
                  ring
                · have hbm : (x != i) = true := bne_iff_ne.mpr hxi
                  simp only [hbm, ↓reduceIte, List.map_cons, intSum_cons, Int.cast_add]
                  rcases List.mem_cons.mp hm with rfl | hmr
                  · exact False.elim (hxi rfl)
                  · rw [ih hrs hmr]
                    by_cases hx : a x = true <;> (simp [Lit.eval, hx]; try ring)
          exact hmap (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)
        push_cast
        rw [hsub]
      have hfold_sum : ∀ (xs : List (Fin n)),
          (xs.foldr (fun i acc => (QMLPoly.ofClause (atLeastClause i)).add acc)
            (QMLPoly.zero n)).evalQ a =
          ratSum xs (fun i => ratSum (List.finRange n) (fun j => if a j then 1 else 0) -
            (if a i then 1 else 0) - 1) := by
        intro xs
        induction xs with
        | nil => simp
        | cons x rest ih =>
            simp only [List.foldr_cons, QMLPoly.evalQ_add, ratSum_cons, ih, hclause_eval]
      rw [hfold_sum]
      have hconst : ∀ (xs : List (Fin n)) (c : ℚ),
          ratSum xs (fun i => c - (if a i then 1 else 0) - 1) =
            (xs.length : ℚ) * (c - 1) - ratSum xs (fun i => if a i then 1 else 0) := by
        intro xs c
        induction xs with
        | nil => simp
        | cons x rest ih =>
            simp only [ratSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
            ring
      rw [hconst, List.length_finRange]
      have hn1 : ((n - 1 : Nat) : ℚ) = (n : ℚ) - 1 := by
        have h1 : 1 ≤ n := by omega
        rw [Nat.cast_sub h1, Nat.cast_one]
      rw [hn1]
      ring
    rw [hfold_at]
    have hn1 : ((n - 1 : Nat) : ℚ) = (n : ℚ) - 1 := by
      have h1 : 1 ≤ n := by omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [hn1]
    dsimp only [id]
    ring
  let dFinal : LSPlusDeriv ax 1 1 (QMLPoly.const n (-1)) :=
    ((dCliqScaled.add (dAtLeast.mono (le_refl 1) (Nat.zero_le 1))).mono (by decide) (by omega)).castEq
      heq_final
  refine ⟨dFinal.toLSPlusProof zero_lt_one, dFinal.toLSPlusProof_rounds_le zero_lt_one, ?_⟩
  rw [LSPlusDeriv.toLSPlusProof_size]
  have hp_len : dPairs.steps.length ≤ 4 * (listOrderedPairs (List.finRange n)).length + 2 := by
    refine sumList_steps_length_le _ _ _ fun p hp => ?_
    dsimp only [mkPair, LSPlusDeriv.castEq, LSPlusDeriv.scale, LSPlusDeriv.liftLit,
      LSPlusDeriv.axiomPoly]
    simp
  have hord := listOrderedPairs_length_le (List.finRange n)
  rw [List.length_finRange] at hord
  have hat_len : dAtLeast.steps.length ≤ 2 * (List.finRange n).length + 2 :=
    sumList_steps_length_le _ _ _ (fun _ _ => by simp [mkAtLeast, LSPlusDeriv.axiomPoly])
  rw [List.length_finRange] at hat_len
  dsimp only [dFinal, dCliqScaled, dCliq1, dSq, LSPlusDeriv.castEq, LSPlusDeriv.mono, LSPlusDeriv.add,
    LSPlusDeriv.scale, LSPlusDeriv.projectLinear, LSPlusDeriv.ofAffineSq, LSPlusDeriv.sqCut]
  simp only [List.length_append, List.length_singleton, List.length_map,
    LSPlusDeriv.castEq, LSPlusDeriv.ofAffineSq, LSPlusDeriv.sqCut]
  have hnn : 2 * n ≤ n * n := by nlinarith
  have h1 : 4 * (listOrderedPairs (List.finRange n)).length ≤ 4 * (n * n) :=
    Nat.mul_le_mul_left 4 hord
  linarith

/-! ## Section 3: Linear `LS` Moment-Matrix Protection & `n - 2` Clique Round Lower Bound -/

/-- Conic membership `(c₀, c) ∈ cone(K)` for a `PolySystem n` relaxation predicate `K`:
`0 ≤ c₀`, `0 ≤ c i ≤ c₀` for all `i`, and `c / c₀ ∈ K` whenever `0 < c₀`. -/
def InConePoly {n : Nat} (K : (Fin n → ℚ) → Prop) (c₀ : ℚ) (c : Fin n → ℚ) : Prop :=
  0 ≤ c₀ ∧ (∀ i : Fin n, 0 ≤ c i ∧ c i ≤ c₀) ∧
    (0 < c₀ → K (fun i => c i / c₀))

/-- Symmetric linear Lovász–Schrijver moment-matrix protection `LSProtected K Y y`
(matching Lovász–Schrijver `N(K)` without PSD). -/
structure LSProtected {n : Nat} (K : (Fin n → ℚ) → Prop)
    (Y : Fin (n + 1) → Fin (n + 1) → ℚ) (y : Fin n → ℚ) : Prop where
  -- Matrix `Y` is symmetric.
  symm : ∀ a b : Fin (n + 1), Y a b = Y b a
  -- Normalization `Y_{0,0} = 1`.
  norm_zero : Y 0 0 = 1
  -- Diagonal equals first row/column `y_i`.
  diag_eq : ∀ i : Fin n, Y 0 i.succ = y i ∧ Y i.succ 0 = y i ∧ Y i.succ i.succ = y i
  -- Zeroth column `(Y_{0,0}, Y_{·, 0})` lies in `cone(K)` (so `y ∈ K`).
  col_zero : InConePoly K (Y 0 0) (fun i => Y i.succ 0)
  -- Every column `Y_{·, j}` (`c_i = Y_{i+1, j+1}`) lies in `cone(K)`.
  col_pos : ∀ j : Fin n, InConePoly K (Y 0 j.succ) (fun i => Y i.succ j.succ)
  -- Every complement column `Y_{·, 0} - Y_{·, j}` lies in `cone(K)`.
  col_neg : ∀ j : Fin n, InConePoly K (1 - Y 0 j.succ) (fun i => Y i.succ 0 - Y i.succ j.succ)

/-- Inductive `r`-th linear Lovász–Schrijver polytope `LSPolytope r P` (`N^r(P)`). -/
def LSPolytope {n : Nat} : Nat → PolySystem n → (Fin n → ℚ) → Prop
  | 0, P, x => FracSol P x
  | r + 1, P, x => ∃ Y : Fin (n + 1) → Fin (n + 1) → ℚ, LSProtected (LSPolytope r P) Y x

/-- Every `x ∈ LSPolytope r P` lies in `InUnitCube x`. -/
theorem lsPolytope_inUnitCube {n : Nat} :
    ∀ (r : Nat) (P : PolySystem n) (x : Fin n → ℚ), LSPolytope r P x → InUnitCube x
  | 0, _, _, hx => hx.1
  | r + 1, P, x, ⟨Y, hY⟩ => by
      have h0 : InConePoly (LSPolytope r P) 1 x := by
        simpa [hY.norm_zero, (hY.diag_eq _).2.1] using hY.col_zero
      have hsub := h0.2.2 zero_lt_one
      have hunit : (fun i => x i / (1 : ℚ)) = x := funext fun i => div_one (x i)
      rw [hunit] at hsub
      exact lsPolytope_inUnitCube r P x hsub

/-- Monotonicity of `LSPolytope`: `LSPolytope (r + 1) P x → LSPolytope r P x`. -/
theorem lsPolytope_succ_subset {n : Nat} (r : Nat) (P : PolySystem n) (x : Fin n → ℚ)
    (hx : LSPolytope (r + 1) P x) : LSPolytope r P x := by
  obtain ⟨Y, hY⟩ := hx
  have h0 : InConePoly (LSPolytope r P) 1 x := by
    simpa [hY.norm_zero, (hY.diag_eq _).2.1] using hY.col_zero
  have hsub := h0.2.2 zero_lt_one
  have hunit : (fun i => x i / (1 : ℚ)) = x := funext fun i => div_one (x i)
  rwa [hunit] at hsub

/-- Monotonicity of `LSPolytope` across arbitrary round counts `k ≤ r`. -/
theorem lsPolytope_mono_le {n : Nat} {k r : Nat} (hkr : k ≤ r) (P : PolySystem n)
    (x : Fin n → ℚ) (hx : LSPolytope r P x) : LSPolytope k P x := by
  induction r with
  | zero =>
      have hk : k = 0 := Nat.le_zero.mp hkr
      subst hk; exact hx
  | succ r' ih =>
      rcases Nat.lt_or_eq_of_le hkr with hlt | rfl
      · exact ih (Nat.le_of_lt_succ hlt) (lsPolytope_succ_subset r' P x hx)
      · exact hx

/-- Degree-`2` symmetric moment evaluation `evalMomentQ Y p` of `p : QMLPoly n` on `Y`. -/
def evalMomentQ {n : Nat} (Y : Fin (n + 1) → Fin (n + 1) → ℚ) (p : QMLPoly n) : ℚ :=
  p.coeff (Monomial.one n) * Y 0 0 +
    ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * Y 0 i.succ) +
    ratSum (listOrderedPairs (List.finRange n))
      (fun ij => p.coeff ((Monomial.var ij.1).mul (Monomial.var ij.2)) * Y ij.1.succ ij.2.succ)

/-- `evalMomentQ Y` respects `QMLPoly.Equiv`. -/
theorem evalMomentQ_eq_of_equiv {n : Nat} (Y : Fin (n + 1) → Fin (n + 1) → ℚ)
    {p q : QMLPoly n} (h : p.Equiv q) : evalMomentQ Y p = evalMomentQ Y q := by
  dsimp only [evalMomentQ]
  rw [h (Monomial.one n)]
  congr 1
  · congr 1
    exact ratSum_congr fun i _ => by rw [h (Monomial.var i)]
  · exact ratSum_congr fun ij _ => by rw [h ((Monomial.var ij.1).mul (Monomial.var ij.2))]

/-- Additivity of `evalMomentQ Y`. -/
theorem evalMomentQ_add {n : Nat} (Y : Fin (n + 1) → Fin (n + 1) → ℚ) (p q : QMLPoly n) :
    evalMomentQ Y (p.add q) = evalMomentQ Y p + evalMomentQ Y q := by
  dsimp only [evalMomentQ]
  simp only [QMLPoly.coeff_add]
  have h1 : ratSum (List.finRange n)
      (fun i => (p.coeff (Monomial.var i) + q.coeff (Monomial.var i)) * Y 0 i.succ) =
      ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * Y 0 i.succ) +
      ratSum (List.finRange n) (fun i => q.coeff (Monomial.var i) * Y 0 i.succ) := by
    rw [← ratSum_add]; exact ratSum_congr fun i _ => by ring
  have h2 : ratSum (listOrderedPairs (List.finRange n))
      (fun ij => (p.coeff ((Monomial.var ij.1).mul (Monomial.var ij.2)) +
        q.coeff ((Monomial.var ij.1).mul (Monomial.var ij.2))) * Y ij.1.succ ij.2.succ) =
      ratSum (listOrderedPairs (List.finRange n))
        (fun ij => p.coeff ((Monomial.var ij.1).mul (Monomial.var ij.2)) * Y ij.1.succ ij.2.succ) +
      ratSum (listOrderedPairs (List.finRange n))
        (fun ij => q.coeff ((Monomial.var ij.1).mul (Monomial.var ij.2)) * Y ij.1.succ ij.2.succ) := by
    rw [← ratSum_add]; exact ratSum_congr fun ij _ => by ring
  rw [h1, h2]
  ring

/-- Scalar homogeneity of `evalMomentQ Y`. -/
theorem evalMomentQ_scale {n : Nat} (Y : Fin (n + 1) → Fin (n + 1) → ℚ) (c : ℚ)
    (p : QMLPoly n) : evalMomentQ Y (p.scale c) = c * evalMomentQ Y p := by
  dsimp only [evalMomentQ]
  simp only [QMLPoly.coeff_scale]
  have h1 : ratSum (List.finRange n) (fun i => c * p.coeff (Monomial.var i) * Y 0 i.succ) =
      c * ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * Y 0 i.succ) := by
    rw [← ratSum_mul_left]; exact ratSum_congr fun i _ => by ring
  have h2 : ratSum (listOrderedPairs (List.finRange n))
      (fun ij => c * p.coeff ((Monomial.var ij.1).mul (Monomial.var ij.2)) * Y ij.1.succ ij.2.succ) =
      c * ratSum (listOrderedPairs (List.finRange n))
        (fun ij => p.coeff ((Monomial.var ij.1).mul (Monomial.var ij.2)) * Y ij.1.succ ij.2.succ) := by
    rw [← ratSum_mul_left]; exact ratSum_congr fun ij _ => by ring
  rw [h1, h2]
  ring

private theorem var_mul_var_deg_two {n : Nat} {i j : Fin n} (hlt : i.val < j.val) :
    ((Monomial.var i).mul (Monomial.var j)).deg = 2 := by
  have hmem : ∀ w : Fin n, w ∈ ((Monomial.var i).mul (Monomial.var j)).vars ↔ w = i ∨ w = j := by
    intro w
    rw [Monomial.mem_mul]
    simp [Monomial.var]
  have hnd : ((Monomial.var i).mul (Monomial.var j)).vars.Nodup :=
    nodup_of_isMonoSorted ((Monomial.var i).mul (Monomial.var j)).sorted
  have hlen : ((Monomial.var i).mul (Monomial.var j)).vars.length = 2 := by
    have hperm : ((Monomial.var i).mul (Monomial.var j)).vars.Perm [i, j] := by
      refine List.perm_ext_iff_of_nodup hnd ?_ |>.mpr ?_
      · exact List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_singleton.mp h with heq; subst heq; omega, List.nodup_singleton _⟩
      · intro w; simp [hmem]
    simpa using hperm.length_eq
  exact hlen

/-- For `qmlSemDeg p ≤ 1`, `evalMomentQ Y p` agrees with `evalPointQ y p` whenever
`Y 0 0 = 1` and `Y 0 i.succ = y i`. -/
theorem evalMomentQ_of_semDeg_le_one {n : Nat} {Y : Fin (n + 1) → Fin (n + 1) → ℚ}
    {y : Fin n → ℚ} (h0 : Y 0 0 = 1) (hrow : ∀ i : Fin n, Y 0 i.succ = y i)
    {p : QMLPoly n} (hp : qmlSemDeg p ≤ 1) : evalMomentQ Y p = evalPointQ y p := by
  have hp_eq := qmlPoly_semDeg_le_one_equiv_affineForm hp
  rw [evalMomentQ_eq_of_equiv Y hp_eq, evalPointQ_eq_of_equiv y hp_eq]
  dsimp only [evalMomentQ, evalPointQ]
  have h2 : ratSum (listOrderedPairs (List.finRange n))
      (fun ij => (AffineForm.ofQMLPoly p).toQMLPoly.coeff
        ((Monomial.var ij.1).mul (Monomial.var ij.2)) * Y ij.1.succ ij.2.succ) = 0 := by
    refine ratSum_zero_of_all fun ij hij => ?_
    have hlt := mem_listOrderedPairs_of_pairwise (pairwise_lt_finRange n) hij
    have hd2 := var_mul_var_deg_two hlt
    have hzero : (AffineForm.ofQMLPoly p).toQMLPoly.coeff
        ((Monomial.var ij.1).mul (Monomial.var ij.2)) = 0 := by
      by_contra hnz
      have hdm := QMLPoly.deg_le_maxDeg_of_coeff_ne_zero hnz
      have hmax := AffineForm.toQMLPoly_maxDeg_le (AffineForm.ofQMLPoly p)
      omega
    simp [hzero]
  rw [h2, add_zero, h0, mul_one]
  congr 1
  exact ratSum_congr fun i _ => by rw [hrow i, mul_comm]

private theorem evalPointQ_inConePoly {n : Nat} {K : (Fin n → ℚ) → Prop}
    {c₀ : ℚ} {c : Fin n → ℚ} (hcone : InConePoly K c₀ c)
    {p : QMLPoly n} (hK : ∀ z, K z → 0 ≤ evalPointQ z p) :
    0 ≤ c₀ * p.coeff (Monomial.one n) +
      ratSum (List.finRange n) (fun i => c i * p.coeff (Monomial.var i)) := by
  rcases eq_or_lt_of_le hcone.1 with hc0 | hc0_pos
  · have hc_zero : ∀ i, c i = 0 := fun i => by
      have hci := hcone.2.1 i
      linarith
    have hsum0 : ratSum (List.finRange n) (fun i => c i * p.coeff (Monomial.var i)) = 0 :=
      ratSum_zero_of_all fun i _ => by simp [hc_zero i]
    rw [← hc0, zero_mul, hsum0, add_zero]
  · have hkz := hK (fun i => c i / c₀) (hcone.2.2 hc0_pos)
    dsimp only [evalPointQ] at hkz
    have hne : c₀ ≠ 0 := ne_of_gt hc0_pos
    have hmul : 0 ≤ c₀ * (p.coeff (Monomial.one n) +
        ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * (c i / c₀))) :=
      mul_nonneg hcone.1 hkz
    have heq : c₀ * (p.coeff (Monomial.one n) +
        ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * (c i / c₀))) =
        c₀ * p.coeff (Monomial.one n) +
          ratSum (List.finRange n) (fun i => c i * p.coeff (Monomial.var i)) := by
      rw [mul_add, ← ratSum_mul_left]
      congr 1
      refine ratSum_congr fun i _ => ?_
      field_simp [hne]
    rwa [← heq]

/-- Helper evaluating `evalMomentQ Y ((QMLPoly.ofLit l).mul p)` via column `l` of symmetric
moment matrix `Y` (`qmlSemDeg p ≤ 1`). -/
theorem evalMomentQ_liftLit_of_semDeg_le_one {n : Nat}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ}
    (hsym : ∀ a b, Y a b = Y b a) (h0 : Y 0 0 = 1)
    (hdiag : ∀ i : Fin n, Y 0 i.succ = y i ∧ Y i.succ 0 = y i ∧ Y i.succ i.succ = y i)
    (l : Lit n) {p : QMLPoly n} (hp : qmlSemDeg p ≤ 1) :
    evalMomentQ Y ((QMLPoly.ofLit l).mul p) =
      if l.sign then
        Y 0 l.var.succ * p.coeff (Monomial.one n) +
          ratSum (List.finRange n) (fun i => Y i.succ l.var.succ * p.coeff (Monomial.var i))
      else
        (1 - Y 0 l.var.succ) * p.coeff (Monomial.one n) +
          ratSum (List.finRange n)
            (fun i => (Y i.succ 0 - Y i.succ l.var.succ) * p.coeff (Monomial.var i)) := by
  let f := AffineForm.ofQMLPoly p
  have hp_eq : p.Equiv f.toQMLPoly := qmlPoly_semDeg_le_one_equiv_affineForm hp
  have hp_one : p.coeff (Monomial.one n) = f.const := rfl
  have hp_var : ∀ i : Fin n, p.coeff (Monomial.var i) = f.coeff i := fun _ => rfl
  have hpair_nodup : (listOrderedPairs (List.finRange n)).Nodup := by
    have hgen : ∀ xs : List (Fin n), xs.Pairwise (·.val < ·.val) →
        (listOrderedPairs xs).Nodup := by
      intro xs hpw
      induction xs with
      | nil => simp [listOrderedPairs]
      | cons x rest ih =>
          obtain ⟨hx, hr⟩ := List.pairwise_cons.mp hpw
          dsimp only [listOrderedPairs]
          rw [List.nodup_append]
          have hpw_ne : rest.Pairwise (· ≠ ·) :=
            hr.imp fun {a b} (hab : a.val < b.val) (heq : a = b) => by
              subst heq; exact Nat.lt_irrefl _ hab
          have hnd_rest : rest.Nodup := List.nodup_iff_pairwise_ne.mpr hpw_ne
          refine ⟨List.Nodup.map (fun a b h => by cases h; rfl) hnd_rest, ih hr, ?_⟩
          intro ⟨u, v⟩ hm1 ⟨u₂, v₂⟩ hm2 heq_pair
          rcases Prod.mk.inj heq_pair with ⟨rfl, rfl⟩
          simp only [List.mem_map] at hm1
          obtain ⟨w, _, heq⟩ := hm1
          have hw : x = u ∧ w = v := Prod.mk.inj heq
          rcases hw with ⟨rfl, rfl⟩
          have hmem_fst : ∀ ys : List (Fin n), ∀ q ∈ listOrderedPairs ys, q.1 ∈ ys := by
            intro ys q hq
            induction ys with
            | nil => cases hq
            | cons a as ihy =>
                simp only [listOrderedPairs, List.mem_append, List.mem_map] at hq
                rcases hq with ⟨b, _, heqb⟩ | hpr
                · cases heqb; exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ihy hpr)
          have hlt := hx x (hmem_fst rest (x, w) hm2)
          exact Nat.lt_irrefl _ hlt
    exact hgen (List.finRange n) (pairwise_lt_finRange n)
  have hpair_mem : ∀ u v : Fin n, u.val < v.val → (u, v) ∈ listOrderedPairs (List.finRange n) := by
    have hgen : ∀ (xs : List (Fin n)) (u v : Fin n),
        xs.Pairwise (·.val < ·.val) → u ∈ xs → v ∈ xs → u.val < v.val →
        (u, v) ∈ listOrderedPairs xs := by
      intro xs u v hpw hu hv huv
      induction xs with
      | nil => cases hu
      | cons x rest ih =>
          obtain ⟨hx, hr⟩ := List.pairwise_cons.mp hpw
          simp only [listOrderedPairs, List.mem_append, List.mem_map]
          rcases List.mem_cons.mp hu with rfl | hu'
          · left
            rcases List.mem_cons.mp hv with hve | hv'
            · subst hve; omega
            · exact ⟨v, hv', rfl⟩
          · right
            rcases List.mem_cons.mp hv with hve | hv'
            · subst hve; have hlt' := hx u hu'; omega
            · exact ih hr hu' hv'
    exact fun u v huv => hgen (List.finRange n) u v (pairwise_lt_finRange n)
      (List.mem_finRange u) (List.mem_finRange v) huv
  have hx_mul : ∀ (v : Fin n),
      evalMomentQ Y ((QMLPoly.var v).mul p) =
        Y 0 v.succ * p.coeff (Monomial.one n) +
          ratSum (List.finRange n) (fun i => Y i.succ v.succ * p.coeff (Monomial.var i)) := by
    intro v
    have heq_m : ((QMLPoly.var v).mul p).Equiv ((QMLPoly.var v).mul f.toQMLPoly) :=
      QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) hp_eq
    rw [evalMomentQ_eq_of_equiv Y heq_m, hp_one]
    simp only [hp_var]
    have hvar_eq_one : ∀ u : Fin n, Monomial.var u ≠ Monomial.one n := fun u h => by
      have := congrArg Monomial.deg h; simp [Monomial.var, Monomial.one, Monomial.deg] at this
    have hpair_eq_one : ∀ u w : Fin n, u.val < w.val →
        (Monomial.var u).mul (Monomial.var w) ≠ Monomial.one n := fun u w huv h => by
      have := congrArg Monomial.deg h
      rw [var_mul_var_deg_two huv] at this
      simp [Monomial.one, Monomial.deg] at this
    have hpair_eq_var : ∀ u w t : Fin n, u.val < w.val →
        (Monomial.var u).mul (Monomial.var w) ≠ Monomial.var t := fun u w t huv h => by
      have := congrArg Monomial.deg h
      rw [var_mul_var_deg_two huv] at this
      simp [Monomial.var, Monomial.deg] at this
    have hmul_coeff : ∀ m : Monomial n,
        ((QMLPoly.var v).mul f.toQMLPoly).coeff m =
          (if Monomial.var v = m then f.const else 0) +
            ratSum (List.finRange n)
              (fun j => if (Monomial.var v).mul (Monomial.var j) = m then f.coeff j else 0) := by
      intro m
      have hdecomp : f.toQMLPoly.Equiv
          ((QMLPoly.const n f.const).add
            ((List.finRange n).foldr (fun j acc => ((QMLPoly.var j).scale (f.coeff j)).add acc)
              (QMLPoly.zero n))) := by
        refine qmlPoly_equiv_of_forall_eval fun a => ?_
        rw [f.toQMLPoly_evalQ, QMLPoly.evalQ_add, QMLPoly.evalQ_const]
        dsimp only [AffineForm.evalQ]
        congr 1
        induction (List.finRange n) with
        | nil => simp
        | cons j rest ih =>
            simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, ratSum_cons, ih]
            have hvj : (QMLPoly.var j).evalQ a = if a j then 1 else 0 := by
              simp [QMLPoly.var, QMLPoly.evalQ, monoEvalQ, Monomial.eval, Monomial.var]
            rw [hvj]
            by_cases haj : a j = true <;> simp [haj]
      have hm2 := QMLPoly.equiv_mul (QMLPoly.Equiv.refl (QMLPoly.var v)) hdecomp m
      rw [hm2]
      rw [QMLPoly.mul_add_equiv _ _ _ m, QMLPoly.coeff_add]
      congr 1
      · by_cases hfc : f.const = 0
        · simp [hfc, QMLPoly.const, QMLPoly.coeff_mul, QMLPoly.var, ratSum]
        · simp [hfc, QMLPoly.const, QMLPoly.var, QMLPoly.coeff_mul, ratSum, Monomial.mul_one]
      · induction (List.finRange n) with
        | nil => simp [QMLPoly.coeff_mul, QMLPoly.zero, QMLPoly.var, ratSum]
        | cons j rest ih =>
            simp only [List.foldr_cons, ratSum_cons]
            rw [QMLPoly.mul_add_equiv _ _ _ m, QMLPoly.coeff_add, ih]
            congr 1
            rw [QMLPoly.mul_scale_equiv _ _ _ m, QMLPoly.coeff_scale]
            simp only [QMLPoly.var, QMLPoly.coeff_mul, ratSum_cons, ratSum_nil, add_zero]
            split_ifs <;> ring
    dsimp only [evalMomentQ]
    have hc_one : ((QMLPoly.var v).mul f.toQMLPoly).coeff (Monomial.one n) = 0 := by
      rw [hmul_coeff (Monomial.one n)]
      have hv1 : Monomial.var v ≠ Monomial.one n := hvar_eq_one v
      simp only [hv1, ↓reduceIte, zero_add]
      refine ratSum_zero_of_all fun j _ => ?_
      by_cases hvj : v = j
      · subst hvj
        have hvv : (Monomial.var v).mul (Monomial.var v) = Monomial.var v := by simp
        simp [hvv, hvar_eq_one v]
      · have hne : (Monomial.var v).mul (Monomial.var j) ≠ Monomial.one n := by
          rcases lt_or_gt_of_ne (fun h => hvj (Fin.ext h)) with hlt | hlt
          · exact hpair_eq_one v j hlt
          · rw [Monomial.mul_comm]; exact hpair_eq_one j v hlt
        simp [hne]
    rw [hc_one, zero_mul, zero_add]
    have hvar_part : ratSum (List.finRange n)
        (fun i => ((QMLPoly.var v).mul f.toQMLPoly).coeff (Monomial.var i) * Y 0 i.succ) =
        f.const * Y 0 v.succ + f.coeff v * Y v.succ v.succ := by
      have hsingle : ∀ i : Fin n,
          ((QMLPoly.var v).mul f.toQMLPoly).coeff (Monomial.var i) =
            if i = v then f.const + f.coeff v else 0 := by
        intro i
        rw [hmul_coeff (Monomial.var i)]
        by_cases hiv : i = v
        · subst hiv
          simp only [↓reduceIte]
          have hsum_v : ratSum (List.finRange n)
              (fun j => if (Monomial.var i).mul (Monomial.var j) = Monomial.var i then f.coeff j else 0) =
              f.coeff i := by
            have hcon : ∀ j : Fin n,
                (if (Monomial.var i).mul (Monomial.var j) = Monomial.var i then f.coeff j else 0) =
                if j = i then f.coeff j else 0 := by
              intro j
              by_cases hji : j = i
              · subst hji; simp
              · have hne_mul : (Monomial.var i).mul (Monomial.var j) ≠ Monomial.var i := by
                  rcases lt_or_gt_of_ne (fun h => hji (Fin.ext h)) with hlt | hlt
                  · rw [Monomial.mul_comm]; exact hpair_eq_var j i i hlt
                  · exact hpair_eq_var i j i hlt
                simp [hji, hne_mul]
            rw [ratSum_congr (fun j _ => hcon j)]
            exact ratSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange i) f.coeff
          rw [hsum_v]
        · have hne_v : Monomial.var v ≠ Monomial.var i := fun h => hiv (by
            have := congrArg Monomial.vars h; simp [Monomial.var] at this; exact this.symm)
          simp only [hne_v, hiv, ↓reduceIte, zero_add]
          refine ratSum_zero_of_all fun j _ => ?_
          by_cases hvj : v = j
          · subst hvj; simp [hne_v]
          · rcases lt_or_gt_of_ne (fun h => hvj (Fin.ext h)) with hlt | hlt
            · simp [hpair_eq_var v j i hlt]
            · rw [Monomial.mul_comm]; simp [hpair_eq_var j v i hlt]
      rw [ratSum_congr (fun i _ => by rw [hsingle i])]
      have hcon2 : ∀ i : Fin n,
          (if i = v then f.const + f.coeff v else 0) * Y 0 i.succ =
            if i = v then (f.const + f.coeff v) * Y 0 i.succ else 0 := by
        intro i; split_ifs <;> ring
      rw [ratSum_congr (fun i _ => hcon2 i)]
      rw [ratSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange v)
        (fun i => (f.const + f.coeff v) * Y 0 i.succ)]
      rw [(hdiag v).1, (hdiag v).2.2]
      ring
    have hpair_part : ratSum (listOrderedPairs (List.finRange n))
        (fun ij => ((QMLPoly.var v).mul f.toQMLPoly).coeff ((Monomial.var ij.1).mul (Monomial.var ij.2)) *
          Y ij.1.succ ij.2.succ) =
        ratSum (List.finRange n) (fun i => if i = v then 0 else f.coeff i * Y i.succ v.succ) := by
      have hcoeff_ij : ∀ ij ∈ listOrderedPairs (List.finRange n),
          ((QMLPoly.var v).mul f.toQMLPoly).coeff ((Monomial.var ij.1).mul (Monomial.var ij.2)) =
            if ij.1 = v then f.coeff ij.2 else if ij.2 = v then f.coeff ij.1 else 0 := by
        rintro ⟨i₁, i₂⟩ hij
        have hlt_ij : i₁.val < i₂.val :=
          mem_listOrderedPairs_of_pairwise (pairwise_lt_finRange n) hij
        have hm_eq : ∀ u w : Fin n, u.val < w.val →
            (((Monomial.var u).mul (Monomial.var w) = (Monomial.var i₁).mul (Monomial.var i₂)) ↔
              (u = i₁ ∧ w = i₂)) := by
          intro u w huw
          constructor
          · intro h
            have hm1 : u ∈ ((Monomial.var i₁).mul (Monomial.var i₂)).vars := by
              rw [← h, Monomial.mem_mul]; left; simp [Monomial.var]
            have hm2 : w ∈ ((Monomial.var i₁).mul (Monomial.var i₂)).vars := by
              rw [← h, Monomial.mem_mul]; right; simp [Monomial.var]
            rw [Monomial.mem_mul] at hm1 hm2
            simp only [Monomial.var, List.mem_singleton] at hm1 hm2
            rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> omega
          · rintro ⟨rfl, rfl⟩; rfl
        rw [hmul_coeff]
        have hne_v : Monomial.var v ≠ (Monomial.var i₁).mul (Monomial.var i₂) :=
          fun h => hpair_eq_var i₁ i₂ v hlt_ij h.symm
        simp only [hne_v, ↓reduceIte, zero_add]
        have hsum_j : ∀ (j : Fin n),
            (if (Monomial.var v).mul (Monomial.var j) = (Monomial.var i₁).mul (Monomial.var i₂)
              then f.coeff j else 0) =
            if (v = i₁ ∧ j = i₂) ∨ (v = i₂ ∧ j = i₁) then f.coeff j else 0 := by
          intro j
          by_cases hvj : v = j
          · subst hvj
            have hvv : (Monomial.var v).mul (Monomial.var v) = Monomial.var v := by simp
            have hne1 : Monomial.var v ≠ (Monomial.var i₁).mul (Monomial.var i₂) :=
              fun h => hpair_eq_var i₁ i₂ v hlt_ij h.symm
            have hne2 : ¬ ((v = i₁ ∧ v = i₂) ∨ (v = i₂ ∧ v = i₁)) := by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
            simp [hvv, hne1, hne2]
          · rcases lt_or_gt_of_ne (fun h => hvj (Fin.ext h)) with hlt_vj | hlt_vj
            · rw [if_congr (hm_eq v j hlt_vj) rfl rfl]
              have hno : ¬ (v = i₂ ∧ j = i₁) := by rintro ⟨rfl, rfl⟩; omega
              simp [hno]
            · rw [Monomial.mul_comm, if_congr (hm_eq j v hlt_vj) rfl rfl]
              have hno : ¬ (v = i₁ ∧ j = i₂) := by rintro ⟨rfl, rfl⟩; omega
              have hiff : (j = i₁ ∧ v = i₂) ↔ (v = i₂ ∧ j = i₁) := and_comm
              simp [hiff, hno]
        rw [ratSum_congr (fun j _ => hsum_j j)]
        by_cases h1 : i₁ = v
        · subst h1
          have hcon2 : ∀ j : Fin n,
              (if (i₁ = i₁ ∧ j = i₂) ∨ (i₁ = i₂ ∧ j = i₁) then f.coeff j else 0) =
              if j = i₂ then f.coeff j else 0 := by
            intro j
            have hne : i₁ ≠ i₂ := fun h => by subst h; omega
            simp [hne]
          rw [ratSum_congr (fun j _ => hcon2 j),
            ratSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange i₂) f.coeff]
          simp
        · by_cases h2 : i₂ = v
          · subst h2
            have hcon2 : ∀ j : Fin n,
                (if (i₂ = i₁ ∧ j = i₂) ∨ (i₂ = i₂ ∧ j = i₁) then f.coeff j else 0) =
                if j = i₁ then f.coeff j else 0 := by
              intro j
              have hne : i₂ ≠ i₁ := fun h => by subst h; omega
              simp [hne]
            rw [ratSum_congr (fun j _ => hcon2 j),
              ratSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange i₁) f.coeff]
            simp [h1]
          · simp only [h1, ↓reduceIte, h2]
            exact ratSum_zero_of_all fun j _ => by simp [Ne.symm h1, Ne.symm h2]
      have hterm_congr : ratSum (listOrderedPairs (List.finRange n))
          (fun ij => ((QMLPoly.var v).mul f.toQMLPoly).coeff ((Monomial.var ij.1).mul (Monomial.var ij.2)) *
            Y ij.1.succ ij.2.succ) =
          ratSum (listOrderedPairs (List.finRange n))
            (fun ij => (if ij.1 = v then f.coeff ij.2 * Y ij.2.succ ij.1.succ
              else if ij.2 = v then f.coeff ij.1 * Y ij.1.succ ij.2.succ else 0)) := by
        refine ratSum_congr fun ij hij => ?_
        rw [hcoeff_ij ij hij]
        by_cases h1 : ij.1 = v
        · simp only [h1, ↓reduceIte, hsym v.succ ij.2.succ]
        · by_cases h2 : ij.2 = v <;> simp [h1, h2]
      rw [hterm_congr]
      have hmatch : ∀ i : Fin n, i ≠ v →
          ratSum (listOrderedPairs (List.finRange n))
            (fun ij => if ij = (if i.val < v.val then (i, v) else (v, i))
              then f.coeff i * Y i.succ v.succ else 0) =
            f.coeff i * Y i.succ v.succ := by
        intro i hiv
        let tgt : Fin n × Fin n := if i.val < v.val then (i, v) else (v, i)
        have htgt_mem : tgt ∈ listOrderedPairs (List.finRange n) := by
          dsimp only [tgt]
          rcases lt_or_gt_of_ne (fun h => hiv (Fin.ext h)) with hlt | hlt
          · simp only [hlt, ↓reduceIte]; exact hpair_mem i v hlt
          · have hni : ¬ i.val < v.val := by omega
            simp only [hni, ↓reduceIte]; exact hpair_mem v i hlt
        exact ratSum_ite_eq_of_nodup hpair_nodup htgt_mem (fun _ => f.coeff i * Y i.succ v.succ)
      have hsum_swap : ∀ (ps : List (Fin n × Fin n)),
          (∀ p ∈ ps, p.1.val < p.2.val) →
          ratSum ps (fun ij => if ij.1 = v then f.coeff ij.2 * Y ij.2.succ ij.1.succ
            else if ij.2 = v then f.coeff ij.1 * Y ij.1.succ ij.2.succ else 0) =
          ratSum (List.finRange n) (fun i =>
            if i = v then 0 else ratSum ps (fun ij =>
              if ij = (if i.val < v.val then (i, v) else (v, i))
              then f.coeff i * Y i.succ v.succ else 0)) := by
        intro ps hlt_ps
        induction ps with
        | nil =>
            simp only [ratSum_nil]
            exact (ratSum_zero_of_all fun i _ => by split_ifs <;> rfl).symm
        | cons q qs ih =>
            have hq_lt := hlt_ps q List.mem_cons_self
            have hqs_lt : ∀ p ∈ qs, p.1.val < p.2.val := fun p hp => hlt_ps p (List.mem_cons_of_mem _ hp)
            rw [ratSum_cons, ih hqs_lt]
            have hsplit : ratSum (List.finRange n) (fun i =>
                if i = v then 0 else ratSum (q :: qs) (fun ij =>
                  if ij = (if i.val < v.val then (i, v) else (v, i))
                  then f.coeff i * Y i.succ v.succ else 0)) =
                ratSum (List.finRange n) (fun i =>
                  (if i = v then 0 else
                    if q = (if i.val < v.val then (i, v) else (v, i))
                    then f.coeff i * Y i.succ v.succ else 0) +
                  (if i = v then 0 else ratSum qs (fun ij =>
                    if ij = (if i.val < v.val then (i, v) else (v, i))
                    then f.coeff i * Y i.succ v.succ else 0))) := by
              refine ratSum_congr fun i _ => ?_
              by_cases hiv : i = v
              · simp [hiv]
              · simp [hiv, ratSum_cons]
            rw [hsplit, ratSum_add]
            congr 1
            by_cases h1 : q.1 = v
            · have hne2 : q.2 ≠ v := fun h => by
                have hv := congrArg Fin.val h; have h1v := congrArg Fin.val h1; omega
              have hq_eq : ratSum (List.finRange n) (fun i => if i = v then 0 else
                  if q = (if i.val < v.val then (i, v) else (v, i))
                  then f.coeff i * Y i.succ v.succ else 0) =
                  f.coeff q.2 * Y q.2.succ q.1.succ := by
                have hcon : ∀ i : Fin n,
                    (if i = v then 0 else
                      if q = (if i.val < v.val then (i, v) else (v, i))
                      then f.coeff i * Y i.succ v.succ else 0) =
                    if i = q.2 then f.coeff i * Y i.succ v.succ else 0 := by
                  intro i
                  by_cases hiv : i = v
                  · simp [hiv, hne2.symm]
                  · by_cases hiq : i = q.2
                    · subst hiq
                      have hni : ¬ q.2.val < v.val := by
                        have h1v := congrArg Fin.val h1
                        omega
                      have hq_eq' : q = (v, q.2) := Prod.ext h1 rfl
                      rw [hq_eq']
                      simp only [hiv, hni, ↓reduceIte]
                    · have hno : q ≠ (if i.val < v.val then (i, v) else (v, i)) := by
                        split_ifs <;> intro heq
                        · have hq1 := congrArg Prod.fst heq; rw [h1] at hq1; exact hiv hq1.symm
                        · have hq2 := congrArg Prod.snd heq; exact hiq hq2.symm
                      simp only [hiv, hiq, hno, ↓reduceIte]
                rw [ratSum_congr (fun i _ => hcon i),
                  ratSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange q.2)
                    (fun i => f.coeff i * Y i.succ v.succ), h1]
              simp only [hq_eq, h1, ↓reduceIte]
            · by_cases h2 : q.2 = v
              · have hne1 : q.1 ≠ v := fun h => by
                  have hv := congrArg Fin.val h; have h2v := congrArg Fin.val h2; omega
                have hq_eq : ratSum (List.finRange n) (fun i => if i = v then 0 else
                    if q = (if i.val < v.val then (i, v) else (v, i))
                    then f.coeff i * Y i.succ v.succ else 0) =
                    f.coeff q.1 * Y q.1.succ q.2.succ := by
                  have hcon : ∀ i : Fin n,
                      (if i = v then 0 else
                        if q = (if i.val < v.val then (i, v) else (v, i))
                        then f.coeff i * Y i.succ v.succ else 0) =
                      if i = q.1 then f.coeff i * Y i.succ v.succ else 0 := by
                    intro i
                    by_cases hiv : i = v
                    · simp [hiv, hne1.symm]
                    · by_cases hiq : i = q.1
                      · subst hiq
                        have hlti : q.1.val < v.val := by
                          have h2v := congrArg Fin.val h2
                          omega
                        have hq_eq' : q = (q.1, v) := Prod.ext rfl h2
                        rw [hq_eq']
                        simp only [hiv, hlti, ↓reduceIte]
                      · have hno : q ≠ (if i.val < v.val then (i, v) else (v, i)) := by
                          split_ifs <;> intro heq
                          · have hq1 := congrArg Prod.fst heq; exact hiq hq1.symm
                          · have hq2 := congrArg Prod.snd heq; rw [h2] at hq2; exact hiv hq2.symm
                        simp only [hiv, hiq, hno, ↓reduceIte]
                  rw [ratSum_congr (fun i _ => hcon i),
                    ratSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange q.1)
                      (fun i => f.coeff i * Y i.succ v.succ), h2]
                simp only [hq_eq, h1, ↓reduceIte, h2]
              · have hz : ratSum (List.finRange n) (fun i => if i = v then 0 else
                    if q = (if i.val < v.val then (i, v) else (v, i))
                    then f.coeff i * Y i.succ v.succ else 0) = 0 :=
                  ratSum_zero_of_all fun i _ => by
                    by_cases hiv : i = v
                    · simp [hiv]
                    · have hno : q ≠ (if i.val < v.val then (i, v) else (v, i)) := by
                        split_ifs <;> intro heq
                        · have hq2 := congrArg Prod.snd heq; exact h2 hq2
                        · have hq1 := congrArg Prod.fst heq; exact h1 hq1
                      simp only [hiv, hno, ↓reduceIte]
                simp only [hz, h1, ↓reduceIte, h2]
      rw [hsum_swap _ (fun p hp => mem_listOrderedPairs_of_pairwise (pairwise_lt_finRange n) hp)]
      refine ratSum_congr fun i _ => ?_
      by_cases hiv : i = v
      · simp [hiv]
      · simp only [hiv, ↓reduceIte, hmatch i hiv]
    rw [hvar_part, hpair_part]
    have hsplit_v : ratSum (List.finRange n) (fun i => Y i.succ v.succ * f.coeff i) =
        f.coeff v * Y v.succ v.succ +
        ratSum (List.finRange n) (fun i => if i = v then 0 else f.coeff i * Y i.succ v.succ) := by
      have hadd : ratSum (List.finRange n) (fun i => Y i.succ v.succ * f.coeff i) =
          ratSum (List.finRange n) (fun i => if i = v then Y i.succ v.succ * f.coeff i else 0) +
          ratSum (List.finRange n) (fun i => if i = v then 0 else f.coeff i * Y i.succ v.succ) := by
        rw [← ratSum_add]
        refine ratSum_congr fun i _ => ?_
        split_ifs <;> ring
      rw [hadd, ratSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange v)
        (fun i => Y i.succ v.succ * f.coeff i)]
      ring
    rw [hsplit_v]
    ring
  by_cases hs : l.sign = true
  · simp only [hs, ↓reduceIte]
    have hl : QMLPoly.ofLit l = QMLPoly.var l.var := by
      rw [QMLPoly.ofLit]
      dsimp only [litPoly, QMLPoly.var]
      simp [hs]
      rfl
    rw [hl]
    exact hx_mul l.var
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    have hl : (QMLPoly.ofLit l).Equiv ((QMLPoly.one n).add ((QMLPoly.var l.var).scale (-1))) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_one, QMLPoly.evalQ_scale, QMLPoly.ofLit,
        QMLPoly.evalQ_ofMLPoly, litPoly_eval]
      have hv : (QMLPoly.var l.var).evalQ a = if a l.var then 1 else 0 := by
        simp [QMLPoly.var, QMLPoly.evalQ, monoEvalQ, Monomial.eval, Monomial.var]
      rw [hv]
      have hsf : l.sign = false := Bool.eq_false_iff.mpr hs
      by_cases ha : a l.var = true <;> simp [Lit.eval, hsf, ha]
    have heq_sub : ((QMLPoly.ofLit l).mul p).Equiv
        (p.add (((QMLPoly.var l.var).mul p).scale (-1))) := by
      refine (QMLPoly.equiv_mul hl (QMLPoly.Equiv.refl p)).trans ?_
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      simp [QMLPoly.evalQ_mul, QMLPoly.evalQ_add, QMLPoly.evalQ_scale]
      ring
    rw [evalMomentQ_eq_of_equiv Y heq_sub, evalMomentQ_add, evalMomentQ_scale,
      evalMomentQ_of_semDeg_le_one h0 (fun i => (hdiag i).1) hp, hx_mul l.var]
    dsimp only [evalPointQ]
    have hdiff : ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * y i) +
        -1 * ratSum (List.finRange n) (fun i => Y i.succ l.var.succ * p.coeff (Monomial.var i)) =
        ratSum (List.finRange n)
          (fun i => (Y i.succ 0 - Y i.succ l.var.succ) * p.coeff (Monomial.var i)) := by
      have hs1 : -1 * ratSum (List.finRange n) (fun i => Y i.succ l.var.succ * p.coeff (Monomial.var i)) =
          ratSum (List.finRange n) (fun i => -(Y i.succ l.var.succ * p.coeff (Monomial.var i))) := by
        rw [neg_one_mul, ← ratSum_neg]
      rw [hs1, ← ratSum_add]
      refine ratSum_congr fun i _ => ?_
      rw [(hdiag i).2.1]
      ring
    linarith

/-- Sequential derivation step in linear Lovász–Schrijver (`LSPS`) over `PolySystem n`
(identically structured to `LSPlusStep`, omitting `.sqCut`). -/
inductive LSPSStep (n : Nat) where
  -- Introduce a linear axiom polynomial `p ∈ axioms` (`p.maxDeg ≤ 1`) at round `0`.
  | axiomPoly (p : QMLPoly n)
  -- Introduce a hypercube literal axiom `x_v ≥ 0` or `1 - x_v ≥ 0` at round `0`.
  | axiomLit (l : Lit n)
  -- Introduce the constant positivity axiom `1 ≥ 0` at round `0`.
  | axiomOne
  -- Add two previously derived lines `i` and `j`.
  | add (i j : Nat)
  -- Multiply previously derived line `i` by a non-negative rational scalar `c ≥ 0`.
  | scale (c : ℚ) (i : Nat)
  -- Multiply a previously derived linear (`degBound ≤ 1`) line `i` by `l`, incrementing `round` by `1`.
  | liftLit (l : Lit n) (i : Nat)
  -- Project a line with `qmlSemDeg ≤ 1` back to `degBound = 1`.
  | projectLinear (i : Nat)
  deriving DecidableEq, Repr

/-- Convert any linear `LSPSStep n` into the corresponding `LSPlusStep n`. -/
def LSPSStep.toLSPlusStep {n : Nat} : LSPSStep n → LSPlusStep n
  | .axiomPoly p => .axiomPoly p
  | .axiomLit l => .axiomLit l
  | .axiomOne => .axiomOne
  | .add i j => .add i j
  | .scale c i => .scale c i
  | .liftLit l i => .liftLit l i
  | .projectLinear i => .projectLinear i

/-- Sequential execution of `LSPSStep`s (`lspsRun`). -/
def lspsRun {n : Nat} (prev : List (LSPlusLine n)) : List (LSPSStep n) → List (LSPlusLine n)
  | [] => prev
  | s :: ss => lspsRun (prev ++ [s.toLSPlusStep.evalLine prev]) ss

/-- Sequential validity of `LSPSStep`s against `axioms : List (QMLPoly n)`. -/
def lspsStepsValid {n : Nat} (axioms : List (QMLPoly n)) (prev : List (LSPlusLine n)) :
    List (LSPSStep n) → Bool
  | [] => true
  | s :: ss =>
      s.toLSPlusStep.isValid axioms prev &&
        lspsStepsValid axioms (prev ++ [s.toLSPlusStep.evalLine prev]) ss

private theorem lspsRun_eq_lsPlusRun {n : Nat} (prev : List (LSPlusLine n))
    (ss : List (LSPSStep n)) :
    lspsRun prev ss = lsPlusRun prev (ss.map LSPSStep.toLSPlusStep) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih => exact ih _

private theorem lspsStepsValid_eq {n : Nat} (axioms : List (QMLPoly n))
    (prev : List (LSPlusLine n)) (ss : List (LSPSStep n)) :
    lspsStepsValid axioms prev ss =
      lsPlusStepsValid axioms prev (ss.map LSPSStep.toLSPlusStep) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [lspsStepsValid, List.map_cons, lsPlusStepsValid, ih]

/-- Certificate witnessing derivation of `target : QMLPoly n` within `r` rounds of linear `LS`
over `PolySystem n`. -/
structure LSPSRoundDeriv {n : Nat} (P : PolySystem n) (r : Nat) (target : QMLPoly n) where
  -- Sequence of linear `LSPS` derivation steps.
  steps : List (LSPSStep n)
  -- Sequential validity of `steps`.
  valid : lspsStepsValid (polySystemToQMLAxioms P) [] steps = true
  -- Non-emptiness of `steps`.
  nonempty : steps ≠ []
  -- Final derived line is linear (`degBound ≤ 1`).
  last_linear : ((lspsRun [] steps).getD (steps.length - 1) (.zero n)).degBound ≤ 1
  -- Round bound `round ≤ r` on the final line.
  last_round_le : ((lspsRun [] steps).getD (steps.length - 1) (.zero n)).round ≤ r
  -- Final derived polynomial is equivalent to `target`.
  derives_target : ((lspsRun [] steps).getD (steps.length - 1) (.zero n)).poly.Equiv target

/-- Existence predicate for an `r`-round linear `LS` derivation of `target` from `P`. -/
def HasLSPSRoundDeriv {n : Nat} (P : PolySystem n) (r : Nat) (target : QMLPoly n) : Prop :=
  Nonempty (LSPSRoundDeriv P r target)

private theorem lspsSteps_semDeg_inv {n : Nat} {axioms : List (QMLPoly n)}
    (_hax : axioms.all (fun p => decide (p.maxDeg ≤ 1)) = true)
    (ss : List (LSPSStep n)) :
    ∀ prev : List (LSPlusLine n),
      lspsStepsValid axioms prev ss = true →
      (∀ i < prev.length, (prev.getD i (.zero n)).degBound ≤ 1 →
        qmlSemDeg (prev.getD i (.zero n)).poly ≤ 1) →
      ∀ i < (lspsRun prev ss).length,
        ((lspsRun prev ss).getD i (.zero n)).degBound ≤ 1 →
        qmlSemDeg ((lspsRun prev ss).getD i (.zero n)).poly ≤ 1 := by
  induction ss with
  | nil => intro prev _ hprev i hi hdeg; exact hprev i hi hdeg
  | cons s ss ih =>
      intro prev hv hprev i hi hdeg
      simp only [lspsStepsValid, Bool.and_eq_true] at hv
      refine ih (prev ++ [s.toLSPlusStep.evalLine prev]) hv.2 (fun k hk hkd => ?_) i hi hdeg
      rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < prev.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hkd ⊢
        exact hprev k hlt hkd
      · have heq : k = prev.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hkd ⊢
        have hsv := hv.1
        cases s with
        | axiomPoly p =>
            simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
              decide_eq_true_eq] at hsv
            exact le_trans (qmlSemDeg_le_maxDeg _) hsv.2
        | axiomLit l =>
            exact le_trans (qmlSemDeg_le_maxDeg _) (QMLPoly.maxDeg_ofLit_le l)
        | axiomOne =>
            exact qmlSemDeg_one_le
        | add a b =>
            simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
              decide_eq_true_eq] at hsv
            dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine] at hkd ⊢
            have hda : (prev.getD a (.zero n)).degBound ≤ 1 := by omega
            have hdb : (prev.getD b (.zero n)).degBound ≤ 1 := by omega
            rw [qmlSemDeg_eq_of_equiv (QMLPoly.compress_equiv _)]
            exact le_trans (qmlSemDeg_add_le _ _) (max_le (hprev a hsv.1 hda) (hprev b hsv.2 hdb))
        | scale c a =>
            simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
              decide_eq_true_eq] at hsv
            dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine] at hkd ⊢
            rw [qmlSemDeg_eq_of_equiv (QMLPoly.compress_equiv _)]
            exact le_trans (qmlSemDeg_scale_le _ _) (hprev a hsv.1 hkd)
        | liftLit l a =>
            dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine] at hkd
            omega
        | projectLinear a =>
            simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
              decide_eq_true_eq] at hsv
            dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine]
            rw [qmlSemDeg_eq_of_equiv (QMLPoly.compress_equiv _)]
            exact hsv.2

private theorem lspsRun_append {n : Nat} (prev : List (LSPlusLine n))
    (s₁ s₂ : List (LSPSStep n)) :
    lspsRun prev (s₁ ++ s₂) = lspsRun (lspsRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s rest ih => exact ih _

private theorem lspsStepsValid_append {n : Nat} (axioms : List (QMLPoly n))
    (prev : List (LSPlusLine n)) (s₁ s₂ : List (LSPSStep n)) :
    lspsStepsValid axioms prev (s₁ ++ s₂) =
      (lspsStepsValid axioms prev s₁ && lspsStepsValid axioms (lspsRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [lspsStepsValid, lspsRun]
  | cons s rest ih =>
      dsimp only [List.cons_append, lspsStepsValid, lspsRun]
      rw [ih, Bool.and_assoc]

private theorem lsps_sound_aux {n : Nat} (P : PolySystem n) :
    ∀ (k : Nat) (steps : List (LSPSStep n)),
      lspsStepsValid (polySystemToQMLAxioms P) [] steps = true →
      ∀ i < (lspsRun [] steps).length,
        ((lspsRun [] steps).getD i (.zero n)).round ≤ k →
        ((lspsRun [] steps).getD i (.zero n)).degBound ≤ 1 →
        ∀ y, LSPolytope k P y →
          0 ≤ evalPointQ y ((lspsRun [] steps).getD i (.zero n)).poly := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih_k =>
      intro steps hval i hi hr hd y hy
      have hsem_all := lspsSteps_semDeg_inv (polySystemToQMLAxioms_maxDeg_le P)
        steps [] hval (fun _ h => False.elim (Nat.not_lt_zero _ h))
      have hsem : qmlSemDeg ((lspsRun [] steps).getD i (.zero n)).poly ≤ 1 :=
        hsem_all i hi hd
      cases k with
      | zero =>
          have hround0 : ∀ (ss : List (LSPSStep n)) (prev : List (LSPlusLine n)),
              lspsStepsValid (polySystemToQMLAxioms P) prev ss = true →
              (∀ j < prev.length, (prev.getD j (.zero n)).round = 0 →
                0 ≤ evalPointQ y (prev.getD j (.zero n)).poly) →
              ∀ j < (lspsRun prev ss).length, ((lspsRun prev ss).getD j (.zero n)).round = 0 →
                0 ≤ evalPointQ y ((lspsRun prev ss).getD j (.zero n)).poly := by
            intro ss
            induction ss with
            | nil => intro prev _ hp j hj hr0; exact hp j hj hr0
            | cons s rest ihr =>
                intro prev hv hp j hj hr0
                simp only [lspsStepsValid, Bool.and_eq_true] at hv
                refine ihr (prev ++ [s.toLSPlusStep.evalLine prev]) hv.2
                  (fun m hm hmr0 => ?_) j hj hr0
                rw [List.length_append, List.length_singleton] at hm
                by_cases hlt : m < prev.length
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hmr0 ⊢
                  exact hp m hlt hmr0
                · have heq : m = prev.length := by omega
                  subst heq
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hmr0 ⊢
                  have hsv := hv.1
                  have hy0 : FracSol P y := hy
                  cases s with
                  | axiomPoly p =>
                      simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
                        decide_eq_true_eq] at hsv
                      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hsv.1
                      exact (evalPointQ_cpLineqToQMLPoly_nonneg_iff y l).mpr (hy0.2 l hl)
                  | axiomLit l =>
                      exact evalPointQ_ofLit_nonneg hy0.1 l
                  | axiomOne =>
                      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine, evalPointQ]
                      rw [QMLPoly.coeff_one]
                      simp only [↓reduceIte]
                      have hz : ratSum (List.finRange n)
                          (fun i => (QMLPoly.one n).coeff (Monomial.var i) * y i) = 0 :=
                        ratSum_zero_of_all fun i _ => by
                          rw [QMLPoly.coeff_one]
                          have hne : Monomial.var i ≠ Monomial.one n := fun h => by
                            have := congrArg Monomial.deg h
                            simp [Monomial.var, Monomial.one, Monomial.deg] at this
                          simp [hne]
                      rw [hz, add_zero]
                      exact zero_le_one
                  | add a b =>
                      simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
                        decide_eq_true_eq] at hsv
                      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine] at hmr0 ⊢
                      rw [evalPointQ_eq_of_equiv y (QMLPoly.compress_equiv _), evalPointQ_add]
                      exact add_nonneg (hp a hsv.1 (by omega)) (hp b hsv.2 (by omega))
                  | scale c a =>
                      simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
                        decide_eq_true_eq] at hsv
                      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine] at hmr0 ⊢
                      rw [evalPointQ_eq_of_equiv y (QMLPoly.compress_equiv _), evalPointQ_scale]
                      exact mul_nonneg hsv.2 (hp a hsv.1 hmr0)
                  | liftLit l a =>
                      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine] at hmr0
                      omega
                  | projectLinear a =>
                      simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
                        decide_eq_true_eq] at hsv
                      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine] at hmr0 ⊢
                      rw [evalPointQ_eq_of_equiv y (QMLPoly.compress_equiv _)]
                      exact hp a hsv.1 hmr0
          exact hround0 steps [] hval (fun _ h => False.elim (Nat.not_lt_zero _ h))
            i hi (Nat.le_zero.mp hr)
      | succ k₀ =>
          have hy0 : FracSol P y := lsPolytope_mono_le (Nat.zero_le (k₀ + 1)) P y hy
          obtain ⟨Y, hY⟩ := hy
          have hinv : ∀ (ss pref : List (LSPSStep n)),
              lspsStepsValid (polySystemToQMLAxioms P) [] pref = true →
              lspsStepsValid (polySystemToQMLAxioms P) (lspsRun [] pref) ss = true →
              (∀ j < (lspsRun [] pref).length,
                ((lspsRun [] pref).getD j (.zero n)).round ≤ k₀ + 1 →
                0 ≤ evalMomentQ Y ((lspsRun [] pref).getD j (.zero n)).poly) →
              ∀ j < (lspsRun (lspsRun [] pref) ss).length,
                ((lspsRun (lspsRun [] pref) ss).getD j (.zero n)).round ≤ k₀ + 1 →
                0 ≤ evalMomentQ Y ((lspsRun (lspsRun [] pref) ss).getD j (.zero n)).poly := by
            intro ss
            induction ss with
            | nil => intro pref _ _ hm j hj hrj; exact hm j hj hrj
            | cons s rest ihr =>
                intro pref hpref hv hm j hj hrj
                simp only [lspsStepsValid, Bool.and_eq_true] at hv
                have hnext_val : lspsStepsValid (polySystemToQMLAxioms P) [] (pref ++ [s]) = true := by
                  rw [lspsStepsValid_append, hpref]
                  simp [lspsStepsValid, hv.1]
                have hnext_run : lspsRun [] (pref ++ [s]) =
                    lspsRun [] pref ++ [s.toLSPlusStep.evalLine (lspsRun [] pref)] := by
                  rw [lspsRun_append]; rfl
                have hsem_pref := lspsSteps_semDeg_inv (polySystemToQMLAxioms_maxDeg_le P)
                  pref [] hpref (fun _ h => False.elim (Nat.not_lt_zero _ h))
                dsimp only [lspsRun] at hv hj hrj ⊢
                rw [← hnext_run] at hv hj hrj ⊢
                refine ihr (pref ++ [s]) hnext_val hv.2 (fun m hm_lt hmr => ?_) j hj hrj
                rw [hnext_run, List.length_append, List.length_singleton] at hm_lt
                by_cases hlt : m < (lspsRun [] pref).length
                · simp only [hnext_run, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left hlt] at hmr ⊢
                  exact hm m hlt hmr
                · have heq : m = (lspsRun [] pref).length := by omega
                  subst heq
                  simp only [hnext_run, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (Nat.le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hmr ⊢
                  have hsv := hv.1
                  cases s with
                  | axiomPoly p =>
                      simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
                        decide_eq_true_eq] at hsv
                      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hsv.1
                      have hsd : qmlSemDeg (cpLineqToQMLPoly l) ≤ 1 :=
                        le_trans (qmlSemDeg_le_maxDeg _) (cpLineqToQMLPoly_maxDeg_le _)
                      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine]
                      rw [evalMomentQ_of_semDeg_le_one hY.norm_zero (fun v => (hY.diag_eq v).1) hsd]
                      exact (evalPointQ_cpLineqToQMLPoly_nonneg_iff y l).mpr (hy0.2 l hl)
                  | axiomLit l =>
                      have hsd : qmlSemDeg (QMLPoly.ofLit l) ≤ 1 :=
                        le_trans (qmlSemDeg_le_maxDeg _) (QMLPoly.maxDeg_ofLit_le l)
                      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine]
                      rw [evalMomentQ_of_semDeg_le_one hY.norm_zero (fun v => (hY.diag_eq v).1) hsd]
                      exact evalPointQ_ofLit_nonneg hy0.1 l
                  | axiomOne =>
                      have hsd : qmlSemDeg (QMLPoly.one n) ≤ 1 := qmlSemDeg_one_le
                      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine]
                      rw [evalMomentQ_of_semDeg_le_one hY.norm_zero (fun v => (hY.diag_eq v).1) hsd]
                      dsimp only [evalPointQ]
                      rw [QMLPoly.coeff_one]
                      simp only [↓reduceIte]
                      have hz : ratSum (List.finRange n)
                          (fun i => (QMLPoly.one n).coeff (Monomial.var i) * y i) = 0 :=
                        ratSum_zero_of_all fun i _ => by
                          rw [QMLPoly.coeff_one]
                          have hne : Monomial.var i ≠ Monomial.one n := fun h => by
                            have := congrArg Monomial.deg h
                            simp [Monomial.var, Monomial.one, Monomial.deg] at this
                          simp [hne]
                      rw [hz, add_zero]
                      exact zero_le_one
                  | add a b =>
                      simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
                        decide_eq_true_eq] at hsv
                      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine] at hmr ⊢
                      rw [evalMomentQ_eq_of_equiv Y (QMLPoly.compress_equiv _), evalMomentQ_add]
                      exact add_nonneg (hm a hsv.1 (by omega)) (hm b hsv.2 (by omega))
                  | scale c a =>
                      simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
                        decide_eq_true_eq] at hsv
                      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine] at hmr ⊢
                      rw [evalMomentQ_eq_of_equiv Y (QMLPoly.compress_equiv _), evalMomentQ_scale]
                      exact mul_nonneg hsv.2 (hm a hsv.1 hmr)
                  | projectLinear a =>
                      simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
                        decide_eq_true_eq] at hsv
                      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine] at hmr ⊢
                      rw [evalMomentQ_eq_of_equiv Y (QMLPoly.compress_equiv _)]
                      exact hm a hsv.1 hmr
                  | liftLit l a =>
                      simp only [LSPSStep.toLSPlusStep, LSPlusStep.isValid, Bool.and_eq_true,
                        decide_eq_true_eq] at hsv
                      dsimp only [LSPSStep.toLSPlusStep, LSPlusStep.evalLine] at hmr ⊢
                      have hra_le : ((lspsRun [] pref).getD a (.zero n)).round ≤ k₀ := by omega
                      have hra_lt : ((lspsRun [] pref).getD a (.zero n)).round < k₀ + 1 := by omega
                      have ha_sem : qmlSemDeg ((lspsRun [] pref).getD a (.zero n)).poly ≤ 1 :=
                        hsem_pref a hsv.1 hsv.2
                      have hz_nonneg : ∀ z, LSPolytope k₀ P z →
                          0 ≤ evalPointQ z ((lspsRun [] pref).getD a (.zero n)).poly := by
                        intro z hz
                        exact ih_k _ hra_lt pref hpref a hsv.1 (le_refl _) hsv.2 z
                          (lsPolytope_mono_le hra_le P z hz)
                      rw [evalMomentQ_eq_of_equiv Y (QMLPoly.compress_equiv _),
                        evalMomentQ_liftLit_of_semDeg_le_one hY.symm hY.norm_zero hY.diag_eq l ha_sem]
                      by_cases hls : l.sign = true
                      · simp only [hls, ↓reduceIte]
                        exact evalPointQ_inConePoly (hY.col_pos l.var) hz_nonneg
                      · simp only [hls, Bool.false_eq_true, ↓reduceIte]
                        exact evalPointQ_inConePoly (hY.col_neg l.var) hz_nonneg
          have hmom := hinv steps [] rfl hval (fun _ h => False.elim (Nat.not_lt_zero _ h)) i hi hr
          rwa [← evalMomentQ_of_semDeg_le_one hY.norm_zero (fun v => (hY.diag_eq v).1) hsem]

/-- **Soundness of Linear `LS` Derivations Against `LSPolytope r P` (`lspsDeriv_sound_lsPolytope`):**
every linear inequality `target` derived in `≤ r` rounds of `LSPS` holds everywhere on
`LSPolytope r P`. -/
theorem lspsDeriv_sound_lsPolytope {n r : Nat} {P : PolySystem n} {target : QMLPoly n}
    (D : LSPSRoundDeriv P r target) (y : Fin n → ℚ) (hy : LSPolytope r P y) :
    0 ≤ evalPointQ y target := by
  have hpos : 0 < D.steps.length := List.length_pos_of_ne_nil D.nonempty
  have hlen : (lspsRun [] D.steps).length = D.steps.length := by
    rw [lspsRun_eq_lsPlusRun, lsPlusRun_length, List.length_nil, Nat.zero_add, List.length_map]
  have hlt : D.steps.length - 1 < (lspsRun [] D.steps).length := by
    rw [hlen]; exact Nat.sub_lt hpos Nat.one_pos
  have h0 := lsps_sound_aux P r D.steps D.valid (D.steps.length - 1) hlt
    D.last_round_le D.last_linear y hy
  rwa [evalPointQ_eq_of_equiv y D.derives_target] at h0

/-- Protective set for `cliquePolytope n` under linear Lovász–Schrijver (`LS`):
`{0} ∪ {e_i} ∪ [0, 1 / (k + 2)]^n` (`1 / (k + 2)` shrinks inversely linearly in `k`, versus
`1 / 2^{k+1}` in `CG` and constant `1` round in `LS₊`). -/
def CliqueLSProtected {n : Nat} (k : Nat) (x : Fin n → ℚ) : Prop :=
  (x = fun _ => 0) ∨ (∃ i : Fin n, x = unitVec i) ∨
    (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 / ((k + 2 : Nat) : ℚ))

private theorem cliqueLSProtected_inUnitCube {n k : Nat} {x : Fin n → ℚ}
    (hx : CliqueLSProtected k x) : InUnitCube x := by
  rcases hx with rfl | ⟨i, rfl⟩ | hbox
  · intro j; exact ⟨le_refl 0, zero_le_one⟩
  · intro j; dsimp only [unitVec]; split_ifs <;> simp
  · intro j
    have hpos : (1 : ℚ) ≤ ((k + 2 : Nat) : ℚ) := by norm_cast; omega
    have hle : 1 / ((k + 2 : Nat) : ℚ) ≤ 1 := div_le_one_of_le₀ hpos (by positivity)
    exact ⟨(hbox j).1, le_trans (hbox j).2 hle⟩

private theorem cliqueLSProtected_base {n : Nat} {x : Fin n → ℚ} (hx : CliqueLSProtected 0 x) :
    FracSol (cliquePolytope n) x := by
  refine ⟨cliqueLSProtected_inUnitCube hx, fun l hl => ?_⟩
  dsimp only [cliquePolytope] at hl
  obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hl
  obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hm
  have hij : i.val < j.val := of_decide_eq_true (List.mem_filter.mp hjf).2
  have hne : i ≠ j := fun h => by subst h; omega
  dsimp only [cpHoldsQ, cpLhsQ, pairExclusion]
  rw [cgRatSum_eq_ratSum]
  have hsum_ij : ratSum (List.finRange n)
      (fun v => (((if v == i then (-1 : Int) else 0) +
          (if v == j then -1 else 0) : Int) : ℚ) * x v) = -x i - x j := by
    have hadd : ratSum (List.finRange n)
        (fun v => (((if v == i then (-1 : Int) else 0) +
            (if v == j then -1 else 0) : Int) : ℚ) * x v) =
        ratSum (List.finRange n) (fun v => if v = i then -x v else 0) +
        ratSum (List.finRange n) (fun v => if v = j then -x v else 0) := by
      rw [← ratSum_add]
      refine ratSum_congr fun v _ => ?_
      by_cases h1 : v = i
      · subst h1
        by_cases h2 : v = j
        · simp [h2]; ring
        · simp [h2]
      · by_cases h2 : v = j
        · simp [h1, h2, hne.symm]
        · simp [h1, h2]
    rw [hadd,
      ratSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange i) (fun v => -x v),
      ratSum_ite_eq_of_nodup (List.nodup_finRange n) (List.mem_finRange j) (fun v => -x v)]
    ring
  rw [hsum_ij]
  rcases hx with rfl | ⟨u, rfl⟩ | hbox
  · norm_num
  · dsimp only [unitVec]
    by_cases hi : i = u <;> by_cases hj : j = u
    · subst hi; exact False.elim (hne hj.symm)
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · have hi := (hbox i).2
    have hj := (hbox j).2
    norm_num at hi hj ⊢
    linarith

private theorem cliqueLSProtected_mono {n k : Nat} {x : Fin n → ℚ}
    (hx : CliqueLSProtected (k + 1) x) : CliqueLSProtected k x := by
  rcases hx with rfl | ⟨i, rfl⟩ | hbox
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · refine Or.inr (Or.inr fun j => ⟨(hbox j).1, le_trans (hbox j).2 ?_⟩)
    have hk1 : (0 : ℚ) < ((k + 2 : Nat) : ℚ) := by norm_cast; omega
    have hle : ((k + 2 : Nat) : ℚ) ≤ ((k + 3 : Nat) : ℚ) := by norm_cast; omega
    exact one_div_le_one_div_of_le hk1 hle

private theorem cliqueLSProtected_step {n k : Nat} {x : Fin n → ℚ}
    (hx : CliqueLSProtected (k + 1) x) :
    ∃ Y : Fin (n + 1) → Fin (n + 1) → ℚ, LSProtected (CliqueLSProtected k) Y x := by
  have hx_k : CliqueLSProtected k x := cliqueLSProtected_mono hx
  have hcol_self : ∀ z : Fin n → ℚ, CliqueLSProtected k z →
      InConePoly (CliqueLSProtected k) 1 z := by
    intro z hz
    have hzc := cliqueLSProtected_inUnitCube hz
    refine ⟨zero_le_one, hzc, fun _ => ?_⟩
    have hz_eq : (fun i => z i / (1 : ℚ)) = z := funext fun i => div_one (z i)
    rwa [hz_eq]
  rcases hx with rfl | ⟨u, rfl⟩ | hbox
  · let Y₀ : Fin (n + 1) → Fin (n + 1) → ℚ := fun a b => if a = 0 ∧ b = 0 then 1 else 0
    have hY00 : Y₀ 0 0 = 1 := by simp [Y₀]
    have hY0s : ∀ j : Fin n, Y₀ 0 j.succ = 0 := fun j => by simp [Y₀, Fin.succ_ne_zero]
    have hYs0 : ∀ i : Fin n, Y₀ i.succ 0 = 0 := fun i => by simp [Y₀, Fin.succ_ne_zero]
    have hYss : ∀ i j : Fin n, Y₀ i.succ j.succ = 0 := fun i j => by simp [Y₀, Fin.succ_ne_zero]
    refine ⟨Y₀, ?_, hY00, ?_, ?_, ?_, ?_⟩
    · intro a b; dsimp only [Y₀]; simp [and_comm]
    · intro i; simp [hY0s i, hYs0 i, hYss i i]
    · simpa [hY00, hYs0] using hcol_self _ hx_k
    · intro j; rw [hY0s j]
      simp only [hYss _ j]
      exact ⟨le_refl 0, fun _ => ⟨le_refl 0, le_refl 0⟩, fun h => False.elim (lt_irrefl 0 h)⟩
    · intro j; rw [hY0s j]
      have hvec : (fun i : Fin n => Y₀ i.succ 0 - Y₀ i.succ j.succ) = fun _ => 0 := by
        ext i; rw [hYs0 i, hYss i j, sub_zero]
      rw [sub_zero, hvec]
      exact hcol_self _ (Or.inl rfl)
  · let e : Fin (n + 1) → ℚ := Fin.cases 1 (unitVec u)
    let Y : Fin (n + 1) → Fin (n + 1) → ℚ := fun a b => e a * e b
    have hY00 : Y 0 0 = 1 := by simp [Y, e]
    have hY0s : ∀ j : Fin n, Y 0 j.succ = unitVec u j := fun j => by simp [Y, e]
    have hYs0 : ∀ i : Fin n, Y i.succ 0 = unitVec u i := fun i => by simp [Y, e]
    have hYss : ∀ i j : Fin n, Y i.succ j.succ = unitVec u i * unitVec u j := fun i j => by
      simp [Y, e]
    refine ⟨Y, ?_, hY00, ?_, ?_, ?_, ?_⟩
    · intro a b; dsimp only [Y]; ring
    · intro i
      refine ⟨hY0s i, hYs0 i, ?_⟩
      rw [hYss i i]
      dsimp only [unitVec]; split_ifs <;> norm_num
    · simpa [hY00, hYs0] using hcol_self _ hx_k
    · intro j
      rw [hY0s j]
      by_cases hj : j = u
      · subst hj
        have h1 : unitVec j j = 1 := by simp [unitVec]
        have hvec : (fun i : Fin n => Y i.succ j.succ) = unitVec j := by
          ext i; rw [hYss i j, h1, mul_one]
        rw [h1, hvec]
        exact hcol_self _ (Or.inr (Or.inl ⟨j, rfl⟩))
      · have h0 : unitVec u j = 0 := by simp [unitVec, hj]
        have hvec : (fun i : Fin n => Y i.succ j.succ) = fun _ => 0 := by
          ext i; rw [hYss i j, h0, mul_zero]
        rw [h0, hvec]
        exact ⟨le_refl 0, fun _ => ⟨le_refl 0, le_refl 0⟩, fun h => False.elim (lt_irrefl 0 h)⟩
    · intro j
      rw [hY0s j]
      by_cases hj : j = u
      · subst hj
        have h1 : unitVec j j = 1 := by simp [unitVec]
        have hvec : (fun i : Fin n => Y i.succ 0 - Y i.succ j.succ) = fun _ => 0 := by
          ext i; rw [hYs0 i, hYss i j, h1, mul_one, sub_self]
        rw [h1, sub_self, hvec]
        exact ⟨le_refl 0, fun _ => ⟨le_refl 0, le_refl 0⟩, fun h => False.elim (lt_irrefl 0 h)⟩
      · have h0 : unitVec u j = 0 := by simp [unitVec, hj]
        have hvec : (fun i : Fin n => Y i.succ 0 - Y i.succ j.succ) = unitVec u := by
          ext i; rw [hYs0 i, hYss i j, h0, mul_zero, sub_zero]
        rw [h0, sub_zero, hvec]
        exact hcol_self _ (Or.inr (Or.inl ⟨u, rfl⟩))
  · let Y : Fin (n + 1) → Fin (n + 1) → ℚ :=
      Fin.cases (Fin.cases 1 x) (fun i => Fin.cases (x i) (fun j => if i = j then x i else 0))
    have hY00 : Y 0 0 = 1 := by simp [Y]
    have hY0s : ∀ j : Fin n, Y 0 j.succ = x j := fun j => by simp [Y]
    have hYs0 : ∀ i : Fin n, Y i.succ 0 = x i := fun i => by simp [Y]
    have hYss : ∀ i j : Fin n, Y i.succ j.succ = if i = j then x i else 0 := fun i j => by
      simp [Y]
    have hcube := cliqueLSProtected_inUnitCube hx_k
    refine ⟨Y, ?_, hY00, ?_, ?_, ?_, ?_⟩
    · intro a b
      cases a using Fin.cases with
      | zero => cases b using Fin.cases with
        | zero => rfl
        | succ jb => rw [hY0s jb, hYs0 jb]
      | succ ia => cases b using Fin.cases with
        | zero => rw [hYs0 ia, hY0s ia]
        | succ jb =>
            rw [hYss ia jb, hYss jb ia]
            by_cases h : ia = jb <;> simp [h, eq_comm]
    · intro i
      refine ⟨hY0s i, hYs0 i, ?_⟩
      simp [hYss i i]
    · simpa [hY00, hYs0] using hcol_self x hx_k
    · intro j
      rw [hY0s j]
      have hx_eq : (fun i => Y i.succ j.succ) = fun i => if i = j then x j else 0 := by
        ext i; rw [hYss i j]; split_ifs with h; exact congrArg x h; rfl
      rw [hx_eq]
      refine ⟨(hcube j).1, fun i => ?_, fun hxj_pos => ?_⟩
      · dsimp only
        split_ifs
        · exact ⟨(hcube j).1, le_refl _⟩
        · exact ⟨le_refl 0, (hcube j).1⟩
      · have hne0 : x j ≠ 0 := ne_of_gt hxj_pos
        have hvec : (fun i : Fin n => (if i = j then x j else 0) / x j) = unitVec j := by
          ext i; dsimp only [unitVec]; split_ifs with h <;> simp [hne0]
        rw [hvec]
        exact Or.inr (Or.inl ⟨j, rfl⟩)
    · intro j
      rw [hY0s j]
      have hvec : (fun i : Fin n => Y i.succ 0 - Y i.succ j.succ) =
          fun i => if i = j then 0 else x i := by
        ext i; rw [hYs0 i, hYss i j]; split_ifs <;> ring
      rw [hvec]
      have hx_le : x j ≤ 1 / ((k + 3 : Nat) : ℚ) := (hbox j).2
      have hdenom_pos : 0 < 1 - x j := by
        have h13 : (1 : ℚ) / ((k + 3 : Nat) : ℚ) ≤ 1 / 3 := by
          refine one_div_le_one_div_of_le (by norm_num) ?_
          norm_cast; omega
        linarith
      refine ⟨le_of_lt hdenom_pos, fun i => ?_, fun _ => ?_⟩
      · dsimp only
        split_ifs
        · exact ⟨le_refl 0, le_of_lt hdenom_pos⟩
        · refine ⟨(hcube i).1, ?_⟩
          have hxi := (hbox i).2
          have hk2 : (1 : ℚ) ≤ ((k + 3 : Nat) : ℚ) - 1 := by
            have : (3 : ℚ) ≤ ((k + 3 : Nat) : ℚ) := by norm_cast; omega
            linarith
          have h13 : (1 : ℚ) / ((k + 3 : Nat) : ℚ) ≤ 1 / 2 := by
            refine one_div_le_one_div_of_le (by norm_num) ?_
            norm_cast; omega
          linarith
      · refine Or.inr (Or.inr fun i => ?_)
        dsimp only
        split_ifs with hij
        · simp only [zero_div]
          exact ⟨le_refl 0, div_nonneg zero_le_one (Nat.cast_nonneg _)⟩
        · refine ⟨div_nonneg (hcube i).1 (le_of_lt hdenom_pos), ?_⟩
          have hxi := (hbox i).2
          have hpos_k3 : (0 : ℚ) < ((k + 3 : Nat) : ℚ) := by norm_cast; omega
          have hpos_k2 : (0 : ℚ) < ((k + 2 : Nat) : ℚ) := by norm_cast; omega
          have hdiff_ge : (((k + 2 : Nat) : ℚ) / ((k + 3 : Nat) : ℚ)) ≤ 1 - x j := by
            have heq : (1 : ℚ) - 1 / ((k + 3 : Nat) : ℚ) =
                ((k + 2 : Nat) : ℚ) / ((k + 3 : Nat) : ℚ) := by
              have hcast : ((k + 3 : Nat) : ℚ) = ((k + 2 : Nat) : ℚ) + 1 := by
                push_cast; ring
              rw [hcast]
              field_simp [ne_of_gt (by positivity : 0 < ((k + 2 : Nat) : ℚ) + 1)]
              ring
            linarith
          rw [div_le_iff₀ hdenom_pos]
          calc x i ≤ 1 / ((k + 3 : Nat) : ℚ) := hxi
            _ = (1 / ((k + 2 : Nat) : ℚ)) * (((k + 2 : Nat) : ℚ) / ((k + 3 : Nat) : ℚ)) := by
                field_simp [ne_of_gt hpos_k2, ne_of_gt hpos_k3]
            _ ≤ (1 / ((k + 2 : Nat) : ℚ)) * (1 - x j) :=
                mul_le_mul_of_nonneg_left hdiff_ge (div_nonneg zero_le_one (le_of_lt hpos_k2))

/-- Every point in `CliqueLSProtected r` survives `r` rounds of linear Lovász–Schrijver
on `cliquePolytope n`. -/
theorem cliqueLSProtected_implies_lsPolytope {n : Nat} :
    ∀ (r : Nat) (x : Fin n → ℚ), CliqueLSProtected r x → LSPolytope r (cliquePolytope n) x
  | 0, x, hx => cliqueLSProtected_base hx
  | r + 1, x, hx => by
      obtain ⟨Y, hY⟩ := cliqueLSProtected_step hx
      refine ⟨Y, ⟨hY.symm, hY.norm_zero, hY.diag_eq, ?_, ?_, ?_⟩⟩
      · refine ⟨hY.col_zero.1, hY.col_zero.2.1, fun h =>
          cliqueLSProtected_implies_lsPolytope r _ (hY.col_zero.2.2 h)⟩
      · intro j
        refine ⟨(hY.col_pos j).1, (hY.col_pos j).2.1, fun h =>
          cliqueLSProtected_implies_lsPolytope r _ ((hY.col_pos j).2.2 h)⟩
      · intro j
        refine ⟨(hY.col_neg j).1, (hY.col_neg j).2.1, fun h =>
          cliqueLSProtected_implies_lsPolytope r _ ((hY.col_neg j).2.2 h)⟩

/-- **Survival Witness in `LSPolytope r (cliquePolytope n)`:**
the uniform fractional point `(1/(r+2), ..., 1/(r+2))` belongs to `LSPolytope r (cliquePolytope n)`. -/
theorem clique_lsPolytope_survives (n r : Nat) :
    LSPolytope r (cliquePolytope n) (fun _ => 1 / ((r + 2 : Nat) : ℚ)) := by
  refine cliqueLSProtected_implies_lsPolytope r _ (Or.inr (Or.inr fun _ => ?_))
  exact ⟨div_nonneg zero_le_one (Nat.cast_nonneg _), le_refl _⟩

/-- **Linear `LS` `n - 2` Round Lower Bound on `cliquePolytope n` (`clique_linear_ls_round_lb`):**
no linear `LS` proof (`LSPSRoundDeriv (cliquePolytope n) r (cliqueIneqQ n)`) can derive the
clique inequality `1 - ∑ x_i ≥ 0` in fewer than `n - 2` rounds (`r + 2 < n`), even though
`LS₊` derives it in `1` round (`O(n²)` steps). -/
theorem clique_linear_ls_round_lb {n r : Nat} (hlt : r + 2 < n) :
    ¬ HasLSPSRoundDeriv (cliquePolytope n) r (cliqueIneqQ n) := by
  rintro ⟨D⟩
  have hsurv := clique_lsPolytope_survives n r
  have hholds := lspsDeriv_sound_lsPolytope D _ hsurv
  have hsum : ratSum (List.finRange n)
      (fun _ => ((-1 : Int) : ℚ) * (1 / ((r + 2 : Nat) : ℚ))) =
      -((n : ℚ) / ((r + 2 : Nat) : ℚ)) := by
    have hconst : ∀ xs : List (Fin n),
        ratSum xs (fun _ => ((-1 : Int) : ℚ) * (1 / ((r + 2 : Nat) : ℚ))) =
          (xs.length : ℚ) * (-1 * (1 / ((r + 2 : Nat) : ℚ))) := by
      intro xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
          rw [ratSum_cons, List.length_cons, ih]
          push_cast
          ring
    rw [hconst, List.length_finRange]
    ring
  dsimp only [cliqueIneqQ] at hholds
  rw [evalPointQ_cpLineqToQMLPoly] at hholds
  dsimp only [cpLhsQ, cliqueIneq] at hholds
  rw [cgRatSum_eq_ratSum, hsum] at hholds
  have hpos : (0 : ℚ) < ((r + 2 : Nat) : ℚ) := by norm_cast; omega
  have hgt : ((r + 2 : Nat) : ℚ) < (n : ℚ) := by norm_cast
  have hdiv : (1 : ℚ) < (n : ℚ) / ((r + 2 : Nat) : ℚ) := (one_lt_div hpos).mpr hgt
  push_cast at hdiv
  norm_num at hholds
  linarith [hdiv, hholds]

/-! ## Section 4: `1`-Round `O(n³)` `LS₊` Refutation of `PHP_n` & `TreeSA ⊊_p LS₊` -/

private theorem ratSum_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℚ) :
    ratSum xs (fun x => ratSum ys (fun y => f x y)) =
      ratSum ys (fun y => ratSum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
      simp only [ratSum_nil]
      exact (ratSum_zero_of_all fun y _ => ratSum_nil (fun x => f x y)).symm
  | cons x rest ih =>
      rw [ratSum_cons, ih, ← ratSum_add]
      refine ratSum_congr fun y _ => ?_
      rw [ratSum_cons]

private theorem evalQ_phpTotalityClause (n : Nat) (i : Fin (n + 1))
    (a : Assignment ((n + 1) * n)) :
    (QMLPoly.ofClause (phpTotalityClause n i)).evalQ a =
      ratSum (List.finRange n) (fun j => if a (phpVar n i j) then 1 else 0) - 1 := by
  rw [QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
  dsimp only [phpTotalityClause]
  have hsum : ((intSum ((List.finRange n).map fun j => (⟨phpVar n i j, true⟩ : Lit ((n + 1) * n)))
      (fun l => if l.eval a then (1 : Int) else 0) : Int) : ℚ) =
      ratSum (List.finRange n) (fun j => if a (phpVar n i j) then 1 else 0) := by
    induction (List.finRange n) with
    | nil => simp [intSum_nil]
    | cons j rest ih =>
        simp only [List.map_cons, intSum_cons, Int.cast_add, ratSum_cons, ih]
        by_cases h : a (phpVar n i j) = true <;> simp [Lit.eval, h]
  push_cast
  rw [hsum]

private theorem evalQ_phpInjectivityClause (n : Nat) (i₁ i₂ : Fin (n + 1)) (j : Fin n)
    (a : Assignment ((n + 1) * n)) :
    (QMLPoly.ofClause (phpInjectivityClause n i₁ i₂ j)).evalQ a =
      1 - (if a (phpVar n i₁ j) then 1 else 0) - (if a (phpVar n i₂ j) then 1 else 0) := by
  rw [QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
  dsimp only [phpInjectivityClause]
  rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
  by_cases h1 : a (phpVar n i₁ j) = true <;> by_cases h2 : a (phpVar n i₂ j) = true <;>
    simp [Lit.eval, h1, h2]

private def phpHolePairDeriv (n : Nat) (j : Fin n) (p : Fin (n + 1) × Fin (n + 1))
    (hp : p ∈ listOrderedPairs (List.finRange (n + 1))) :
    LSPlusDeriv (cnfToQMLAxioms (phpCNF n)) 2 1
      (pairCutPoly (phpVar n p.1 j) (phpVar n p.2 j)) :=
  have hlt : p.1.val < p.2.val :=
    mem_listOrderedPairs_of_pairwise (pairwise_lt_finRange (n + 1)) hp
  have hcm : phpInjectivityClause n p.1 p.2 j ∈ phpCNF n :=
    phpInjectivityClause_mem_phpCNF hlt j
  have haxm : QMLPoly.ofClause (phpInjectivityClause n p.1 p.2 j) ∈
      cnfToQMLAxioms (phpCNF n) :=
    List.mem_map.mpr ⟨_, hcm, rfl⟩
  have hcd : (QMLPoly.ofClause (phpInjectivityClause n p.1 p.2 j)).maxDeg ≤ 1 := by
    have h1 := QMLPoly.maxDeg_ofClause_le (phpInjectivityClause n p.1 p.2 j)
    have h2 : clauseAxDeg (phpInjectivityClause n p.1 p.2 j) ≤ 1 := by
      dsimp only [clauseAxDeg]; split_ifs <;> omega
    omega
  have heq_inj : (QMLPoly.ofClause (phpInjectivityClause n p.1 p.2 j)).Equiv
      (((QMLPoly.const ((n + 1) * n) 1).add ((QMLPoly.ofLit ⟨phpVar n p.1 j, true⟩).scale (-1))).add
        ((QMLPoly.ofLit ⟨phpVar n p.2 j, true⟩).scale (-1))) := by
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [evalQ_phpInjectivityClause, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_const,
      QMLPoly.evalQ_scale, QMLPoly.evalQ_scale]
    have h1 : (QMLPoly.ofLit ⟨phpVar n p.1 j, true⟩).evalQ a = if a (phpVar n p.1 j) then 1 else 0 := by
      rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
      by_cases h : a (phpVar n p.1 j) = true <;> simp [Lit.eval, h]
    have h2 : (QMLPoly.ofLit ⟨phpVar n p.2 j, true⟩).evalQ a = if a (phpVar n p.2 j) then 1 else 0 := by
      rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
      by_cases h : a (phpVar n p.2 j) = true <;> simp [Lit.eval, h]
    rw [h1, h2]
    ring
  let d0 := (LSPlusDeriv.axiomPoly haxm hcd).castEq heq_inj
  ((d0.liftLit ⟨phpVar n p.1 j, true⟩).scale 2 (by norm_num)).castEq
    (by dsimp only [pairCutPoly]; exact QMLPoly.Equiv.refl _)

private def phpHoleCutDeriv (n : Nat) (j : Fin n) :
    LSPlusDeriv (cnfToQMLAxioms (phpCNF n)) 1 1
      (sumVarsAffine (fun i => phpVar n i j) (List.finRange (n + 1))).toQMLPoly :=
  let idx : Fin (n + 1) → Fin ((n + 1) * n) := fun i => phpVar n i j
  let dSq := (LSPlusDeriv.ofAffineSq (cnfToQMLAxioms (phpCNF n)) 1 zero_le_one
    (sumVarsAffine idx (List.finRange (n + 1)))).castEq (qmlPoly_scale_one_equiv _)
  let dPairs : LSPlusDeriv (cnfToQMLAxioms (phpCNF n)) 2 1
      ((listOrderedPairs (List.finRange (n + 1))).foldr
        (fun p acc => (pairCutPoly (idx p.1) (idx p.2)).add acc) (QMLPoly.zero ((n + 1) * n))) :=
    LSPlusDeriv.sumList (d := 2) (r := 1) (listOrderedPairs (List.finRange (n + 1)))
      (fun p => pairCutPoly (idx p.1) (idx p.2))
      (phpHolePairDeriv n j)
  (((dSq.add dPairs).mono (d₂ := 2) (r₂ := 1) (by decide) (by omega)).castEq
    (orderedPairs_psd_cut_equiv idx (List.finRange (n + 1)))).projectLinear
      (le_trans (qmlSemDeg_le_maxDeg _) (AffineForm.toQMLPoly_maxDeg_le _))

private theorem phpHoleCutDeriv_steps_le (n : Nat) (j : Fin n) :
    (phpHoleCutDeriv n j).steps.length ≤ 4 * (n + 1) * (n + 1) + 8 := by
  dsimp only [phpHoleCutDeriv, LSPlusDeriv.projectLinear, LSPlusDeriv.castEq, LSPlusDeriv.mono,
    LSPlusDeriv.add, LSPlusDeriv.ofAffineSq, LSPlusDeriv.sqCut]
  have hp_len :
      (LSPlusDeriv.sumList (d := 2) (r := 1) (listOrderedPairs (List.finRange (n + 1)))
        (fun p => pairCutPoly (phpVar n p.1 j) (phpVar n p.2 j))
        (phpHolePairDeriv n j)).steps.length ≤
      4 * (listOrderedPairs (List.finRange (n + 1))).length + 2 := by
    refine sumList_steps_length_le _ _ _ fun p hp => ?_
    dsimp only [phpHolePairDeriv, LSPlusDeriv.castEq, LSPlusDeriv.scale, LSPlusDeriv.liftLit,
      LSPlusDeriv.axiomPoly]
    simp
  have hord := listOrderedPairs_length_le (List.finRange (n + 1))
  rw [List.length_finRange] at hord
  simp only [List.length_append, List.length_singleton, List.length_map,
    LSPlusDeriv.castEq, LSPlusDeriv.ofAffineSq, LSPlusDeriv.sqCut]
  have h4 : 4 * (listOrderedPairs (List.finRange (n + 1))).length ≤ 4 * ((n + 1) * (n + 1)) :=
    Nat.mul_le_mul_left 4 hord
  linarith

/-- **`1`-Round `O(n³)` `LS₊` Refutation of `PHP_n` (`php_lsPlus_round1_poly_refutation`):**
for every `n : Nat`, `phpCNF n` admits a dynamic `LSPlusCNFProof (phpCNF n)` refutation in
**at most `1` round** and **`≤ 6 * (n + 1) ^ 3 + 20` steps** (Grigoriev–Hirsch–Pasechnik). -/
theorem php_lsPlus_round1_poly_refutation (n : Nat) :
    ∃ π : LSPlusCNFProof (phpCNF n),
      π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20 := by
  cases n with
  | zero =>
      let c0 := phpTotalityClause 0 ⟨0, Nat.zero_lt_one⟩
      have hc0_mem : c0 ∈ phpCNF 0 := phpTotalityClause_mem_phpCNF 0 ⟨0, Nat.zero_lt_one⟩
      have hax0 : QMLPoly.ofClause c0 ∈ cnfToQMLAxioms (phpCNF 0) :=
        List.mem_map.mpr ⟨c0, hc0_mem, rfl⟩
      have hcd : (QMLPoly.ofClause c0).maxDeg ≤ 1 := by
        have h1 := QMLPoly.maxDeg_ofClause_le c0
        have h2 : clauseAxDeg c0 ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
        omega
      have heq0 : (QMLPoly.ofClause c0).Equiv (QMLPoly.const (1 * 0) (-1)) := by
        refine qmlPoly_equiv_of_forall_eval fun a => ?_
        rw [QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq, QMLPoly.evalQ_const]
        have hc0_nil : c0 = [] := by simp [c0, phpTotalityClause]
        rw [hc0_nil]
        simp [intSum_nil]
      let d0 : LSPlusDeriv (cnfToQMLAxioms (phpCNF 0)) 1 1 (QMLPoly.const (1 * 0) (-1)) :=
        ((LSPlusDeriv.axiomPoly hax0 hcd).castEq heq0).mono (le_refl 1) (Nat.zero_le 1)
      refine ⟨d0.toLSPlusProof zero_lt_one, d0.toLSPlusProof_rounds_le zero_lt_one, ?_⟩
      rw [LSPlusDeriv.toLSPlusProof_size]
      simp [d0, LSPlusDeriv.mono, LSPlusDeriv.castEq, LSPlusDeriv.axiomPoly]
  | succ m =>
      let n := m + 1
      let ax := cnfToQMLAxioms (phpCNF n)
      let dHoles : LSPlusDeriv ax 1 1
          ((List.finRange n).foldr
            (fun j acc =>
              (sumVarsAffine (fun i => phpVar n i j) (List.finRange (n + 1))).toQMLPoly.add acc)
            (QMLPoly.zero ((n + 1) * n))) :=
        LSPlusDeriv.sumList (d := 1) (r := 1) (List.finRange n)
          (fun j => (sumVarsAffine (fun i => phpVar n i j) (List.finRange (n + 1))).toQMLPoly)
          (fun j _ => phpHoleCutDeriv n j)
      let mkPigeon : (i : Fin (n + 1)) →
          LSPlusDeriv ax 1 0 (QMLPoly.ofClause (phpTotalityClause n i)) := fun i =>
        have hcm : phpTotalityClause n i ∈ phpCNF n := phpTotalityClause_mem_phpCNF n i
        have haxm : QMLPoly.ofClause (phpTotalityClause n i) ∈ ax :=
          List.mem_map.mpr ⟨_, hcm, rfl⟩
        have hcd : (QMLPoly.ofClause (phpTotalityClause n i)).maxDeg ≤ 1 := by
          have h1 := QMLPoly.maxDeg_ofClause_le (phpTotalityClause n i)
          have h2 : clauseAxDeg (phpTotalityClause n i) ≤ 1 := by
            dsimp only [clauseAxDeg]; split_ifs <;> omega
          omega
        LSPlusDeriv.axiomPoly haxm hcd
      let dPigeons : LSPlusDeriv ax 1 0
          ((List.finRange (n + 1)).foldr
            (fun i acc => (QMLPoly.ofClause (phpTotalityClause n i)).add acc)
            (QMLPoly.zero ((n + 1) * n))) :=
        LSPlusDeriv.sumList (d := 1) (r := 0) (List.finRange (n + 1))
          (fun i => QMLPoly.ofClause (phpTotalityClause n i))
          (fun i _ => mkPigeon i)
      have heq_ref : (((List.finRange n).foldr
          (fun j acc =>
            (sumVarsAffine (fun i => phpVar n i j) (List.finRange (n + 1))).toQMLPoly.add acc)
          (QMLPoly.zero ((n + 1) * n))).add
          ((List.finRange (n + 1)).foldr
            (fun i acc => (QMLPoly.ofClause (phpTotalityClause n i)).add acc)
            (QMLPoly.zero ((n + 1) * n)))).Equiv
          (QMLPoly.const ((n + 1) * n) (-1)) := by
        refine qmlPoly_equiv_of_forall_eval fun a => ?_
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_const]
        have h1 : ((List.finRange n).foldr
            (fun j acc =>
              (sumVarsAffine (fun i => phpVar n i j) (List.finRange (n + 1))).toQMLPoly.add acc)
            (QMLPoly.zero ((n + 1) * n))).evalQ a =
            (n : ℚ) - ratSum (List.finRange n) (fun j =>
              ratSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0)) := by
          have hgen : ∀ xs : List (Fin n),
              (xs.foldr
                (fun j acc =>
                  (sumVarsAffine (fun i => phpVar n i j) (List.finRange (n + 1))).toQMLPoly.add acc)
                (QMLPoly.zero ((n + 1) * n))).evalQ a =
                (xs.length : ℚ) - ratSum xs (fun j =>
                  ratSum (List.finRange (n + 1)) (fun i => if a (phpVar n i j) then 1 else 0)) := by
            intro xs
            induction xs with
            | nil => simp
            | cons j rest ih =>
                rw [List.foldr_cons, QMLPoly.evalQ_add, AffineForm.toQMLPoly_evalQ,
                  sumVarsAffine_evalQ, ih, List.length_cons, Nat.cast_add, Nat.cast_one,
                  ratSum_cons]
                ring
          simpa [List.length_finRange] using hgen (List.finRange n)
        have h2 : ((List.finRange (n + 1)).foldr
            (fun i acc => (QMLPoly.ofClause (phpTotalityClause n i)).add acc)
            (QMLPoly.zero ((n + 1) * n))).evalQ a =
            ratSum (List.finRange (n + 1)) (fun i =>
              ratSum (List.finRange n) (fun j => if a (phpVar n i j) then 1 else 0)) -
              ((n + 1 : Nat) : ℚ) := by
          have hgen : ∀ xs : List (Fin (n + 1)),
              (xs.foldr (fun i acc => (QMLPoly.ofClause (phpTotalityClause n i)).add acc)
                (QMLPoly.zero ((n + 1) * n))).evalQ a =
                ratSum xs (fun i =>
                  ratSum (List.finRange n) (fun j => if a (phpVar n i j) then 1 else 0)) -
                  (xs.length : ℚ) := by
            intro xs
            induction xs with
            | nil => simp
            | cons i rest ih =>
                rw [List.foldr_cons, QMLPoly.evalQ_add, evalQ_phpTotalityClause, ih,
                  List.length_cons, Nat.cast_add, Nat.cast_one, ratSum_cons]
                ring
          simpa [List.length_finRange] using hgen (List.finRange (n + 1))
        rw [h1, h2, ratSum_comm (List.finRange n) (List.finRange (n + 1))]
        push_cast
        ring
      let dFinal : LSPlusDeriv ax 1 1 (QMLPoly.const ((n + 1) * n) (-1)) :=
        ((dHoles.add (dPigeons.mono (le_refl 1) (Nat.zero_le 1))).mono
          (by decide) (by omega)).castEq heq_ref
      refine ⟨dFinal.toLSPlusProof zero_lt_one, dFinal.toLSPlusProof_rounds_le zero_lt_one, ?_⟩
      rw [LSPlusDeriv.toLSPlusProof_size]
      have hh_len : dHoles.steps.length ≤ (4 * (n + 1) * (n + 1) + 9) * n + 2 := by
        have hb := sumList_steps_length_le (List.finRange n)
          (fun j => (sumVarsAffine (fun i => phpVar n i j) (List.finRange (n + 1))).toQMLPoly)
          (fun j _ => phpHoleCutDeriv n j)
          (B := 4 * (n + 1) * (n + 1) + 8)
          (fun j _ => phpHoleCutDeriv_steps_le n j)
        rwa [List.length_finRange] at hb
      have hp_len : dPigeons.steps.length ≤ 2 * (n + 1) + 2 := by
        have hb := sumList_steps_length_le (List.finRange (n + 1))
          (fun i => QMLPoly.ofClause (phpTotalityClause n i))
          (fun i _ => mkPigeon i)
          (B := 1)
          (fun _ _ => by simp [mkPigeon, LSPlusDeriv.axiomPoly])
        rwa [List.length_finRange] at hb
      dsimp only [dFinal, LSPlusDeriv.castEq, LSPlusDeriv.mono, LSPlusDeriv.add]
      rw [List.length_append, List.length_append, List.length_singleton, List.length_map]
      have hbd : (4 * (n + 1) * (n + 1) + 9) * n + (2 * (n + 1) + 2) + 3 ≤
          6 * (n + 1) ^ 3 + 20 := by
        have hn_le : n ≤ n + 1 := Nat.le_succ n
        nlinarith [pow_succ (n + 1) 2, pow_succ (n + 1) 1]
      dsimp only [n] at hh_len hp_len hbd ⊢
      omega

/-- **Round & Size Separation Between `LS` and `LS₊` on `Clique_n` and `PHP_n`:**
1. On `cliquePolytope n`, `LS₊` derives `cliqueIneqQ n` in `1` round (`≤ 4n² + 8` steps),
   whereas linear `LS` requires `n - 2` rounds (`r + 2 < n → ¬ HasLSPSRoundDeriv`).
2. On `phpCNF n`, `LS₊` refutes `phpCNF n` in `1` round and `≤ 6(n + 1)³ + 20` steps,
   whereas every `LSProof (phpCNF n)` requires at least `n - 1` rounds.
3. On `clique2Axioms n` and `clique2ClausalCNF n` (`2 ≤ n`), `LS₊` gives `1`-round,
   `O(n²)`-size refutations. -/
theorem ls_vs_lsPlus_clique_and_php_separation (n : Nat) :
    ((∃ D : LSPlusRoundDeriv (polySystemToQMLAxioms (cliquePolytope n)) 1 (cliqueIneqQ n),
        D.steps.length ≤ 4 * n * n + 8) ∧
      (∀ r : Nat, r + 2 < n → ¬ HasLSPSRoundDeriv (cliquePolytope n) r (cliqueIneqQ n))) ∧
    ((∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20) ∧
      (∀ π : LSProof (phpCNF n), n - 1 ≤ π.rounds)) := by
  refine ⟨⟨cliquePolytope_lsPlus_cliqueIneq_round1 n, fun r hr => clique_linear_ls_round_lb hr⟩,
    ⟨php_lsPlus_round1_poly_refutation n, fun π => (php_lovasz_schrijver_rounds_lower_bound n π).1⟩⟩

/-- **Strict Polynomial Separation `TreeSA ⊊_p LS₊` (`treeSA_strictly_p_dominated_by_lsPlus`):**
1. **Simulation (`LS ⊆_p LS₊`):** Every `LSProof cnf` translates into `LSPlusCNFProof cnf`
   preserving rounds (`≤ π.rounds`) and steps within a linear factor (`≤ π.size + 1`).
2. **Exponential Separation (`TreeSA` vs `LS₊` on `phpCNF n`):**
   Every `TreeSAProof (phpCNF n)` requires `≥ 2 ^ (n - 1)` leaves and size, whereas `LS₊`
   refutes `phpCNF n` in `1` round and `≤ 6 * (n + 1) ^ 3 + 20` steps (`O(n³)`). -/
theorem treeSA_strictly_p_dominated_by_lsPlus (n : Nat) :
    (∀ {m : Nat} {cnf : CNF m} (π : LSProof cnf),
      ∃ π' : LSPlusCNFProof cnf, π'.rounds ≤ π.rounds ∧ π'.size ≤ π.size + 1) ∧
    ((∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) ∧
      (∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20)) := by
  refine ⟨fun π => ?_, php_tree_sa_exp_lower_bound n, php_lsPlus_round1_poly_refutation n⟩
  have hsim := ls_simulates_in_lsPlus π
  exact ⟨lsToLSPlus π, le_of_eq hsim.1, by omega⟩

end PNP.CliqueCardinalityLSPlusSeparation


