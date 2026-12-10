/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ROABPAndEvalDimensionCore
import PNP.KNS16ExpanderEvalDimROABPCore
import PNP.SchwartzZippelAndPITCore
import PNP.AFSSV16ReadKOABPCore

/-!
# Sums of ROABPs vs. 2-Pass ABPs & Exponential Read-`k` OABP Lower Bounds (`AFSSV '16` §§3–4)

This module proves the two lower-bound separations of Matthew Anderson, Michael A. Forbes,
Ramprasad Saptharishi, Amir Shpilka, and Ben Lee Volk (*CCC '16*,
`doi:10.4230/LIPIcs.CCC.2016.30`; *ACM ToCT* 10(2), 2018, `doi:10.1145/3170709`;
`ECCC TR15-184`):

1. **Sum-of-ROABPs Elimination & Separation from 2-Pass OABPs (`Sections 1–2`, §§3):**
   - `roabpPartialEval` and `roabpFinLinearComb` prove exact width-preserving closure of `ROABP`
     under partial evaluation and same-order linear combinations.
   - `afssv16_lemma_3_3` formalizes Lemma 3.3 (eliminating one `ROABP` summand via a nontrivial
     linear combination of `w + 1` partial evaluations on a prefix of its variable order, inflating
     the remaining `c - 1` widths to `(w + 1) * w`).
   - `afssv16_lemma_3_6_subgrid` and `afssv16_lemma_3_6` prove Lemma 3.6 on `P_n` (and every
     `m × m` subgrid `subgridPolyPn F R C`): `2 ^ max(a, b)` linearly independent `{0, 1}` partial
     evaluations over every `[Field F]`, plus self-reducible projection back to a nonzero scalar
     multiple of an `(m - t - 1) × (m - t - 1)` subgrid via Schwartz–Zippel (`|E| > 2 * n`) and
     shift cancellation using `|E| ≥ 3` on the final corner variable.
   - `afssv16_thm32_w15_counterexample` verifies by `decide` why choosing `t = ⌈log₂(w + 1)⌉`
     fails `2 ^ ⌊√t⌋ > w` at `w = 15`, whereas the repaired parameter `t = ⌈log₂(w + 1)⌉ ^ 2`
     yields `afssv16_theorem_3_2`: any sum of `c` width-`w` `ROABP`s computing `P_n` satisfies
     `3 * (n - c) ≤ (4 ^ c - 1) * (Nat.clog 2 (w + 1)) ^ 2` and hence
     `2 ^ √(3 * (n - c) / (4 ^ c - 1)) ≤ 2 * w`.
2. **Explicit Multilinear `ΣΠΣ` Polynomial `Q_n` & Read-`k` OABP Lower Bound (`Sections 3–4`, §§4):**
   - Constructs `polyQn F n` on `3 * n` variables (`x, y, z`) from the `n` cyclic-shift perfect
     matchings of `K_{n,n}` together with its explicit `Depth3SPSCircuit F (3 * n)` witness
     `qnDepth3Circuit` (`IsMultilinearSPS`, `topFanIn = n`, `wireCount = n * (3 * n + 3)`).
   - `afssv16_lemma_4_2` proves the characteristic-free repaired Lemma 4.2 over **every**
     `[Field F]` (including `𝔽_2` and `ℚ`): for any disjoint `S, T ⊆ X ∪ Y` with
     `10 * |S ∪ T| ≥ 18 * n`, fixing `Z` to select the maximum-crossing matching `M_i` and using
     `(1, 0)`-fixing on `S-S`, `W-W`, and `S-W` edges yields `20 * t ≥ 3 * min(|S|, |T|)` and
     `2 ^ t ≤ evalDim F S (partialEval (W ∪ Z) α (polyQn F n))`.
   - `afssv16_theorem_4_3` proves Theorem 4.3 via `r = 20 * k ^ 2` layer-block pigeonhole (handling
     `0`-read variables explicitly and neutralizing `W` layers via `partialEvalOABP` +
     `readKOABP_blockCount_bilinear_decomp`), yielding `evalDim ≤ w ^ (2 * k)` over every
     `[Field F]`.
   - `afssv16_theorem_4_4` combines Theorems 4.3 and Lemma 4.2 to prove the unconditional
     exponential lower bound `2 ^ (3 * n) ≤ w ^ (40 * k * (20 * k ^ 2) ^ k)` over **every**
     `[Field F]`.
-/

set_option autoImplicit false

namespace PNP.AFSSV16SumROABPAndReadKLowerBounds

open scoped BigOperators
open Matrix
open PNP.ROABPAndEvalDimension
open PNP.KNS16ExpanderEvalDimROABPCore
open PNP.SchwartzZippelPIT
open PNP.AFSSV16ReadKOABPCore

/-! ## Section 1: ROABP Partial Evaluation, Same-Order Linear Combinations, & Lemma 3.3 -/

section ROABPClosureAndLemma33

/-- **Width-Preserving Partial Evaluation of an `ROABP` (`roabpPartialEval`):**
Replaces every layer whose variable lies in `S` by its constant matrix evaluated at `α`, preserving
both width `w` and variable order `B.order`. -/
def roabpPartialEval {R : Type} [CommRing R] {n w : Nat} [DecidableEq (Fin n)]
    (B : ROABP R n w) (S : Finset (Fin n)) (α : Fin n → R) : ROABP R n w where
  order := B.order
  init := B.init
  layers := fun k =>
    if B.order.posToVar k ∈ S then
      [evalMatPoly (RingHom.id R) (α (B.order.posToVar k)) (B.layers k)]
    else B.layers k
  final := B.final

private theorem evalMatPoly_const_singleton {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (x : S) (M : Matrix (Fin w) (Fin w) R) :
    evalMatPoly ι x [M] = M.map ι := by
  simp [evalMatPoly]

private theorem evalMatPoly_map_hom {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (a : R) (mp : MatPoly R w) :
    (evalMatPoly (RingHom.id R) a mp).map ι = evalMatPoly ι (ι a) mp := by
  induction mp with
  | nil => ext i j; simp [evalMatPoly]
  | cons A As ih =>
      simp only [evalMatPoly]
      ext i j
      have hij := congrFun (congrFun ih i) j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        RingHom.id_apply, map_add, map_mul] at hij ⊢
      rw [hij]

/-- Exact evaluation identity for `roabpPartialEval`:
`(roabpPartialEval B S α).toMvPoly = partialEval S α B.toMvPoly`. -/
theorem roabpPartialEval_toMvPoly {F : Type} [CommRing F] {n w : Nat} [DecidableEq (Fin n)]
    (B : ROABP F n w) (S : Finset (Fin n)) (α : Fin n → F) :
    (roabpPartialEval B S α).toMvPoly = partialEval S α B.toMvPoly := by
  have hcomp : ((partialEval S α).toRingHom.comp (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)) =
      MvPolynomial.C := by
    ext c; simp
  have hpe : partialEval S α B.toMvPoly =
      B.evalHom MvPolynomial.C
        (fun v => if v ∈ S then MvPolynomial.C (α v) else MvPolynomial.X v) := by
    unfold partialEval
    rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.coe_eval₂Hom,
      B.eval₂Hom_toMvPoly]
    congr 1
    funext v
    by_cases hv : v ∈ S <;> simp [hv]
  rw [hpe]
  unfold ROABP.toMvPoly ROABP.evalHom ROABP.evalLayerList roabpPartialEval
  congr 1
  congr 1
  congr 1
  apply List.map_congr_left
  intro k _
  by_cases hk : B.order.posToVar k ∈ S
  · simp only [hk, ↓reduceIte, evalMatPoly_const_singleton, evalMatPoly_map_hom]
  · simp only [hk, ↓reduceIte]

/-- Width-`0` zero `ROABP` in any variable order `σ`. -/
def roabpZeroWidth (R : Type) [CommRing R] {n : Nat} (σ : VarOrder n) : ROABP R n 0 where
  order := σ
  init := Fin.elim0
  layers := fun _ => []
  final := Fin.elim0

/-- `roabpZeroWidth` computes `0`. -/
@[simp] theorem roabpZeroWidth_toMvPoly (R : Type) [CommRing R] {n : Nat} (σ : VarOrder n) :
    (roabpZeroWidth R σ).toMvPoly = 0 := by
  simp [ROABP.toMvPoly, ROABP.evalHom, dotProduct]

private def roabpCastWidth {R : Type} {n w₁ w₂ : Nat} (h : w₁ = w₂) (B : ROABP R n w₁) :
    ROABP R n w₂ := h ▸ B

private theorem roabpCastWidth_order {R : Type} {n w₁ w₂ : Nat} (h : w₁ = w₂) (B : ROABP R n w₁) :
    (roabpCastWidth h B).order = B.order := by subst h; rfl

private theorem roabpCastWidth_toMvPoly {R : Type} [CommRing R] {n w₁ w₂ : Nat} (h : w₁ = w₂)
    (B : ROABP R n w₁) : (roabpCastWidth h B).toMvPoly = B.toMvPoly := by subst h; rfl

/-- **Same-Order Linear Combination of `m` Width-`w` `ROABP`s (`roabpFinLinearComb`):**
Constructs a single `ROABP F n (m * w)` with variable order `σ` computing
`∑ r : Fin m, c r • (Bs r).toMvPoly`. -/
def roabpFinLinearComb {F : Type} [CommRing F] {n w : Nat} (σ : VarOrder n) :
    ∀ (m : Nat) (c : Fin m → F) (Bs : Fin m → ROABP F n w),
      (∀ r, (Bs r).order = σ) →
      { B : ROABP F n (m * w) // B.order = σ ∧ B.toMvPoly = ∑ r : Fin m, c r • (Bs r).toMvPoly }
  | 0, _, _, _ =>
      ⟨roabpCastWidth (Nat.zero_mul w).symm (roabpZeroWidth F σ),
        roabpCastWidth_order _ _, by rw [roabpCastWidth_toMvPoly, roabpZeroWidth_toMvPoly]; simp⟩
  | m + 1, c, Bs, hord =>
      let prev := roabpFinLinearComb σ m (fun r => c r.castSucc) (fun r => Bs r.castSucc)
        (fun r => hord r.castSucc)
      let last := (Bs (Fin.last m)).scale (c (Fin.last m))
      have hlast_ord : last.order = σ := hord (Fin.last m)
      have hsum_ord : prev.1.order = last.order := prev.2.1.trans hlast_ord.symm
      let comb : ROABP F n (m * w + w) := prev.1.add last hsum_ord
      ⟨roabpCastWidth (Nat.succ_mul m w).symm comb,
        (roabpCastWidth_order _ _).trans prev.2.1,
        by
          have heval : comb.toMvPoly = prev.1.toMvPoly + last.toMvPoly := by
            unfold ROABP.toMvPoly
            exact ROABP.evalHom_add prev.1 last hsum_ord MvPolynomial.C MvPolynomial.X
          have hlast_eval : last.toMvPoly = c (Fin.last m) • (Bs (Fin.last m)).toMvPoly := by
            unfold ROABP.toMvPoly
            rw [ROABP.evalHom_scale, MvPolynomial.C_mul']
          rw [roabpCastWidth_toMvPoly, heval, prev.2.2, hlast_eval, Fin.sum_univ_castSucc]⟩

/-- For any variable order `σ`, active variable set `Active`, and `t ≤ Active.card`, there exists a
prefix `U = roabpPrefixSet σ p` whose intersection with `Active` has exact cardinality `t`. -/
theorem exists_roabpPrefixSet_inter_card {n : Nat} (σ : VarOrder n)
    (Active : Finset (Fin n)) {t : Nat} (ht : t ≤ Active.card) :
    ∃ p : Nat, p ≤ n ∧ (roabpPrefixSet σ p ∩ Active).card = t := by
  have hstep : ∀ p : Nat, p < n →
      (roabpPrefixSet σ (p + 1) ∩ Active).card ≤ (roabpPrefixSet σ p ∩ Active).card + 1 := by
    intro p hp
    have hsub : roabpPrefixSet σ (p + 1) ∩ Active ⊆
        insert (σ.posToVar ⟨p, hp⟩) (roabpPrefixSet σ p ∩ Active) := by
      intro v hv
      simp only [Finset.mem_inter, roabpPrefixSet, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert] at hv ⊢
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv.1) with hlt | heq
      · exact Or.inr ⟨hlt, hv.2⟩
      · left
        have hvpos : σ.varToPos v = ⟨p, hp⟩ := Fin.ext heq
        rw [← hvpos, σ.right_inv]
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have h0 : (roabpPrefixSet σ 0 ∩ Active).card = 0 := by
    have : roabpPrefixSet σ 0 = ∅ := by ext v; simp [roabpPrefixSet]
    simp [this]
  have hn : (roabpPrefixSet σ n ∩ Active).card = Active.card := by
    have : roabpPrefixSet σ n = Finset.univ := by ext v; simp [roabpPrefixSet]
    simp [this]
  have hreach : ∀ k : Nat, k ≤ n → ∀ target : Nat,
      target ≤ (roabpPrefixSet σ k ∩ Active).card →
      ∃ p : Nat, p ≤ k ∧ (roabpPrefixSet σ p ∩ Active).card = target := by
    intro k
    induction k with
    | zero =>
        intro _ target htar
        rw [h0] at htar
        exact ⟨0, le_refl 0, by rw [h0]; omega⟩
    | succ k ih =>
        intro hkn target htar
        by_cases hle : target ≤ (roabpPrefixSet σ k ∩ Active).card
        · obtain ⟨p, hp, hpeq⟩ := ih (Nat.le_of_succ_le hkn) target hle
          exact ⟨p, Nat.le_succ_of_le hp, hpeq⟩
        · have hstepk := hstep k (Nat.lt_of_succ_le hkn)
          exact ⟨k + 1, le_refl _, by omega⟩
  exact hreach n (le_refl n) t (hn.symm ▸ ht)

/-- **AFSSV '16 Lemma 3.3 (Active-Subset Form, `afssv16_lemma_3_3_active`):**
Given `c + 1` width-`w` `ROABP`s `Bs` in possibly different variable orders, an active variable
subset `Active`, and `t ≤ Active.card`, there exists a prefix `U = roabpPrefixSet (Bs 0).order p`
with `(U ∩ Active).card = t` such that for **every** `w + 1` partial assignments `a`, some
nontrivial linear combination `∑ r, α r • partialEval U (a r) (∑ j, (Bs j).toMvPoly)` is computed
by a sum of `c` `ROABP`s of width `(w + 1) * w`. -/
theorem afssv16_lemma_3_3_active {F : Type} [Field F] {n c w t : Nat}
    (Bs : Fin (c + 1) → ROABP F n w) (Active : Finset (Fin n)) (ht : t ≤ Active.card) :
    ∃ (p : Nat), p ≤ n ∧ (roabpPrefixSet (Bs 0).order p ∩ Active).card = t ∧
      ∀ (a : Fin (w + 1) → (Fin n → F)),
        ∃ (α : Fin (w + 1) → F) (Bs' : Fin c → ROABP F n ((w + 1) * w)),
          (∃ r : Fin (w + 1), α r ≠ 0) ∧
          (∑ r : Fin (w + 1), α r • partialEval (roabpPrefixSet (Bs 0).order p) (a r)
            (∑ j : Fin (c + 1), (Bs j).toMvPoly)) =
            ∑ j : Fin c, (Bs' j).toMvPoly := by
  classical
  obtain ⟨p, hpn, hcard⟩ := exists_roabpPrefixSet_inter_card (Bs 0).order Active ht
  refine ⟨p, hpn, hcard, fun a => ?_⟩
  let U := roabpPrefixSet (Bs 0).order p
  have hdim : evalDim F U (Bs 0).toMvPoly ≤ w :=
    (kns16_lemma12_roabp_evalDim_le (Bs 0) p hpn).2
  have hdep : ¬ LinearIndependent F
      (fun r : Fin (w + 1) =>
        (⟨partialEval U (a r) (Bs 0).toMvPoly,
          Submodule.subset_span ⟨a r, rfl⟩⟩ : evalSubspace F U (Bs 0).toMvPoly)) := by
    intro hindep
    have hle := hindep.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    change w + 1 ≤ evalDim F U (Bs 0).toMvPoly at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨α, hα_sum, r₀, hr₀⟩ := hdep
  have hzero0 : (∑ r : Fin (w + 1), α r • partialEval U (a r) (Bs 0).toMvPoly) = 0 := by
    have hval := congrArg Subtype.val hα_sum
    simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hval
  let comb : ∀ j : Fin c, { B : ROABP F n ((w + 1) * w) //
      B.order = (Bs j.succ).order ∧
      B.toMvPoly = ∑ r : Fin (w + 1), α r • partialEval U (a r) (Bs j.succ).toMvPoly } :=
    fun j =>
      let res := roabpFinLinearComb (Bs j.succ).order (w + 1) α
        (fun r => roabpPartialEval (Bs j.succ) U (a r)) (fun _ => rfl)
      ⟨res.1, res.2.1, by
        rw [res.2.2]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [roabpPartialEval_toMvPoly]⟩
  refine ⟨α, fun j => (comb j).1, ⟨r₀, hr₀⟩, ?_⟩
  have hexp : (∑ r : Fin (w + 1), α r • partialEval U (a r) (∑ j : Fin (c + 1), (Bs j).toMvPoly)) =
      ∑ j : Fin (c + 1), ∑ r : Fin (w + 1), α r • partialEval U (a r) (Bs j).toMvPoly := by
    trans (∑ r : Fin (w + 1), ∑ j : Fin (c + 1), α r • partialEval U (a r) (Bs j).toMvPoly)
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum, Finset.smul_sum]
    · exact Finset.sum_comm
  rw [hexp, Fin.sum_univ_succ, hzero0, zero_add]
  refine Finset.sum_congr rfl fun j _ => (comb j).2.2.symm

/-- **AFSSV '16 Lemma 3.3 (`afssv16_lemma_3_3`):**
For any sum `f = ∑_{j : Fin (c + 1)} (Bs j).toMvPoly` of `c + 1` width-`w` `ROABP`s and any
`t ≤ n`, there exists a subset `S` of `t` variables such that for every `w + 1` partial assignments
`a`, some nontrivial linear combination of `{partialEval S (a r) f}` is computed by a sum of `c`
`ROABP`s of width `(w + 1) * w`. -/
theorem afssv16_lemma_3_3 {F : Type} [Field F] {n c w t : Nat}
    (Bs : Fin (c + 1) → ROABP F n w) (ht : t ≤ n) :
    ∃ (S : Finset (Fin n)), S.card = t ∧
      ∀ (a : Fin (w + 1) → (Fin n → F)),
        ∃ (α : Fin (w + 1) → F) (Bs' : Fin c → ROABP F n ((w + 1) * w)),
          (∃ r : Fin (w + 1), α r ≠ 0) ∧
          (∑ r : Fin (w + 1), α r • partialEval S (a r)
            (∑ j : Fin (c + 1), (Bs j).toMvPoly)) =
            ∑ j : Fin c, (Bs' j).toMvPoly := by
  have ht' : t ≤ (Finset.univ : Finset (Fin n)).card := by simpa using ht
  obtain ⟨p, _, hcard, hprop⟩ := afssv16_lemma_3_3_active Bs Finset.univ ht'
  refine ⟨roabpPrefixSet (Bs 0).order p, ?_, hprop⟩
  simpa using hcard

end ROABPClosureAndLemma33

/-! ## Section 2: Lemma 3.6 & Repaired Theorem 3.2 (Sum of `c` ROABPs vs. 2-Pass `P_n`) -/

section SumOfROABPsVsPn

/-- Grid variable set `activeGridVars n R C = { gridVar n i j | i ∈ R, j ∈ C }`. -/
def activeGridVars (n : Nat) (R C : Finset (Fin n)) : Finset (Fin (n * n)) :=
  (R ×ˢ C).image fun p => gridVar n p.1 p.2

/-- Membership in `activeGridVars n R C` is equivalent to `gridRow v ∈ R ∧ gridCol v ∈ C`. -/
@[simp] theorem mem_activeGridVars {n : Nat} {R C : Finset (Fin n)} {v : Fin (n * n)} :
    v ∈ activeGridVars n R C ↔ gridRow v ∈ R ∧ gridCol v ∈ C := by
  simp only [activeGridVars, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
    simp [hi, hj]
  · rintro ⟨hi, hj⟩
    exact ⟨(gridRow v, gridCol v), ⟨hi, hj⟩, gridVar_gridRow_gridCol v⟩

/-- Exact cardinality of `activeGridVars n R C`. -/
theorem card_activeGridVars (n : Nat) (R C : Finset (Fin n)) :
    (activeGridVars n R C).card = R.card * C.card := by
  unfold activeGridVars
  rw [Finset.card_image_of_injective _ (fun p q h => by
    have ⟨h1, h2⟩ := gridVar_injective h
    exact Prod.ext h1 h2), Finset.card_product]

/-- **Subgrid Grid Polynomial (`subgridPolyPn F R C`):**
Product of row sums and column sums restricted to rows `R` and columns `C` inside `F[x_{i,j}]`.
When `R = univ` and `C = univ`, this coincides definitionally with `polyPn F n`. -/
noncomputable def subgridPolyPn (F : Type) [CommSemiring F] {n : Nat}
    (R C : Finset (Fin n)) : MvPolynomial (Fin (n * n)) F :=
  (∏ i ∈ R, ∑ j ∈ C, MvPolynomial.X (gridVar n i j)) *
  (∏ j ∈ C, ∑ i ∈ R, MvPolynomial.X (gridVar n i j))

/-- On the full `n × n` grid, `subgridPolyPn F Finset.univ Finset.univ = polyPn F n`. -/
theorem subgridPolyPn_univ (F : Type) [CommSemiring F] (n : Nat) :
    subgridPolyPn F (Finset.univ : Finset (Fin n)) Finset.univ = polyPn F n := rfl

private theorem vars_prod_subset_biUnion_aux {R : Type} [CommSemiring R] {n : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    (∏ i ∈ s, f i).vars ⊆ s.biUnion fun i => (f i).vars := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.biUnion_insert]
      exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union_right ih)

private theorem vars_X_mem_eq {R : Type} [CommSemiring R] {N : Nat} {u v : Fin N}
    (h : u ∈ (MvPolynomial.X v : MvPolynomial (Fin N) R).vars) : u = v := by
  by_cases h0 : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one h0.symm
    have : (MvPolynomial.X v : MvPolynomial (Fin N) R) = 0 := Subsingleton.elim _ _
    rw [this] at h; simp at h
  · have : Nontrivial R := ⟨⟨1, 0, h0⟩⟩
    simpa [MvPolynomial.vars_X] using h

private theorem totalDegree_X_le_one {R : Type} [CommSemiring R] {N : Nat} (v : Fin N) :
    (MvPolynomial.X v : MvPolynomial (Fin N) R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single v 1) (1 : R)).trans ?_
  simp

private theorem vars_partialEval_subset_aux2 {F : Type} [CommRing F] {N : Nat}
    (S : Finset (Fin N)) (α : Fin N → F) (p : MvPolynomial (Fin N) F) :
    (partialEval S α p).vars ⊆ p.vars := by
  classical
  intro v hv
  rw [p.as_sum, map_sum] at hv
  obtain ⟨d, hd, hvd⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hv)
  rw [partialEval_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at hvd
  obtain ⟨m, hm, hvm⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hvd
  have hmeq : m = restrictOutside S d := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
    simp [Ne.symm hne] at hm
  subst hmeq
  have hdv : d v ≠ 0 := by
    have h0 := Finsupp.mem_support_iff.mp hvm
    unfold restrictOutside at h0
    change (if v ∈ S then 0 else d v) ≠ 0 at h0
    split_ifs at h0
    · exact absurd rfl h0
    · exact h0
  exact (MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hdv⟩

private theorem vars_subgridPolyPn_subset {F : Type} [CommSemiring F] {n : Nat}
    (R C : Finset (Fin n)) :
    ∀ v ∈ (subgridPolyPn F R C).vars, v ∈ activeGridVars n R C := by
  classical
  intro v hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with hrow | hcol
  · obtain ⟨i, hiR, hvi⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion_aux R _ hrow)
    obtain ⟨j, hjC, hvj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset C _ hvi)
    have hveq : v = gridVar n i j := vars_X_mem_eq hvj
    rw [hveq, mem_activeGridVars]; simp [hiR, hjC]
  · obtain ⟨j, hjC, hvj⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion_aux C _ hcol)
    obtain ⟨i, hiR, hvi⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset R _ hvj)
    have hveq : v = gridVar n i j := vars_X_mem_eq hvi
    rw [hveq, mem_activeGridVars]; simp [hiR, hjC]

private theorem sum_vars_ne_zero {F : Type} [Field F] {N : Nat} {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Fin N) (hf : Set.InjOn f (s : Set ι)) :
    (∑ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial (Fin N) F)) ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hs
  intro h0
  let assign : Fin N → F := fun w => if w = f i₀ then 1 else 0
  have hev := congrArg (MvPolynomial.eval assign) h0
  rw [map_sum, map_zero] at hev
  rw [Finset.sum_eq_single i₀] at hev
  · simp [assign] at hev
  · intro i hi hne
    have hfn : f i ≠ f i₀ := fun heq => hne (hf hi hi₀ heq)
    simp [assign, hfn]
  · intro hnot; exact absurd hi₀ hnot

/-- `subgridPolyPn F R C` is nonzero whenever `R.card = C.card`. -/
theorem subgridPolyPn_ne_zero {F : Type} [Field F] {n : Nat}
    (R C : Finset (Fin n)) (hcard : R.card = C.card) :
    subgridPolyPn F R C ≠ 0 := by
  by_cases hR : R = ∅
  · subst hR
    have hC : C = ∅ := Finset.card_eq_zero.mp (by simpa using hcard.symm)
    subst hC
    simp [subgridPolyPn]
  · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR
    have hCne : C.Nonempty := Finset.card_pos.mp (by rw [← hcard]; exact Finset.card_pos.mpr hRne)
    unfold subgridPolyPn
    refine mul_ne_zero ?_ ?_
    · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        sum_vars_ne_zero C hCne (fun j => gridVar n i j) fun _ _ _ _ h => (gridVar_injective h).2
    · exact Finset.prod_ne_zero_iff.mpr fun j _ =>
        sum_vars_ne_zero R hRne (fun i => gridVar n i j) fun _ _ _ _ h => (gridVar_injective h).1

private theorem totalDegree_sum_le_aux {F : Type} [CommSemiring F] {N : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin N) F) (D : Nat)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    (∑ i ∈ s, f i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (h a (Finset.mem_insert_self a t))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem totalDegree_prod_le_card_aux {F : Type} [CommSemiring F] {N : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin N) F)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ 1) :
    (∏ i ∈ s, f i).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have h1 := h a (Finset.mem_insert_self a t)
      have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private theorem totalDegree_partialEval_le {F : Type} [CommRing F] {N : Nat}
    (S : Finset (Fin N)) (α : Fin N → F) (p : MvPolynomial (Fin N) F) :
    (partialEval S α p).totalDegree ≤ p.totalDegree := by
  classical
  have hsum : partialEval S α p =
      ∑ d ∈ p.support, partialEval S α (MvPolynomial.monomial d (p.coeff d)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [hsum]
  refine totalDegree_sum_le_aux p.support _ p.totalDegree fun d hd => ?_
  rw [partialEval_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have h1 : (MvPolynomial.monomial (restrictOutside S d) (p.coeff d * ∏ v ∈ S, α v ^ d v)).totalDegree ≤
      (restrictOutside S d).sum fun _ e => e :=
    MvPolynomial.totalDegree_monomial_le (restrictOutside S d) _
  have h2 : ((restrictOutside S d).sum fun _ e => e) ≤ d.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    refine Finset.sum_le_sum fun v _ => ?_
    change (if v ∈ S then 0 else d v) ≤ d v
    split_ifs <;> omega
  have h3 : (d.sum fun _ e => e) ≤ p.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin N →₀ Nat => s.sum fun _ e => e) hd
  omega

private theorem partialEval_eq_of_vars_subset {F : Type} [CommRing F] {N : Nat}
    (S T : Finset (Fin N)) (α : Fin N → F) (p : MvPolynomial (Fin N) F)
    (hvars : ∀ v ∈ p.vars, v ∈ T) :
    partialEval S α p = partialEval (S ∩ T) α p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hmon : MvPolynomial.monomial d (p.coeff d) =
      MvPolynomial.C (p.coeff d) *
        ∏ v : Fin N, (MvPolynomial.X v : MvPolynomial (Fin N) F) ^ d v := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]; intro _; simp
  rw [hmon, map_mul, map_mul, partialEval_C, partialEval_C, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hdv : d v = 0
  · simp [hdv]
  · have hvT : v ∈ T := hvars v ((MvPolynomial.mem_vars_iff_mem_support v).mpr
      ⟨d, hd, Finsupp.mem_support_iff.mpr hdv⟩)
    rw [map_pow, map_pow, partialEval_X, partialEval_X]
    simp [hvT]

private theorem partialEval_eq_C_eval_of_vars_subset {F : Type} [CommRing F] {N : Nat}
    (U : Finset (Fin N)) (α : Fin N → F) (p : MvPolynomial (Fin N) F)
    (hvars : ∀ v ∈ p.vars, v ∈ U) :
    partialEval U α p = MvPolynomial.C (MvPolynomial.eval α p) := by
  have h1 : partialEval U α p = partialEval Finset.univ α p := by
    have := partialEval_eq_of_vars_subset Finset.univ U α p hvars
    simpa [Finset.univ_inter] using this.symm
  rw [h1]
  have hcomp : (partialEval (Finset.univ : Finset (Fin N)) α).toRingHom =
      (MvPolynomial.C : F →+* MvPolynomial (Fin N) F).comp (MvPolynomial.eval α) := by
    apply MvPolynomial.ringHom_ext <;> simp
  exact congrArg (fun h => h p) hcomp

private theorem partialEval_comp_disjoint {F : Type} [CommRing F] {N : Nat}
    (U₁ U₂ : Finset (Fin N)) (α₁ α₂ : Fin N → F) (p : MvPolynomial (Fin N) F) :
    partialEval U₂ α₂ (partialEval U₁ α₁ p) =
      partialEval (U₁ ∪ U₂) (fun v => if v ∈ U₁ then α₁ v else α₂ v) p := by
  have hcomp : (partialEval U₂ α₂).comp (partialEval U₁ α₁) =
      partialEval (U₁ ∪ U₂) (fun v => if v ∈ U₁ then α₁ v else α₂ v) := by
    apply MvPolynomial.algHom_ext; intro v
    simp only [AlgHom.comp_apply, partialEval_X, Finset.mem_union]
    by_cases h1 : v ∈ U₁
    · simp [h1]
    · by_cases h2 : v ∈ U₂ <;> simp [h1, h2]
  exact congrArg (fun h => h p) hcomp

private theorem exists_superset_card {α : Type*} [DecidableEq α]
    (A B : Finset α) (hAB : A ⊆ B) {t : Nat} (hAt : A.card ≤ t) (htB : t ≤ B.card) :
    ∃ D : Finset α, A ⊆ D ∧ D ⊆ B ∧ D.card = t := by
  have hdiff : t - A.card ≤ (B \ A).card := by
    rw [Finset.card_sdiff_of_subset hAB]; omega
  obtain ⟨E, hEB, hEcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨A ∪ E, Finset.subset_union_left, Finset.union_subset hAB (hEB.trans Finset.sdiff_subset), ?_⟩
  have hdisj : Disjoint A E := Disjoint.mono_right hEB disjoint_sdiff_self_right
  rw [Finset.card_union_of_disjoint hdisj, hEcard]
  omega

/-- Auxiliary column-dominant case of AFSSV Lemma 3.6 Part 1:
when `S ⊆ activeGridVars n R C` has `Srows.card < R.card` and `Scols.card < C.card`,
there exist `2 ^ Scols.card` explicit `{0, 1}` partial evaluations on `S` making
`partialEval S (a b) (subgridPolyPn F R C)` linearly independent over `F`. -/
private theorem subgridPolyPn_indep_cols {F : Type} [Field F] {n : Nat}
    (R C : Finset (Fin n)) (S : Finset (Fin (n * n)))
    (hS_sub : S ⊆ activeGridVars n R C)
    (hRlt : (S.image gridRow).card < R.card)
    (hClt : (S.image gridCol).card < C.card) :
    ∃ a : (Fin (S.image gridCol).card → Bool) → (Fin (n * n) → F),
      (∀ b w, a b w = 0 ∨ a b w = 1) ∧
      LinearIndependent F (fun b => partialEval S (a b) (subgridPolyPn F R C)) := by
  classical
  let Srows := S.image gridRow
  let Scols := S.image gridCol
  have hSrows_sub : Srows ⊆ R := by
    intro i hi; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    exact (mem_activeGridVars.mp (hS_sub hv)).1
  have hScols_sub : Scols ⊆ C := by
    intro j hj; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    exact (mem_activeGridVars.mp (hS_sub hv)).2
  have hRrem_ne : (R \ Srows).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hSrows_sub]; dsimp only [Srows]; omega)
  have hCrem_ne : (C \ Scols).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hScols_sub]; dsimp only [Scols]; omega)
  have hCne : C.Nonempty := hCrem_ne.mono Finset.sdiff_subset
  have hRne : R.Nonempty := hRrem_ne.mono Finset.sdiff_subset
  let P_in : MvPolynomial (Fin (n * n)) F :=
    (∏ j ∈ Scols, ∑ i ∈ R, MvPolynomial.X (gridVar n i j)) *
    (∏ i ∈ Srows, ∑ j ∈ C, MvPolynomial.X (gridVar n i j))
  let Q_out : MvPolynomial (Fin (n * n)) F :=
    (∏ i ∈ R \ Srows, ∑ j ∈ C, MvPolynomial.X (gridVar n i j)) *
    (∏ j ∈ C \ Scols, ∑ i ∈ R, MvPolynomial.X (gridVar n i j))
  have hfac : subgridPolyPn F R C = P_in * Q_out := by
    unfold subgridPolyPn
    have hRsplit : (∏ i ∈ R, (∑ j ∈ C, (MvPolynomial.X (gridVar n i j) : MvPolynomial (Fin (n * n)) F))) =
        (∏ i ∈ Srows, ∑ j ∈ C, MvPolynomial.X (gridVar n i j)) *
        (∏ i ∈ R \ Srows, ∑ j ∈ C, MvPolynomial.X (gridVar n i j)) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hSrows_sub]
    have hCsplit : (∏ j ∈ C, (∑ i ∈ R, (MvPolynomial.X (gridVar n i j) : MvPolynomial (Fin (n * n)) F))) =
        (∏ j ∈ Scols, ∑ i ∈ R, MvPolynomial.X (gridVar n i j)) *
        (∏ j ∈ C \ Scols, ∑ i ∈ R, MvPolynomial.X (gridVar n i j)) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hScols_sub]
    rw [hRsplit, hCsplit]; dsimp only [P_in, Q_out]; ring
  have hQ_avoid : ∀ v ∈ Q_out.vars, v ∉ S := by
    intro v hv hvS
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with h1 | h2
    · obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion_aux _ _ h1)
      obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hvi)
      have heq : v = gridVar n i j := vars_X_mem_eq hvj
      have hiS : i ∈ Srows := by
        rw [← gridRow_gridVar (n := n) i j, ← heq]; exact Finset.mem_image_of_mem _ hvS
      exact (Finset.mem_sdiff.mp hi).2 hiS
    · obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion_aux _ _ h2)
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hvj)
      have heq : v = gridVar n i j := vars_X_mem_eq hvi
      have hjS : j ∈ Scols := by
        rw [← gridCol_gridVar (n := n) i j, ← heq]; exact Finset.mem_image_of_mem _ hvS
      exact (Finset.mem_sdiff.mp hj).2 hjS
  have hQ_ne : Q_out ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        sum_vars_ne_zero C hCne (fun j => gridVar n i j) fun _ _ _ _ h => (gridVar_injective h).2
    · exact Finset.prod_ne_zero_iff.mpr fun j _ =>
        sum_vars_ne_zero R hRne (fun i => gridVar n i j) fun _ _ _ _ h => (gridVar_injective h).1
  let Z0 : Finset (Fin (n * n)) := activeGridVars n Srows Scols \ S
  let φ : MvPolynomial (Fin (n * n)) F →ₐ[F] MvPolynomial (Fin (n * n)) F :=
    MvPolynomial.aeval fun w => if w ∈ Z0 then 0 else MvPolynomial.X w
  have hφ_comm : ∀ α : Fin (n * n) → F, ∀ p, φ (partialEval S α p) = partialEval S α (φ p) := by
    intro α p
    have hcomp : φ.comp (partialEval S α) = (partialEval S α).comp φ := by
      apply MvPolynomial.algHom_ext; intro w
      by_cases hwS : w ∈ S
      · have hwNotZ0 : w ∉ Z0 := fun h => (Finset.mem_sdiff.mp h).2 hwS
        simp [φ, partialEval, hwS, hwNotZ0]
      · by_cases hwZ0 : w ∈ Z0 <;> simp [φ, partialEval, hwS, hwZ0]
    exact congrArg (fun h => h p) hcomp
  let embC : Fin Scols.card ≃ Scols := (Fintype.equivFinOfCardEq (Fintype.card_coe Scols)).symm
  let colAt : Fin Scols.card → Fin n := fun k => (embC k).val
  let V : Finset (Fin (n * n)) := activeGridVars n (R \ Srows) Scols
  have hSV_disj : Disjoint S V := by
    rw [Finset.disjoint_left]
    intro v hvS hvV
    have hiR : gridRow v ∈ R \ Srows := (mem_activeGridVars.mp hvV).1
    exact (Finset.mem_sdiff.mp hiR).2 (Finset.mem_image_of_mem _ hvS)
  let Us : Fin Scols.card → Finset (Fin (n * n)) := fun k =>
    S.filter fun v => gridCol v = colAt k
  let Vs : Fin Scols.card → Finset (Fin (n * n)) := fun k =>
    (R \ Srows).image fun i => gridVar n i (colAt k)
  let g_row : MvPolynomial (Fin (n * n)) F :=
    φ (∏ i ∈ Srows, ∑ j ∈ C, MvPolynomial.X (gridVar n i j))
  have hφ_Pin : φ P_in =
      (∏ k : Fin Scols.card, ((∑ x ∈ Vs k, MvPolynomial.X x) + ∑ x ∈ Us k, MvPolynomial.X x)) *
        g_row := by
    dsimp only [P_in, g_row]
    rw [map_mul, map_prod]
    congr 1
    rw [← Finset.prod_coe_sort Scols, ← Equiv.prod_comp embC]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sum]
    have hRsplit : (∑ i ∈ R, φ (MvPolynomial.X (gridVar n i (colAt k)))) =
        (∑ i ∈ R \ Srows, φ (MvPolynomial.X (gridVar n i (colAt k)))) +
        (∑ i ∈ Srows, φ (MvPolynomial.X (gridVar n i (colAt k)))) := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hSrows_sub]
    rw [hRsplit]
    congr 1
    · rw [Finset.sum_image (fun a _ b _ h => (gridVar_injective h).1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnotZ : gridVar n i (colAt k) ∉ Z0 := fun h => by
        have hmem := mem_activeGridVars.mp (Finset.mem_sdiff.mp h).1
        simp only [gridRow_gridVar] at hmem
        exact (Finset.mem_sdiff.mp hi).2 hmem.1
      simp [φ, hnotZ]
    · have hSsum : (∑ i ∈ Srows, φ (MvPolynomial.X (gridVar n i (colAt k)))) =
          ∑ i ∈ Srows.filter (fun i => gridVar n i (colAt k) ∈ S),
            MvPolynomial.X (gridVar n i (colAt k)) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun i => gridVar n i (colAt k) ∈ S) Srows)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hmemS : gridVar n i (colAt k) ∈ S := (Finset.mem_filter.mp hi).2
          have hnotZ : gridVar n i (colAt k) ∉ Z0 := fun h => (Finset.mem_sdiff.mp h).2 hmemS
          simp [φ, hnotZ]
        · intro i hi hnot
          have hnotS : gridVar n i (colAt k) ∉ S := fun h =>
            hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
          have hmemZ : gridVar n i (colAt k) ∈ Z0 :=
            Finset.mem_sdiff.mpr
              ⟨mem_activeGridVars.mpr ⟨by simp [hi], by rw [gridCol_gridVar]; exact (embC k).2⟩,
               hnotS⟩
          simp [φ, hmemZ]
      rw [hSsum]
      refine Finset.sum_bij (fun i _ => gridVar n i (colAt k)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, by simp⟩
      · intro i₁ _ i₂ _ h; exact (gridVar_injective h).1
      · intro v hv
        obtain ⟨hvS, hvcol⟩ := Finset.mem_filter.mp hv
        refine ⟨gridRow v, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hvS, ?_⟩, ?_⟩
        · rw [← hvcol, gridVar_gridRow_gridCol]; exact hvS
        · rw [← hvcol, gridVar_gridRow_gridCol]
  have hg_avoid : ∀ w ∈ g_row.vars, w ∉ V := by
    intro w hw hwV
    dsimp only [g_row] at hw
    rw [map_prod] at hw
    obtain ⟨i, hiS, hwi⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion_aux Srows _ hw)
    rw [map_sum] at hwi
    obtain ⟨j, _, hwj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset C _ hwi)
    simp only [φ, MvPolynomial.aeval_X] at hwj
    split_ifs at hwj
    · simp at hwj
    · have hweq : w = gridVar n i j := vars_X_mem_eq hwj
      have hrow : gridRow w ∈ R \ Srows := (mem_activeGridVars.mp hwV).1
      rw [hweq, gridRow_gridVar] at hrow
      exact (Finset.mem_sdiff.mp hrow).2 hiS
  have hg_ne : ∀ α : Fin (n * n) → F, partialEval S α g_row ≠ 0 := by
    intro α
    dsimp only [g_row]
    rw [map_prod, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hiS => ?_
    obtain ⟨j₀, hj₀⟩ := hCrem_ne
    intro h0
    have hev := congrArg (MvPolynomial.eval fun w => if w = gridVar n i j₀ then 1 else 0) h0
    have hev0 := congrArg (MvPolynomial.eval fun _ => (0 : F)) h0
    have hdiff : MvPolynomial.eval (fun w => if w = gridVar n i j₀ then 1 else 0)
        (partialEval S α (φ (∑ j ∈ C, MvPolynomial.X (gridVar n i j)))) -
      MvPolynomial.eval (fun _ => (0 : F))
        (partialEval S α (φ (∑ j ∈ C, MvPolynomial.X (gridVar n i j)))) = 1 := by
      rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j₀]
      · have hj₀_not : gridVar n i j₀ ∉ S := fun h => by
          have hmem := Finset.mem_image_of_mem gridCol h
          rw [gridCol_gridVar] at hmem
          exact (Finset.mem_sdiff.mp hj₀).2 hmem
        have hj₀_notZ : gridVar n i j₀ ∉ Z0 := fun h => by
          have := (mem_activeGridVars.mp (Finset.mem_sdiff.mp h).1).2
          simp only [gridCol_gridVar] at this
          exact (Finset.mem_sdiff.mp hj₀).2 this
        simp [φ, hj₀_not, hj₀_notZ]
      · intro j _ hne
        have hveq : gridVar n i j ≠ gridVar n i j₀ := fun h => hne (gridVar_injective h).2
        simp only [φ, MvPolynomial.aeval_X]
        by_cases hZ : gridVar n i j ∈ Z0
        · simp [hZ]
        · by_cases hS : gridVar n i j ∈ S <;> simp [hZ, hS, hveq]
      · intro hnot; exact absurd (Finset.mem_sdiff.mp hj₀).1 hnot
    rw [hev, hev0, map_zero, map_zero, sub_self] at hdiff
    exact zero_ne_one hdiff
  have hlem25 := afssv16_lemma_2_5_disjoint_forms S V hSV_disj Us Vs
    (fun _ => Finset.filter_subset _ S)
    (fun k v hv => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact mem_activeGridVars.mpr ⟨by simp [hi], by rw [gridCol_gridVar]; exact (embC k).2⟩)
    (fun k => by
      obtain ⟨v, hvS, hvcol⟩ := Finset.mem_image.mp (embC k).2
      exact ⟨v, Finset.mem_filter.mpr ⟨hvS, hvcol⟩⟩)
    (fun k => by
      obtain ⟨i, hi⟩ := hRrem_ne
      exact ⟨gridVar n i (colAt k), Finset.mem_image_of_mem _ hi⟩)
    (fun k₁ k₂ hne => Finset.disjoint_left.mpr fun v h1 h2 => by
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2
      exact hne (embC.injective (Subtype.ext (hc1.symm.trans hc2))))
    (fun k₁ k₂ hne => Finset.disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (embC.injective (Subtype.ext (gridVar_injective heq).2.symm)))
    g_row hg_avoid hg_ne
  obtain ⟨⟨a, ha01, hindep_img⟩, _⟩ := hlem25
  have hindep_Pin : LinearIndependent F (fun b => partialEval S (a b) P_in) := by
    refine LinearIndependent.of_comp φ.toLinearMap ?_
    have heq : (fun b => φ.toLinearMap (partialEval S (a b) P_in)) =
        (fun b => partialEval S (a b)
          ((∏ k : Fin Scols.card, ((∑ x ∈ Vs k, MvPolynomial.X x) +
            ∑ x ∈ Us k, MvPolynomial.X x)) * g_row)) := by
      funext b; change φ (partialEval S (a b) P_in) = _; rw [hφ_comm, hφ_Pin]
    change LinearIndependent F (fun b => φ.toLinearMap (partialEval S (a b) P_in))
    rw [heq]; exact hindep_img
  refine ⟨a, ha01, ?_⟩
  rw [linearIndependent_iff'] at hindep_Pin ⊢
  intro s c hsum b hb
  have hmul : (∑ x ∈ s, c x • partialEval S (a x) (subgridPolyPn F R C)) =
      (∑ x ∈ s, c x • partialEval S (a x) P_in) * Q_out := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hfac, map_mul, partialEval_eq_self_of_disjoint (a x) hQ_avoid, smul_mul_assoc]
  rw [hmul] at hsum
  exact hindep_Pin s c ((mul_eq_zero.mp hsum).resolve_right hQ_ne) b hb

-- Row/column transpose equivalence on `MvPolynomial (Fin (n * n)) F`.
private noncomputable def gridTransposeHom (F : Type) [CommRing F] (n : Nat) :
    MvPolynomial (Fin (n * n)) F →ₐ[F] MvPolynomial (Fin (n * n)) F :=
  MvPolynomial.aeval fun v => MvPolynomial.X (gridVar n (gridCol v) (gridRow v))

private theorem gridTransposeHom_invol {F : Type} [CommRing F] {n : Nat}
    (p : MvPolynomial (Fin (n * n)) F) :
    gridTransposeHom F n (gridTransposeHom F n p) = p := by
  have hcomp : (gridTransposeHom F n).comp (gridTransposeHom F n) =
      AlgHom.id F (MvPolynomial (Fin (n * n)) F) := by
    apply MvPolynomial.algHom_ext; intro v; simp [gridTransposeHom]
  exact congrArg (fun h => h p) hcomp

private theorem gridTransposeHom_subgridPolyPn {F : Type} [CommRing F] {n : Nat}
    (R C : Finset (Fin n)) :
    gridTransposeHom F n (subgridPolyPn F R C) = subgridPolyPn F C R := by
  unfold subgridPolyPn
  rw [map_mul, map_prod, map_prod]
  rw [mul_comm (∏ x ∈ R, _)]
  congr 1 <;> refine Finset.prod_congr rfl fun _ _ => by rw [map_sum]; simp [gridTransposeHom]

/-- **AFSSV '16 Lemma 3.6 (Generalized Subgrid Form, `afssv16_lemma_3_6_subgrid`):**
Let `R, C ⊆ Fin n` have `R.card = m`, `C.card = m`, and let `S ⊆ activeGridVars n R C` have size
`t < m` with `r_cnt := max (S.image gridRow).card (S.image gridCol).card`.
1. Over **every** `[Field F]`, `r_cnt ^ 2 ≥ t` and there exist `2 ^ r_cnt` explicit `{0, 1}`
   partial evaluations `a` on `S` such that `{ partialEval S (a b) (subgridPolyPn F R C) }` is
   linearly independent over `F`.
2. Over any `[Field F]` with a finite subset `E : Finset F` satisfying `2 * t < E.card` and
   `3 ≤ E.card`, for **every** nontrivial linear combination
   `g = ∑ b, α b • partialEval S (a b) (subgridPolyPn F R C)`, there exist subgrid sets
   `R' ⊆ R`, `C' ⊆ C` with `R'.card = m - t - 1`, `C'.card = m - t - 1`, a variable set `U`, an
   assignment `γ`, and a nonzero scalar `c ≠ 0` such that
   `partialEval U γ g = MvPolynomial.C c * subgridPolyPn F R' C'`. -/
theorem afssv16_lemma_3_6_subgrid {F : Type} [Field F] {n m t : Nat}
    (R C : Finset (Fin n)) (hR : R.card = m) (hC : C.card = m)
    (S : Finset (Fin (n * n))) (hS_sub : S ⊆ activeGridVars n R C)
    (hS_card : S.card = t) (ht : t < m) :
    let r_cnt := max (S.image gridRow).card (S.image gridCol).card
    t ≤ r_cnt * r_cnt ∧
    ∃ a : (Fin r_cnt → Bool) → (Fin (n * n) → F),
      (∀ b w, a b w = 0 ∨ a b w = 1) ∧
      LinearIndependent F (fun b => partialEval S (a b) (subgridPolyPn F R C)) ∧
      ∀ (E : Finset F), 2 * t < E.card → 3 ≤ E.card →
        ∀ (α : (Fin r_cnt → Bool) → F), (∃ b, α b ≠ 0) →
          ∃ (R' C' : Finset (Fin n)) (U : Finset (Fin (n * n))) (γ : Fin (n * n) → F) (c : F),
            R' ⊆ R ∧ C' ⊆ C ∧ R'.card = m - t - 1 ∧ C'.card = m - t - 1 ∧ c ≠ 0 ∧
            partialEval U γ
              (∑ b : Fin r_cnt → Bool, α b • partialEval S (a b) (subgridPolyPn F R C)) =
              MvPolynomial.C c * subgridPolyPn F R' C' := by
  classical
  let Srows := S.image gridRow
  let Scols := S.image gridCol
  let r_cnt := max Srows.card Scols.card
  have hSrows_sub : Srows ⊆ R := fun i hi => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi; exact (mem_activeGridVars.mp (hS_sub hv)).1
  have hScols_sub : Scols ⊆ C := fun j hj => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj; exact (mem_activeGridVars.mp (hS_sub hv)).2
  have hSrows_le : Srows.card ≤ t := hS_card ▸ Finset.card_image_le
  have hScols_le : Scols.card ≤ t := hS_card ▸ Finset.card_image_le
  have hS_sub_prod : S ⊆ activeGridVars n Srows Scols := fun v hv =>
    mem_activeGridVars.mpr ⟨Finset.mem_image_of_mem _ hv, Finset.mem_image_of_mem _ hv⟩
  have ht_le_sq : t ≤ r_cnt * r_cnt := by
    calc t = S.card := hS_card.symm
      _ ≤ (activeGridVars n Srows Scols).card := Finset.card_le_card hS_sub_prod
      _ = Srows.card * Scols.card := card_activeGridVars n Srows Scols
      _ ≤ r_cnt * r_cnt := Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  have hpart1 : ∃ a : (Fin r_cnt → Bool) → (Fin (n * n) → F),
      (∀ b w, a b w = 0 ∨ a b w = 1) ∧
      LinearIndependent F (fun b => partialEval S (a b) (subgridPolyPn F R C)) := by
    by_cases hcmp : Srows.card ≤ Scols.card
    · have hreq : r_cnt = Scols.card := max_eq_right hcmp
      have hRlt : (S.image gridRow).card < R.card := by dsimp only [Srows] at hSrows_le; omega
      have hClt : (S.image gridCol).card < C.card := by dsimp only [Scols] at hScols_le; omega
      obtain ⟨a₀, ha₀, hind₀⟩ := subgridPolyPn_indep_cols (F := F) R C S hS_sub hRlt hClt
      let e : (Fin r_cnt → Bool) ≃ (Fin Scols.card → Bool) :=
        Equiv.arrowCongr (finCongr hreq) (Equiv.refl Bool)
      exact ⟨fun b => a₀ (e b), fun b w => ha₀ (e b) w, hind₀.comp e e.injective⟩
    · have hreq : r_cnt = Srows.card := max_eq_left (Nat.le_of_not_le hcmp)
      let swap : Fin (n * n) → Fin (n * n) := fun v => gridVar n (gridCol v) (gridRow v)
      have hswap_invol : ∀ v, swap (swap v) = v := fun v => by simp [swap]
      let St := S.image swap
      have hSt_sub : St ⊆ activeGridVars n C R := fun w hw => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have ⟨hi, hj⟩ := mem_activeGridVars.mp (hS_sub hv)
        exact mem_activeGridVars.mpr ⟨by simp [swap, hj], by simp [swap, hi]⟩
      have hSt_rows : (St.image gridRow) = Scols := by
        ext j; simp only [St, Scols, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, by simp [swap]⟩
        · rintro ⟨v, hv, rfl⟩; exact ⟨swap v, ⟨v, hv, rfl⟩, by simp [swap]⟩
      have hSt_cols : (St.image gridCol) = Srows := by
        ext i; simp only [St, Srows, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, by simp [swap]⟩
        · rintro ⟨v, hv, rfl⟩; exact ⟨swap v, ⟨v, hv, rfl⟩, by simp [swap]⟩
      obtain ⟨a₀, ha₀, hind₀⟩ := subgridPolyPn_indep_cols (F := F) C R St hSt_sub
        (by rw [hSt_rows]; exact lt_of_le_of_lt hScols_le (hC.symm ▸ ht))
        (by rw [hSt_cols]; exact lt_of_le_of_lt hSrows_le (hR.symm ▸ ht))
      have hT_comm : ∀ (α : Fin (n * n) → F) (p : MvPolynomial (Fin (n * n)) F),
          gridTransposeHom F n (partialEval S (fun v => α (swap v)) p) =
            partialEval St α (gridTransposeHom F n p) := by
        intro α p
        have hcomp : (gridTransposeHom F n).comp (partialEval S (fun v => α (swap v))) =
            (partialEval St α).comp (gridTransposeHom F n) := by
          apply MvPolynomial.algHom_ext; intro v
          simp only [AlgHom.comp_apply, gridTransposeHom, MvPolynomial.aeval_X, partialEval_X]
          by_cases hvS : v ∈ S
          · have hmem : swap v ∈ St := Finset.mem_image_of_mem swap hvS
            simp [hvS, hmem, swap]
          · have hnot : swap v ∉ St := fun h => by
              obtain ⟨u, huS, huq⟩ := Finset.mem_image.mp h
              have : u = v := by simpa [hswap_invol] using congrArg swap huq
              exact hvS (this ▸ huS)
            simp [hvS, hnot, swap]
        exact congrArg (fun h => h p) hcomp
      let e : (Fin r_cnt → Bool) ≃ (Fin (St.image gridCol).card → Bool) :=
        Equiv.arrowCongr (finCongr (hreq.trans (congrArg Finset.card hSt_cols.symm))) (Equiv.refl Bool)
      refine ⟨fun b v => a₀ (e b) (swap v), fun b w => ha₀ (e b) (swap w), ?_⟩
      refine LinearIndependent.of_comp (gridTransposeHom F n).toLinearMap ?_
      have heq : (fun b => (gridTransposeHom F n).toLinearMap
          (partialEval S (fun v => a₀ (e b) (swap v)) (subgridPolyPn F R C))) =
          (fun b => partialEval St (a₀ (e b)) (subgridPolyPn F C R)) := by
        funext b
        change gridTransposeHom F n (partialEval S (fun v => a₀ (e b) (swap v)) (subgridPolyPn F R C)) = _
        rw [hT_comm, gridTransposeHom_subgridPolyPn]
      change LinearIndependent F (fun b => (gridTransposeHom F n).toLinearMap
        (partialEval S (fun v => a₀ (e b) (swap v)) (subgridPolyPn F R C)))
      rw [heq]
      exact hind₀.comp e e.injective
  obtain ⟨a, ha01, hindep⟩ := hpart1
  refine ⟨ht_le_sq, a, ha01, hindep, fun E hEdeg hE3 α hα => ?_⟩
  -- Part 2: self-reducible projection to an `(m - t - 1) × (m - t - 1)` subgrid.
  let g := ∑ b : Fin r_cnt → Bool, α b • partialEval S (a b) (subgridPolyPn F R C)
  have hg_ne : g ≠ 0 := by
    intro h0
    obtain ⟨b₀, hb₀⟩ := hα
    rw [Fintype.linearIndependent_iff] at hindep
    exact hb₀ (hindep α h0 b₀)
  obtain ⟨Rdel, hSrows_Rdel, hRdel_sub, hRdel_card⟩ :=
    exists_superset_card Srows R hSrows_sub hSrows_le (by omega)
  obtain ⟨Cdel, hScols_Cdel, hCdel_sub, hCdel_card⟩ :=
    exists_superset_card Scols C hScols_sub hScols_le (by omega)
  let Rrem := R \ Rdel
  let Crem := C \ Cdel
  have hRrem_card : Rrem.card = m - t := by
    rw [Finset.card_sdiff_of_subset hRdel_sub, hR, hRdel_card]
  have hCrem_card : Crem.card = m - t := by
    rw [Finset.card_sdiff_of_subset hCdel_sub, hC, hCdel_card]
  let P_del : MvPolynomial (Fin (n * n)) F :=
    (∏ i ∈ Rdel, ∑ j ∈ C, MvPolynomial.X (gridVar n i j)) *
    (∏ j ∈ Cdel, ∑ i ∈ R, MvPolynomial.X (gridVar n i j))
  let Q_rem : MvPolynomial (Fin (n * n)) F :=
    (∏ i ∈ Rrem, ∑ j ∈ C, MvPolynomial.X (gridVar n i j)) *
    (∏ j ∈ Crem, ∑ i ∈ R, MvPolynomial.X (gridVar n i j))
  have hfac_del : subgridPolyPn F R C = P_del * Q_rem := by
    unfold subgridPolyPn
    have h1 : (∏ i ∈ R, (∑ j ∈ C, (MvPolynomial.X (gridVar n i j) : MvPolynomial (Fin (n * n)) F))) =
        (∏ i ∈ Rdel, ∑ j ∈ C, MvPolynomial.X (gridVar n i j)) *
        (∏ i ∈ Rrem, ∑ j ∈ C, MvPolynomial.X (gridVar n i j)) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hRdel_sub]
    have h2 : (∏ j ∈ C, (∑ i ∈ R, (MvPolynomial.X (gridVar n i j) : MvPolynomial (Fin (n * n)) F))) =
        (∏ j ∈ Cdel, ∑ i ∈ R, MvPolynomial.X (gridVar n i j)) *
        (∏ j ∈ Crem, ∑ i ∈ R, MvPolynomial.X (gridVar n i j)) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hCdel_sub]
    rw [h1, h2]; dsimp only [P_del, Q_rem]; ring
  have hQrem_avoid_S : ∀ v ∈ Q_rem.vars, v ∉ S := by
    intro v hv hvS
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with h1 | h2
    · obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion_aux _ _ h1)
      obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hvi)
      have heq : v = gridVar n i j := vars_X_mem_eq hvj
      have hiR : i ∈ Rdel := hSrows_Rdel (by
        rw [← gridRow_gridVar (n := n) i j, ← heq]; exact Finset.mem_image_of_mem _ hvS)
      exact (Finset.mem_sdiff.mp hi).2 hiR
    · obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion_aux _ _ h2)
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hvj)
      have heq : v = gridVar n i j := vars_X_mem_eq hvi
      have hjC : j ∈ Cdel := hScols_Cdel (by
        rw [← gridCol_gridVar (n := n) i j, ← heq]; exact Finset.mem_image_of_mem _ hvS)
      exact (Finset.mem_sdiff.mp hj).2 hjC
  let hpoly : MvPolynomial (Fin (n * n)) F :=
    ∑ b : Fin r_cnt → Bool, α b • partialEval S (a b) P_del
  have hg_eq : g = hpoly * Q_rem := by
    dsimp only [g, hpoly]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hfac_del, map_mul, partialEval_eq_self_of_disjoint (a b) hQrem_avoid_S, smul_mul_assoc]
  have hh_ne : hpoly ≠ 0 := fun h0 => hg_ne (by rw [hg_eq, h0, zero_mul])
  have hh_deg : hpoly.totalDegree ≤ 2 * t := by
    have hPdel_deg : P_del.totalDegree ≤ 2 * t := by
      have hd1 : (∏ i ∈ Rdel, ∑ j ∈ C,
          (MvPolynomial.X (gridVar n i j) : MvPolynomial (Fin (n * n)) F)).totalDegree ≤ t := by
        rw [← hRdel_card]
        refine totalDegree_prod_le_card_aux Rdel _ fun i _ =>
          totalDegree_sum_le_aux C _ 1 fun j _ => totalDegree_X_le_one _
      have hd2 : (∏ j ∈ Cdel, ∑ i ∈ R,
          (MvPolynomial.X (gridVar n i j) : MvPolynomial (Fin (n * n)) F)).totalDegree ≤ t := by
        rw [← hCdel_card]
        refine totalDegree_prod_le_card_aux Cdel _ fun j _ =>
          totalDegree_sum_le_aux R _ 1 fun i _ => totalDegree_X_le_one _
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    refine totalDegree_sum_le_aux Finset.univ _ (2 * t) fun b _ => ?_
    exact (MvPolynomial.totalDegree_smul_le _ _).trans
      ((totalDegree_partialEval_le S (a b) P_del).trans hPdel_deg)
  let Udel : Finset (Fin (n * n)) := activeGridVars n Rdel C ∪ activeGridVars n R Cdel
  have hh_vars : ∀ v ∈ hpoly.vars, v ∈ Udel := by
    intro v hv
    obtain ⟨b, _, hvb⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hv)
    have hvb' : v ∈ (partialEval S (a b) P_del).vars := by
      have hsm : α b • partialEval S (a b) P_del = MvPolynomial.C (α b) * partialEval S (a b) P_del := by
        rw [MvPolynomial.C_mul']
      rw [hsm] at hvb
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvb) with hC0 | hP0
      · simp at hC0
      · exact hP0
    have hvP : v ∈ P_del.vars := vars_partialEval_subset_aux2 S (a b) P_del hvb'
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvP) with h1 | h2
    · obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion_aux _ _ h1)
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hvi)
      have heq : v = gridVar n i j := vars_X_mem_eq hvj
      exact Finset.mem_union_left _ (by rw [heq, mem_activeGridVars]; simp [hi, hj])
    · obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion_aux _ _ h2)
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hvj)
      have heq : v = gridVar n i j := vars_X_mem_eq hvi
      exact Finset.mem_union_right _ (by rw [heq, mem_activeGridVars]; simp [hi, hj])
  obtain ⟨a_del, _, ha_del_ne⟩ := schwartz_zippel_nonzero_point_exists hh_ne hh_deg hEdeg
  let c₁ : F := MvPolynomial.eval a_del hpoly
  have hc₁ : c₁ ≠ 0 := ha_del_ne
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < Rrem.card)
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < Crem.card)
  let R' := Rrem.erase i₀
  let C' := Crem.erase j₀
  have hR'_sub : R' ⊆ R := (Finset.erase_subset i₀ Rrem).trans Finset.sdiff_subset
  have hC'_sub : C' ⊆ C := (Finset.erase_subset j₀ Crem).trans Finset.sdiff_subset
  have hR'_card : R'.card = m - t - 1 := by rw [Finset.card_erase_of_mem hi₀, hRrem_card]
  have hC'_card : C'.card = m - t - 1 := by rw [Finset.card_erase_of_mem hj₀, hCrem_card]
  let α_shift : Fin n → F := fun i => ∑ j ∈ Cdel, a_del (gridVar n i j)
  let β_shift : Fin n → F := fun j => ∑ i ∈ Rdel, a_del (gridVar n i j)
  let δ₁ : F := α_shift i₀ + ∑ j ∈ C', -(β_shift j)
  let δ₂ : F := β_shift j₀ + ∑ i ∈ R', -(α_shift i)
  have hErem : ((E.erase (-δ₁)).erase (-δ₂)).Nonempty := Finset.card_pos.mp (by
    have h1 := Finset.card_erase_le (a := -δ₁) (s := E)
    have h2 : E.card - 1 ≤ (E.erase (-δ₁)).card := Finset.pred_card_le_card_erase
    have h3 : (E.erase (-δ₁)).card - 1 ≤ ((E.erase (-δ₁)).erase (-δ₂)).card :=
      Finset.pred_card_le_card_erase
    omega)
  obtain ⟨lam, hlam⟩ := hErem
  have hlam1 : lam ≠ -δ₁ := fun h => by
    have := Finset.mem_of_mem_erase hlam
    exact (Finset.mem_erase.mp this).1 h
  have hlam2 : lam ≠ -δ₂ := (Finset.mem_erase.mp hlam).1
  have hd1_ne : δ₁ + lam ≠ 0 := fun h => hlam1 (eq_neg_of_add_eq_zero_right h)
  have hd2_ne : δ₂ + lam ≠ 0 := fun h => hlam2 (eq_neg_of_add_eq_zero_right h)
  let Ucancel : Finset (Fin (n * n)) :=
    (R'.image fun i => gridVar n i j₀) ∪ (C'.image fun j => gridVar n i₀ j) ∪ {gridVar n i₀ j₀}
  let a_cancel : Fin (n * n) → F := fun v =>
    if v = gridVar n i₀ j₀ then lam
    else if gridCol v = j₀ then -(α_shift (gridRow v))
    else -(β_shift (gridCol v))
  refine ⟨R', C', Udel ∪ Ucancel, fun v => if v ∈ Udel then a_del v else a_cancel v,
    c₁ * (δ₁ + lam) * (δ₂ + lam), hR'_sub, hC'_sub, hR'_card, hC'_card,
    mul_ne_zero (mul_ne_zero hc₁ hd1_ne) hd2_ne, ?_⟩
  rw [← partialEval_comp_disjoint Udel Ucancel a_del a_cancel g, hg_eq, map_mul,
    partialEval_eq_C_eval_of_vars_subset Udel a_del hpoly hh_vars, map_mul, partialEval_C]
  have hnot_Udel : ∀ i ∈ Rrem, ∀ j ∈ Crem, gridVar n i j ∉ Udel := by
    intro i hi j hj hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact (Finset.mem_sdiff.mp hi).2 (by simpa using (mem_activeGridVars.mp h1).1)
    · exact (Finset.mem_sdiff.mp hj).2 (by simpa using (mem_activeGridVars.mp h2).2)
  have hnot_Ucancel : ∀ i ∈ R', ∀ j ∈ C', gridVar n i j ∉ Ucancel := by
    intro i hi j hj hmem
    have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp only [Ucancel, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hmem
    rcases hmem with (⟨i', _, heq⟩ | ⟨j', _, heq⟩) | heq
    · exact hj_ne (gridVar_injective heq).2.symm
    · exact hi_ne (gridVar_injective heq).1.symm
    · exact hi_ne (gridVar_injective heq).1
  have hrow_eval : ∀ i ∈ Rrem,
      partialEval Udel a_del (∑ j ∈ C, (MvPolynomial.X (gridVar n i j) : MvPolynomial (Fin (n * n)) F)) =
      MvPolynomial.C (α_shift i) + ∑ j ∈ Crem, MvPolynomial.X (gridVar n i j) := by
    intro i hi
    have hsplit : (∑ j ∈ C, (MvPolynomial.X (gridVar n i j) : MvPolynomial (Fin (n * n)) F)) =
        (∑ j ∈ Cdel, MvPolynomial.X (gridVar n i j)) +
        (∑ j ∈ Crem, MvPolynomial.X (gridVar n i j)) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hCdel_sub]
    rw [hsplit, map_add, map_sum, map_sum]
    congr 1
    · rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hmem : gridVar n i j ∈ Udel :=
        Finset.mem_union_right _ (mem_activeGridVars.mpr ⟨by simp [(Finset.mem_sdiff.mp hi).1], by simp [hj]⟩)
      simp [hmem]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [hnot_Udel i hi j hj]
  have hcol_eval : ∀ j ∈ Crem,
      partialEval Udel a_del (∑ i ∈ R, (MvPolynomial.X (gridVar n i j) : MvPolynomial (Fin (n * n)) F)) =
      MvPolynomial.C (β_shift j) + ∑ i ∈ Rrem, MvPolynomial.X (gridVar n i j) := by
    intro j hj
    have hsplit : (∑ i ∈ R, (MvPolynomial.X (gridVar n i j) : MvPolynomial (Fin (n * n)) F)) =
        (∑ i ∈ Rdel, MvPolynomial.X (gridVar n i j)) +
        (∑ i ∈ Rrem, MvPolynomial.X (gridVar n i j)) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hRdel_sub]
    rw [hsplit, map_add, map_sum, map_sum]
    congr 1
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hmem : gridVar n i j ∈ Udel :=
        Finset.mem_union_left _ (mem_activeGridVars.mpr ⟨by simp [hi], by simp [(Finset.mem_sdiff.mp hj).1]⟩)
      simp [hmem]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [hnot_Udel i hi j hj]
  have hQ_step1 : partialEval Udel a_del Q_rem =
      (∏ i ∈ Rrem, (MvPolynomial.C (α_shift i) + ∑ j ∈ Crem, MvPolynomial.X (gridVar n i j))) *
      (∏ j ∈ Crem, (MvPolynomial.C (β_shift j) + ∑ i ∈ Rrem, MvPolynomial.X (gridVar n i j))) := by
    dsimp only [Q_rem]
    rw [map_mul, map_prod, map_prod]
    congr 1
    · exact Finset.prod_congr rfl hrow_eval
    · exact Finset.prod_congr rfl hcol_eval
  rw [hQ_step1, map_mul, map_prod, map_prod]
  have hR_prod : (∏ i ∈ Rrem, partialEval Ucancel a_cancel
        (MvPolynomial.C (α_shift i) + ∑ j ∈ Crem, MvPolynomial.X (gridVar n i j))) =
      MvPolynomial.C (δ₁ + lam) * ∏ i ∈ R', ∑ j ∈ C', MvPolynomial.X (gridVar n i j) := by
    rw [← Finset.insert_erase hi₀, Finset.prod_insert (Finset.notMem_erase i₀ Rrem)]
    congr 1
    · rw [← Finset.insert_erase hj₀, Finset.sum_insert (Finset.notMem_erase j₀ Crem)]
      rw [map_add, partialEval_C, map_add, partialEval_X]
      have hmem0 : gridVar n i₀ j₀ ∈ Ucancel := by simp [Ucancel]
      have ha0 : a_cancel (gridVar n i₀ j₀) = lam := by simp [a_cancel]
      simp only [hmem0, ↓reduceIte, ha0]
      have hsum_j : partialEval Ucancel a_cancel
          (∑ j ∈ Crem.erase j₀, (MvPolynomial.X (gridVar n i₀ j) : MvPolynomial (Fin (n * n)) F)) =
          MvPolynomial.C (∑ j ∈ C', -(β_shift j)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hmem : gridVar n i₀ j ∈ Ucancel :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
        have hne0 : gridVar n i₀ j ≠ gridVar n i₀ j₀ := fun h => hjne (gridVar_injective h).2
        simp [hmem, a_cancel, hne0, hjne]
      rw [hsum_j, ← map_add, ← map_add]; congr 1; dsimp only [δ₁]; ring
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      rw [← Finset.insert_erase hj₀, Finset.sum_insert (Finset.notMem_erase j₀ Crem)]
      rw [map_add, partialEval_C, map_add, partialEval_X]
      have hmem : gridVar n i j₀ ∈ Ucancel :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
      have hne0 : gridVar n i j₀ ≠ gridVar n i₀ j₀ := fun h => hine (gridVar_injective h).1
      have ha_i : a_cancel (gridVar n i j₀) = -(α_shift i) := by simp [a_cancel, hne0]
      simp only [hmem, ↓reduceIte, ha_i]
      have hsum_j : partialEval Ucancel a_cancel
          (∑ j ∈ Crem.erase j₀, (MvPolynomial.X (gridVar n i j) : MvPolynomial (Fin (n * n)) F)) =
          ∑ j ∈ C', MvPolynomial.X (gridVar n i j) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j hj => by simp [hnot_Ucancel i hi j hj]
      rw [hsum_j, ← add_assoc, ← map_add, add_neg_cancel, map_zero, zero_add]
  have hC_prod : (∏ j ∈ Crem, partialEval Ucancel a_cancel
        (MvPolynomial.C (β_shift j) + ∑ i ∈ Rrem, MvPolynomial.X (gridVar n i j))) =
      MvPolynomial.C (δ₂ + lam) * ∏ j ∈ C', ∑ i ∈ R', MvPolynomial.X (gridVar n i j) := by
    rw [← Finset.insert_erase hj₀, Finset.prod_insert (Finset.notMem_erase j₀ Crem)]
    congr 1
    · rw [← Finset.insert_erase hi₀, Finset.sum_insert (Finset.notMem_erase i₀ Rrem)]
      rw [map_add, partialEval_C, map_add, partialEval_X]
      have hmem0 : gridVar n i₀ j₀ ∈ Ucancel := by simp [Ucancel]
      have ha0 : a_cancel (gridVar n i₀ j₀) = lam := by simp [a_cancel]
      simp only [hmem0, ↓reduceIte, ha0]
      have hsum_i : partialEval Ucancel a_cancel
          (∑ i ∈ Rrem.erase i₀, (MvPolynomial.X (gridVar n i j₀) : MvPolynomial (Fin (n * n)) F)) =
          MvPolynomial.C (∑ i ∈ R', -(α_shift i)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hmem : gridVar n i j₀ ∈ Ucancel :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
        have hne0 : gridVar n i j₀ ≠ gridVar n i₀ j₀ := fun h => hine (gridVar_injective h).1
        simp [hmem, a_cancel, hne0]
      rw [hsum_i, ← map_add, ← map_add]; congr 1; dsimp only [δ₂]; ring
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      rw [← Finset.insert_erase hi₀, Finset.sum_insert (Finset.notMem_erase i₀ Rrem)]
      rw [map_add, partialEval_C, map_add, partialEval_X]
      have hmem : gridVar n i₀ j ∈ Ucancel :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
      have hne0 : gridVar n i₀ j ≠ gridVar n i₀ j₀ := fun h => hjne (gridVar_injective h).2
      have ha_j : a_cancel (gridVar n i₀ j) = -(β_shift j) := by simp [a_cancel, hne0, hjne]
      simp only [hmem, ↓reduceIte, ha_j]
      have hsum_i : partialEval Ucancel a_cancel
          (∑ i ∈ Rrem.erase i₀, (MvPolynomial.X (gridVar n i j) : MvPolynomial (Fin (n * n)) F)) =
          ∑ i ∈ R', MvPolynomial.X (gridVar n i j) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i hi => by simp [hnot_Ucancel i hi j hj]
      rw [hsum_i, ← add_assoc, ← map_add, add_neg_cancel, map_zero, zero_add]
  rw [hR_prod, hC_prod]
  dsimp only [c₁, subgridPolyPn]
  simp only [map_mul]
  ring

/-- **AFSSV '16 Lemma 3.6 (`afssv16_lemma_3_6`):**
Specialization of `afssv16_lemma_3_6_subgrid` to the full `n × n` grid polynomial `polyPn F n`. -/
theorem afssv16_lemma_3_6 {F : Type} [Field F] {n t : Nat}
    (S : Finset (Fin (n * n))) (hS_card : S.card = t) (ht : t < n) :
    let r_cnt := max (S.image gridRow).card (S.image gridCol).card
    t ≤ r_cnt * r_cnt ∧
    ∃ a : (Fin r_cnt → Bool) → (Fin (n * n) → F),
      (∀ b w, a b w = 0 ∨ a b w = 1) ∧
      LinearIndependent F (fun b => partialEval S (a b) (polyPn F n)) ∧
      ∀ (E : Finset F), 2 * t < E.card → 3 ≤ E.card →
        ∀ (α : (Fin r_cnt → Bool) → F), (∃ b, α b ≠ 0) →
          ∃ (R' C' : Finset (Fin n)) (U : Finset (Fin (n * n))) (γ : Fin (n * n) → F) (c : F),
            R'.card = n - t - 1 ∧ C'.card = n - t - 1 ∧ c ≠ 0 ∧
            partialEval U γ (∑ b : Fin r_cnt → Bool, α b • partialEval S (a b) (polyPn F n)) =
              MvPolynomial.C c * subgridPolyPn F R' C' := by
  have hsub : S ⊆ activeGridVars n Finset.univ Finset.univ := fun v _ => by simp
  obtain ⟨hsq, a, ha01, hind, hproj⟩ := afssv16_lemma_3_6_subgrid (F := F)
    Finset.univ Finset.univ (by simp) (by simp) S hsub hS_card ht
  refine ⟨hsq, a, ha01, hind, fun E hEdeg hE3 α hα => ?_⟩
  obtain ⟨R', C', U, γ, c, _, _, hR', hC', hc, heq⟩ := hproj E hEdeg hE3 α hα
  exact ⟨R', C', U, γ, c, hR', hC', hc, heq⟩

/-- **Exact `w = 15` Counterexample Witness for Unrepaired `t = ⌈log₂(w + 1)⌉`:**
At `w = 15`, `Nat.clog 2 (15 + 1) = 4` gives `2 ^ Nat.sqrt 4 = 4 ≤ 15` (failing `2 ^ √t > w`),
whereas the repaired `t = (Nat.clog 2 (15 + 1)) ^ 2 = 16` gives `2 ^ Nat.sqrt 16 = 16 > 15`. -/
theorem afssv16_thm32_w15_counterexample :
    Nat.clog 2 (15 + 1) = 4 ∧
    2 ^ Nat.sqrt (Nat.clog 2 (15 + 1)) ≤ 15 ∧
    15 < 2 ^ Nat.sqrt ((Nat.clog 2 (15 + 1)) ^ 2) := by
  have h4 : Nat.clog 2 (15 + 1) = 4 := by
    rw [show (15 + 1 : Nat) = 2 ^ 4 by norm_num, Nat.clog_pow 2 4 (by norm_num)]
  have hsq4 : Nat.sqrt 4 = 2 := by
    rw [show (4 : Nat) = 2 * 2 by norm_num, Nat.sqrt_eq]
  have hsq16 : Nat.sqrt (4 ^ 2) = 4 := by
    rw [show (4 ^ 2 : Nat) = 4 * 4 by norm_num, Nat.sqrt_eq]
  rw [h4, hsq4, hsq16]
  norm_num

/-- Exact induction threshold `thm32Threshold c s = s ^ 2 * ((4 ^ c - 1) / 3) + c`. -/
def thm32Threshold : Nat → Nat → Nat
  | 0, _ => 0
  | c + 1, s => s ^ 2 + 1 + thm32Threshold c (2 * s)

/-- Exact closed form `3 * thm32Threshold c s = (4 ^ c - 1) * s ^ 2 + 3 * c`. -/
theorem three_mul_thm32Threshold (c s : Nat) :
    3 * thm32Threshold c s = (4 ^ c - 1) * s ^ 2 + 3 * c := by
  induction c generalizing s with
  | zero => simp [thm32Threshold]
  | succ c ih =>
      unfold thm32Threshold
      have h1 : 1 ≤ 4 ^ c := Nat.one_le_pow c 4 (by omega)
      have h4 : 4 ^ (c + 1) = 4 * 4 ^ c := by rw [pow_succ, Nat.mul_comm]
      have hih := ih (2 * s)
      zify [h1, show 1 ≤ 4 ^ (c + 1) by omega] at hih ⊢
      have h4z : (4 : Int) ^ (c + 1) = 4 * (4 : Int) ^ c := by rw [pow_succ, mul_comm]
      nlinarith

private theorem thm32Threshold_mono {c s₁ s₂ : Nat} (h : s₁ ≤ s₂) :
    thm32Threshold c s₁ ≤ thm32Threshold c s₂ := by
  induction c generalizing s₁ s₂ with
  | zero => exact le_refl 0
  | succ c ih =>
      unfold thm32Threshold
      have hsq : s₁ ^ 2 ≤ s₂ ^ 2 := Nat.pow_le_pow_left h 2
      have hrec := ih (Nat.mul_le_mul_left 2 h)
      omega

private theorem sum_roabp_subgrid_impossible {F : Type} [Field F] {n : Nat}
    (E : Finset F) (hE : 2 * n < E.card) (hE3 : 3 ≤ E.card) :
    ∀ (c w m : Nat) (R C : Finset (Fin n)),
      R.card = m → C.card = m →
      1 ≤ w →
      thm32Threshold c (Nat.clog 2 (w + 1)) ≤ m →
      ∀ (Bs : Fin c → ROABP F (n * n) w),
        subgridPolyPn F R C ≠ ∑ j : Fin c, (Bs j).toMvPoly := by
  intro c
  induction c with
  | zero =>
      intro w m R C hR hC _ _ Bs heq
      have h0 : (∑ j : Fin 0, (Bs j).toMvPoly) = 0 := by simp
      rw [h0] at heq
      exact subgridPolyPn_ne_zero R C (hR.trans hC.symm) heq
  | succ c ih =>
      intro w m R C hR hC hw hthr Bs heq
      let s := Nat.clog 2 (w + 1)
      let t := s ^ 2
      have ht_lt_m : t < m := by
        unfold thm32Threshold at hthr; dsimp only [t, s] at *; omega
      have ht_le_act : t ≤ (activeGridVars n R C).card := by
        rw [card_activeGridVars, hR, hC]
        exact Nat.le_of_lt (calc t < m := ht_lt_m
          _ ≤ m * m := Nat.le_mul_self m)
      obtain ⟨p, hpn, hScard, hlem33⟩ :=
        afssv16_lemma_3_3_active Bs (activeGridVars n R C) ht_le_act
      let U := roabpPrefixSet (Bs 0).order p
      let S := U ∩ activeGridVars n R C
      have hS_sub : S ⊆ activeGridVars n R C := Finset.inter_subset_right
      obtain ⟨hsq, a_bool, _, _, hproj⟩ :=
        afssv16_lemma_3_6_subgrid (F := F) R C hR hC S hS_sub hScard ht_lt_m
      let r_cnt := max (S.image gridRow).card (S.image gridCol).card
      have hs_le_r : s ≤ r_cnt := by
        by_contra hlt
        have hlt' : r_cnt < s := Nat.lt_of_not_le hlt
        have hmul : r_cnt * r_cnt < s * s := Nat.mul_lt_mul'' hlt' hlt'
        have ht_def : t = s * s := by simp [t, pow_two]
        have hsq' : t ≤ r_cnt * r_cnt := hsq
        omega
      have hw1_le : w + 1 ≤ 2 ^ r_cnt := by
        calc w + 1 ≤ 2 ^ s := Nat.le_pow_clog (by omega : 1 < 2) (w + 1)
          _ ≤ 2 ^ r_cnt := Nat.pow_le_pow_right (by omega) hs_le_r
      let embB : Fin (w + 1) ↪ (Fin r_cnt → Bool) :=
        (Fin.castLEEmb hw1_le).trans
          ((Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin r_cnt → Bool) = 2 ^ r_cnt)).symm.toEmbedding)
      let a_w1 : Fin (w + 1) → (Fin (n * n) → F) := fun r => a_bool (embB r)
      obtain ⟨α, Bs', ⟨r₀, hr₀⟩, hcomb⟩ := hlem33 a_w1
      let α_ext : (Fin r_cnt → Bool) → F := fun b =>
        if h : ∃ r : Fin (w + 1), embB r = b then α (Classical.choose h) else 0
      have hα_ext_ne : ∃ b, α_ext b ≠ 0 := by
        refine ⟨embB r₀, ?_⟩
        have hex : ∃ r : Fin (w + 1), embB r = embB r₀ := ⟨r₀, rfl⟩
        dsimp only [α_ext]; simp only [hex, ↓reduceDIte]
        rw [embB.injective (Classical.choose_spec hex)]
        exact hr₀
      have hsum_eq : (∑ b : Fin r_cnt → Bool, α_ext b • partialEval S (a_bool b) (subgridPolyPn F R C)) =
          ∑ j : Fin c, (Bs' j).toMvPoly := by
        have hsub : (∑ b : Fin r_cnt → Bool, α_ext b • partialEval S (a_bool b) (subgridPolyPn F R C)) =
            ∑ b ∈ Finset.univ.image embB, α_ext b • partialEval S (a_bool b) (subgridPolyPn F R C) := by
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          intro b _ hnot
          have hnex : ¬ ∃ r : Fin (w + 1), embB r = b := fun ⟨r, hr⟩ =>
            hnot (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
          simp [α_ext, hnex]
        rw [hsub, Finset.sum_image (fun x _ y _ h => embB.injective h)]
        rw [← hcomb, ← heq]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hex : ∃ r' : Fin (w + 1), embB r' = embB r := ⟨r, rfl⟩
        have hcoeff : α_ext (embB r) = α r := by
          dsimp only [α_ext]; simp only [hex, ↓reduceDIte]
          rw [embB.injective (Classical.choose_spec hex)]
        rw [hcoeff]
        congr 1
        exact (partialEval_eq_of_vars_subset U (activeGridVars n R C) (a_w1 r)
          (subgridPolyPn F R C) (vars_subgridPolyPn_subset R C)).symm
      have hm_le_n : m ≤ n := by rw [← hR]; exact le_trans (Finset.card_le_univ R) (by simp)
      have h2t_lt_E : 2 * t < E.card := by omega
      obtain ⟨R', C', Uproj, γ, c_nz, _, _, hR', hC', hc_nz, hproj_eq⟩ :=
        hproj E h2t_lt_E hE3 α_ext hα_ext_ne
      rw [hsum_eq, map_sum] at hproj_eq
      let Bs'' : Fin c → ROABP F (n * n) ((w + 1) * w) := fun j =>
        (roabpPartialEval (Bs' j) Uproj γ).scale c_nz⁻¹
      have hsub_eq : subgridPolyPn F R' C' = ∑ j : Fin c, (Bs'' j).toMvPoly := by
        have hmul := congrArg (fun p => MvPolynomial.C c_nz⁻¹ * p) hproj_eq
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_nz, map_one, one_mul] at hmul
        rw [← hmul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [Bs'']
        change MvPolynomial.C c_nz⁻¹ * partialEval Uproj γ (Bs' j).toMvPoly =
          ((roabpPartialEval (Bs' j) Uproj γ).scale c_nz⁻¹).toMvPoly
        rw [← roabpPartialEval_toMvPoly]
        unfold ROABP.toMvPoly
        rw [ROABP.evalHom_scale]
      let w' := (w + 1) * w
      have hw' : 1 ≤ w' := Nat.mul_pos (by omega) hw
      have hs'_le : Nat.clog 2 (w' + 1) ≤ 2 * s := by
        rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
        have hpow : w + 1 ≤ 2 ^ s := Nat.le_pow_clog (by omega : 1 < 2) (w + 1)
        calc w' + 1 = w * w + w + 1 := by dsimp only [w']; ring
          _ ≤ (w + 1) * (w + 1) := by nlinarith
          _ ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul hpow hpow
          _ = 2 ^ (2 * s) := by rw [← pow_add, two_mul]
      have hthr' : thm32Threshold c (Nat.clog 2 (w' + 1)) ≤ m - t - 1 := by
        have h1 : thm32Threshold c (2 * s) ≤ m - t - 1 := by
          unfold thm32Threshold at hthr; dsimp only [t, s] at *; omega
        exact le_trans (thm32Threshold_mono hs'_le) h1
      exact ih w' (m - t - 1) R' C' hR' hC' hw' hthr' Bs'' hsub_eq

/-- **Repaired AFSSV '16 Theorem 3.2 (`afssv16_theorem_3_2`):**
Over any `[Field F]` containing a finite subset `E` with `2 * n < E.card` (hence `|F| > 2 * n`),
if `polyPn F n` is computed by a sum of `c` width-`w` `ROABP`s in arbitrary variable orders, then
`w ≥ 1` and `3 * (n - c) ≤ (4 ^ c - 1) * (Nat.clog 2 (w + 1)) ^ 2`. -/
theorem afssv16_theorem_3_2 {F : Type} [Field F] {n c w : Nat}
    (E : Finset F) (hE : 2 * n < E.card)
    (Bs : Fin c → ROABP F (n * n) w)
    (hcomp : polyPn F n = ∑ j : Fin c, (Bs j).toMvPoly) :
    1 ≤ w ∧ 3 * (n - c) ≤ (4 ^ c - 1) * (Nat.clog 2 (w + 1)) ^ 2 := by
  have hw : 1 ≤ w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    subst hw0
    have hsum0 : (∑ j : Fin c, (Bs j).toMvPoly) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [ROABP.toMvPoly, ROABP.evalHom, dotProduct]
    rw [hsum0] at hcomp
    exact polyPn_ne_zero F n hcomp
  refine ⟨hw, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hE3 : 3 ≤ E.card := by omega
  have hlt : n < thm32Threshold c (Nat.clog 2 (w + 1)) := by
    by_contra hge
    exact sum_roabp_subgrid_impossible E hE hE3 c w n Finset.univ Finset.univ
      (by simp) (by simp) hw (Nat.le_of_not_lt hge) Bs (subgridPolyPn_univ F n ▸ hcomp)
  have hclosed := three_mul_thm32Threshold c (Nat.clog 2 (w + 1))
  omega

/-- **Real-Valued Exponential Corollary of Repaired AFSSV Theorem 3.2 (`afssv16_theorem_3_2_real`):**
For `c ≥ 1` and `|F| > 2 * n`, any sum of `c` width-`w` `ROABP`s computing `polyPn F n` satisfies
`2 ^ √(3 * (n - c) / (4 ^ c - 1)) ≤ 2 * w`. -/
theorem afssv16_theorem_3_2_real {F : Type} [Field F] {n c w : Nat}
    (hc : 1 ≤ c) (E : Finset F) (hE : 2 * n < E.card)
    (Bs : Fin c → ROABP F (n * n) w)
    (hcomp : polyPn F n = ∑ j : Fin c, (Bs j).toMvPoly) :
    (2 : Real) ^ Real.sqrt ((3 * ((n - c : Nat) : Real)) / ((4 ^ c - 1 : Nat) : Real)) ≤
      2 * (w : Real) := by
  obtain ⟨hw, hnat⟩ := afssv16_theorem_3_2 E hE Bs hcomp
  let s := Nat.clog 2 (w + 1)
  have hden_pos : (0 : Real) < ((4 ^ c - 1 : Nat) : Real) := by
    have : 4 ≤ 4 ^ c := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ c := Nat.pow_le_pow_right (by omega) hc
    exact Nat.cast_pos.mpr (by omega)
  have hsq : (3 * ((n - c : Nat) : Real)) / ((4 ^ c - 1 : Nat) : Real) ≤ ((s : Real) ^ 2) := by
    rw [div_le_iff₀ hden_pos]
    have hcast : ((3 * (n - c) : Nat) : Real) ≤ (((4 ^ c - 1) * s ^ 2 : Nat) : Real) :=
      Nat.cast_le.mpr hnat
    push_cast at hcast
    linarith
  have hsqrt_le : Real.sqrt ((3 * ((n - c : Nat) : Real)) / ((4 ^ c - 1 : Nat) : Real)) ≤ (s : Real) := by
    calc Real.sqrt ((3 * ((n - c : Nat) : Real)) / ((4 ^ c - 1 : Nat) : Real))
        ≤ Real.sqrt ((s : Real) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (s : Real) := Real.sqrt_sq (Nat.cast_nonneg s)
  have hpow_nat : 2 ^ s ≤ 2 * w := by
    have hs_pos : 1 ≤ s := by
      have : 0 < Nat.clog 2 (w + 1) := Nat.clog_pos (by omega) (by omega)
      omega
    have hpred : 2 ^ (s - 1) < w + 1 := by
      have hlt : s - 1 < Nat.clog 2 (w + 1) := by omega
      exact (Nat.lt_clog_iff_pow_lt (by omega)).mp hlt
    have hmul : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  calc (2 : Real) ^ Real.sqrt ((3 * ((n - c : Nat) : Real)) / ((4 ^ c - 1 : Nat) : Real))
      ≤ (2 : Real) ^ (s : Real) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt_le
    _ = ((2 ^ s : Nat) : Real) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ ((2 * w : Nat) : Real) := Nat.cast_le.mpr hpow_nat
    _ = 2 * (w : Real) := by push_cast; ring

end SumOfROABPsVsPn

/-! ## Section 3: Explicit Multilinear `ΣΠΣ` Polynomial `Q_n` & Repaired Lemma 4.2 (`AFSSV '16` §4.1) -/

section PolynomialQnAndLemma42

/-- Left bipartite variable `x_j` inside `Fin (3 * n)`. -/
def qnVarX (n : Nat) (j : Fin n) : Fin (3 * n) := ⟨j.val, by omega⟩

/-- Right bipartite variable `y_k` inside `Fin (3 * n)`. -/
def qnVarY (n : Nat) (k : Fin n) : Fin (3 * n) := ⟨n + k.val, by omega⟩

/-- Matching-selector variable `z_i` inside `Fin (3 * n)`. -/
def qnVarZ (n : Nat) (i : Fin n) : Fin (3 * n) := ⟨2 * n + i.val, by omega⟩

/-- Cyclic shift `(j + i) mod n` pairing `x_j` with `y_{(j + i) mod n}` in matching `M_i`. -/
def qnShift {n : Nat} (i j : Fin n) : Fin n :=
  ⟨(j.val + i.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 j)⟩

/-- Set of `x`-variables `qnXSet n ⊆ Fin (3 * n)`. -/
def qnXSet (n : Nat) : Finset (Fin (3 * n)) := Finset.univ.image (qnVarX n)

/-- Set of `y`-variables `qnYSet n ⊆ Fin (3 * n)`. -/
def qnYSet (n : Nat) : Finset (Fin (3 * n)) := Finset.univ.image (qnVarY n)

/-- Set of `z`-variables `qnZSet n ⊆ Fin (3 * n)`. -/
def qnZSet (n : Nat) : Finset (Fin (3 * n)) := Finset.univ.image (qnVarZ n)

/-- Union of bipartite variables `qnXYSet n = qnXSet n ∪ qnYSet n`. -/
def qnXYSet (n : Nat) : Finset (Fin (3 * n)) := qnXSet n ∪ qnYSet n

private theorem qnVarX_inj (n : Nat) : Function.Injective (qnVarX n) := fun _ _ h =>
  Fin.ext (congrArg (Fin.val : Fin (3 * n) → Nat) h)

private theorem qnVarY_inj (n : Nat) : Function.Injective (qnVarY n) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp [qnVarY] at this; omega)

private theorem qnVarZ_inj (n : Nat) : Function.Injective (qnVarZ n) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp [qnVarZ] at this; omega)

private theorem qnVarX_ne_qnVarY {n : Nat} (j k : Fin n) : qnVarX n j ≠ qnVarY n k := fun h => by
  have := congrArg Fin.val h; dsimp [qnVarX, qnVarY] at this; omega

private theorem qnVarX_ne_qnVarZ {n : Nat} (j i : Fin n) : qnVarX n j ≠ qnVarZ n i := fun h => by
  have := congrArg Fin.val h; dsimp [qnVarX, qnVarZ] at this; omega

private theorem qnVarY_ne_qnVarZ {n : Nat} (k i : Fin n) : qnVarY n k ≠ qnVarZ n i := fun h => by
  have := congrArg Fin.val h; dsimp [qnVarY, qnVarZ] at this; omega

private theorem qnShift_inj {n : Nat} (i : Fin n) : Function.Injective (qnShift i) := by
  intro j₁ j₂ h
  have hm : (j₁.val + i.val) % n = (j₂.val + i.val) % n := congrArg Fin.val h
  apply Fin.ext
  have hlt1 := j₁.isLt; have hlt2 := j₂.isLt; have hi := i.isLt
  by_cases h1 : j₁.val + i.val < n <;> by_cases h2 : j₂.val + i.val < n
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; omega
  · have hsub : (j₂.val + i.val) % n = j₂.val + i.val - n := by
      have : j₂.val + i.val = n * 1 + (j₂.val + i.val - n) := by omega
      conv_lhs => rw [this]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt h1, hsub] at hm; omega
  · have hsub : (j₁.val + i.val) % n = j₁.val + i.val - n := by
      have : j₁.val + i.val = n * 1 + (j₁.val + i.val - n) := by omega
      conv_lhs => rw [this]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hsub, Nat.mod_eq_of_lt h2] at hm; omega
  · have hsub1 : (j₁.val + i.val) % n = j₁.val + i.val - n := by
      have : j₁.val + i.val = n * 1 + (j₁.val + i.val - n) := by omega
      conv_lhs => rw [this]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hsub2 : (j₂.val + i.val) % n = j₂.val + i.val - n := by
      have : j₂.val + i.val = n * 1 + (j₂.val + i.val - n) := by omega
      conv_lhs => rw [this]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hsub1, hsub2] at hm; omega

private theorem qnShift_unique_matching {n : Nat} (j k : Fin n) :
    ∃! i : Fin n, qnShift i j = k := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 j
  let i₀ : Fin n := ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hn⟩
  refine ⟨i₀, ?_, ?_⟩
  · apply Fin.ext; dsimp only [qnShift, i₀]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : j.val + (k.val + n - j.val) = n * 1 + k.val := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  · intro i hi
    have hm : (j.val + i.val) % n = k.val := congrArg Fin.val hi
    apply Fin.ext; dsimp only [i₀]
    have hj := j.isLt; have hk := k.isLt; have hi' := i.isLt
    by_cases hji : j.val + i.val < n
    · rw [Nat.mod_eq_of_lt hji] at hm
      have : k.val + n - j.val = n * 1 + i.val := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
    · have hsub : (j.val + i.val) % n = j.val + i.val - n := by
        have : j.val + i.val = n * 1 + (j.val + i.val - n) := by omega
        conv_lhs => rw [this]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hm
      have : k.val + n - j.val = i.val := by omega
      rw [this, Nat.mod_eq_of_lt hi']

/-- Exact cardinality `(qnXSet n).card = n`. -/
@[simp] theorem card_qnXSet (n : Nat) : (qnXSet n).card = n := by
  rw [qnXSet, Finset.card_image_of_injective _ (qnVarX_inj n), Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality `(qnYSet n).card = n`. -/
@[simp] theorem card_qnYSet (n : Nat) : (qnYSet n).card = n := by
  rw [qnYSet, Finset.card_image_of_injective _ (qnVarY_inj n), Finset.card_univ, Fintype.card_fin]

/-- Disjointness of `qnXSet n` and `qnYSet n`. -/
theorem disjoint_qnXSet_qnYSet (n : Nat) : Disjoint (qnXSet n) (qnYSet n) :=
  Finset.disjoint_left.mpr fun _ hx hy => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hy
    exact qnVarX_ne_qnVarY j k heq.symm

/-- Exact cardinality `(qnXYSet n).card = 2 * n`. -/
@[simp] theorem card_qnXYSet (n : Nat) : (qnXYSet n).card = 2 * n := by
  rw [qnXYSet, Finset.card_union_of_disjoint (disjoint_qnXSet_qnYSet n), card_qnXSet, card_qnYSet]
  omega

/-- Complement of `qnXYSet n` in `Fin (3 * n)` is `qnZSet n`. -/
theorem compl_qnXYSet (n : Nat) : (qnXYSet n)ᶜ = qnZSet n := by
  ext v
  simp only [Finset.mem_compl, qnXYSet, qnXSet, qnYSet, qnZSet, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, true_and, not_or]
  constructor
  · rintro ⟨hnx, hny⟩
    have hv1 : ¬ v.val < n := fun h => hnx ⟨⟨v.val, h⟩, Fin.ext rfl⟩
    have hv2 : ¬ v.val < 2 * n := fun h =>
      hny ⟨⟨v.val - n, by omega⟩, Fin.ext (by dsimp [qnVarY]; omega)⟩
    exact ⟨⟨v.val - 2 * n, by omega⟩, Fin.ext (by dsimp [qnVarZ]; omega)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨fun ⟨j, h⟩ => qnVarX_ne_qnVarZ j i h, fun ⟨k, h⟩ => qnVarY_ne_qnVarZ k i h⟩

/-- **AFSSV '16 Eq. (4.1) Cyclic-Shift Matching Polynomial (`polyQn F n`):**
`Q_n(x, y, z) = ∑_{i < n} z_i * ∏_{j < n} (x_j + y_{(j + i) mod n})`. -/
noncomputable def polyQn (F : Type) [CommSemiring F] (n : Nat) : MvPolynomial (Fin (3 * n)) F :=
  ∑ i : Fin n,
    MvPolynomial.X (qnVarZ n i) *
      ∏ j : Fin n, (MvPolynomial.X (qnVarX n j) + MvPolynomial.X (qnVarY n (qnShift i j)))

/-- **Explicit Depth-3 Multilinear `ΣΠΣ` Circuit for `Q_n` (`qnDepth3Circuit`):**
`n` product gates, each multiplying `z_i` by the `n` variable-disjoint linear forms
`x_j + y_{(j + i) mod n}`. -/
def qnDepth3Circuit (F : Type) [Zero F] [One F] (n : Nat) : Depth3SPSCircuit F (3 * n) where
  gates := (List.finRange n).map fun i =>
    AffLinearForm.ofVar (qnVarZ n i) ::
      (List.finRange n).map fun j =>
        AffLinearForm.sumTwoVars (qnVarX n j) (qnVarY n (qnShift i j))

private theorem affLinearForm_toMvPoly_sumTwoVars {F : Type} [CommSemiring F] {N : Nat}
    {u v : Fin N} (huv : u ≠ v) :
    (AffLinearForm.sumTwoVars (F := F) u v).toMvPoly = MvPolynomial.X u + MvPolynomial.X v := by
  unfold AffLinearForm.toMvPoly AffLinearForm.sumTwoVars
  simp only [map_zero, zero_add]
  rw [← Finset.sum_subset (s₁ := ({u, v} : Finset (Fin N))) (Finset.subset_univ _)]
  · rw [Finset.sum_pair huv]; simp
  · intro w _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    simp [hw.1, hw.2]

private theorem affLinearForm_supportSize_ofVar {F : Type} [Zero F] [One F] [NeZero (1 : F)]
    {N : Nat} (v : Fin N) : (AffLinearForm.ofVar (F := F) v).supportSize = 1 := by
  classical
  unfold AffLinearForm.supportSize
  rw [AffLinearForm.varSupport_ofVar]
  simp [AffLinearForm.ofVar]

private theorem affLinearForm_supportSize_sumTwoVars {F : Type} [Zero F] [One F] [NeZero (1 : F)]
    {N : Nat} {u v : Fin N} (huv : u ≠ v) :
    (AffLinearForm.sumTwoVars (F := F) u v).supportSize = 2 := by
  classical
  unfold AffLinearForm.supportSize
  rw [AffLinearForm.varSupport_sumTwoVars, Finset.card_pair huv]
  simp [AffLinearForm.sumTwoVars]

/-- Exact polynomial correctness, syntactic multilinearity, top fan-in, and wire count of
`qnDepth3Circuit F n` over every field `F`. -/
theorem qnDepth3Circuit_spec (F : Type) [Field F] (n : Nat) :
    (qnDepth3Circuit F n).toMvPoly = polyQn F n ∧
    IsMultilinearSPS (qnDepth3Circuit F n) ∧
    (qnDepth3Circuit F n).topFanIn = n ∧
    (qnDepth3Circuit F n).wireCount = n * (3 * n + 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Depth3SPSCircuit.toMvPoly qnDepth3Circuit polyQn
    rw [List.map_map, ← Fin.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro idx hi₁ hi₂
    simp only [List.getElem_map, Function.comp_def, List.getElem_finRange, List.getElem_ofFn,
      prodGatePoly, List.map_cons, List.prod_cons, AffLinearForm.toMvPoly_ofVar]
    congr 1
    rw [List.map_map, ← Fin.prod_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj₁ hj₂
    simp only [List.getElem_map, Function.comp_def, List.getElem_finRange, List.getElem_ofFn]
    exact affLinearForm_toMvPoly_sumTwoVars (qnVarX_ne_qnVarY _ _)
  · intro P hP
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
    intro a b hab
    rcases a with ⟨av, hav⟩
    rcases b with ⟨bv, hbv⟩
    cases av with
    | zero =>
        cases bv with
        | zero => exact absurd (Fin.ext rfl) hab
        | succ b' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map,
              List.getElem_finRange, AffLinearForm.varSupport_ofVar,
              AffLinearForm.varSupport_sumTwoVars]
            rw [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton]
            push Not
            exact ⟨(qnVarX_ne_qnVarZ _ _).symm, (qnVarY_ne_qnVarZ _ _).symm⟩
    | succ a' =>
        cases bv with
        | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map,
              List.getElem_finRange, AffLinearForm.varSupport_ofVar,
              AffLinearForm.varSupport_sumTwoVars]
            rw [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]
            push Not
            exact ⟨(qnVarX_ne_qnVarZ _ _).symm, (qnVarY_ne_qnVarZ _ _).symm⟩
        | succ b' =>
            have hab' : a' ≠ b' := fun h => hab (Fin.ext (by dsimp; omega))
            simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_finRange,
              AffLinearForm.varSupport_sumTwoVars]
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
            rcases hw1 with rfl | rfl <;> rcases hw2 with h2 | h2
            · exact hab' (congrArg Fin.val (qnVarX_inj n h2))
            · exact qnVarX_ne_qnVarY _ _ h2
            · exact qnVarX_ne_qnVarY _ _ h2.symm
            · exact hab' (congrArg Fin.val (qnShift_inj i (qnVarY_inj n h2)))
  · simp [Depth3SPSCircuit.topFanIn, qnDepth3Circuit]
  · unfold Depth3SPSCircuit.wireCount qnDepth3Circuit
    rw [List.length_map, List.length_finRange, List.map_map]
    have hgate : ∀ i ∈ List.finRange n,
        ((fun P : List (AffLinearForm F (3 * n)) =>
            P.length + (P.map AffLinearForm.supportSize).sum) ∘
          fun i : Fin n =>
            AffLinearForm.ofVar (qnVarZ n i) ::
              (List.finRange n).map fun j =>
                AffLinearForm.sumTwoVars (qnVarX n j) (qnVarY n (qnShift i j))) i =
          3 * n + 2 := by
      intro i _
      dsimp only [Function.comp_def]
      rw [List.length_cons, List.length_map, List.length_finRange,
        List.map_cons, List.sum_cons, affLinearForm_supportSize_ofVar, List.map_map]
      have h2 : ((List.finRange n).map (AffLinearForm.supportSize ∘ fun j : Fin n =>
          AffLinearForm.sumTwoVars (F := F) (qnVarX n j) (qnVarY n (qnShift i j)))) =
          List.replicate n 2 := by
        apply List.ext_getElem (by simp)
        intro idx h1 h2
        simp only [List.getElem_map, Function.comp_def, List.getElem_finRange, List.getElem_replicate]
        exact affLinearForm_supportSize_sumTwoVars (qnVarX_ne_qnVarY _ _)
      rw [h2, List.sum_replicate, smul_eq_mul]
      omega
    rw [List.map_congr_left hgate]
    have hrep : ((List.finRange n).map fun _ : Fin n => 3 * n + 2) = List.replicate n (3 * n + 2) := by
      apply List.ext_getElem (by simp)
      intro _ _ _; simp
    rw [hrep, List.sum_replicate, smul_eq_mul]
    ring

/-- **Repaired AFSSV '16 Lemma 4.2 (`afssv16_lemma_4_2`, Characteristic-Free):**
Over **every** `[Field F]` (including `𝔽_2` and `ℚ`), for `1 ≤ n` and any disjoint
`S, T ⊆ qnXYSet n` with `18 * n ≤ 10 * (S ∪ T).card`, letting `W := qnXYSet n \ (S ∪ T)`, there
exist a `{0, 1}`-valued assignment `α : Fin (3 * n) → F` and a crossing-edge count `t` with
`3 * min S.card T.card ≤ 20 * t` such that
`2 ^ t ≤ evalDim F S (partialEval (W ∪ qnZSet n) α (polyQn F n))`. -/
theorem afssv16_lemma_4_2 {F : Type} [Field F] {n : Nat} (hn : 1 ≤ n)
    (S T : Finset (Fin (3 * n)))
    (hS : S ⊆ qnXYSet n) (hT : T ⊆ qnXYSet n) (hST : Disjoint S T)
    (hcov : 18 * n ≤ 10 * (S ∪ T).card) :
    let W := qnXYSet n \ (S ∪ T)
    ∃ (α : Fin (3 * n) → F) (t : Nat),
      (∀ w, α w = 0 ∨ α w = 1) ∧
      3 * min S.card T.card ≤ 20 * t ∧
      2 ^ t ≤ evalDim F S (partialEval (W ∪ qnZSet n) α (polyQn F n)) := by
  classical
  intro W
  let sX := (S ∩ qnXSet n).card
  let sY := (S ∩ qnYSet n).card
  let tX := (T ∩ qnXSet n).card
  let tY := (T ∩ qnYSet n).card
  have hS_split : S.card = sX + sY := by
    have heq : S = (S ∩ qnXSet n) ∪ (S ∩ qnYSet n) := by
      rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hS).symm
    have hdisj : Disjoint (S ∩ qnXSet n) (S ∩ qnYSet n) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (disjoint_qnXSet_qnYSet n)
    rw [heq, Finset.card_union_of_disjoint hdisj]
  have hT_split : T.card = tX + tY := by
    have heq : T = (T ∩ qnXSet n) ∪ (T ∩ qnYSet n) := by
      rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hT).symm
    have hdisj : Disjoint (T ∩ qnXSet n) (T ∩ qnYSet n) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (disjoint_qnXSet_qnYSet n)
    rw [heq, Finset.card_union_of_disjoint hdisj]
  have hX_le : sX + tX ≤ n := by
    have hdisj : Disjoint (S ∩ qnXSet n) (T ∩ qnXSet n) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hST
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans
      (by simp)
  have hY_le : sY + tY ≤ n := by
    have hdisj : Disjoint (S ∩ qnYSet n) (T ∩ qnYSet n) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hST
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans
      (by simp)
  have hsum_cov : 18 * n ≤ 10 * (sX + sY + tX + tY) := by
    rw [Finset.card_union_of_disjoint hST, hS_split, hT_split] at hcov; omega
  have hprod_lb : 3 * min S.card T.card * n ≤ 20 * (sX * tY + tX * sY) := by
    rw [hS_split, hT_split]
    by_cases hSTc : sX + sY ≤ tX + tY
    · rw [min_eq_left hSTc]
      by_cases hxy : sY ≤ sX
      · have htY : 3 * n ≤ 10 * tY := by omega
        have h2s : sX + sY ≤ 2 * sX := by omega
        calc 3 * (sX + sY) * n = (sX + sY) * (3 * n) := by ring
          _ ≤ (2 * sX) * (10 * tY) := Nat.mul_le_mul h2s htY
          _ = 20 * (sX * tY) := by ring
          _ ≤ 20 * (sX * tY + tX * sY) := by omega
      · have htX : 3 * n ≤ 10 * tX := by omega
        have h2s : sX + sY ≤ 2 * sY := by omega
        calc 3 * (sX + sY) * n = (sX + sY) * (3 * n) := by ring
          _ ≤ (2 * sY) * (10 * tX) := Nat.mul_le_mul h2s htX
          _ = 20 * (tX * sY) := by ring
          _ ≤ 20 * (sX * tY + tX * sY) := by omega
    · rw [min_eq_right (Nat.le_of_not_le hSTc)]
      by_cases hxy : tY ≤ tX
      · have hsY : 3 * n ≤ 10 * sY := by omega
        have h2t : tX + tY ≤ 2 * tX := by omega
        calc 3 * (tX + tY) * n = (tX + tY) * (3 * n) := by ring
          _ ≤ (2 * tX) * (10 * sY) := Nat.mul_le_mul h2t hsY
          _ = 20 * (tX * sY) := by ring
          _ ≤ 20 * (sX * tY + tX * sY) := by omega
      · have hsX : 3 * n ≤ 10 * sX := by omega
        have h2t : tX + tY ≤ 2 * tY := by omega
        calc 3 * (tX + tY) * n = (tX + tY) * (3 * n) := by ring
          _ ≤ (2 * tY) * (10 * sX) := Nat.mul_le_mul h2t hsX
          _ = 20 * (sX * tY) := by ring
          _ ≤ 20 * (sX * tY + tX * sY) := by omega
  let crossEdges : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j : Fin n =>
      (qnVarX n j ∈ S ∧ qnVarY n (qnShift i j) ∈ T) ∨
      (qnVarX n j ∈ T ∧ qnVarY n (qnShift i j) ∈ S)
  have hdouble : (∑ i : Fin n, (crossEdges i).card) = sX * tY + tX * sY := by
    let LHS := (Finset.univ : Finset (Fin n)).sigma crossEdges
    let RHS := ((S ∩ qnXSet n) ×ˢ (T ∩ qnYSet n)) ∪ ((T ∩ qnXSet n) ×ˢ (S ∩ qnYSet n))
    have hdisjR : Disjoint ((S ∩ qnXSet n) ×ˢ (T ∩ qnYSet n))
        ((T ∩ qnXSet n) ×ˢ (S ∩ qnYSet n)) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      exact Finset.disjoint_left.mp hST
        (Finset.mem_inter.mp (Finset.mem_product.mp h1).1).1
        (Finset.mem_inter.mp (Finset.mem_product.mp h2).1).1
    have hRHS_card : RHS.card = sX * tY + tX * sY := by
      rw [Finset.card_union_of_disjoint hdisjR, Finset.card_product, Finset.card_product]
    have hLHS_card : LHS.card = ∑ i : Fin n, (crossEdges i).card := Finset.card_sigma _ _
    rw [← hLHS_card, ← hRHS_card]
    refine Finset.card_bij (fun p _ => (qnVarX n p.2, qnVarY n (qnShift p.1 p.2))) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      have hj := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      rcases hj with ⟨hxS, hyT⟩ | ⟨hxT, hyS⟩
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_inter.mpr ⟨hxS, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩,
           Finset.mem_inter.mpr ⟨hyT, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_inter.mpr ⟨hxT, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩,
           Finset.mem_inter.mpr ⟨hyS, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩)
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      have hj : j₁ = j₂ := qnVarX_inj n (congrArg Prod.fst heq)
      subst hj
      have hk : qnShift i₁ j₁ = qnShift i₂ j₁ := qnVarY_inj n (congrArg Prod.snd heq)
      obtain ⟨i₀, _, huniq⟩ := qnShift_unique_matching j₁ (qnShift i₁ j₁)
      have hi : i₁ = i₂ := (huniq i₁ rfl).trans (huniq i₂ hk.symm).symm
      subst hi; rfl
    · rintro ⟨x, y⟩ hxy
      rcases Finset.mem_union.mp hxy with h1 | h2
      · obtain ⟨hx, hy⟩ := Finset.mem_product.mp h1
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
        obtain ⟨i, hi, _⟩ := qnShift_unique_matching j k
        refine ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl ⟨(Finset.mem_inter.mp hx).1,
            hi.symm ▸ (Finset.mem_inter.mp hy).1⟩⟩⟩, by rw [hi]⟩
      · obtain ⟨hx, hy⟩ := Finset.mem_product.mp h2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
        obtain ⟨i, hi, _⟩ := qnShift_unique_matching j k
        refine ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr ⟨(Finset.mem_inter.mp hx).1,
            hi.symm ▸ (Finset.mem_inter.mp hy).1⟩⟩⟩, by rw [hi]⟩
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun i => (crossEdges i).card)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let t := (crossEdges i).card
  have ht_lb : 3 * min S.card T.card ≤ 20 * t := by
    have hsum_le : ∑ i' : Fin n, (crossEdges i').card ≤ n * t := by
      calc ∑ i' : Fin n, (crossEdges i').card
          ≤ ∑ _i' : Fin n, t := Finset.sum_le_sum fun i' _ => hi_max i' (Finset.mem_univ i')
        _ = n * t := by simp
    have hmul : 3 * min S.card T.card * n ≤ 20 * t * n := by
      calc 3 * min S.card T.card * n
          ≤ 20 * (sX * tY + tX * sY) := hprod_lb
        _ = 20 * ∑ i' : Fin n, (crossEdges i').card := by rw [hdouble]
        _ ≤ 20 * (n * t) := Nat.mul_le_mul_left 20 hsum_le
        _ = 20 * t * n := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  -- Construct `{0, 1}`-valued assignment `α` on `W ∪ qnZSet n` selecting matching `M_i`.
  let α : Fin (3 * n) → F := fun w =>
    if w = qnVarZ n i then 1
    else if ∃ j : Fin n, w = qnVarX n j ∧ qnVarX n j ∈ W ∧ qnVarY n (qnShift i j) ∈ W then 1
    else 0
  have hα01 : ∀ w, α w = 0 ∨ α w = 1 := fun w => by dsimp only [α]; split_ifs <;> simp
  refine ⟨α, t, hα01, ht_lb, ?_⟩
  -- Build the `t` matched `(u r ∈ S, v r ∈ T)` endpoints of `crossEdges i`.
  let eCross : Fin t ≃ crossEdges i :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (crossEdges i))).symm
  let u : Fin t → Fin (3 * n) := fun r =>
    let j := (eCross r).val
    if qnVarX n j ∈ S then qnVarX n j else qnVarY n (qnShift i j)
  let v : Fin t → Fin (3 * n) := fun r =>
    let j := (eCross r).val
    if qnVarX n j ∈ S then qnVarY n (qnShift i j) else qnVarX n j
  have hu_memS : ∀ r : Fin t, u r ∈ S := fun r => by
    have hmem := (Finset.mem_filter.mp (eCross r).2).2
    dsimp only [u]
    split_ifs with hxS
    · exact hxS
    · rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 hxS
      · exact h2
  have hv_memT : ∀ r : Fin t, v r ∈ T := fun r => by
    have hmem := (Finset.mem_filter.mp (eCross r).2).2
    dsimp only [v]
    split_ifs with hxS
    · rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (Finset.disjoint_left.mp hST hxS)
    · rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 hxS
      · exact h1
  have hu_inj : Function.Injective u := fun r₁ r₂ h => by
    dsimp only [u] at h
    split_ifs at h
    · exact eCross.injective (Subtype.ext (qnVarX_inj n h))
    · exact absurd h (qnVarX_ne_qnVarY _ _)
    · exact absurd h.symm (qnVarX_ne_qnVarY _ _)
    · exact eCross.injective (Subtype.ext (qnShift_inj i (qnVarY_inj n h)))
  have hv_inj : Function.Injective v := fun r₁ r₂ h => by
    dsimp only [v] at h
    split_ifs at h
    · exact eCross.injective (Subtype.ext (qnShift_inj i (qnVarY_inj n h)))
    · exact absurd h.symm (qnVarX_ne_qnVarY _ _)
    · exact absurd h (qnVarX_ne_qnVarY _ _)
    · exact eCross.injective (Subtype.ext (qnVarX_inj n h))
  let S_st : Finset (Fin (3 * n)) := Finset.univ.image u
  let S_rest : Finset (Fin (3 * n)) := S \ S_st
  have hSst_sub : S_st ⊆ S := by
    intro w hw; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw; exact hu_memS r
  have hv_notS : ∀ r : Fin t, v r ∉ S := fun r h => Finset.disjoint_left.mp hST h (hv_memT r)
  have hnot_Sst : ∀ j : Fin n, j ∉ crossEdges i →
      qnVarX n j ∉ S_st ∧ qnVarY n (qnShift i j) ∉ S_st := by
    intro j hj
    constructor <;> intro hmem <;> obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
    · dsimp only [u] at hr; split_ifs at hr
      · exact hj (qnVarX_inj n hr ▸ (eCross r).2)
      · exact qnVarX_ne_qnVarY _ _ hr.symm
    · dsimp only [u] at hr; split_ifs at hr
      · exact qnVarX_ne_qnVarY _ _ hr
      · exact hj (qnShift_inj i (qnVarY_inj n hr) ▸ (eCross r).2)
  have hnot_Vst : ∀ j : Fin n, j ∉ crossEdges i →
      qnVarX n j ∉ Finset.univ.image v ∧ qnVarY n (qnShift i j) ∉ Finset.univ.image v := by
    intro j hj
    constructor <;> intro hmem <;> obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
    · dsimp only [v] at hr; split_ifs at hr
      · exact qnVarX_ne_qnVarY _ _ hr.symm
      · exact hj (qnVarX_inj n hr ▸ (eCross r).2)
    · dsimp only [v] at hr; split_ifs at hr
      · exact hj (qnShift_inj i (qnVarY_inj n hr) ▸ (eCross r).2)
      · exact qnVarX_ne_qnVarY _ _ hr
  -- Fix `S_rest` with `(1, 0)` on `S-S` edges and `1` on `S-W` edges.
  let a_rest : Fin (3 * n) → F := fun w =>
    if ∃ j : Fin n, w = qnVarX n j then 1
    else if ∃ j : Fin n, w = qnVarY n (qnShift i j) ∧ qnVarX n j ∈ S then 0
    else 1
  let p_WZ : MvPolynomial (Fin (3 * n)) F := partialEval (W ∪ qnZSet n) α (polyQn F n)
  let p_fixed : MvPolynomial (Fin (3 * n)) F := partialEval S_rest a_rest p_WZ
  have hWZ_match : p_WZ =
      ∏ j : Fin n, partialEval (W ∪ qnZSet n) α
        (MvPolynomial.X (qnVarX n j) + MvPolynomial.X (qnVarY n (qnShift i j))) := by
    dsimp only [p_WZ, polyQn]
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_mul, partialEval_X]
      have hz_mem : qnVarZ n i ∈ W ∪ qnZSet n :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simp only [hz_mem, ↓reduceIte, α, map_one, one_mul, map_prod]
    · intro i' _ hne
      rw [map_mul, partialEval_X]
      have hz_mem : qnVarZ n i' ∈ W ∪ qnZSet n :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i'))
      have hz_ne : qnVarZ n i' ≠ qnVarZ n i := fun h => hne (qnVarZ_inj n h)
      have hnex : ¬ ∃ j : Fin n, qnVarZ n i' = qnVarX n j ∧
          qnVarX n j ∈ W ∧ qnVarY n (qnShift i j) ∈ W := by
        rintro ⟨j, h, _, _⟩; exact qnVarX_ne_qnVarZ j i' h.symm
      simp [hz_mem, α, hz_ne, hnex]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  let edgeFac : Fin n → MvPolynomial (Fin (3 * n)) F := fun j =>
    partialEval S_rest a_rest (partialEval (W ∪ qnZSet n) α
      (MvPolynomial.X (qnVarX n j) + MvPolynomial.X (qnVarY n (qnShift i j))))
  let g_T : MvPolynomial (Fin (3 * n)) F := ∏ j ∈ Finset.univ \ crossEdges i, edgeFac j
  have hpfixed_eq : p_fixed =
      (∏ r : Fin t, (MvPolynomial.X (v r) + MvPolynomial.X (u r))) * g_T := by
    dsimp only [p_fixed, g_T]
    rw [hWZ_match, map_prod]
    have hsplit : (∏ j : Fin n, edgeFac j) =
        (∏ j ∈ crossEdges i, edgeFac j) * (∏ j ∈ Finset.univ \ crossEdges i, edgeFac j) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [hsplit]
    congr 1
    rw [← Finset.prod_coe_sort (crossEdges i), ← Equiv.prod_comp eCross]
    refine Finset.prod_congr rfl fun r _ => ?_
    let j := (eCross r).val
    have hx_notWZ : qnVarX n j ∉ W ∪ qnZSet n := by
      intro h; rcases Finset.mem_union.mp h with hW | hZ
      · rcases (Finset.mem_filter.mp (eCross r).2).2 with ⟨hxS, _⟩ | ⟨hxT, _⟩
        · exact (Finset.mem_sdiff.mp hW).2 (Finset.mem_union_left _ hxS)
        · exact (Finset.mem_sdiff.mp hW).2 (Finset.mem_union_right _ hxT)
      · obtain ⟨i', _, heq⟩ := Finset.mem_image.mp hZ; exact qnVarX_ne_qnVarZ j i' heq.symm
    have hy_notWZ : qnVarY n (qnShift i j) ∉ W ∪ qnZSet n := by
      intro h; rcases Finset.mem_union.mp h with hW | hZ
      · rcases (Finset.mem_filter.mp (eCross r).2).2 with ⟨_, hyT⟩ | ⟨_, hyS⟩
        · exact (Finset.mem_sdiff.mp hW).2 (Finset.mem_union_right _ hyT)
        · exact (Finset.mem_sdiff.mp hW).2 (Finset.mem_union_left _ hyS)
      · obtain ⟨i', _, heq⟩ := Finset.mem_image.mp hZ; exact qnVarY_ne_qnVarZ _ i' heq.symm
    have hx_notSr : qnVarX n j ∉ S_rest := by
      intro h; obtain ⟨hxS, hxNot⟩ := Finset.mem_sdiff.mp h
      exact hxNot (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp [u, j, hxS]⟩)
    have hy_notSr : qnVarY n (qnShift i j) ∉ S_rest := by
      intro h; obtain ⟨hyS, hyNot⟩ := Finset.mem_sdiff.mp h
      have hxNotS : qnVarX n j ∉ S := fun hxS => by
        rcases (Finset.mem_filter.mp (eCross r).2).2 with ⟨_, hyT⟩ | ⟨hxT, _⟩
        · exact Finset.disjoint_left.mp hST hyS hyT
        · exact Finset.disjoint_left.mp hST hxS hxT
      exact hyNot (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp [u, j, hxNotS]⟩)
    dsimp only [edgeFac]
    change partialEval S_rest a_rest (partialEval (W ∪ qnZSet n) α
      (MvPolynomial.X (qnVarX n j) + MvPolynomial.X (qnVarY n (qnShift i j)))) = _
    rw [map_add, partialEval_X, partialEval_X]
    simp only [hx_notWZ, hy_notWZ, ↓reduceIte, map_add, partialEval_X, hx_notSr, hy_notSr]
    by_cases hxS : qnVarX n j ∈ S
    · simp [u, v, j, hxS, add_comm]
    · simp [u, v, j, hxS]
  have hedge_other : ∀ j ∈ Finset.univ \ crossEdges i,
      (∀ w ∈ (edgeFac j).vars, w ∉ S_st ∧ w ∉ Finset.univ.image v) ∧ edgeFac j ≠ 0 := by
    intro j hj
    have hnotC : j ∉ crossEdges i := (Finset.mem_sdiff.mp hj).2
    have hnotSst := hnot_Sst j hnotC
    have hnotVst := hnot_Vst j hnotC
    let x := qnVarX n j
    let y := qnVarY n (qnShift i j)
    have hxXY : x ∈ qnXYSet n := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hyXY : y ∈ qnXYSet n := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hxZ : x ∉ qnZSet n := fun h => by
      obtain ⟨i', _, heq⟩ := Finset.mem_image.mp h; exact qnVarX_ne_qnVarZ j i' heq.symm
    have hyZ : y ∉ qnZSet n := fun h => by
      obtain ⟨i', _, heq⟩ := Finset.mem_image.mp h; exact qnVarY_ne_qnVarZ _ i' heq.symm
    have hvar_ok : ∀ p : MvPolynomial (Fin (3 * n)) F,
        (∀ w ∈ p.vars, w = x ∨ w = y) →
        ∀ w ∈ p.vars, w ∉ S_st ∧ w ∉ Finset.univ.image v := fun p hp w hw => by
      rcases hp w hw with rfl | rfl
      · exact ⟨hnotSst.1, hnotVst.1⟩
      · exact ⟨hnotSst.2, hnotVst.2⟩
    have hx_cases : x ∈ S ∨ x ∈ T ∨ x ∈ W := by
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · by_cases hxT : x ∈ T
        · exact Or.inr (Or.inl hxT)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hxXY, by simp [hxS, hxT]⟩))
    have hy_cases : y ∈ S ∨ y ∈ T ∨ y ∈ W := by
      by_cases hyS : y ∈ S
      · exact Or.inl hyS
      · by_cases hyT : y ∈ T
        · exact Or.inr (Or.inl hyT)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hyXY, by simp [hyS, hyT]⟩))
    have hX_ne0 : (MvPolynomial.X x : MvPolynomial (Fin (3 * n)) F) ≠ 0 := MvPolynomial.X_ne_zero x
    have hY_ne0 : (MvPolynomial.X y : MvPolynomial (Fin (3 * n)) F) ≠ 0 := MvPolynomial.X_ne_zero y
    have hXY_ne0 : (MvPolynomial.X x + MvPolynomial.X y : MvPolynomial (Fin (3 * n)) F) ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval fun w => if w = x then (1 : F) else 0) h0
      simp [x, y, (qnVarX_ne_qnVarY j (qnShift i j)).symm] at this
    rcases hx_cases with hxS | hxT | hxW <;> rcases hy_cases with hyS | hyT | hyW
    · -- S-S edge: evaluates to 1 + 0 = 1
      have hxW' : x ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hxS)
      have hyW' : y ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hyS)
      have hxSr : x ∈ S_rest := Finset.mem_sdiff.mpr ⟨hxS, hnotSst.1⟩
      have hySr : y ∈ S_rest := Finset.mem_sdiff.mpr ⟨hyS, hnotSst.2⟩
      have hax : a_rest x = 1 := by simp [a_rest, x]
      have hay : a_rest y = 0 := by
        have h1 : ¬ ∃ j' : Fin n, y = qnVarX n j' := fun ⟨j', h⟩ => qnVarX_ne_qnVarY j' _ h.symm
        have h2 : ∃ j' : Fin n, y = qnVarY n (qnShift i j') ∧ qnVarX n j' ∈ S := ⟨j, rfl, hxS⟩
        simp [a_rest, h1, h2]
      have heq1 : edgeFac j = 1 := by
        dsimp only [edgeFac]; change partialEval S_rest a_rest (partialEval (W ∪ qnZSet n) α
          (MvPolynomial.X x + MvPolynomial.X y)) = 1
        rw [map_add, partialEval_X, partialEval_X]
        simp only [Finset.mem_union, hxW', hxZ, hyW', hyZ, or_self, ↓reduceIte, map_add,
          partialEval_X, hxSr, hySr, hax, hay, map_one, map_zero, add_zero]
      rw [heq1]; exact ⟨fun _ h => by simp at h, one_ne_zero⟩
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl ⟨hxS, hyT⟩⟩) hnotC
    · -- S-W edge: α y = 0, a_rest x = 1 -> 1
      have hxW' : x ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hxS)
      have hxSr : x ∈ S_rest := Finset.mem_sdiff.mpr ⟨hxS, hnotSst.1⟩
      have hax : a_rest x = 1 := by simp [a_rest, x]
      have hαy : α y = 0 := by
        have h1 : y ≠ qnVarZ n i := qnVarY_ne_qnVarZ _ i
        have h2 : ¬ ∃ j' : Fin n, y = qnVarX n j' ∧ qnVarX n j' ∈ W ∧ qnVarY n (qnShift i j') ∈ W :=
          fun ⟨j', h, _, _⟩ => qnVarX_ne_qnVarY j' _ h.symm
        simp [α, h1, h2]
      have heq1 : edgeFac j = 1 := by
        dsimp only [edgeFac]; change partialEval S_rest a_rest (partialEval (W ∪ qnZSet n) α
          (MvPolynomial.X x + MvPolynomial.X y)) = 1
        rw [map_add, partialEval_X, partialEval_X]
        simp only [Finset.mem_union, hxW', hxZ, hyW, or_self, true_or, ↓reduceIte, hαy, map_zero,
          add_zero, partialEval_X, hxSr, hax, map_one]
      rw [heq1]; exact ⟨fun _ h => by simp at h, one_ne_zero⟩
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr ⟨hxT, hyS⟩⟩) hnotC
    · -- T-T edge: untouched `X x + X y`
      have hxW' : x ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hxT)
      have hyW' : y ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hyT)
      have hxSr : x ∉ S_rest := fun h => Finset.disjoint_left.mp hST (Finset.mem_sdiff.mp h).1 hxT
      have hySr : y ∉ S_rest := fun h => Finset.disjoint_left.mp hST (Finset.mem_sdiff.mp h).1 hyT
      have heq : edgeFac j = MvPolynomial.X x + MvPolynomial.X y := by
        dsimp only [edgeFac]; change partialEval S_rest a_rest (partialEval (W ∪ qnZSet n) α
          (MvPolynomial.X x + MvPolynomial.X y)) = _
        rw [map_add, partialEval_X, partialEval_X]
        simp only [Finset.mem_union, hxW', hxZ, hyW', hyZ, or_self, ↓reduceIte, map_add,
          partialEval_X, hxSr, hySr]
      rw [heq]
      refine ⟨hvar_ok _ fun w hw => ?_, hXY_ne0⟩
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hw) with h1 | h2
      · exact Or.inl (vars_X_mem_eq h1)
      · exact Or.inr (vars_X_mem_eq h2)
    · -- T-W edge: evaluates to `X x`
      have hxW' : x ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hxT)
      have hxSr : x ∉ S_rest := fun h => Finset.disjoint_left.mp hST (Finset.mem_sdiff.mp h).1 hxT
      have hαy : α y = 0 := by
        have h1 : y ≠ qnVarZ n i := qnVarY_ne_qnVarZ _ i
        have h2 : ¬ ∃ j' : Fin n, y = qnVarX n j' ∧ qnVarX n j' ∈ W ∧ qnVarY n (qnShift i j') ∈ W :=
          fun ⟨j', h, _, _⟩ => qnVarX_ne_qnVarY j' _ h.symm
        simp [α, h1, h2]
      have heq : edgeFac j = MvPolynomial.X x := by
        dsimp only [edgeFac]; change partialEval S_rest a_rest (partialEval (W ∪ qnZSet n) α
          (MvPolynomial.X x + MvPolynomial.X y)) = _
        rw [map_add, partialEval_X, partialEval_X]
        simp only [Finset.mem_union, hxW', hxZ, hyW, or_self, true_or, ↓reduceIte, hαy, map_zero,
          add_zero, partialEval_X, hxSr]
      rw [heq]
      exact ⟨hvar_ok _ fun w hw => Or.inl (vars_X_mem_eq hw), hX_ne0⟩
    · -- W-S edge: α x = 0, a_rest y = 1 -> 1
      have hyW' : y ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hyS)
      have hySr : y ∈ S_rest := Finset.mem_sdiff.mpr ⟨hyS, hnotSst.2⟩
      have hxNotS : x ∉ S := fun h => (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left _ h)
      have hαx : α x = 0 := by
        have h1 : x ≠ qnVarZ n i := qnVarX_ne_qnVarZ j i
        have h2 : ¬ ∃ j' : Fin n, x = qnVarX n j' ∧ qnVarX n j' ∈ W ∧ qnVarY n (qnShift i j') ∈ W := by
          rintro ⟨j', hj', _, hyW''⟩
          have heqj : j = j' := qnVarX_inj n hj'
          subst heqj; exact hyW' hyW''
        simp [α, h1, h2]
      have hay : a_rest y = 1 := by
        have h1 : ¬ ∃ j' : Fin n, y = qnVarX n j' := fun ⟨j', h⟩ => qnVarX_ne_qnVarY j' _ h.symm
        have h2 : ¬ ∃ j' : Fin n, y = qnVarY n (qnShift i j') ∧ qnVarX n j' ∈ S := by
          rintro ⟨j', hj', hxS'⟩
          have heqj : j = j' := qnShift_inj i (qnVarY_inj n hj')
          subst heqj; exact hxNotS hxS'
        simp [a_rest, h1, h2]
      have heq1 : edgeFac j = 1 := by
        dsimp only [edgeFac]; change partialEval S_rest a_rest (partialEval (W ∪ qnZSet n) α
          (MvPolynomial.X x + MvPolynomial.X y)) = 1
        rw [map_add, partialEval_X, partialEval_X]
        simp only [Finset.mem_union, hxW, hyW', hyZ, or_self, true_or, ↓reduceIte, hαx, map_zero,
          zero_add, partialEval_X, hySr, hay, map_one]
      rw [heq1]; exact ⟨fun _ h => by simp at h, one_ne_zero⟩
    · -- W-T edge: evaluates to `X y`
      have hyW' : y ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hyT)
      have hySr : y ∉ S_rest := fun h => Finset.disjoint_left.mp hST (Finset.mem_sdiff.mp h).1 hyT
      have hαx : α x = 0 := by
        have h1 : x ≠ qnVarZ n i := qnVarX_ne_qnVarZ j i
        have h2 : ¬ ∃ j' : Fin n, x = qnVarX n j' ∧ qnVarX n j' ∈ W ∧ qnVarY n (qnShift i j') ∈ W := by
          rintro ⟨j', hj', _, hyW''⟩
          have heqj : j = j' := qnVarX_inj n hj'
          subst heqj; exact hyW' hyW''
        simp [α, h1, h2]
      have heq : edgeFac j = MvPolynomial.X y := by
        dsimp only [edgeFac]; change partialEval S_rest a_rest (partialEval (W ∪ qnZSet n) α
          (MvPolynomial.X x + MvPolynomial.X y)) = _
        rw [map_add, partialEval_X, partialEval_X]
        simp only [Finset.mem_union, hxW, hyW', hyZ, or_self, true_or, ↓reduceIte, hαx, map_zero,
          zero_add, partialEval_X, hySr]
      rw [heq]
      exact ⟨hvar_ok _ fun w hw => Or.inr (vars_X_mem_eq hw), hY_ne0⟩
    · -- W-W edge: α x = 1, α y = 0 -> 1
      have hαx : α x = 1 := by
        have h1 : x ≠ qnVarZ n i := qnVarX_ne_qnVarZ j i
        have h2 : ∃ j' : Fin n, x = qnVarX n j' ∧ qnVarX n j' ∈ W ∧ qnVarY n (qnShift i j') ∈ W :=
          ⟨j, rfl, hxW, hyW⟩
        simp [α, h1, h2]
      have hαy : α y = 0 := by
        have h1 : y ≠ qnVarZ n i := qnVarY_ne_qnVarZ _ i
        have h2 : ¬ ∃ j' : Fin n, y = qnVarX n j' ∧ qnVarX n j' ∈ W ∧ qnVarY n (qnShift i j') ∈ W :=
          fun ⟨j', h, _, _⟩ => qnVarX_ne_qnVarY j' _ h.symm
        simp [α, h1, h2]
      have heq1 : edgeFac j = 1 := by
        dsimp only [edgeFac]; change partialEval S_rest a_rest (partialEval (W ∪ qnZSet n) α
          (MvPolynomial.X x + MvPolynomial.X y)) = 1
        rw [map_add, partialEval_X, partialEval_X]
        simp only [Finset.mem_union, hxW, hyW, true_or, ↓reduceIte, hαx, hαy, map_one, map_zero,
          add_zero]
      rw [heq1]; exact ⟨fun _ h => by simp at h, one_ne_zero⟩
  have hgT_avoid_Sst : ∀ w ∈ g_T.vars, w ∉ S_st := by
    intro w hw
    obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion_aux _ _ hw)
    exact ((hedge_other j hj).1 w hwj).1
  have hgT_avoid_Vst : ∀ w ∈ g_T.vars, w ∉ Finset.univ.image v := by
    intro w hw
    obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp (vars_prod_subset_biUnion_aux _ _ hw)
    exact ((hedge_other j hj).1 w hwj).2
  have hgT_ne : g_T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => (hedge_other j hj).2
  have hlem := evalDim_prod_add_vars_mul S_st u v hu_inj hv_inj
    (fun r => Finset.mem_image_of_mem u (Finset.mem_univ r))
    (fun r h => hv_notS r (hSst_sub h))
    g_T hgT_avoid_Vst
    (fun γ => by rw [partialEval_eq_self_of_disjoint γ hgT_avoid_Sst]; exact hgT_ne)
  obtain ⟨⟨a_bool, _, hindep⟩, _⟩ := hlem
  have hindep_S : LinearIndependent F (fun b : Fin t → Bool =>
      partialEval S (fun w => if w ∈ S_rest then a_rest w else a_bool b w) p_WZ) := by
    have heq : (fun b : Fin t → Bool =>
        partialEval S (fun w => if w ∈ S_rest then a_rest w else a_bool b w) p_WZ) =
        (fun b : Fin t → Bool =>
          partialEval S_st (a_bool b) ((∏ r : Fin t, (MvPolynomial.X (v r) + MvPolynomial.X (u r))) * g_T)) := by
      funext b
      rw [← hpfixed_eq]
      dsimp only [p_fixed]
      rw [partialEval_comp_disjoint S_rest S_st a_rest (a_bool b) p_WZ,
        Finset.sdiff_union_of_subset hSst_sub]
    rw [heq]; exact hindep
  have hsub : Submodule.span F (Set.range fun b : Fin t → Bool =>
      partialEval S (fun w => if w ∈ S_rest then a_rest w else a_bool b w) p_WZ) ≤
      evalSubspace F S p_WZ := by
    rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact Submodule.subset_span ⟨_, rfl⟩
  have hcard : Module.finrank F (Submodule.span F (Set.range fun b : Fin t → Bool =>
      partialEval S (fun w => if w ∈ S_rest then a_rest w else a_bool b w) p_WZ)) = 2 ^ t := by
    rw [finrank_span_eq_card hindep_S]; simp
  calc 2 ^ t = Module.finrank F _ := hcard.symm
    _ ≤ evalDim F S p_WZ := Submodule.finrank_mono hsub

end PolynomialQnAndLemma42

/-! ## Section 4: AFSSV '16 Theorems 4.3 & 4.4 (Read-`k` OABP Exponential Lower Bounds) -/

section ReadKOABPLowerBounds

private theorem blockCount_union_intervals_le {L : Nat} {ι : Type*} [DecidableEq ι]
    (Bset : Finset ι) (lo hi : ι → Nat) (P : Fin L → Bool)
    (hP_iff : ∀ ℓ : Fin L, P ℓ = true ↔ ∃ b ∈ Bset, lo b ≤ ℓ.val ∧ ℓ.val ≤ hi b) :
    blockCount P ≤ Bset.card := by
  classical
  unfold blockCount
  calc (Finset.univ.filter fun ℓ : Fin L => isRunStart P ℓ = true).card
      ≤ (Bset.image lo).card := by
        refine Finset.card_le_card_of_injOn (fun ℓ : Fin L => ℓ.val) ?_
          (fun a _ b _ hab => Fin.ext hab)
        intro ℓ hℓ
        have hstart : isRunStart P ℓ = true := (Finset.mem_filter.mp hℓ).2
        unfold isRunStart at hstart
        have hPℓ : P ℓ = true := by
          cases h1 : P ℓ <;> simp [h1] at hstart; rfl
        obtain ⟨b, hb, hlo, hhi⟩ := (hP_iff ℓ).mp hPℓ
        refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
        dsimp only
        by_cases h0 : ℓ.val = 0
        · omega
        · have hpos : 0 < ℓ.val := Nat.pos_of_ne_zero h0
          simp only [hPℓ, hpos, ↓reduceDIte, Bool.true_and, Bool.not_eq_true'] at hstart
          have hnot : ¬ (lo b ≤ ℓ.val - 1 ∧ ℓ.val - 1 ≤ hi b) := fun h =>
            Bool.false_ne_true (hstart.symm.trans ((hP_iff ⟨ℓ.val - 1, by omega⟩).mpr ⟨b, hb, h⟩))
          omega
    _ ≤ Bset.card := Finset.card_image_le

private theorem card_fin_arrow_prod_aux (t w : Nat) :
    Fintype.card (Fin t → Fin w × Fin w) = w ^ (2 * t) := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  rw [← pow_two, ← pow_mul, Nat.mul_comm 2 t]

private theorem pigeonhole_finset_map {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    (s : Finset α) (f : α → β) (hne : (Finset.univ : Finset β).Nonempty) :
    ∃ y : β, s.card ≤ Fintype.card β * (s.filter fun x => f x = y).card := by
  obtain ⟨y, _, hy_max⟩ := Finset.exists_max_image Finset.univ
    (fun b : β => (s.filter fun x => f x = b).card) hne
  refine ⟨y, ?_⟩
  have hpart : s.card = ∑ b : β, (s.filter fun x => f x = b).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  calc ∑ b : β, (s.filter fun x => f x = b).card
      ≤ ∑ _b : β, (s.filter fun x => f x = y).card :=
        Finset.sum_le_sum fun b _ => hy_max b (Finset.mem_univ b)
    _ = Fintype.card β * (s.filter fun x => f x = y).card := by simp

private theorem evalMatPoly_vars_subset_aux {R : Type} [CommRing R] {N w : Nat}
    (v : Fin N) (mp : MatPoly R w) (i j : Fin w) (u : Fin N)
    (hu : u ∈ (evalMatPoly MvPolynomial.C (MvPolynomial.X v) mp i j).vars) : u = v := by
  induction mp with
  | nil => simp [evalMatPoly] at hu
  | cons A As ih =>
      simp only [evalMatPoly, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul] at hu
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with hA | hAs
      · simp at hA
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hAs) with hX | hrec
        · exact vars_X_mem_eq hX
        · exact ih hrec

private theorem partialEvalOABP_layer_const_vars {F : Type} [CommRing F] {N L w : Nat}
    [DecidableEq (Fin N)] (B : ReadKOABP F N L w) (S : Finset (Fin N)) (α : Fin N → F)
    (ℓ : Fin L) (hmem : B.readSeq ℓ ∈ S) (i j : Fin w) (v : Fin N) :
    v ∉ (evalMatPoly MvPolynomial.C (MvPolynomial.X ((B.partialEvalOABP S α).readSeq ℓ))
      ((B.partialEvalOABP S α).layers ℓ) i j).vars := by
  dsimp only [ReadKOABP.partialEvalOABP]
  simp only [hmem, ↓reduceIte, evalMatPoly]
  simp

/-- **AFSSV '16 Theorem 4.3 (Active-Subset Form, `afssv16_theorem_4_3_subset`):**
Over **every** `[Field F]`, given any `B : ReadKOABP F N L w` (`w ≥ 1`) and any variable subset
`A : Finset (Fin N)` of size `m ≥ 20 * k` (`k ≥ 1`) whose variables each occur at most `k` times
in `B.readSeq`, there exists a partition `U ⊔ V ⊔ W = A` such that:
1. `m ≤ 2 * (20 * k ^ 2) ^ k * U.card`,
2. `9 * m ≤ 10 * V.card` and `U.card ≤ V.card`,
3. `10 * W.card ≤ m`, and
4. for **every** partial assignment `α : Fin N → F` to `W ∪ Aᶜ`,
   `evalDim F U (partialEval (W ∪ Aᶜ) α B.toMvPoly) ≤ w ^ (2 * k)`. -/
theorem afssv16_theorem_4_3_subset {F : Type} [Field F] {N L w k : Nat}
    (B : ReadKOABP F N L w) (A : Finset (Fin N))
    (hk : 1 ≤ k) (hw : 1 ≤ w) (hm : 20 * k ≤ A.card)
    (hread : ∀ v ∈ A, (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = v).card ≤ k) :
    ∃ (U V W : Finset (Fin N)),
      Disjoint U V ∧ Disjoint U W ∧ Disjoint V W ∧ U ∪ V ∪ W = A ∧
      A.card ≤ 2 * (20 * k ^ 2) ^ k * U.card ∧
      9 * A.card ≤ 10 * V.card ∧
      U.card ≤ V.card ∧
      10 * W.card ≤ A.card ∧
      ∀ α : Fin N → F, evalDim F U (partialEval (W ∪ Aᶜ) α B.toMvPoly) ≤ w ^ (2 * k) := by
  classical
  let m := A.card
  let r := 20 * k ^ 2
  have hr_ge : 20 ≤ r := by
    have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
    dsimp only [r]; omega
  have hrk_ge : 20 ≤ r ^ k := by
    calc 20 ≤ r := hr_ge
      _ = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ k := Nat.pow_le_pow_right (by omega) hk
  let A_zero := A.filter fun v => ∀ ℓ : Fin L, B.readSeq ℓ ≠ v
  let A_pos := A \ A_zero
  by_cases hzero : m ≤ 2 * A_zero.card
  · -- Case 1: At least half of `A` is never read; pick `U ⊆ A_zero` of size `m / 10`, `W = ∅`.
    have h10_le : m / 10 ≤ A_zero.card := by omega
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq h10_le
    let V := A \ U
    have hUA : U ⊆ A := hU_sub.trans (Finset.filter_subset _ A)
    have hV_card : V.card = m - m / 10 := by
      rw [Finset.card_sdiff_of_subset hUA, hU_card]
    refine ⟨U, V, ∅, disjoint_sdiff_self_right, Finset.disjoint_empty_right U,
      Finset.disjoint_empty_right V, ?_, ?_, ?_, ?_, by simp, fun α => ?_⟩
    · rw [Finset.union_empty, Finset.union_sdiff_of_subset hUA]
    · have h40 : m ≤ 40 * (m / 10) := by omega
      calc m ≤ 40 * (m / 10) := h40
        _ = 2 * 20 * U.card := by rw [hU_card]
        _ ≤ 2 * r ^ k * U.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hrk_ge)
    · rw [hV_card]; omega
    · rw [hU_card, hV_card]; omega
    · let Bα := B.partialEvalOABP (∅ ∪ Aᶜ) α
      obtain ⟨pref, suff, hpref, hsuff, hsum⟩ := readKOABP_blockCount_bilinear_decomp Bα U
        (fun _ => false)
        (fun _ h => Bool.false_ne_true h |>.elim)
        (fun ℓ _ i j v hv => by
          intro hvU
          have hveq := evalMatPoly_vars_subset_aux (Bα.readSeq ℓ) (Bα.layers ℓ) i j v hv
          have hread_eq : B.readSeq ℓ = v := hveq.symm
          exact (Finset.mem_filter.mp (hU_sub hvU)).2 ℓ hread_eq)
      have hbc0 : blockCount (fun _ : Fin L => false) = 0 := by
        unfold blockCount; simp [isRunStart]
      have hdim := evalDim_le_of_bilinear_decomp U Bα.toMvPoly pref suff hpref hsuff hsum
      rw [B.toMvPoly_partialEvalOABP, card_fin_arrow_prod_aux, hbc0] at hdim
      exact le_trans hdim (Nat.pow_le_pow_right hw (Nat.zero_le _))
  · -- Case 2: `2 * A_pos.card ≥ m`. Partition `A`-layers into `r = 20 * k ^ 2` blocks.
    have hApos_card : m ≤ 2 * A_pos.card := by
      have h1 : A_pos.card = m - A_zero.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ A)
      omega
    let Alayers : Finset (Fin L) := Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ ∈ A
    have hAlayers_card : Alayers.card ≤ k * m := by
      have hbi : Alayers = A.biUnion fun v => Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = v := by
        ext ℓ; simp [Alayers]
      rw [hbi]
      calc (A.biUnion fun v => Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = v).card
          ≤ ∑ v ∈ A, (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ A, k := Finset.sum_le_sum hread
        _ = k * m := by simp [m, Nat.mul_comm]
    let posEmb : Fin Alayers.card ↪o Fin L := Alayers.orderEmbOfFin rfl
    let bsz : Nat := Alayers.card / r + 1
    have hbsz_pos : 0 < bsz := Nat.succ_pos _
    have hblk_lt : ∀ idx : Fin Alayers.card, idx.val / bsz < r := fun idx => by
      have h1 : Alayers.card < r * bsz := by
        have hdm := Nat.div_add_mod Alayers.card r
        have hmod := Nat.mod_lt Alayers.card (by omega : 0 < r)
        dsimp only [bsz]; nlinarith
      exact Nat.div_lt_of_lt_mul (Nat.mul_comm bsz r ▸ Nat.lt_trans idx.isLt h1)
    let blk : Fin Alayers.card → Fin r := fun idx => ⟨idx.val / bsz, hblk_lt idx⟩
    -- For each `v ∈ A_pos`, pick a `k`-tuple of blocks covering all occurrences of `v`.
    have hcover : ∀ v ∈ A_pos, ∃ tup : Fin k → Fin r,
        ∀ idx : Fin Alayers.card, B.readSeq (posEmb idx) = v → ∃ j : Fin k, tup j = blk idx := by
      intro v hv
      let occ := Finset.univ.filter fun idx : Fin Alayers.card => B.readSeq (posEmb idx) = v
      have hocc_le : occ.card ≤ k := by
        have hsub : occ.image posEmb ⊆ Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = v := by
          intro ℓ hℓ
          obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hℓ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩
        calc occ.card = (occ.image posEmb).card := (Finset.card_image_of_injective _ posEmb.injective).symm
          _ ≤ (Finset.univ.filter fun ℓ : Fin L => B.readSeq ℓ = v).card := Finset.card_le_card hsub
          _ ≤ k := hread v (Finset.mem_sdiff.mp hv).1
      have hocc_ne : occ.Nonempty := by
        have hnotZ : v ∉ A_zero := (Finset.mem_sdiff.mp hv).2
        have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
        have hex : ∃ ℓ : Fin L, B.readSeq ℓ = v := by
          by_contra hall; push Not at hall
          exact hnotZ (Finset.mem_filter.mpr ⟨hvA, hall⟩)
        obtain ⟨ℓ, hℓ⟩ := hex
        have hℓmem : ℓ ∈ Alayers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ.symm ▸ hvA⟩
        have hmem_range : ℓ ∈ Set.range posEmb := by
          rw [Finset.range_orderEmbOfFin]; exact hℓmem
        obtain ⟨idx, hidx⟩ := hmem_range
        exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx.symm ▸ hℓ⟩⟩
      obtain ⟨idx₀, hidx₀⟩ := hocc_ne
      let embO : Fin occ.card ≃ occ := (Fintype.equivFinOfCardEq (Fintype.card_coe occ)).symm
      refine ⟨fun j => if h : j.val < occ.card then blk (embO ⟨j.val, h⟩).val else blk idx₀, ?_⟩
      intro idx hidx
      have hmem : idx ∈ occ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩
      let j₀ : Fin occ.card := embO.symm ⟨idx, hmem⟩
      refine ⟨⟨j₀.val, Nat.lt_of_lt_of_le j₀.isLt hocc_le⟩, ?_⟩
      simp only [j₀.isLt, ↓reduceDIte, Fin.eta]
      dsimp only [j₀]
      rw [Equiv.apply_symm_apply]
    let sig : Fin N → (Fin k → Fin r) := fun v =>
      if hv : v ∈ A_pos then Classical.choose (hcover v hv) else fun _ => ⟨0, by omega⟩
    have hsig_spec : ∀ v (hv : v ∈ A_pos) (idx : Fin Alayers.card),
        B.readSeq (posEmb idx) = v → ∃ j : Fin k, sig v j = blk idx := fun v hv => by
      simpa [sig, hv] using Classical.choose_spec (hcover v hv)
    obtain ⟨bs, hbs_card⟩ := pigeonhole_finset_map A_pos sig
      ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
    let U := A_pos.filter fun v => sig v = bs
    have hU_card : m ≤ 2 * r ^ k * U.card := by
      simp only [Fintype.card_fun, Fintype.card_fin] at hbs_card
      calc m ≤ 2 * A_pos.card := hApos_card
        _ ≤ 2 * (r ^ k * U.card) := Nat.mul_le_mul_left 2 hbs_card
        _ = 2 * r ^ k * U.card := by ring
    let Bset : Finset (Fin r) := Finset.univ.image bs
    have hBset_card : Bset.card ≤ k :=
      Finset.card_image_le.trans (by simp)
    let BlayersIdx : Finset (Fin Alayers.card) := Finset.univ.filter fun idx => blk idx ∈ Bset
    have hBlayersIdx_card : BlayersIdx.card ≤ k * bsz := by
      have hbi : BlayersIdx = Bset.biUnion fun b => Finset.univ.filter fun idx : Fin Alayers.card => blk idx = b := by
        ext idx; simp [BlayersIdx]
      rw [hbi]
      have hper : ∀ b ∈ Bset, (Finset.univ.filter fun idx : Fin Alayers.card => blk idx = b).card ≤ bsz := by
        intro b _
        refine (Finset.card_le_card_of_injOn (fun idx : Fin Alayers.card => idx.val - b.val * bsz)
          (t := Finset.range bsz) ?_ ?_).trans (by simp)
        · intro idx hidx
          have hdiv : idx.val / bsz = b.val := congrArg Fin.val (Finset.mem_filter.mp hidx).2
          have h1 := Nat.div_add_mod idx.val bsz
          have h2 := Nat.mod_lt idx.val hbsz_pos
          rw [hdiv, Nat.mul_comm] at h1
          exact Finset.mem_range.mpr (by dsimp only; omega)
        · intro x hx y hy hxy
          have hxdiv : x.val / bsz = b.val := congrArg Fin.val (Finset.mem_filter.mp hx).2
          have hydiv : y.val / bsz = b.val := congrArg Fin.val (Finset.mem_filter.mp hy).2
          have hx1 := Nat.div_add_mod x.val bsz
          have hy1 := Nat.div_add_mod y.val bsz
          rw [hxdiv, Nat.mul_comm] at hx1; rw [hydiv, Nat.mul_comm] at hy1
          dsimp only at hxy
          exact Fin.ext (by omega)
      calc (Bset.biUnion _).card
          ≤ ∑ b ∈ Bset, (Finset.univ.filter fun idx : Fin Alayers.card => blk idx = b).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ Bset, bsz := Finset.sum_le_sum hper
        _ = Bset.card * bsz := by simp
        _ ≤ k * bsz := Nat.mul_le_mul_right bsz hBset_card
    have h10_kbsz : 10 * (k * bsz) ≤ m := by
      have hq : 20 * k * (Alayers.card / r) ≤ m := by
        have h1 : r * (Alayers.card / r) ≤ Alayers.card := Nat.mul_div_le Alayers.card r
        have h2 : 20 * k ^ 2 * (Alayers.card / r) ≤ k * m := le_trans h1 hAlayers_card
        have h3 : k * (20 * k * (Alayers.card / r)) ≤ k * m := by
          calc k * (20 * k * (Alayers.card / r)) = 20 * k ^ 2 * (Alayers.card / r) := by ring
            _ ≤ k * m := h2
        exact Nat.le_of_mul_le_mul_left h3 (by omega)
      have hmul_eq : 10 * (k * bsz) = 10 * (k * (Alayers.card / r)) + 10 * k := by
        dsimp only [bsz]; ring
      have hq' : 2 * (10 * (k * (Alayers.card / r))) ≤ m := by linarith
      omega
    let Bvars : Finset (Fin N) := (BlayersIdx.image posEmb).image B.readSeq
    have hBvars_sub : Bvars ⊆ A := by
      intro v hv
      obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hℓ
      have hmem : posEmb idx ∈ Alayers := Finset.orderEmbOfFin_mem Alayers rfl idx
      exact (Finset.mem_filter.mp hmem).2
    have hBvars_card : 10 * Bvars.card ≤ m := by
      have hle : Bvars.card ≤ k * bsz :=
        Finset.card_image_le.trans (Finset.card_image_le.trans hBlayersIdx_card)
      omega
    have hU_sub_Bvars : U ⊆ Bvars := by
      intro v hv
      have hv_pos : v ∈ A_pos := (Finset.mem_filter.mp hv).1
      have hsig_eq : sig v = bs := (Finset.mem_filter.mp hv).2
      have hvA : v ∈ A := (Finset.mem_sdiff.mp hv_pos).1
      have hex : ∃ ℓ : Fin L, B.readSeq ℓ = v := by
        by_contra hall; push Not at hall
        exact (Finset.mem_sdiff.mp hv_pos).2 (Finset.mem_filter.mpr ⟨hvA, hall⟩)
      obtain ⟨ℓ, hℓ⟩ := hex
      have hℓmem : ℓ ∈ Alayers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ.symm ▸ hvA⟩
      have hrange : ℓ ∈ Set.range posEmb := by rw [Finset.range_orderEmbOfFin]; exact hℓmem
      obtain ⟨idx, hidx⟩ := hrange
      obtain ⟨j, hj⟩ := hsig_spec v hv_pos idx (hidx.symm ▸ hℓ)
      rw [hsig_eq] at hj
      have hidx_mem : idx ∈ BlayersIdx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩⟩
      exact Finset.mem_image.mpr ⟨posEmb idx, Finset.mem_image_of_mem _ hidx_mem, hidx.symm ▸ hℓ⟩
    let W := Bvars \ U
    let V := A \ Bvars
    have hV_card : V.card = m - Bvars.card := Finset.card_sdiff_of_subset hBvars_sub
    have hW_card : W.card ≤ Bvars.card := Finset.card_le_card Finset.sdiff_subset
    have hU_le_Bv : U.card ≤ Bvars.card := Finset.card_le_card hU_sub_Bvars
    refine ⟨U, V, W,
      Disjoint.mono_left hU_sub_Bvars disjoint_sdiff_self_right,
      disjoint_sdiff_self_right,
      Disjoint.mono_right Finset.sdiff_subset disjoint_sdiff_self_left,
      ?_, hU_card, by omega, by omega, by omega, fun α => ?_⟩
    · rw [Finset.union_right_comm, Finset.union_sdiff_of_subset hU_sub_Bvars,
        Finset.union_sdiff_of_subset hBvars_sub]
    · -- Prove `evalDim F U (partialEval (W ∪ Aᶜ) α B.toMvPoly) ≤ w ^ (2 * k)`.
      let Bα := B.partialEvalOABP (W ∪ Aᶜ) α
      let blkSet : Fin r → Finset (Fin Alayers.card) := fun b =>
        Finset.univ.filter fun idx : Fin Alayers.card => blk idx = b
      let BsetNE : Finset (Fin r) := Bset.filter fun b => (blkSet b).Nonempty
      let lo : Fin r → Nat := fun b =>
        if h : (blkSet b).Nonempty then (posEmb ((blkSet b).min' h)).val else 0
      let hi : Fin r → Nat := fun b =>
        if h : (blkSet b).Nonempty then (posEmb ((blkSet b).max' h)).val else 0
      let P : Fin L → Bool := fun ℓ => decide (∃ b ∈ BsetNE, lo b ≤ ℓ.val ∧ ℓ.val ≤ hi b)
      have hbc : blockCount P ≤ k :=
        (blockCount_union_intervals_le BsetNE lo hi P (fun ℓ => decide_eq_true_iff)).trans
          ((Finset.card_le_card (Finset.filter_subset _ Bset)).trans hBset_card)
      obtain ⟨pref, suff, hpref, hsuff, hsum⟩ := readKOABP_blockCount_bilinear_decomp Bα U P
        (fun ℓ hP i j v hv => by
          by_cases hmem : B.readSeq ℓ ∈ W ∪ Aᶜ
          · exact absurd hv (partialEvalOABP_layer_const_vars B (W ∪ Aᶜ) α ℓ hmem i j v)
          · have hveq := evalMatPoly_vars_subset_aux (Bα.readSeq ℓ) (Bα.layers ℓ) i j v hv
            have hv_read : B.readSeq ℓ = v := hveq.symm
            have hvA : B.readSeq ℓ ∈ A := by
              by_contra hnotA; exact hmem (Finset.mem_union_right _ (Finset.mem_compl.mpr hnotA))
            have hℓA : ℓ ∈ Alayers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩
            have hrange : ℓ ∈ Set.range posEmb := by rw [Finset.range_orderEmbOfFin]; exact hℓA
            obtain ⟨idx, hidx⟩ := hrange
            obtain ⟨b, hbNE, hlo, hhi⟩ := of_decide_eq_true hP
            have hb_mem : b ∈ Bset := (Finset.mem_filter.mp hbNE).1
            have hb_ne : (blkSet b).Nonempty := (Finset.mem_filter.mp hbNE).2
            simp only [lo, hi, hb_ne, ↓reduceDIte] at hlo hhi
            have hmin_le : (blkSet b).min' hb_ne ≤ idx := by
              rw [← posEmb.le_iff_le]; exact hidx.symm ▸ hlo
            have hle_max : idx ≤ (blkSet b).max' hb_ne := by
              rw [← posEmb.le_iff_le]; exact hidx.symm ▸ hhi
            have hblk_min : blk ((blkSet b).min' hb_ne) = b :=
              (Finset.mem_filter.mp (Finset.min'_mem _ hb_ne)).2
            have hblk_max : blk ((blkSet b).max' hb_ne) = b :=
              (Finset.mem_filter.mp (Finset.max'_mem _ hb_ne)).2
            have hblk_idx : blk idx = b := by
              apply Fin.ext
              have h1 : ((blkSet b).min' hb_ne).val / bsz ≤ idx.val / bsz :=
                Nat.div_le_div_right hmin_le
              have h2 : idx.val / bsz ≤ ((blkSet b).max' hb_ne).val / bsz :=
                Nat.div_le_div_right hle_max
              have h1' : b.val ≤ idx.val / bsz := by
                simpa [blk] using (congrArg Fin.val hblk_min).symm ▸ h1
              have h2' : idx.val / bsz ≤ b.val := by
                simpa [blk] using (congrArg Fin.val hblk_max).symm ▸ h2
              exact le_antisymm h2' h1'
            have hvBvars : v ∈ Bvars := by
              rw [← hv_read, ← hidx]
              exact Finset.mem_image.mpr ⟨posEmb idx,
                Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk_idx.symm ▸ hb_mem⟩),
                rfl⟩
            by_contra hvNotU
            exact hmem (Finset.mem_union_left _ (hv_read.symm ▸ Finset.mem_sdiff.mpr ⟨hvBvars, hvNotU⟩)))
        (fun ℓ hP i j v hv => by
          intro hvU
          have hveq := evalMatPoly_vars_subset_aux (Bα.readSeq ℓ) (Bα.layers ℓ) i j v hv
          have hv_read : B.readSeq ℓ = v := hveq.symm
          have hv_pos : v ∈ A_pos := (Finset.mem_filter.mp hvU).1
          have hsig_eq : sig v = bs := (Finset.mem_filter.mp hvU).2
          have hvA : v ∈ A := (Finset.mem_sdiff.mp hv_pos).1
          have hℓA : ℓ ∈ Alayers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_read.symm ▸ hvA⟩
          have hrange : ℓ ∈ Set.range posEmb := by rw [Finset.range_orderEmbOfFin]; exact hℓA
          obtain ⟨idx, hidx⟩ := hrange
          obtain ⟨q, hq⟩ := hsig_spec v hv_pos idx (hidx.symm ▸ hv_read)
          rw [hsig_eq] at hq
          let b := blk idx
          have hb_mem : b ∈ Bset := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq⟩
          have hidx_blk : idx ∈ blkSet b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hb_ne : (blkSet b).Nonempty := ⟨idx, hidx_blk⟩
          have hbNE : b ∈ BsetNE := Finset.mem_filter.mpr ⟨hb_mem, hb_ne⟩
          have hlo : lo b ≤ ℓ.val := by
            simp only [lo, hb_ne, ↓reduceDIte]
            rw [← hidx]
            exact posEmb.monotone (Finset.min'_le _ _ hidx_blk)
          have hhi : ℓ.val ≤ hi b := by
            simp only [hi, hb_ne, ↓reduceDIte]
            rw [← hidx]
            exact posEmb.monotone (Finset.le_max' _ _ hidx_blk)
          exact Bool.false_ne_true (hP.symm.trans (decide_eq_true ⟨b, hbNE, hlo, hhi⟩)))
      have hdim := evalDim_le_of_bilinear_decomp U Bα.toMvPoly pref suff hpref hsuff hsum
      rw [B.toMvPoly_partialEvalOABP, card_fin_arrow_prod_aux] at hdim
      exact le_trans hdim (Nat.pow_le_pow_right hw (by omega))

/-- **AFSSV '16 Theorem 4.3 (`afssv16_theorem_4_3`):**
Specialization of `afssv16_theorem_4_3_subset` to the full variable set `Fin n`. -/
theorem afssv16_theorem_4_3 {F : Type} [Field F] {n L w k : Nat}
    (B : ReadKOABP F n L w) (hread : IsReadK B.readSeq k)
    (hk : 1 ≤ k) (hw : 1 ≤ w) (hn : 20 * k ≤ n) :
    ∃ (U V W : Finset (Fin n)),
      Disjoint U V ∧ Disjoint U W ∧ Disjoint V W ∧ U ∪ V ∪ W = Finset.univ ∧
      n ≤ 2 * (20 * k ^ 2) ^ k * U.card ∧
      9 * n ≤ 10 * V.card ∧
      10 * W.card ≤ n ∧
      ∀ α : Fin n → F, evalDim F U (partialEval W α B.toMvPoly) ≤ w ^ (2 * k) := by
  obtain ⟨U, V, W, hUV, hUW, hVW, hunion, hU, hV, _, hW, hdim⟩ :=
    afssv16_theorem_4_3_subset B Finset.univ hk hw (by simpa using hn) (fun v _ => hread v)
  refine ⟨U, V, W, hUV, hUW, hVW, hunion, by simpa using hU, by simpa using hV,
    by simpa using hW, fun α => by simpa using hdim α⟩

/-- **AFSSV '16 Theorem 4.4 (Exponential Read-`k` OABP Lower Bound for `Q_n`, `afssv16_theorem_4_4`):**
Over **every** `[Field F]` (including `𝔽_2` and `ℚ`), for `1 ≤ k` and `10 * k ≤ n`, any width-`w`
read-`k` oblivious ABP computing `polyQn F n` satisfies
`1 ≤ w` and `2 ^ (3 * n) ≤ w ^ (40 * k * (20 * k ^ 2) ^ k)`. -/
theorem afssv16_theorem_4_4 {F : Type} [Field F] {n L w k : Nat}
    (B : ReadKOABP F (3 * n) L w) (hread : IsReadK B.readSeq k)
    (hcomp : B.toMvPoly = polyQn F n)
    (hk : 1 ≤ k) (hn : 10 * k ≤ n) :
    1 ≤ w ∧ 2 ^ (3 * n) ≤ w ^ (40 * k * (20 * k ^ 2) ^ k) := by
  have hn1 : 1 ≤ n := by omega
  have hw : 1 ≤ w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    subst hw0
    have hB0 : B.toMvPoly = 0 := by simp [ReadKOABP.toMvPoly, ReadKOABP.evalHom, dotProduct]
    rw [hB0] at hcomp
    let a : Fin (3 * n) → F := fun v =>
      if v = qnVarZ n ⟨0, hn1⟩ then 1
      else if v ∈ qnXSet n then 1
      else 0
    have hev := congrArg (MvPolynomial.eval a) hcomp
    rw [map_zero, polyQn, map_sum, Finset.sum_eq_single (⟨0, hn1⟩ : Fin n)] at hev
    · rw [map_mul, MvPolynomial.eval_X, map_prod] at hev
      have hz1 : a (qnVarZ n ⟨0, hn1⟩) = 1 := by simp [a]
      have hprod1 : (∏ j : Fin n,
          MvPolynomial.eval a (MvPolynomial.X (qnVarX n j) + MvPolynomial.X (qnVarY n (qnShift ⟨0, hn1⟩ j)))) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        rw [map_add, MvPolynomial.eval_X, MvPolynomial.eval_X]
        have hx1 : a (qnVarX n j) = 1 := by
          have h1 : qnVarX n j ≠ qnVarZ n ⟨0, hn1⟩ := qnVarX_ne_qnVarZ j _
          have h2 : qnVarX n j ∈ qnXSet n := Finset.mem_image_of_mem _ (Finset.mem_univ j)
          simp [a, h1, h2]
        have hy0 : a (qnVarY n (qnShift ⟨0, hn1⟩ j)) = 0 := by
          have h1 : qnVarY n (qnShift ⟨0, hn1⟩ j) ≠ qnVarZ n ⟨0, hn1⟩ := qnVarY_ne_qnVarZ _ _
          have h2 : qnVarY n (qnShift ⟨0, hn1⟩ j) ∉ qnXSet n := fun h => by
            obtain ⟨j', _, heq⟩ := Finset.mem_image.mp h
            exact qnVarX_ne_qnVarY j' _ heq
          simp [a, h1, h2]
        rw [hx1, hy0, add_zero]
      rw [hz1, hprod1, one_mul] at hev
      exact zero_ne_one hev
    · intro i' _ hne
      rw [map_mul, MvPolynomial.eval_X]
      have h1 : qnVarZ n i' ≠ qnVarZ n ⟨0, hn1⟩ := fun h => hne (qnVarZ_inj n h)
      have h2 : qnVarZ n i' ∉ qnXSet n := fun h => by
        obtain ⟨j', _, heq⟩ := Finset.mem_image.mp h
        exact qnVarX_ne_qnVarZ j' i' heq
      simp [a, h1, h2]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  refine ⟨hw, ?_⟩
  have hm : 20 * k ≤ (qnXYSet n).card := by rw [card_qnXYSet]; omega
  obtain ⟨U, V, W, hUV, hUW, hVW, hunion, hU_lb, hV_lb, hU_le_V, hW_ub, hdim_ub⟩ :=
    afssv16_theorem_4_3_subset B (qnXYSet n) hk hw hm (fun v _ => hread v)
  rw [card_qnXYSet] at hU_lb hV_lb hW_ub
  have hU_sub : U ⊆ qnXYSet n := hunion ▸ (Finset.subset_union_left.trans Finset.subset_union_left)
  have hV_sub : V ⊆ qnXYSet n := hunion ▸ (Finset.subset_union_right.trans Finset.subset_union_left)
  have hW_eq : W = qnXYSet n \ (U ∪ V) := by
    rw [← hunion]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro hvW
      refine ⟨Or.inr hvW, ?_⟩
      rintro (hvU | hvV)
      · exact Finset.disjoint_left.mp hUW hvU hvW
      · exact Finset.disjoint_left.mp hVW hvV hvW
    · rintro ⟨(hvU | hvV) | hvW, hnot⟩
      · exact absurd (Or.inl hvU) hnot
      · exact absurd (Or.inr hvV) hnot
      · exact hvW
  have hcov : 18 * n ≤ 10 * (U ∪ V).card := by
    have hcard_all : (U ∪ V).card + W.card = 2 * n := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hUW, hVW⟩),
        hunion, card_qnXYSet]
    omega
  obtain ⟨α, t, _, ht_lb, hdim_lb⟩ := afssv16_lemma_4_2 (F := F) hn1 U V hU_sub hV_sub hUV hcov
  have hdim_both : 2 ^ t ≤ w ^ (2 * k) := by
    have hub := hdim_ub α
    rw [hcomp, compl_qnXYSet, hW_eq] at hub
    exact le_trans hdim_lb hub
  have hU_min : min U.card V.card = U.card := min_eq_left hU_le_V
  rw [hU_min] at ht_lb
  have hU_n : n ≤ (20 * k ^ 2) ^ k * U.card := by
    rw [mul_assoc] at hU_lb; exact Nat.le_of_mul_le_mul_left hU_lb (by omega)
  have hexp_le : 3 * n ≤ 20 * (20 * k ^ 2) ^ k * t := by
    calc 3 * n ≤ 3 * ((20 * k ^ 2) ^ k * U.card) := Nat.mul_le_mul_left 3 hU_n
      _ = (20 * k ^ 2) ^ k * (3 * U.card) := by ring
      _ ≤ (20 * k ^ 2) ^ k * (20 * t) := Nat.mul_le_mul_left _ ht_lb
      _ = 20 * (20 * k ^ 2) ^ k * t := by ring
  calc 2 ^ (3 * n)
      ≤ 2 ^ (20 * (20 * k ^ 2) ^ k * t) := Nat.pow_le_pow_right (by omega) hexp_le
    _ = (2 ^ t) ^ (20 * (20 * k ^ 2) ^ k) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ (w ^ (2 * k)) ^ (20 * (20 * k ^ 2) ^ k) := Nat.pow_le_pow_left hdim_both _
    _ = w ^ (40 * k * (20 * k ^ 2) ^ k) := by rw [← pow_mul]; congr 1; ring

/-- **Real-Valued Exponential Corollary of AFSSV Theorem 4.4 (`afssv16_theorem_4_4_real`):**
Over every `[Field F]`, `2 ^ (3 * n / (40 * k * (20 * k ^ 2) ^ k)) ≤ w`. -/
theorem afssv16_theorem_4_4_real {F : Type} [Field F] {n L w k : Nat}
    (B : ReadKOABP F (3 * n) L w) (hread : IsReadK B.readSeq k)
    (hcomp : B.toMvPoly = polyQn F n)
    (hk : 1 ≤ k) (hn : 10 * k ≤ n) :
    (2 : Real) ^ ((3 * (n : Real)) / ((40 * k * (20 * k ^ 2) ^ k : Nat) : Real)) ≤ (w : Real) := by
  obtain ⟨hw, hnat⟩ := afssv16_theorem_4_4 B hread hcomp hk hn
  let D : Nat := 40 * k * (20 * k ^ 2) ^ k
  have hD_pos : 0 < D := by
    have hk2 : 0 < 20 * k ^ 2 := by positivity
    have hpow : 0 < (20 * k ^ 2) ^ k := pow_pos hk2 k
    dsimp only [D]; positivity
  have hD_rpos : (0 : Real) < (D : Real) := Nat.cast_pos.mpr hD_pos
  have hpow_real : ((2 : Real) ^ ((3 * (n : Real)) / (D : Real))) ^ (D : Real) ≤ (w : Real) ^ (D : Real) := by
    rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (ne_of_gt hD_rpos)]
    have hcast : ((2 ^ (3 * n) : Nat) : Real) ≤ ((w ^ D : Nat) : Real) := Nat.cast_le.mpr hnat
    rw [show (3 * (n : Real)) = ((3 * n : Nat) : Real) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast]
    simpa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hcast
  by_contra hlt
  have hlt' : (w : Real) < (2 : Real) ^ ((3 * (n : Real)) / (D : Real)) := lt_of_not_ge hlt
  have hstrict : (w : Real) ^ (D : Real) < ((2 : Real) ^ ((3 * (n : Real)) / (D : Real))) ^ (D : Real) :=
    Real.rpow_lt_rpow (Nat.cast_nonneg w) hlt' hD_rpos
  linarith

end ReadKOABPLowerBounds

end PNP.AFSSV16SumROABPAndReadKLowerBounds
