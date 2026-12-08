/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazElusiveToCircuitLowerBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Cut Obstruction Refutation, Unbounded-Fanin Circuits, and Raz Section 2 Normal Forms

This module begins the mechanization of Ran Raz's arithmetic circuit lower-bound program
(*Elusive Functions and Lower Bounds for Arithmetic Circuits*, Theory of Computing
6(7):135–177, 2010, `doi:10.4086/toc.2010.v006a007`):

1. **Formal Refutation of `CutHypothesis` (`L ≥ s + 1`, `r ≥ 1`) & Resolution of `L ≤ s`:**
   - `PNP.RazElusiveToCircuitLowerBounds.CutHypothesis f L s r` asserts that every well-formed
     multi-output straight-line circuit of size `≤ L` computing `f` admits an `(s, r)` wire cut
     (`HasCut f s r`).
   - We prove that `CutHypothesis` is **false** whenever `L ≥ s + 1` and `r ≥ 1` (across both
     finite and infinite fields, even for single-input maps and degree-1 maps):
     - `not_cutHypothesis_of_elusive_circuit`: any `(s, r)`-elusive map computed by a
       well-formed circuit of size `≤ L` refutes `CutHypothesis f L s r`.
     - `coordEmbed_refutes_cutHypothesis`: over **every** field `F` (finite or infinite) and
       all `s, r` and `L ≥ s + 1`, the degree-1 identity embedding `coordEmbed le_rfl` is
       `(s, r)`-elusive and computed in `s + 1` gates, refuting `CutHypothesis`.
     - `momentCurve_refutes_cutHypothesis` (`r = 1`) and `powerPair_refutes_cutHypothesis`
       (`s = 1`): single-variable (`n = 1`) refutations over infinite fields.
   - Conversely (`cutHypothesis_of_le`), for `L ≤ s` and `1 ≤ r`, `CutHypothesis f L s r` holds
     trivially (by cutting at all `≤ s` wires of `G`), yielding at most `s < 5 * Cc.size`—which
     is already proved unconditionally by
     `PNP.RazElusiveToCircuitLowerBounds.elusive_map_to_single_poly`.
2. **Unbounded-Fanin Arithmetic Circuits & Raz Section 2 Normal Forms:**
   - Defines Raz's edge-weighted unbounded-fanin arithmetic circuits (`UArithCircuit`) and
     underlying circuit-graphs (`UArithGraph`) with syntactic degree and depth metrics.
   - Mechanizes **Normal-Homogeneous-Form** (Definition 2.2 / Proposition 2.3:
     `raz_prop_2_3_normalHomogForm`) and **Normal-Depth-4 Decomposition** (Definition 2.6 /
     Proposition 2.7: `[r/3, 2r/3]` cut decomposition `raz_prop_2_7_normalDepth4`).
   - (Normal-Linear-Form, universal circuit parametrizations `Γ_G` / `Γ_D`, Lemma 4.1,
     coefficient lifting, and Corollaries 4.5–4.6 live in the companion modules
     `PNP.Raz10UniversalCircuitParametrization` and `PNP.Raz10ElusiveCoeffLiftAndDepthLB`.)
-/

namespace PNP.Raz10CutObstructionAndNormalForms

open MvPolynomial
open scoped BigOperators
open PNP.BaurStrassenReverseGradientCore
open PNP.ElusivePolynomialMapsCore
open PNP.ElusivePolynomialMapsCore.PolyMap
open PNP.RazElusiveExistenceAndDepthReduction
open PNP.RazElusiveToCircuitLowerBounds

/-! ## Section 1: Refutation of `CutHypothesis` and Resolution of `L ≤ s` -/

section CutObstruction

variable {F : Type} [Field F]

/-- **General refutation principle (`not_cutHypothesis_of_elusive_circuit`).** Any `(s, r)`-elusive
polynomial map `f` computed by a well-formed multi-output circuit `G` of size at most `L` refutes
`CutHypothesis f L s r`, because `HasCut f s r` contradicts `IsElusive f s r`. -/
theorem not_cutHypothesis_of_elusive_circuit {n m L s r : ℕ} {f : PolyMap F n m}
    (he : IsElusive f s r) (G : MultiOutLinArithDAG F n m) (hWF : G.WellFormed = true)
    (hsz : G.size ≤ L) (hf : ∀ j, G.toMvPolyVec j = f j) :
    ¬ CutHypothesis f L s r := by
  intro hyp; exact not_hasCut_of_elusive he (hyp G hWF hsz hf)

/-- When `L ≤ s` and `1 ≤ r`, `CutHypothesis f L s r` holds unconditionally: any well-formed
circuit `G` of size `≤ L ≤ s` computing `f` already has at most `s` internal wires, so cutting at
every wire yields a degree-`1 ≤ r` projection top circuit. -/
theorem cutHypothesis_of_le {n m L s r : ℕ} (f : PolyMap F n m) (hLs : L ≤ s) (hr : 1 ≤ r) :
    CutHypothesis f L s r := by
  intro G hWF hGsz hf; have hWF' := hWF
  simp only [MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF'
  by_cases hlen : G.gates.length = 0
  · have hm0 : m = 0 := (by by_contra hm; have h0 := hWF'.2 ⟨0, Nat.pos_of_ne_zero hm⟩; omega); subst hm0
    exact ⟨{ gates := [], outputs := fun j => j.elim0 }, { gates := [.const 0], outputs := fun _ => 0 },
      by simp [MultiOutLinArithDAG.WellFormed, linGatesValidFrom, LinArithGate.valid],
      fun j => j.elim0, fun j => j.elim0⟩
  · have hGpos : 1 ≤ G.gates.length := Nat.pos_of_ne_zero hlen; have hGs : G.gates.length ≤ s := hGsz.trans hLs
    let B : MultiOutLinArithDAG F n s :=
      { gates := G.gates, outputs := fun k => if k.val < G.gates.length then k.val else 0 }
    let T : MultiOutLinArithDAG F s m :=
      { gates := (List.finRange m).map fun j => .var ⟨G.outputs j, (hWF'.2 j).trans_le hGs⟩
        outputs := fun j => j.val }
    have hBWF : B.WellFormed = true := by
      simp only [B, MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
        List.mem_finRange, decide_eq_true_eq, true_implies]
      exact ⟨hWF'.1, fun k => by split_ifs with hk <;> [exact hk; exact hGpos]⟩
    have hTdeg : ∀ j, StraightLine.outDeg T j ≤ r := by
      have hvar : ∀ (xs : List (LinArithGate F s)),
          (∀ g ∈ xs, ∃ a, g = .var a) → ∀ u, (degLinWires xs).getD u 0 ≤ 1 := by
        intro xs hxs; induction xs using List.reverseRecOn with
        | nil => intro u; simp [degLinWires]
        | append_singleton xs g ih =>
            intro u; rcases hxs g (by simp) with ⟨a, rfl⟩
            have hstep : degLinWires (xs ++ [.var a]) = degLinWires xs ++ [1] := by
              simp [degLinWires, LinArithGate.degStep]
            rw [hstep, List.getD_eq_getElem?_getD]; by_cases hu : u < xs.length
            · rw [List.getElem?_append_left (by rw [degLinWires_length]; exact hu)]
              simpa [List.getD_eq_getElem?_getD] using ih (fun g' hg' => hxs g' (by simp [hg'])) u
            · by_cases hueq : u = xs.length
              · subst hueq; rw [List.getElem?_append_right (by rw [degLinWires_length]),
                  degLinWires_length, Nat.sub_self]; simp
              · rw [List.getElem?_eq_none (by simp [degLinWires_length]; omega)]; simp
      exact fun j => (hvar T.gates (fun g hg => by
        rcases List.mem_map.mp hg with ⟨j', _, rfl⟩; exact ⟨_, rfl⟩) (T.outputs j)).trans hr
    refine ⟨T, B, hBWF, hTdeg, fun j => ?_⟩
    have hcomp := congrFun
      (StraightLine.evalRingVec_compose T B hBWF (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) MvPolynomial.X) j
    rw [← hf j]; change (StraightLine.compose T B).toMvPolyVec j = T.evalRingVec MvPolynomial.C B.toMvPolyVec j at hcomp
    rw [hcomp]; simp only [MultiOutLinArithDAG.evalRingVec, T, evalLinWires]
    have hex : ∀ (xs : List (Fin m)) (acc : List (MvPolynomial (Fin n) F)) (y : Fin s → MvPolynomial (Fin n) F),
        (xs.map fun j' => LinArithGate.var (R := F) ⟨G.outputs j', (hWF'.2 j').trans_le hGs⟩).foldl
            (fun vals g => vals ++ [g.evalStep MvPolynomial.C y vals]) acc =
          acc ++ xs.map fun j' => y ⟨G.outputs j', (hWF'.2 j').trans_le hGs⟩ := by
      intro xs; induction xs with
      | nil => intro acc y; simp
      | cons j' xs ih =>
          intro acc y; simp only [List.map_cons, List.foldl_cons]
          exact (ih (acc ++ [_]) y).trans (by simp [LinArithGate.evalStep, List.append_assoc])
    rw [hex (List.finRange m) [] B.toMvPolyVec, List.nil_append]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j.isLt]), Option.getD_some,
      List.getElem_map, List.getElem_finRange]
    simp [MultiOutLinArithDAG.toMvPolyVec, MultiOutLinArithDAG.evalRingVec, B, hWF'.2 j]

/-- For `L ≤ s` and `1 ≤ r`, `CutHypothesis` yields strictly no stronger single-polynomial
circuit lower bound than `elusive_map_to_single_poly`: any `IsElusive f s r` map already yields
`s < 5 * Cc.size` unconditionally without `CutHypothesis`. -/
theorem cutHypothesis_le_subsumed_by_elusive_map_to_single_poly {n m s r : ℕ}
    {f : PolyMap F n m} (he : IsElusive f s r) (hr : 1 ≤ r)
    (Cc : LinArithDAG F (n + m)) (hWF : Cc.WellFormed = true)
    (hP : Cc.toMvPoly = selectorPoly f) : s < 5 * Cc.size :=
  elusive_map_to_single_poly (elusive_anti_mono le_rfl hr he) Cc hWF hP

private theorem polynomial_natDegree_map_eq_of_eval_ne_zero {K : Type} [Field K] {n : ℕ}
    (xTail : Fin n → K) (Q : Polynomial (MvPolynomial (Fin n) K))
    (hxTail : MvPolynomial.eval xTail Q.leadingCoeff ≠ 0) :
    (Q.map (MvPolynomial.eval xTail)).natDegree = Q.natDegree := by
  refine le_antisymm (Polynomial.natDegree_map_le) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff]; exact hxTail

/-- **Combinatorial Nullstellensatz / Box Non-Vanishing (`mvPoly_exists_eval_ne_zero_of_degreeOf_lt`).**
Over any field `K`, if a nonzero multivariate polynomial `p : MvPolynomial (Fin n) K` has
individual degree `p.degreeOf i < (S i).card` on every coordinate `i`, then there exists a point
`x` with `x i ∈ S i` where `MvPolynomial.eval x p ≠ 0`. -/
theorem mvPoly_exists_eval_ne_zero_of_degreeOf_lt {K : Type} [Field K] :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) K) (S : Fin n → Finset K), p ≠ 0 → (∀ i, p.degreeOf i < (S i).card) →
      ∃ x : Fin n → K, (∀ i, x i ∈ S i) ∧ MvPolynomial.eval x p ≠ 0
  | 0, p, _, hp, _ => by
      refine ⟨Fin.elim0, fun i => i.elim0, fun hev => hp ?_⟩
      have hC : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := (by rw [MvPolynomial.eq_C_of_isEmpty p]; simp)
      rw [hC, hev, map_zero]
  | n + 1, p, S, hp, hdeg => by
      classical
      let Q := MvPolynomial.finSuccEquiv K n p
      have hQ0 : Q ≠ 0 := fun h0 => hp ((MvPolynomial.finSuccEquiv K n).injective (by simpa [Q] using h0))
      have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      obtain ⟨xTail, hxTailS, hxTail⟩ := mvPoly_exists_eval_ne_zero_of_degreeOf_lt Q.leadingCoeff (fun i => S i.succ)
        hlc fun i => lt_of_le_of_lt (MvPolynomial.degreeOf_coeff_finSuccEquiv p i Q.natDegree) (hdeg i.succ)
      let q : Polynomial K := Q.map (MvPolynomial.eval xTail)
      have hqDeg : q.natDegree = Q.natDegree := polynomial_natDegree_map_eq_of_eval_ne_zero xTail Q hxTail
      have hqNe : q ≠ 0 := fun h0 => hxTail (by
        have hlc0 : q.coeff Q.natDegree = 0 := by simp [h0]
        rwa [Polynomial.coeff_map, ← Polynomial.leadingCoeff] at hlc0)
      have hltCard : q.natDegree < (S 0).card := (by rw [hqDeg, MvPolynomial.natDegree_finSuccEquiv]; exact hdeg 0)
      have hnotSub : ¬ S 0 ⊆ q.roots.toFinset := fun hsub => by
        have hc := Finset.card_le_card hsub
        have hrc := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' q); omega
      obtain ⟨x0, hx0S, hx0not⟩ := Finset.not_subset.mp hnotSub
      have hqx0 : q.eval x0 ≠ 0 :=
        fun hev => hx0not (by rw [Multiset.mem_toFinset, Polynomial.mem_roots hqNe]; exact hev)
      refine ⟨Fin.cons x0 xTail, Fin.cases hx0S hxTailS, ?_⟩
      rw [MvPolynomial.eval_eq_eval_mv_eval' xTail x0 p]; exact hqx0

/-- Over any infinite field `K`, a nonzero polynomial in `MvPolynomial (Fin n) K` does not vanish
identically on `Fin n → K`. -/
theorem mvPoly_exists_eval_ne_zero_of_infinite {K : Type} [Field K] [Infinite K] {n : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : ∃ x : Fin n → K, MvPolynomial.eval x p ≠ 0 := by
  classical
  let B := (Finset.univ : Finset (Fin n)).sup (fun i => p.degreeOf i) + 1
  obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq K B
  obtain ⟨x, -, hx⟩ := mvPoly_exists_eval_ne_zero_of_degreeOf_lt p (fun _ => S) hp fun i => by
    rw [hScard]; exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => p.degreeOf i) (Finset.mem_univ i))
  exact ⟨x, hx⟩

private theorem coordEmbed_eq_ident (s : ℕ) :
    (coordEmbed (F := F) (le_rfl : s + 1 ≤ s + 1) : PolyMap F (s + 1) (s + 1)) = ident (s + 1) := by
  funext j; simp [coordEmbed, ident, j.isLt]

private theorem exists_annihilator_count (s r : ℕ) :
    let k := ((s + 1) * r + 1) ^ s
    (boxFinset s ((s + 1) * k * r)).card < Fintype.card (Fin (s + 1) → Fin (k + 1)) := by
  intro k; have hkpos : 0 < k + 1 := Nat.succ_pos k
  have h1 : (s + 1) * k * r + 1 ≤ ((s + 1) * r + 1) * (k + 1) := by
    have h2 : ((s + 1) * r + 1) * (k + 1) = (s + 1) * k * r + 1 + ((s + 1) * r + k) := (by ring); omega
  calc (boxFinset s ((s + 1) * k * r)).card ≤ ((s + 1) * k * r + 1) ^ s := card_boxFinset_le _ _
    _ ≤ (((s + 1) * r + 1) * (k + 1)) ^ s := Nat.pow_le_pow_left h1 s
    _ = k * (k + 1) ^ s := by rw [mul_pow]
    _ < (k + 1) * (k + 1) ^ s := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) (Nat.pow_pos hkpos)
    _ = (k + 1) ^ (s + 1) := by ring
    _ = Fintype.card (Fin (s + 1) → Fin (k + 1)) := by simp

private theorem prod_monomial_one {σ K : Type} [CommSemiring K] {ι : Type} (s : Finset ι) (e : ι → σ →₀ ℕ) :
    (∏ j ∈ s, MvPolynomial.monomial (e j) (1 : K)) = MvPolynomial.monomial (∑ j ∈ s, e j) (1 : K) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial, one_mul]

/-- Over every infinite field `F`, `coordEmbed le_rfl : F^{s+1} → F^{s+1}` (= `ident (s + 1)`) is
`(s, r)`-elusive for every `s` and every `r`. -/
theorem coordEmbed_elusive_infinite [Infinite F] (s r : ℕ) :
    IsElusive (coordEmbed (F := F) (le_rfl : s + 1 ≤ s + 1)) s r := by
  classical
  intro Γ hΓ hsub; let k := ((s + 1) * r + 1) ^ s; let D : Type := Fin (s + 1) → Fin (k + 1)
  obtain ⟨c, hc0, hc⟩ := exists_annihilator (D := D) (k := (s + 1) * k) (fun d j => (d j : ℕ))
    (fun d => by
      calc ∑ j : Fin (s + 1), (d j : ℕ) ≤ ∑ _j : Fin (s + 1), k :=
            Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.mp (d j).isLt
        _ = (s + 1) * k := by simp)
    Γ hΓ (boxFinset s ((s + 1) * k * r)) (fun u hu => mem_boxFinset u hu) (exists_annihilator_count s r)
  let P : MvPolynomial (Fin (s + 1)) F :=
    ∑ d : D, MvPolynomial.C (c d) * ∏ j : Fin (s + 1), MvPolynomial.X j ^ (d j : ℕ)
  have hPne : P ≠ 0 := fun hP0 => hc0 (funext fun d0 => by
    let μ0 : Fin (s + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (d0 j : ℕ)
    have hprod : ∀ d : D, (∏ j : Fin (s + 1), (MvPolynomial.X j : MvPolynomial (Fin (s + 1)) F) ^ (d j : ℕ)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (d j : ℕ)) (1 : F) := fun d => by
      simp_rw [MvPolynomial.X_pow_eq_monomial, prod_monomial_one]
      refine congrArg (fun μ => MvPolynomial.monomial μ (1 : F)) ?_; ext j; simp [Finsupp.single_apply]
    have hcoeff : P.coeff μ0 = c d0 := by
      simp only [P, coeff_sum, coeff_C_mul]; rw [Finset.sum_eq_single d0]
      · simp [hprod d0, μ0]
      · intro d _ hne; rw [hprod d, MvPolynomial.coeff_monomial]; split_ifs with heq
        · exfalso; exact hne (funext fun j => Fin.ext (by
            simpa [μ0] using congrArg (fun f : Fin (s + 1) →₀ ℕ => f j) heq))
        · simp
      · exact fun hnot => absurd (Finset.mem_univ d0) hnot
    rw [hP0, AddMonoidAlgebra.coeff_zero] at hcoeff; exact hcoeff.symm)
  obtain ⟨x, hx⟩ := mvPoly_exists_eval_ne_zero_of_infinite hPne; obtain ⟨y, hy⟩ := hsub ⟨x, rfl⟩
  have hev : MvPolynomial.eval x P = ∑ d : D, c d * ∏ j : Fin (s + 1), Γ.evalAt y j ^ (d j : ℕ) := by
    rw [hy]; simp [P, PolyMap.evalAt, coordEmbed_eq_ident, ident, map_sum, map_prod]
  exact hx (hev.trans (hc y))

/-- Over **every** field `F` (finite or infinite), `coordEmbed le_rfl : F^{s+1} → F^{s+1}` is
`(s, r)`-elusive for every `s` and every `r`. -/
theorem coordEmbed_elusive_any_field (s r : ℕ) :
    IsElusive (coordEmbed (F := F) (le_rfl : s + 1 ≤ s + 1)) s r := by
  rcases finite_or_infinite F with hfin | hinf
  · have : Fintype F := Fintype.ofFinite F
    exact elusive_of_injective_finite _ (coordEmbed_injective le_rfl) (Nat.lt_succ_self s) r
  · exact coordEmbed_elusive_infinite s r

/-- Explicit `(s + 1)`-gate multi-output circuit computing `coordEmbed le_rfl : F^{s+1} → F^{s+1}`. -/
def coordEmbedCircuit (s : ℕ) : MultiOutLinArithDAG F (s + 1) (s + 1) where
  gates := (List.finRange (s + 1)).map LinArithGate.var
  outputs := fun j => j.val

/-- `coordEmbedCircuit s` is well-formed, has `size = s + 1`, and computes `coordEmbed le_rfl`. -/
theorem coordEmbedCircuit_spec (s : ℕ) :
    (coordEmbedCircuit (F := F) s).WellFormed = true ∧ (coordEmbedCircuit (F := F) s).size = s + 1 ∧
    ∀ j, (coordEmbedCircuit (F := F) s).toMvPolyVec j = coordEmbed (F := F) (le_rfl : s + 1 ≤ s + 1) j := by
  have hval : ∀ (k : ℕ) (xs : List (Fin (s + 1))), linGatesValidFrom k (xs.map (LinArithGate.var (R := F))) = true := by
    intro k xs
    induction xs generalizing k with | nil => rfl | cons _ _ ih => simp [linGatesValidFrom, LinArithGate.valid, ih]
  refine ⟨?_, (by simp [coordEmbedCircuit, MultiOutLinArithDAG.size]), fun j => ?_⟩
  · simp only [coordEmbedCircuit, MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, true_implies]
    exact ⟨hval 0 _, fun k => by simpa [decide_eq_true_eq, List.length_map, List.length_finRange] using k.isLt⟩
  · simp only [MultiOutLinArithDAG.toMvPolyVec, MultiOutLinArithDAG.evalRingVec, coordEmbedCircuit, evalLinWires]
    have hfold : ∀ (xs : List (Fin (s + 1))) (acc : List (MvPolynomial (Fin (s + 1)) F)),
        (xs.map (LinArithGate.var (R := F))).foldl
            (fun vals g => vals ++ [g.evalStep MvPolynomial.C MvPolynomial.X vals]) acc =
          acc ++ xs.map MvPolynomial.X := by
      intro xs; induction xs with | nil => intro acc; simp | cons i xs ih =>
        intro acc; simp only [List.map_cons, List.foldl_cons]
        exact (ih (acc ++ [MvPolynomial.X i])).trans (by simp [List.append_assoc])
    have hlt : j.val < ((List.finRange (s + 1)).map
        (MvPolynomial.X : Fin (s + 1) → MvPolynomial (Fin (s + 1)) F)).length := by simp [j.isLt]
    rw [hfold (List.finRange (s + 1)) [], List.nil_append, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_finRange]
    simp [coordEmbed, j.isLt]

/-- **Universal refutation of `CutHypothesis` via `coordEmbed` (`coordEmbed_refutes_cutHypothesis`).**
Over **every** field `F` (finite or infinite), for all `s, r : ℕ` and all `L ≥ s + 1`,
`CutHypothesis (coordEmbed le_rfl) L s r` is **false**. -/
theorem coordEmbed_refutes_cutHypothesis {L s r : ℕ} (hL : s + 1 ≤ L) :
    ¬ CutHypothesis (coordEmbed (F := F) (le_rfl : s + 1 ≤ s + 1)) L s r := by
  obtain ⟨hWF, hsz, hf⟩ := coordEmbedCircuit_spec (F := F) s
  exact not_cutHypothesis_of_elusive_circuit (coordEmbed_elusive_any_field s r)
    (coordEmbedCircuit s) hWF (le_trans (le_of_eq hsz) hL) hf

omit [Field F] in
private theorem powGates_linValid (k : ℕ) : linGatesValidFrom 0 (powGates (F := F) k) = true := by
  induction k with
  | zero => simp [powGates, linGatesValidFrom, LinArithGate.valid]
  | succ k ih =>
      rw [powGates, linGatesValidFrom_append, ih, Bool.true_and, powGates_length]
      simp [linGatesValidFrom, LinArithGate.valid]

/-- **Single-variable `momentCurve` refutation (`momentCurve_refutes_cutHypothesis`).**
Over every infinite field `F`, for all `s : ℕ` and all `L ≥ s + 1`,
`CutHypothesis (momentCurve (s + 1)) L s 1` is **false** (witnessed by `powCircuit s`). -/
theorem momentCurve_refutes_cutHypothesis [Infinite F] {L s : ℕ} (hL : s + 1 ≤ L) :
    ¬ CutHypothesis (momentCurve (F := F) (s + 1)) L s 1 := by
  have hWF : (powCircuit (F := F) s).WellFormed = true := by
    simp only [powCircuit, MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, true_implies]
    exact ⟨powGates_linValid s, fun j => by simpa [powGates_length, decide_eq_true_eq] using j.isLt⟩
  exact not_cutHypothesis_of_elusive_circuit (momentCurve_elusive (F := F) (Nat.lt_succ_self s))
    (powCircuit s) hWF (le_trans (le_of_eq (powGates_length s)) hL) (powCircuit_spec s).2

/-- Explicit `(r + 1)`-gate multi-output circuit computing `powerPair (r + 1) : t ↦ (t, t^{r+1})`. -/
def powerPairCircuit (r : ℕ) : MultiOutLinArithDAG F 1 2 where
  gates := powGates r
  outputs := fun j => if j = 0 then 0 else r

/-- **Single-variable `powerPair` refutation (`powerPair_refutes_cutHypothesis`).**
Over every infinite field `F`, for all `r : ℕ` and all `L ≥ r + 1`,
`CutHypothesis (powerPair (r + 1)) L 1 r` is **false**. -/
theorem powerPair_refutes_cutHypothesis [Infinite F] {L r : ℕ} (hL : r + 1 ≤ L) :
    ¬ CutHypothesis (powerPair (F := F) (r + 1)) L 1 r := by
  have hWF : (powerPairCircuit (F := F) r).WellFormed = true := by
    simp only [powerPairCircuit, MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, true_implies]
    exact ⟨powGates_linValid r, fun j => by simp only [decide_eq_true_eq, powGates_length]; fin_cases j <;> simp⟩
  have hsz : (powerPairCircuit (F := F) r).size = r + 1 := powGates_length r
  refine not_cutHypothesis_of_elusive_circuit (powerPair_elusive (F := F) r)
    (powerPairCircuit r) hWF (le_trans (le_of_eq hsz) hL) fun j => ?_
  fin_cases j
  · simpa [powerPairCircuit, powerPair, MultiOutLinArithDAG.toMvPolyVec,
      MultiOutLinArithDAG.evalRingVec] using powGates_wire r 0 (Nat.zero_le r)
  · simpa [powerPairCircuit, powerPair, MultiOutLinArithDAG.toMvPolyVec,
      MultiOutLinArithDAG.evalRingVec] using powGates_wire r r le_rfl

end CutObstruction

/-! ## Section 2: Unbounded-Fanin Arithmetic Circuits and Circuit-Graphs (Raz §1.1, §2.1) -/

section UnboundedCircuits

/-- Node label in an arithmetic circuit-graph over `n` input variables: leaf `1` (`.constOne`),
input variable `.var i`, sum gate `.sum`, or product gate `.prod`. -/
inductive UNodeKind (n : ℕ) : Type
  | constOne
  | var (i : Fin n)
  | sum
  | prod
  deriving DecidableEq

/-- Node in an unweighted circuit-graph: its gate kind together with topologically ordered
child indices. -/
structure UGraphNode (n : ℕ) : Type where
  kind : UNodeKind n
  children : List ℕ
  deriving DecidableEq

/-- Unweighted arithmetic circuit-graph `G` with `n` input variables and `m` outputs
(Definition 2.1 of Raz 2010). -/
structure UArithGraph (n m : ℕ) : Type where
  nodes : List (UGraphNode n)
  outputs : Fin m → ℕ

/-- Node in an edge-weighted unbounded-fanin arithmetic circuit over ring `R` and `n` input
variables, storing incoming edges `(u, w)` with child index `u` and edge weight `w : R`. -/
structure UCircNode (R : Type) (n : ℕ) : Type where
  kind : UNodeKind n
  edges : List (ℕ × R)

/-- Unbounded-fanin edge-weighted arithmetic circuit `Φ` over ring `R` with `n` input variables
and `m` outputs. -/
structure UArithCircuit (R : Type) (n m : ℕ) : Type where
  nodes : List (UCircNode R n)
  outputs : Fin m → ℕ

/-- Decidable local validity of a graph node at index `idx`: leaf nodes have no children, and
every child edge points strictly backwards (`u < idx`). -/
def UGraphNode.valid {n : ℕ} (idx : ℕ) (nd : UGraphNode n) : Bool :=
  (match nd.kind with
    | .constOne | .var _ => nd.children.isEmpty
    | .sum | .prod => true) &&
  nd.children.all fun u => decide (u < idx)

/-- Recursive check that every node in a suffix starting at index `idx` is locally valid. -/
def uGraphNodesValidFrom {n : ℕ} : ℕ → List (UGraphNode n) → Bool
  | _, [] => true
  | idx, nd :: nds => nd.valid idx && uGraphNodesValidFrom (idx + 1) nds

/-- Well-formedness of a circuit-graph `G`: acyclic topological ordering (`u < idx`) and all
output indices in range `< G.nodes.length`. -/
def UArithGraph.WellFormed {n m : ℕ} (G : UArithGraph n m) : Bool :=
  uGraphNodesValidFrom 0 G.nodes && (List.finRange m).all fun j => decide (G.outputs j < G.nodes.length)

/-- Number of edges `Size(G)` in a circuit-graph `G` (Section 1.1 / Definition 2.1 of Raz 2010). -/
def UArithGraph.size {n m : ℕ} (G : UArithGraph n m) : ℕ :=
  (G.nodes.map fun nd => nd.children.length).sum

/-- Number of edges `S(G)` reaching `.sum` gates in `G` (Section 3.1 of Raz 2010). -/
def UArithGraph.sumEdges {n m : ℕ} (G : UArithGraph n m) : ℕ :=
  (G.nodes.map fun nd => if nd.kind = .sum then nd.children.length else 0).sum

/-- Maximum fanin of any `.prod` gate in `G`. -/
def UArithGraph.maxProdFanin {n m : ℕ} (G : UArithGraph n m) : ℕ :=
  G.nodes.foldl (fun acc nd => if nd.kind = .prod then max acc nd.children.length else acc) 0

/-- Depth step for a node given previous node depths: leaves and fanin-0 gates have depth `0`,
while non-empty gates have depth `1 + max_{u ∈ children} depth(u)`. -/
def UGraphNode.depthStep {n : ℕ} (ds : List ℕ) (nd : UGraphNode n) : ℕ :=
  if nd.children.isEmpty then 0
  else match nd.kind with
    | .constOne | .var _ => 0
    | .sum | .prod => 1 + nd.children.foldl (fun acc u => max acc (ds.getD u 0)) 0

/-- Topological depths of all nodes in `G`. -/
def UArithGraph.nodeDepths {n m : ℕ} (G : UArithGraph n m) : List ℕ :=
  G.nodes.foldl (fun ds nd => ds ++ [nd.depthStep ds]) []

/-- Longest directed path length `Depth(G)` in `G` (Definition 2.1 of Raz 2010). -/
def UArithGraph.depth {n m : ℕ} (G : UArithGraph n m) : ℕ :=
  G.nodeDepths.foldl max 0

/-- Syntactic degree step for a node given previous node syntactic degrees: `0` for `1`,
`1` for variables, `max` over children for `.sum`, and `sum` over children for `.prod`. -/
def UGraphNode.syntacticDegStep {n : ℕ} (sd : List ℕ) (nd : UGraphNode n) : ℕ :=
  match nd.kind with
  | .constOne => 0
  | .var _ => 1
  | .sum => nd.children.foldl (fun acc u => max acc (sd.getD u 0)) 0
  | .prod => (nd.children.map fun u => sd.getD u 0).sum

/-- Topological syntactic degrees of all nodes in `G`. -/
def UArithGraph.syntacticDegWires {n m : ℕ} (G : UArithGraph n m) : List ℕ :=
  G.nodes.foldl (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []

/-- Syntactic degree of node `v` in `G`. -/
def UArithGraph.syntacticDeg {n m : ℕ} (G : UArithGraph n m) (v : ℕ) : ℕ :=
  G.syntacticDegWires.getD v 0

/-- Circuit-graph `G` is homogeneous (Section 2.1 of Raz 2010) if at every `.sum` gate all
children share a common syntactic degree. -/
def UArithGraph.IsHomogeneous {n m : ℕ} (G : UArithGraph n m) : Prop :=
  ∀ nd ∈ G.nodes, nd.kind = .sum → ∃ d : ℕ, ∀ u ∈ nd.children, G.syntacticDeg u = d

/-- Circuit-graph `G` is homogeneous of syntactic degree `r` at all outputs. -/
def UArithGraph.IsHomogOfDeg {n m : ℕ} (G : UArithGraph n m) (r : ℕ) : Prop :=
  G.IsHomogeneous ∧ ∀ j : Fin m, G.syntacticDeg (G.outputs j) = r

/-- Sum-edge index offset of node `v` (sum of `children.length` over earlier `.sum` nodes). -/
def UArithGraph.sumEdgeOffset {n m : ℕ} (G : UArithGraph n m) (v : ℕ) : ℕ :=
  ((G.nodes.take v).map fun nd => if nd.kind = .sum then nd.children.length else 0).sum

/-- Length invariant for `foldl` accumulating one step element per list item. -/
theorem uGraphFoldl_len {α β : Type} (step : List β → α → β) :
    ∀ (xs : List α) (acc : List β), (xs.foldl (fun vs x => vs ++ [step vs x]) acc).length = acc.length + xs.length
  | [], acc => by simp
  | x :: xs, acc => by
      simp only [List.foldl_cons, uGraphFoldl_len step xs (acc ++ [step acc x]),
        List.length_append, List.length_cons, List.length_nil]
      omega

/-- Prefix preservation for `foldl` accumulating one step element per list item. -/
theorem uGraphFoldl_prefix {α β : Type} (step : List β → α → β) :
    ∀ (xs : List α) (acc : List β), ∃ ext : List β, xs.foldl (fun vs x => vs ++ [step vs x]) acc = acc ++ ext
  | [], acc => ⟨[], by simp⟩
  | x :: xs, acc => by
      obtain ⟨ext, hext⟩ := uGraphFoldl_prefix step xs (acc ++ [step acc x])
      exact ⟨step acc x :: ext, by simpa [List.append_assoc] using hext⟩

/-- Reading an earlier element of `foldl` ignores appended suffix nodes. -/
theorem uGraphFoldl_take {α β : Type} (step : List β → α → β) (dflt : β) :
    ∀ (xs ys : List α) (acc : List β) (v : ℕ), v < xs.length →
      ((xs ++ ys).foldl (fun vs x => vs ++ [step vs x]) acc).getD (acc.length + v) dflt =
        (xs.foldl (fun vs x => vs ++ [step vs x]) acc).getD (acc.length + v) dflt := by
  intro xs ys acc v hv; rw [List.foldl_append]; obtain ⟨ext, hext⟩ := uGraphFoldl_prefix step ys
    (xs.foldl (fun vs x => vs ++ [step vs x]) acc)
  rw [hext, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [uGraphFoldl_len]; omega)]

/-- Specialization of `uGraphFoldl_take` starting from the empty accumulator `[]`. -/
theorem uGraphFoldl_take_nil {α β : Type} (step : List β → α → β) (dflt : β)
    (xs ys : List α) (v : ℕ) (hv : v < xs.length) :
    ((xs ++ ys).foldl (fun vs x => vs ++ [step vs x]) []).getD v dflt =
      (xs.foldl (fun vs x => vs ++ [step vs x]) []).getD v dflt := by
  simpa using uGraphFoldl_take step dflt xs ys [] v hv

/-- Value at `acc.length + xs.length` after appending one step element. -/
theorem uGraphFoldl_snoc_val {α β : Type} (step : List β → α → β) (dflt : β)
    (xs : List α) (x : α) (acc : List β) :
    ((xs ++ [x]).foldl (fun vs y => vs ++ [step vs y]) acc).getD (acc.length + xs.length) dflt =
      step (xs.foldl (fun vs y => vs ++ [step vs y]) acc) x := by
  rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [uGraphFoldl_len])]
  rw [uGraphFoldl_len, Nat.sub_self]; simp

/-- Specialization of `uGraphFoldl_snoc_val` starting from `[]`. -/
theorem uGraphFoldl_snoc_val_nil {α β : Type} (step : List β → α → β) (dflt : β)
    (xs : List α) (x : α) :
    ((xs ++ [x]).foldl (fun vs y => vs ++ [step vs y]) []).getD xs.length dflt =
      step (xs.foldl (fun vs y => vs ++ [step vs y]) []) x := by
  simpa using uGraphFoldl_snoc_val step dflt xs x []

/-- Element-wise local validity extracted from `uGraphNodesValidFrom`. -/
theorem uGraphNodesValidFrom_take_elem {n : ℕ} :
    ∀ (nds : List (UGraphNode n)) (k v : ℕ), uGraphNodesValidFrom k nds = true → (hv : v < nds.length) →
      (nds[v]'hv).valid (k + v) = true
  | [], _, _, _, hv => by simp at hv
  | nd :: nds, k, 0, hval, _ => by simp only [uGraphNodesValidFrom, Bool.and_eq_true] at hval; simpa using hval.1
  | nd :: nds, k, v + 1, hval, hv => by
      simp only [uGraphNodesValidFrom, Bool.and_eq_true] at hval
      have hrest := uGraphNodesValidFrom_take_elem nds (k + 1) v hval.2 (Nat.lt_of_succ_lt_succ hv)
      simpa [Nat.add_assoc, Nat.add_comm 1 v] using hrest

/-- Length of `G.nodeDepths` equals `G.nodes.length`. -/
@[simp] theorem UArithGraph.nodeDepths_length {n m : ℕ} (G : UArithGraph n m) :
    G.nodeDepths.length = G.nodes.length := by
  simpa [UArithGraph.nodeDepths] using uGraphFoldl_len UGraphNode.depthStep G.nodes []

/-- Length of `G.syntacticDegWires` equals `G.nodes.length`. -/
@[simp] theorem UArithGraph.syntacticDegWires_length {n m : ℕ} (G : UArithGraph n m) :
    G.syntacticDegWires.length = G.nodes.length := by
  simpa [UArithGraph.syntacticDegWires] using
    uGraphFoldl_len UGraphNode.syntacticDegStep G.nodes []

/-- Forget edge weights of a circuit `C` to obtain its circuit-graph `C.toGraph`. -/
def UArithCircuit.toGraph {R : Type} {n m : ℕ} (C : UArithCircuit R n m) : UArithGraph n m where
  nodes := C.nodes.map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩
  outputs := C.outputs

/-- Number of edges `Size(C)` of circuit `C`. -/
def UArithCircuit.size {R : Type} {n m : ℕ} (C : UArithCircuit R n m) : ℕ :=
  C.toGraph.size

/-- Number of sum-incoming edges `S(C)` of circuit `C`. -/
def UArithCircuit.sumEdges {R : Type} {n m : ℕ} (C : UArithCircuit R n m) : ℕ :=
  C.toGraph.sumEdges

/-- Depth `Depth(C)` of circuit `C`. -/
def UArithCircuit.depth {R : Type} {n m : ℕ} (C : UArithCircuit R n m) : ℕ :=
  C.toGraph.depth

/-- Maximum product fanin of circuit `C`. -/
def UArithCircuit.maxProdFanin {R : Type} {n m : ℕ} (C : UArithCircuit R n m) : ℕ :=
  C.toGraph.maxProdFanin

/-- Well-formedness of circuit `C`. -/
def UArithCircuit.WellFormed {R : Type} {n m : ℕ} (C : UArithCircuit R n m) : Bool :=
  C.toGraph.WellFormed

/-- Single-node evaluation step in ring `S` via homomorphism `φ : R →+* S` and inputs `x`. -/
def UCircNode.evalStep {R S : Type} [NonAssocSemiring R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (x : Fin n → S) (vals : List S) (nd : UCircNode R n) : S :=
  match nd.kind with
  | .constOne => 1
  | .var i => x i
  | .sum => (nd.edges.map fun (u, w) => φ w * vals.getD u 0).sum
  | .prod => (nd.edges.map fun (u, w) => φ w * vals.getD u 0).prod

/-- Topological evaluation of all nodes of `C` in ring `S`. -/
def UArithCircuit.evalWires {R S : Type} [NonAssocSemiring R] [CommRing S] {n m : ℕ}
    (C : UArithCircuit R n m) (φ : R →+* S) (x : Fin n → S) : List S :=
  C.nodes.foldl (fun vals nd => vals ++ [nd.evalStep φ x vals]) []

/-- Output vector computed by `C` in ring `S`. -/
def UArithCircuit.evalRingVec {R S : Type} [NonAssocSemiring R] [CommRing S] {n m : ℕ}
    (C : UArithCircuit R n m) (φ : R →+* S) (x : Fin n → S) (j : Fin m) : S :=
  (C.evalWires φ x).getD (C.outputs j) 0

/-- Formal polynomial map `PolyMap R n m` computed by `C` in `MvPolynomial (Fin n) R`. -/
noncomputable def UArithCircuit.toMvPolyVec {R : Type} [CommRing R] {n m : ℕ}
    (C : UArithCircuit R n m) : PolyMap R n m :=
  C.evalRingVec MvPolynomial.C MvPolynomial.X

/-- Formal polynomial computed at internal wire `v` of `C`. -/
noncomputable def UArithCircuit.toMvPolyWire {R : Type} [CommRing R] {n m : ℕ}
    (C : UArithCircuit R n m) (v : ℕ) : MvPolynomial (Fin n) R :=
  (C.evalWires MvPolynomial.C MvPolynomial.X).getD v 0

/-- Length of `C.evalWires φ x` equals `C.nodes.length`. -/
@[simp] theorem UArithCircuit.evalWires_length {R S : Type} [NonAssocSemiring R] [CommRing S]
    {n m : ℕ} (C : UArithCircuit R n m) (φ : R →+* S) (x : Fin n → S) :
    (C.evalWires φ x).length = C.nodes.length := by
  simpa [UArithCircuit.evalWires] using uGraphFoldl_len (UCircNode.evalStep φ x) C.nodes []

/-- Wire evaluation invariant under appending trailing nodes. -/
theorem uEvalWires_append_left {R S : Type} [NonAssocSemiring R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (x : Fin n → S) (ns₁ ns₂ : List (UCircNode R n)) {v : ℕ}
    (hv : v < ns₁.length) :
    ((ns₁ ++ ns₂).foldl (fun vals nd => vals ++ [nd.evalStep φ x vals]) []).getD v 0 =
      (ns₁.foldl (fun vals nd => vals ++ [nd.evalStep φ x vals]) []).getD v 0 := by
  rw [List.foldl_append]; obtain ⟨ext, hext⟩ := uGraphFoldl_prefix (UCircNode.evalStep φ x) ns₂
    (ns₁.foldl (fun vals nd => vals ++ [nd.evalStep φ x vals]) [])
  rw [hext, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [uGraphFoldl_len]; simpa using hv)]

private theorem list_getD_map_zero {S₁ S₂ : Type} [Zero S₁] [Zero S₂] (ψ : S₁ → S₂)
    (h0 : ψ 0 = 0) : ∀ (xs : List S₁) (k : ℕ), (xs.map ψ).getD k 0 = ψ (xs.getD k 0)
  | [], _ => by simp [h0]
  | _ :: _, 0 => by simp
  | _ :: xs, k + 1 => list_getD_map_zero ψ h0 xs k

/-- Evaluation of any circuit node list commutes with arbitrary ring homomorphisms `ψ : S₁ →+* S₂`. -/
theorem uEvalWires_map {R S₁ S₂ : Type} [NonAssocSemiring R] [CommRing S₁] [CommRing S₂] {n : ℕ}
    (ψ : S₁ →+* S₂) (φ : R →+* S₁) (x : Fin n → S₁) :
    ∀ (ns : List (UCircNode R n)) (acc : List S₁),
      ns.foldl (fun vals nd => vals ++ [nd.evalStep (ψ.comp φ) (fun i => ψ (x i)) vals]) (acc.map ψ) =
        (ns.foldl (fun vals nd => vals ++ [nd.evalStep φ x vals]) acc).map ψ
  | [], _ => rfl
  | nd :: ns, acc => by
      have hgd : ∀ k, (acc.map ψ).getD k 0 = ψ (acc.getD k 0) := list_getD_map_zero ψ (map_zero ψ) acc
      have hstep : nd.evalStep (ψ.comp φ) (fun i => ψ (x i)) (acc.map ψ) = ψ (nd.evalStep φ x acc) := by
        cases hkind : nd.kind <;> simp only [UCircNode.evalStep, hkind, hgd, map_list_sum, map_list_prod,
          List.map_map, Function.comp_def, map_mul, map_one, RingHom.comp_apply]
      rw [List.foldl_cons, List.foldl_cons, hstep, ← List.map_singleton, ← List.map_append]
      exact uEvalWires_map ψ φ x ns (acc ++ [nd.evalStep φ x acc])

/-- Evaluating `C.toMvPolyVec j` (lifted across ring homomorphism `ι : R →+* S`) at `x : Fin n → S`
coincides with evaluating `C` directly in `S` via `ι` (`C.evalRingVec ι x j`). -/
theorem UArithCircuit.eval₂_toMvPolyVec {R S : Type} [CommRing R] [CommRing S] {n m : ℕ}
    (C : UArithCircuit R n m) (ι : R →+* S) (x : Fin n → S) (j : Fin m) :
    MvPolynomial.eval₂ ι x (C.toMvPolyVec j) = C.evalRingVec ι x j := by
  let ψ : MvPolynomial (Fin n) R →+* S := MvPolynomial.eval₂Hom ι x
  have hcomp : ψ.comp MvPolynomial.C = ι := (by ext r; simp [ψ])
  have hvar : (fun i => ψ (MvPolynomial.X i)) = x := (by funext i; simp [ψ])
  have hmap := uEvalWires_map ψ MvPolynomial.C MvPolynomial.X C.nodes []; rw [List.map_nil, hcomp, hvar] at hmap
  dsimp only [UArithCircuit.evalRingVec, UArithCircuit.toMvPolyVec, UArithCircuit.evalWires]
  change ψ ((C.evalWires MvPolynomial.C MvPolynomial.X).getD (C.outputs j) 0) = _
  rw [← list_getD_map_zero ψ (map_zero ψ)]; exact congrArg (fun l => l.getD (C.outputs j) 0) hmap.symm

/-- Evaluating `C.toMvPolyVec j` at `x : Fin n → R` equals `C.evalRingVec (RingHom.id R) x j`. -/
theorem UArithCircuit.eval_toMvPolyVec {R : Type} [CommRing R] {n m : ℕ}
    (C : UArithCircuit R n m) (x : Fin n → R) (j : Fin m) :
    MvPolynomial.eval x (C.toMvPolyVec j) = C.evalRingVec (RingHom.id R) x j :=
  C.eval₂_toMvPolyVec (RingHom.id R) x j

/-- Under a field extension or ring homomorphism `ι : R →+* S`, `MvPolynomial.map ι (C.toMvPolyVec j)`
evaluates identically to `C.evalRingVec ι x j`. -/
theorem UArithCircuit.eval_map_toMvPolyVec {R S : Type} [CommRing R] [CommRing S] {n m : ℕ}
    (C : UArithCircuit R n m) (ι : R →+* S) (x : Fin n → S) (j : Fin m) :
    MvPolynomial.eval x (MvPolynomial.map ι (C.toMvPolyVec j)) = C.evalRingVec ι x j := by
  rw [MvPolynomial.eval_map]; exact C.eval₂_toMvPolyVec ι x j

/-- Expand `G.syntacticDeg v` as one `syntacticDegStep` on its prefix. -/
theorem uGraphSyntacticDeg_step_prefix {n m : ℕ} (G : UArithGraph n m)
    (v : ℕ) (hv : v < G.nodes.length) :
    G.syntacticDeg v = (G.nodes[v]'hv).syntacticDegStep
        ((G.nodes.take v).foldl (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []) := by
  have htake : G.nodes = (G.nodes.take v ++ [G.nodes[v]'hv]) ++ G.nodes.drop (v + 1) := by
    have ht : G.nodes.take (v + 1) = G.nodes.take v ++ [G.nodes[v]'hv] :=
      List.take_succ_eq_append_getElem hv
    conv_lhs => rw [← List.take_append_drop (v + 1) G.nodes, ht]
  have hlen : (G.nodes.take v).length = v := List.length_take_of_le (Nat.le_of_lt hv)
  have hv_snoc : v < (G.nodes.take v ++ [G.nodes[v]'hv]).length := by
    rw [List.length_append, hlen, List.length_singleton]; exact Nat.lt_succ_self v
  have hsnoc := uGraphFoldl_snoc_val_nil UGraphNode.syntacticDegStep 0
    (G.nodes.take v) (G.nodes[v]'hv)
  rw [hlen] at hsnoc; unfold UArithGraph.syntacticDeg UArithGraph.syntacticDegWires
  conv_lhs => rw [htake]
  rw [uGraphFoldl_take_nil UGraphNode.syntacticDegStep 0 (G.nodes.take v ++ [G.nodes[v]'hv])
      (G.nodes.drop (v + 1)) v hv_snoc]
  exact hsnoc

/-- Identify prefix syntactic degree lookup at `u < v` with `G.syntacticDeg u`. -/
theorem uGraphSyntacticDeg_take {n m : ℕ} (G : UArithGraph n m)
    {v u : ℕ} (hv : v < G.nodes.length) (hu : u < v) :
    ((G.nodes.take v).foldl (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []).getD u 0 = G.syntacticDeg u := by
  have hlen : (G.nodes.take v).length = v := List.length_take_of_le (Nat.le_of_lt hv)
  have hu' : u < (G.nodes.take v).length := by omega
  have h := (uGraphFoldl_take_nil UGraphNode.syntacticDegStep 0 (G.nodes.take v) (G.nodes.drop v) u hu').symm
  rw [List.take_append_drop] at h; exact h

/-- Expand `C.toMvPolyWire v` as one `evalStep` on its prefix. -/
theorem uCircEvalWires_step_prefix {R : Type} [CommRing R] {n m : ℕ}
    (C : UArithCircuit R n m) (v : ℕ) (hv : v < C.nodes.length) :
    C.toMvPolyWire v = (C.nodes[v]'hv).evalStep MvPolynomial.C MvPolynomial.X
        ((C.nodes.take v).foldl
          (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []) := by
  have htake : C.nodes = (C.nodes.take v ++ [C.nodes[v]'hv]) ++ C.nodes.drop (v + 1) := by
    have ht : C.nodes.take (v + 1) = C.nodes.take v ++ [C.nodes[v]'hv] :=
      List.take_succ_eq_append_getElem hv
    conv_lhs => rw [← List.take_append_drop (v + 1) C.nodes, ht]
  have hlen : (C.nodes.take v).length = v := List.length_take_of_le (Nat.le_of_lt hv)
  have hv_snoc : v < (C.nodes.take v ++ [C.nodes[v]'hv]).length := by
    rw [List.length_append, hlen, List.length_singleton]; exact Nat.lt_succ_self v
  have hsnoc := uGraphFoldl_snoc_val_nil (UCircNode.evalStep MvPolynomial.C MvPolynomial.X) 0
    (C.nodes.take v) (C.nodes[v]'hv)
  rw [hlen] at hsnoc; unfold UArithCircuit.toMvPolyWire UArithCircuit.evalWires
  conv_lhs => rw [htake]
  rw [uGraphFoldl_take_nil (UCircNode.evalStep MvPolynomial.C MvPolynomial.X) 0
      (C.nodes.take v ++ [C.nodes[v]'hv]) (C.nodes.drop (v + 1)) v hv_snoc]
  exact hsnoc

/-- Identify prefix wire evaluation lookup at `u < v` with `C.toMvPolyWire u`. -/
theorem uCircEvalWires_take {R : Type} [CommRing R] {n m : ℕ}
    (C : UArithCircuit R n m) {v u : ℕ} (hv : v < C.nodes.length) (hu : u < v) :
    ((C.nodes.take v).foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD u 0 =
      C.toMvPolyWire u := by
  have hlen : (C.nodes.take v).length = v := List.length_take_of_le (Nat.le_of_lt hv)
  have hu' : u < (C.nodes.take v).length := by omega
  have h := (uGraphFoldl_take_nil (UCircNode.evalStep MvPolynomial.C MvPolynomial.X) 0
    (C.nodes.take v) (C.nodes.drop v) u hu').symm
  rw [List.take_append_drop] at h; exact h

private theorem uGraphNodes_getElem_toGraph {R : Type} {n m : ℕ}
    (C : UArithCircuit R n m) {v : ℕ} (hv : v < C.nodes.length) :
    (C.toGraph.nodes[v]'(by simpa [UArithCircuit.toGraph] using hv)).kind = (C.nodes[v]'hv).kind ∧
    (C.toGraph.nodes[v]'(by simpa [UArithCircuit.toGraph] using hv)).children =
      (C.nodes[v]'hv).edges.map Prod.fst := by
  simp [UArithCircuit.toGraph]

/-- Total degree of a list sum bounded by `D` when each summand is bounded by `D`. -/
theorem list_sum_totalDegree_le {σ R : Type} [CommSemiring R] (ps : List (MvPolynomial σ R))
    {D : ℕ} (hps : ∀ p ∈ ps, p.totalDegree ≤ D) :
    ps.sum.totalDegree ≤ D := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.sum_cons]; exact (MvPolynomial.totalDegree_add p ps.sum).trans
        (max_le (hps p List.mem_cons_self) (ih fun q hq => hps q (List.mem_cons_of_mem p hq)))

/-- Total degree of a list product is at most the sum of total degrees of factors. -/
theorem list_prod_totalDegree_le {σ R : Type} [CommSemiring R] :
    ∀ (ps : List (MvPolynomial σ R)), ps.prod.totalDegree ≤ (ps.map MvPolynomial.totalDegree).sum
  | [] => by simp
  | p :: ps => by
      simp only [List.prod_cons, List.map_cons, List.sum_cons]; exact (MvPolynomial.totalDegree_mul p ps.prod).trans
        (Nat.add_le_add_left (list_prod_totalDegree_le ps) _)

/-- A list sum of degree-`d` homogeneous polynomials is homogeneous of degree `d`. -/
theorem list_sum_isHomogeneous {σ R : Type} [CommSemiring R] (ps : List (MvPolynomial σ R))
    {d : ℕ} (hps : ∀ p ∈ ps, MvPolynomial.IsHomogeneous p d) :
    MvPolynomial.IsHomogeneous ps.sum d := by
  induction ps with
  | nil => simp [MvPolynomial.isHomogeneous_zero]
  | cons p ps ih =>
      simp only [List.sum_cons]; exact MvPolynomial.IsHomogeneous.add (hps p List.mem_cons_self)
        (ih fun q hq => hps q (List.mem_cons_of_mem p hq))

/-- A list product of homogeneous polynomials is homogeneous of the sum of their degrees. -/
theorem list_prod_isHomogeneous {σ R : Type} [CommSemiring R] :
    ∀ (ps : List (MvPolynomial σ R)) (ds : List ℕ) (hlen : ps.length = ds.length),
      (∀ k (hk : k < ps.length), MvPolynomial.IsHomogeneous (ps[k]'hk) (ds[k]'(by omega))) →
      MvPolynomial.IsHomogeneous ps.prod ds.sum
  | [], [], _, _ => by simp [MvPolynomial.isHomogeneous_one]
  | p :: ps, d :: ds, hlen, hhom => by
      simp only [List.prod_cons, List.sum_cons]; refine MvPolynomial.IsHomogeneous.mul (hhom 0 (by simp)) ?_
      refine list_prod_isHomogeneous ps ds (by simpa using hlen) fun k hk => ?_
      exact hhom (k + 1) (Nat.succ_lt_succ hk)

/-- Unfold `UCircNode.evalStep` at a `.sum` gate. -/
theorem uCircEvalStep_sum {R S : Type} [NonAssocSemiring R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (x : Fin n → S) (vals : List S) (nd : UCircNode R n) (hk : nd.kind = .sum) :
    nd.evalStep φ x vals = (nd.edges.map fun p => φ p.2 * vals.getD p.1 0).sum := by
  simp [UCircNode.evalStep, hk]

/-- Unfold `UCircNode.evalStep` at a `.prod` gate. -/
theorem uCircEvalStep_prod {R S : Type} [NonAssocSemiring R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (x : Fin n → S) (vals : List S) (nd : UCircNode R n) (hk : nd.kind = .prod) :
    nd.evalStep φ x vals = (nd.edges.map fun p => φ p.2 * vals.getD p.1 0).prod := by
  simp [UCircNode.evalStep, hk]

/-- Unfold `UGraphNode.syntacticDegStep` at a `.sum` gate. -/
theorem uGraphSyntacticDegStep_sum {n : ℕ} (sd : List ℕ) (nd : UGraphNode n)
    (hk : nd.kind = .sum) :
    nd.syntacticDegStep sd = nd.children.foldl (fun acc u => max acc (sd.getD u 0)) 0 := by
  simp [UGraphNode.syntacticDegStep, hk]

/-- Unfold `UGraphNode.syntacticDegStep` at a `.prod` gate. -/
theorem uGraphSyntacticDegStep_prod {n : ℕ} (sd : List ℕ) (nd : UGraphNode n)
    (hk : nd.kind = .prod) :
    nd.syntacticDegStep sd = (nd.children.map fun u => sd.getD u 0).sum := by
  simp [UGraphNode.syntacticDegStep, hk]

private theorem totalDegree_C_mul_le' {σ R : Type} [CommSemiring R] (c : R) (p : MvPolynomial σ R) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem list_foldl_max_eq (xs : List ℕ) (f : ℕ → ℕ) (c : ℕ) (hf : ∀ x ∈ xs, f x = c)
    (hne : xs ≠ []) : xs.foldl (fun a u => max a (f u)) 0 = c := by
  have hgen : ∀ (ys : List ℕ) (acc : ℕ), ys ≠ [] → (∀ x ∈ ys, f x = c) →
      ys.foldl (fun a u => max a (f u)) acc = max acc c := by
    intro ys; induction ys with
    | nil => intro _ h; exact absurd rfl h
    | cons y ys ih =>
        intro acc _ hy; rw [List.foldl_cons, hy y List.mem_cons_self]; cases ys with
        | nil => simp
        | cons y' ys' =>
            rw [ih (max acc c) (by simp) fun x hx => hy x (List.mem_cons_of_mem y hx), max_assoc, max_self]
  simpa using hgen xs 0 hne hf

private theorem list_foldl_max_le (f : ℕ → ℕ) :
    ∀ (us : List ℕ) (acc u : ℕ), u ∈ us → f u ≤ us.foldl (fun a x => max a (f x)) acc := by
  have hacc : ∀ (xs : List ℕ) (b : ℕ), b ≤ xs.foldl (fun a x => max a (f x)) b := by
    intro xs; induction xs with
    | nil => intro b; exact le_rfl
    | cons y ys ih => intro b; exact (le_max_left _ _).trans (ih _)
  intro us; induction us with
  | nil => intro _ _ h; simp at h
  | cons a us ih =>
      intro acc u hu; rcases List.mem_cons.mp hu with rfl | hu
      · exact (le_max_right _ _).trans (hacc us _)
      · exact ih _ u hu

/-- Every internal wire `v` of a well-formed circuit `C` computes a polynomial of total degree
at most its syntactic degree `C.toGraph.syntacticDeg v`. -/
theorem UArithCircuit.toMvPolyWire_totalDegree_le {R : Type} [CommRing R] {n m : ℕ}
    (C : UArithCircuit R n m) (hWF : C.WellFormed = true) :
    ∀ v : ℕ, v < C.nodes.length → (C.toMvPolyWire v).totalDegree ≤ C.toGraph.syntacticDeg v := by
  intro v; induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv; have hGWF := hWF; simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, Bool.and_eq_true] at hGWF
      have hvG : v < C.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hv
      have hloc := uGraphNodesValidFrom_take_elem C.toGraph.nodes 0 v hGWF.1 hvG
      simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
      have hch : ∀ p ∈ (C.nodes[v]'hv).edges, p.1 < v := fun p hp =>
        hloc.2 p.1 (by rw [(uGraphNodes_getElem_toGraph C hv).2]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [uCircEvalWires_step_prefix C v hv, uGraphSyntacticDeg_step_prefix C.toGraph v hvG]
      have hgk := (uGraphNodes_getElem_toGraph C hv).1; cases hk : (C.nodes[v]'hv).kind with
      | constOne => rw [hk] at hgk; simp [UCircNode.evalStep, UGraphNode.syntacticDegStep, hk, hgk]
      | var i =>
          rw [hk] at hgk; by_cases hnt : Nontrivial R
          · simp [UCircNode.evalStep, UGraphNode.syntacticDegStep, hk, hgk, MvPolynomial.totalDegree_X]
          · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
            simp [UCircNode.evalStep, UGraphNode.syntacticDegStep, hk, hgk,
              Subsingleton.elim (MvPolynomial.X i : MvPolynomial (Fin n) R) 0]
      | sum =>
          rw [hk] at hgk; rw [uCircEvalStep_sum _ _ _ _ hk, uGraphSyntacticDegStep_sum _ _ hgk]
          refine list_sum_totalDegree_le _ fun p hp => ?_; rcases List.mem_map.mp hp with ⟨⟨u, w⟩, he, rfl⟩
          have hu := hch _ he; rw [uCircEvalWires_take C hv hu]; refine (totalDegree_C_mul_le' _ _).trans ?_
          have hmem : u ∈ (C.toGraph.nodes[v]'hvG).children :=
            (uGraphNodes_getElem_toGraph C hv).2 ▸ List.mem_map.mpr ⟨(u, w), he, rfl⟩
          have hfu := list_foldl_max_le (fun x => ((C.toGraph.nodes.take v).foldl
            (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []).getD x 0) _ 0 u hmem
          rw [uGraphSyntacticDeg_take C.toGraph hvG hu] at hfu; exact (ih u hu (hu.trans hv)).trans hfu
      | prod =>
          rw [hk] at hgk; rw [uCircEvalStep_prod _ _ _ _ hk, uGraphSyntacticDegStep_prod _ _ hgk]
          refine (list_prod_totalDegree_le _).trans ?_; rw [List.map_map]
          have hsum_le : ∀ es : List (ℕ × R), (∀ p ∈ es, p.1 < v) →
              (es.map (MvPolynomial.totalDegree ∘ fun x => MvPolynomial.C x.2 * ((C.nodes.take v).foldl
                (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD x.1 0)).sum ≤
              ((es.map Prod.fst).map fun u => ((C.toGraph.nodes.take v).foldl
                (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []).getD u 0).sum := fun es hes => by
            induction es with
            | nil => simp
            | cons e es ihe =>
                have hev := hes e List.mem_cons_self; simp only [List.map_cons, List.sum_cons, Function.comp_def]
                refine Nat.add_le_add ?_ (ihe fun p hp => hes p (List.mem_cons_of_mem e hp))
                rw [uCircEvalWires_take C hv hev, uGraphSyntacticDeg_take C.toGraph hvG hev]
                exact (totalDegree_C_mul_le' _ _).trans (ih e.1 hev (hev.trans hv))
          simpa [(uGraphNodes_getElem_toGraph C hv).2] using hsum_le _ hch

/-- Every internal wire `v` of a well-formed homogeneous circuit `C` computes a homogeneous
polynomial of degree equal to `C.toGraph.syntacticDeg v`. -/
theorem UArithCircuit.toMvPolyWire_isHomogeneous {R : Type} [CommRing R] {n m : ℕ}
    (C : UArithCircuit R n m) (hWF : C.WellFormed = true) (hhom : C.toGraph.IsHomogeneous) :
    ∀ v : ℕ, v < C.nodes.length → MvPolynomial.IsHomogeneous (C.toMvPolyWire v) (C.toGraph.syntacticDeg v) := by
  intro v; induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv; have hGWF := hWF; simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, Bool.and_eq_true] at hGWF
      have hvG : v < C.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hv
      have hloc := uGraphNodesValidFrom_take_elem C.toGraph.nodes 0 v hGWF.1 hvG
      simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
      have hch : ∀ p ∈ (C.nodes[v]'hv).edges, p.1 < v := fun p hp =>
        hloc.2 p.1 (by rw [(uGraphNodes_getElem_toGraph C hv).2]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [uCircEvalWires_step_prefix C v hv, uGraphSyntacticDeg_step_prefix C.toGraph v hvG]
      have hgk := (uGraphNodes_getElem_toGraph C hv).1; cases hk : (C.nodes[v]'hv).kind with
      | constOne => rw [hk] at hgk; simp [UCircNode.evalStep, UGraphNode.syntacticDegStep, hk,
          hgk, MvPolynomial.isHomogeneous_one]
      | var i => rw [hk] at hgk; simp [UCircNode.evalStep, UGraphNode.syntacticDegStep, hk,
          hgk, MvPolynomial.isHomogeneous_X]
      | sum =>
          rw [hk] at hgk; rw [uCircEvalStep_sum _ _ _ _ hk, uGraphSyntacticDegStep_sum _ _ hgk]
          obtain ⟨d0, hd0⟩ := hhom (C.toGraph.nodes[v]'hvG) (List.getElem_mem hvG) hgk
          cases hch_eq : (C.toGraph.nodes[v]'hvG).children with
          | nil => simp [List.map_eq_nil_iff.mp ((uGraphNodes_getElem_toGraph C hv).2.symm.trans hch_eq),
            MvPolynomial.isHomogeneous_zero]
          | cons u0 us0 =>
              have hd_all : ∀ u ∈ u0 :: us0, ((C.toGraph.nodes.take v).foldl
                  (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []).getD u 0 = d0 := fun u hu => by
                have hu' : u ∈ (C.toGraph.nodes[v]'hvG).children := hch_eq ▸ hu
                rw [uGraphSyntacticDeg_take C.toGraph hvG (hloc.2 u hu')]; exact hd0 u hu'
              rw [list_foldl_max_eq (u0 :: us0) _ d0 hd_all (by simp)]
              refine list_sum_isHomogeneous _ fun p hp => ?_; rcases List.mem_map.mp hp with ⟨⟨u, w⟩, he, rfl⟩
              have hu := hch _ he
              have hu_mem : u ∈ (C.toGraph.nodes[v]'hvG).children :=
                (uGraphNodes_getElem_toGraph C hv).2 ▸ List.mem_map.mpr ⟨(u, w), he, rfl⟩
              rw [uCircEvalWires_take C hv hu, ← hd0 u hu_mem]
              simpa using MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_C _ w) (ih u hu (hu.trans hv))
      | prod =>
          rw [hk] at hgk; rw [uCircEvalStep_prod _ _ _ _ hk, uGraphSyntacticDegStep_prod _ _ hgk]
          refine list_prod_isHomogeneous _ _ (by simp [(uGraphNodes_getElem_toGraph C hv).2]) fun k hk_lt => ?_
          simp only [List.length_map] at hk_lt; have he_u := hch _ (List.getElem_mem hk_lt)
          have hchild_k : (C.toGraph.nodes[v]'hvG).children[k]'(by
              rw [(uGraphNodes_getElem_toGraph C hv).2, List.length_map]; exact hk_lt) =
              ((C.nodes[v]'hv).edges[k]'hk_lt).1 := by simp [(uGraphNodes_getElem_toGraph C hv).2]
          simp only [List.getElem_map, hchild_k]
          rw [uCircEvalWires_take C hv he_u, uGraphSyntacticDeg_take C.toGraph hvG he_u]
          simpa using MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_C _ _) (ih _ he_u (he_u.trans hv))

/-- Instantiate a circuit-graph `G` by assigning variable labels `y` (from `G.sumEdgeOffset`)
to incoming edges of `.sum` gates and constant `1` to all other edges (used by `Γ_G` and `Γ_L`). -/
def UArithGraph.assignSumEdges {R : Type} [One R] {n m : ℕ} (G : UArithGraph n m)
    (y : ℕ → R) : UArithCircuit R n m where
  nodes := G.nodes.mapIdx fun v nd =>
    { kind := nd.kind
      edges := match nd.kind with
        | .sum => nd.children.mapIdx fun j u => (u, y (G.sumEdgeOffset v + j))
        | _ => nd.children.map fun u => (u, (1 : R)) }
  outputs := G.outputs

private theorem list_map_fst_mapIdx {α β : Type} (xs : List α) (f : ℕ → α → α × β)
    (hf : ∀ j u, (f j u).1 = u) :
    (xs.mapIdx f).map Prod.fst = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2; simp only [List.getElem_map, List.getElem_mapIdx, hf]

/-- `G.assignSumEdges y` has underlying graph identically equal to `G`. -/
theorem UArithGraph.assignSumEdges_toGraph {R : Type} [One R] {n m : ℕ}
    (G : UArithGraph n m) (y : ℕ → R) :
    (G.assignSumEdges y).toGraph = G := by
  rcases G with ⟨nodes, outputs⟩; simp only [UArithCircuit.toGraph, UArithGraph.assignSumEdges]
  congr 1; apply List.ext_getElem
  · simp
  · intro i hi1 hi2; simp only [List.getElem_map, List.getElem_mapIdx]
    cases nodes[i] with
    | mk kind children =>
        cases kind
        · simp [Function.comp_def]
        · simp [Function.comp_def]
        · simpa using congrArg (fun xs => (⟨.sum, xs⟩ : UGraphNode n))
            (list_map_fst_mapIdx children
              (fun j u => (u, y (({ nodes := nodes, outputs := outputs } : UArithGraph n m).sumEdgeOffset i + j)))
              fun _ _ => rfl)
        · simp [Function.comp_def]

private def linGateToUNodeShifted {R : Type} [Ring R] {n : ℕ} :
    LinArithGate R n → UCircNode R n
  | .const c => ⟨.sum, [(0, c)]⟩
  | .var i => ⟨.var i, []⟩
  | .add u v => ⟨.sum, [(u + 1, 1), (v + 1, 1)]⟩
  | .sub u v => ⟨.sum, [(u + 1, 1), (v + 1, -1)]⟩
  | .smul c u => ⟨.sum, [(u + 1, c)]⟩
  | .mul u v => ⟨.prod, [(u + 1, 1), (v + 1, 1)]⟩

/-- Embed any binary straight-line `MultiOutLinArithDAG R n m` into `UArithCircuit R n m`. -/
def UArithCircuit.ofLinArithDAG {R : Type} [Ring R] {n m : ℕ}
    (D : MultiOutLinArithDAG R n m) : UArithCircuit R n m where
  nodes := (⟨.constOne, []⟩ : UCircNode R n) :: D.gates.map linGateToUNodeShifted
  outputs := fun j => D.outputs j + 1

/-- `UArithCircuit.ofLinArithDAG D` preserves well-formedness, has `maxProdFanin ≤ 2`,
`size ≤ 2 * D.size`, and computes the exact same polynomial map `D.toMvPolyVec`. -/
theorem UArithCircuit.ofLinArithDAG_spec {R : Type} [CommRing R] {n m : ℕ}
    (D : MultiOutLinArithDAG R n m) (hWF : D.WellFormed = true) :
    (UArithCircuit.ofLinArithDAG D).WellFormed = true ∧
    (UArithCircuit.ofLinArithDAG D).maxProdFanin ≤ 2 ∧
    (UArithCircuit.ofLinArithDAG D).size ≤ 2 * D.size ∧
    ∀ j, (UArithCircuit.ofLinArithDAG D).toMvPolyVec j = D.toMvPolyVec j := by
  have hWF' := hWF
  simp only [MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF'
  have hval : ∀ (k : ℕ) (gs : List (LinArithGate R n)), linGatesValidFrom k gs = true → uGraphNodesValidFrom (k + 1)
        (gs.map fun g => ⟨(linGateToUNodeShifted g).kind, (linGateToUNodeShifted g).edges.map Prod.fst⟩) = true := by
    intro k gs hgs; induction gs generalizing k with
    | nil => rfl
    | cons g gs ih =>
        simp only [linGatesValidFrom, Bool.and_eq_true] at hgs
        have hloc : (⟨(linGateToUNodeShifted g).kind,
            (linGateToUNodeShifted g).edges.map Prod.fst⟩ : UGraphNode n).valid (k + 1) = true := by
          cases g <;> simp [linGateToUNodeShifted, UGraphNode.valid, LinArithGate.valid] at hgs ⊢ <;> omega
        exact Bool.and_eq_true_iff.mpr ⟨hloc, ih (k + 1) hgs.2⟩
  have hmax : ∀ (gs : List (UGraphNode n)) (acc : ℕ), acc ≤ 2 → (∀ nd ∈ gs, nd.kind = .prod → nd.children.length ≤ 2) →
      gs.foldl (fun a nd => if nd.kind = .prod then max a nd.children.length else a) acc ≤ 2 := by
    intro gs acc ha hgs; induction gs generalizing acc with
    | nil => exact ha
    | cons nd gs ih =>
        dsimp only [List.foldl_cons]; split_ifs with hpk
        · exact ih _ (max_le ha (hgs nd List.mem_cons_self hpk)) fun x hx => hgs x (List.mem_cons_of_mem nd hx)
        · exact ih _ ha fun x hx => hgs x (List.mem_cons_of_mem nd hx)
  have hsize : ∀ gs : List (LinArithGate R n),
      (gs.map fun g => ((linGateToUNodeShifted g).edges.map Prod.fst).length).sum ≤ 2 * gs.length := by
    intro gs; induction gs with
    | nil => simp
    | cons g gs ih =>
        have hg : ((linGateToUNodeShifted g).edges.map Prod.fst).length ≤ 2 := by
          cases g <;> simp [linGateToUNodeShifted]
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have heval : ∀ (gs : List (LinArithGate R n)) (acc : List (MvPolynomial (Fin n) R)),
      (gs.map linGateToUNodeShifted).foldl
          (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) (1 :: acc) =
        1 :: gs.foldl (fun vals g => vals ++ [g.evalStep MvPolynomial.C MvPolynomial.X vals]) acc := by
    intro gs; induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc; have hstep : (linGateToUNodeShifted g).evalStep MvPolynomial.C MvPolynomial.X (1 :: acc) =
            g.evalStep MvPolynomial.C MvPolynomial.X acc := by
          cases g <;> simp [linGateToUNodeShifted, UCircNode.evalStep, LinArithGate.evalStep, sub_eq_add_neg]
        simp only [List.map_cons, List.foldl_cons, hstep]
        simpa [List.cons_append] using ih (acc ++ [g.evalStep MvPolynomial.C MvPolynomial.X acc])
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, decide_eq_true_eq, true_implies]
    exact ⟨by simp [UArithCircuit.ofLinArithDAG, UArithCircuit.toGraph, uGraphNodesValidFrom,
        UGraphNode.valid, List.map_map, Function.comp_def, hval 0 D.gates hWF'.1],
      fun j => by simp [UArithCircuit.ofLinArithDAG, UArithCircuit.toGraph, hWF'.2 j]⟩
  · simp only [UArithCircuit.maxProdFanin, UArithGraph.maxProdFanin, UArithCircuit.ofLinArithDAG,
      UArithCircuit.toGraph, List.map_cons, List.foldl_cons]
    refine hmax _ 0 (by omega) fun nd hnd hpk => ?_
    rcases List.mem_map.mp hnd with ⟨_, hnd', rfl⟩; rcases List.mem_map.mp hnd' with ⟨g, _, rfl⟩
    cases g <;> simp [linGateToUNodeShifted] at hpk ⊢
  · simpa [UArithCircuit.size, UArithGraph.size, UArithCircuit.ofLinArithDAG,
      UArithCircuit.toGraph, MultiOutLinArithDAG.size, Function.comp_def] using hsize D.gates
  · have hwf_eval := heval D.gates []
    simp only [UArithCircuit.toMvPolyVec, UArithCircuit.evalRingVec, UArithCircuit.evalWires,
      MultiOutLinArithDAG.toMvPolyVec, MultiOutLinArithDAG.evalRingVec, evalLinWires,
      UArithCircuit.ofLinArithDAG, List.foldl_cons]
    have hinit : (⟨.constOne, []⟩ : UCircNode R n).evalStep MvPolynomial.C MvPolynomial.X [] = 1 := rfl
    simp only [List.nil_append, hinit]; rw [hwf_eval]; simp

end UnboundedCircuits

/-! ## Section 3: Raz Section 2 Normal Forms -/

section RazNormalForms

/-! ### Part 3A: Normal-Homogeneous-Form (Definition 2.2 & Proposition 2.3) -/

/-- Out-degree of node `v` including both internal edge targets and circuit outputs. -/
def UArithGraph.sumOutCount {n m : ℕ} (G : UArithGraph n m) (v : ℕ) : ℕ :=
  (G.nodes.map fun nd => nd.children.count v).sum + ((List.finRange m).filter fun j => G.outputs j = v).length

/-- `G` is in **Normal-Homogeneous-Form** of degree `r` (Definition 2.2 of Raz 2010):
well-formed, `1 ≤ r`, homogeneous of degree `r`, variable-only leaves, alternating `.prod` (fanin 2)
and `.sum` (out-degree `≤ 1`) layers, and all outputs `.sum`. -/
def InNormalHomogForm {n m : ℕ} (G : UArithGraph n m) (r : ℕ) : Prop :=
  G.WellFormed = true ∧ 1 ≤ r ∧ G.IsHomogOfDeg r ∧
  (∀ nd ∈ G.nodes, nd.kind ≠ .constOne) ∧
  (∀ nd ∈ G.nodes, nd.kind = .prod → nd.children.length = 2 ∧
    ∀ u ∈ nd.children, ∃ ndu, G.nodes[u]? = some ndu ∧ ndu.kind = .sum) ∧
  (∀ nd ∈ G.nodes, nd.kind = .sum → ∀ u ∈ nd.children, ∃ ndu, G.nodes[u]? = some ndu ∧
      (ndu.kind = .prod ∨ ∃ i, ndu.kind = .var i)) ∧
  (∀ j : Fin m, ∃ nd, G.nodes[G.outputs j]? = some nd ∧ nd.kind = .sum) ∧
  (∀ v < G.nodes.length, ∀ nd, G.nodes[v]? = some nd → nd.kind = .sum → G.sumOutCount v ≤ 1)

private structure NHRep (R : Type) (n : ℕ) where
  constVal : R
  linVec : Fin n → R
  prods : ℕ → List (ℕ × R)

/-- Count of incoming internal edges targeting node `v` across `ns`. -/
def internalCount {R : Type} {n : ℕ} (ns : List (UCircNode R n)) (v : ℕ) : ℕ :=
  (ns.map fun nd => (nd.edges.map Prod.fst).count v).sum

/-- Additivity of `internalCount` under list concatenation. -/
theorem internalCount_append {R : Type} {n : ℕ} (ns₁ ns₂ : List (UCircNode R n)) (v : ℕ) :
    internalCount (ns₁ ++ ns₂) v = internalCount ns₁ v + internalCount ns₂ v := by
  simp [internalCount]

/-- Topological polynomial evaluation table `uEvalList ns` in `MvPolynomial (Fin n) R`. -/
noncomputable def uEvalList {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) : List (MvPolynomial (Fin n) R) :=
  ns.foldl (fun vals (nd : UCircNode R n) => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []

/-- Length of `uEvalList ns` matches `ns.length`. -/
theorem uEvalList_len {R : Type} [CommRing R] {n : ℕ} (ns : List (UCircNode R n)) :
    (uEvalList ns).length = ns.length := by
  simpa [uEvalList] using uGraphFoldl_len (UCircNode.evalStep MvPolynomial.C MvPolynomial.X) ns []

/-- Append rule for `uEvalList`. -/
theorem uEvalList_snoc {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) (nd : UCircNode R n) :
    uEvalList (ns ++ [nd]) = uEvalList ns ++ [nd.evalStep MvPolynomial.C MvPolynomial.X (uEvalList ns)] := by
  simp [uEvalList, List.foldl_append]

/-- Evaluation at the newly appended node `ns.length`. -/
theorem uEvalList_snoc_self {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) (nd : UCircNode R n) :
    (uEvalList (ns ++ [nd])).getD ns.length 0 = nd.evalStep MvPolynomial.C MvPolynomial.X (uEvalList ns) := by
  rw [uEvalList_snoc, ← uEvalList_len ns, List.getD_eq_getElem?_getD,
    List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Wire values in `uEvalList` are invariant under trailing appends. -/
theorem uCircEvalWires_append_eq {R : Type} [CommRing R] {n : ℕ}
    (ns₁ ns₂ : List (UCircNode R n)) {v : ℕ} (hv : v < ns₁.length) :
    (uEvalList (ns₁ ++ ns₂)).getD v 0 = (uEvalList ns₁).getD v 0 := by
  unfold uEvalList; rw [List.foldl_append]; obtain ⟨ext, hext⟩ := uGraphFoldl_prefix
    (UCircNode.evalStep (R := R) (S := MvPolynomial (Fin n) R) MvPolynomial.C MvPolynomial.X) ns₂
    (ns₁.foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) [])
  rw [hext, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [uGraphFoldl_len]; simpa using hv)]

private theorem uGraphSyntacticDeg_append_eq {n : ℕ} (ns₁ ns₂ : List (UGraphNode n)) {v : ℕ}
    (hv : v < ns₁.length) :
    ((ns₁ ++ ns₂).foldl (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []).getD v 0 =
      (ns₁.foldl (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []).getD v 0 :=
  uGraphFoldl_take_nil UGraphNode.syntacticDegStep 0 ns₁ ns₂ v hv

/-- Concatenation law for `uGraphNodesValidFrom`. -/
theorem uGraphNodesValidFrom_append {n : ℕ} :
    ∀ (k : ℕ) (xs ys : List (UGraphNode n)), uGraphNodesValidFrom k (xs ++ ys) =
        (uGraphNodesValidFrom k xs && uGraphNodesValidFrom (k + xs.length) ys)
  | k, [], ys => by simp [uGraphNodesValidFrom]
  | k, x :: xs, ys => by
      simp only [List.cons_append, uGraphNodesValidFrom, uGraphNodesValidFrom_append (k + 1) xs ys,
        List.length_cons, Bool.and_assoc, Nat.add_assoc, Nat.add_comm 1 xs.length]

/-- Degree-`k` homogeneous part of a product decomposes as the Cauchy convolution. -/
theorem nh_homogeneousComponent_mul {σ R : Type} [CommSemiring R]
    (p q : MvPolynomial σ R) (k : ℕ) :
    MvPolynomial.homogeneousComponent k (p * q) = ∑ a ∈ Finset.range (k + 1),
        MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent (k - a) q := by
  classical
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]; by_cases hd : d.degree = k
  · simp only [hd, ↓reduceIte]; rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum_deg : x.1.degree + x.2.degree = k := (by have := Finset.mem_antidiagonal.mp hx; rw [← map_add, this, hd])
    rw [Finset.sum_eq_single x.1.degree]
    · have hx2 : x.2.degree = k - x.1.degree := (by omega); simp [hx2]
    · intro a _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun x hx => ?_
    have hsum_deg : x.1.degree + x.2.degree = d.degree := by
      have := Finset.mem_antidiagonal.mp hx; rw [← map_add, this]
    have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases h1 : x.1.degree = a <;> by_cases h2 : x.2.degree = k - a
    · exfalso; apply hd; omega
    · simp [h1, h2]
    · simp [h1]
    · simp [h1]

private structure NHInvariant {R : Type} [CommRing R] (n r : ℕ)
    (ns : List (UCircNode R n)) (degs : List ℕ) (dummies : ℕ → ℕ) : Prop where
  nodes_valid : uGraphNodesValidFrom 0 (ns.map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩) = true
  degs_eq : degs = (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n)).foldl
    (fun sd x => sd ++ [x.syntacticDegStep sd]) []
  no_constOne : ∀ nd ∈ ns, nd.kind ≠ .constOne
  prod_spec : ∀ nd ∈ ns, nd.kind = .prod → nd.edges.length = 2 ∧
    ∀ p ∈ nd.edges, ∃ ndu, ns[p.1]? = some ndu ∧ ndu.kind = .sum
  sum_spec : ∀ nd ∈ ns, nd.kind = .sum → (∀ p ∈ nd.edges, ∃ ndu, ns[p.1]? = some ndu ∧
      (ndu.kind = .prod ∨ ∃ i, ndu.kind = .var i)) ∧
    ∃ d, (1 ≤ d ∧ nd.edges ≠ [] ∧ ∀ p ∈ nd.edges, degs.getD p.1 0 = d)
  sum_out_le : ∀ v < ns.length, ∀ nd, ns[v]? = some nd → nd.kind = .sum → internalCount ns v ≤ 1
  vars_init : ∀ i : Fin n, i.val < ns.length ∧ ns[i.val]? = some ⟨.var i, []⟩
  dummies_ok : ∀ d, 2 ≤ d → d ≤ r → dummies d < ns.length ∧ ∃ nd, ns[dummies d]? = some nd ∧
      nd.kind = .prod ∧ degs.getD (dummies d) 0 = d

private def nhNodeForDeg {R : Type} [Zero R] {n : ℕ} (_hn : 1 ≤ n) (dummies : ℕ → ℕ)
    (rep : NHRep R n) (k : ℕ) : UCircNode R n :=
  if k ≤ 1 then
    ⟨.sum, (List.finRange n).map fun i => (i.val, rep.linVec i)⟩
  else
    let es := rep.prods k
    ⟨.sum, if es.isEmpty then [(dummies k, 0)] else es⟩

private def nhEmitTriad {R : Type} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n)
    (st : List (UCircNode R n) × (ℕ → ℕ)) (repA repB : NHRep R n) (a b : ℕ) :
    List (UCircNode R n) × ℕ :=
  let s1 := st.1.length
  let n1 := nhNodeForDeg hn st.2 repA a
  let n2 := nhNodeForDeg hn st.2 repB b
  let np : UCircNode R n := ⟨.prod, [(s1, 1), (s1 + 1, 1)]⟩
  (st.1 ++ [n1, n2, np], s1 + 2)

private def nhAddRep {R : Type} [CommRing R] {n : ℕ} (A B : NHRep R n) : NHRep R n where
  constVal := A.constVal + B.constVal
  linVec := fun i => A.linVec i + B.linVec i
  prods := fun k => A.prods k ++ B.prods k

private def nhSmulRep {R : Type} [CommRing R] {n : ℕ} (α : R) (A : NHRep R n) : NHRep R n where
  constVal := α * A.constVal
  linVec := fun i => α * A.linVec i
  prods := fun k => (A.prods k).map fun p => (p.1, α * p.2)

private def nhZeroRep {R : Type} [Zero R] {n : ℕ} : NHRep R n where
  constVal := 0
  linVec := fun _ => 0
  prods := fun _ => []

private def nhOneRep {R : Type} [Zero R] [One R] {n : ℕ} : NHRep R n where
  constVal := 1
  linVec := fun _ => 0
  prods := fun _ => []

private def nhMulInner {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (repA repB : NHRep R n) (k : ℕ) :
    ℕ → List (UCircNode R n) × (ℕ → ℕ) × List (ℕ × R) →
    List (UCircNode R n) × (ℕ → ℕ) × List (ℕ × R)
  | 0, st => st
  | rem + 1, st =>
      let a := k - (rem + 1)
      let b := k - a
      if 1 ≤ a ∧ 1 ≤ b then
        let res := nhEmitTriad hn (st.1, st.2.1) repA repB a b
        nhMulInner hn repA repB k rem (res.1, st.2.1, (res.2, 1) :: st.2.2)
      else
        nhMulInner hn repA repB k rem st

private def nhMulOuter {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (repA repB : NHRep R n) :
    ℕ → List (UCircNode R n) × (ℕ → ℕ) × (ℕ → List (ℕ × R)) →
    List (UCircNode R n) × (ℕ → ℕ) × (ℕ → List (ℕ × R))
  | 0, st => st
  | k + 1, st =>
      let st1 := nhMulOuter hn repA repB k st
      if 2 ≤ k + 1 then
        let st2 := nhMulInner hn repA repB (k + 1) k (st1.1, st1.2.1, [])
        let cur := (repB.prods (k + 1)).map (fun p => (p.1, repA.constVal * p.2)) ++
          (repA.prods (k + 1)).map (fun p => (p.1, repB.constVal * p.2)) ++ st2.2.2
        (st2.1, st2.2.1, fun m => if m = k + 1 then cur else st1.2.2 m)
      else st1

private def nhMulTwo {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (repA repB : NHRep R n) (ns : List (UCircNode R n)) (dummies : ℕ → ℕ) :
    List (UCircNode R n) × NHRep R n :=
  let res := nhMulOuter hn repA repB r (ns, dummies, fun _ => [])
  (res.1,
    { constVal := repA.constVal * repB.constVal
      linVec := fun i => repA.constVal * repB.linVec i + repB.constVal * repA.linVec i
      prods := res.2.2 })

private def nhInitDummies {R : Type} [Zero R] [One R] {n : ℕ} :
    ℕ → List (UCircNode R n) × (ℕ → ℕ) → List (UCircNode R n) × (ℕ → ℕ)
  | 0, st => st
  | 1, st => st
  | d + 2, st =>
      let st1 := nhInitDummies (d + 1) st
      let s1 := st1.1.length
      let n1 : UCircNode R n := ⟨.sum, [(0, 0)]⟩
      let n2 : UCircNode R n := ⟨.sum, [(if d = 0 then 0 else st1.2 (d + 1), 0)]⟩
      let np : UCircNode R n := ⟨.prod, [(s1, 1), (s1 + 1, 1)]⟩
      (st1.1 ++ [n1, n2, np], fun m => if m = d + 2 then s1 + 2 else st1.2 m)

private def nhDegs {R : Type} {n : ℕ} (ns : List (UCircNode R n)) : List ℕ :=
  (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n)).foldl
    (fun sd x => sd ++ [x.syntacticDegStep sd]) []

private def NHRepOk {R : Type} {n : ℕ} (r : ℕ) (ns : List (UCircNode R n))
    (degs : List ℕ) (rep : NHRep R n) : Prop :=
  ∀ k, 2 ≤ k → k ≤ r → ∀ p ∈ rep.prods k,
    p.1 < ns.length ∧ ∃ nd, ns[p.1]? = some nd ∧ nd.kind = .prod ∧ degs.getD p.1 0 = k

private noncomputable def nhRepComp {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) (rep : NHRep R n) : ℕ → MvPolynomial (Fin n) R
  | 0 => MvPolynomial.C rep.constVal
  | 1 => ∑ i : Fin n, MvPolynomial.C (rep.linVec i) * MvPolynomial.X i
  | k + 2 => ((rep.prods (k + 2)).map fun p => MvPolynomial.C p.2 * (uEvalList ns).getD p.1 0).sum

/-- Index of `some x` in `xs` is strictly less than `xs.length`. -/
theorem list_lt_of_getElem?_some {α : Type} {xs : List α} {v : ℕ} {x : α}
    (h : xs[v]? = some x) : v < xs.length := by
  by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h

/-- List sum over `List.finRange n` equals `Finset.univ` sum over `Fin n`. -/
theorem list_sum_map_finRange {M : Type} [AddCommMonoid M] :
    ∀ (n : ℕ) (f : Fin n → M), ((List.finRange n).map f).sum = ∑ i : Fin n, f i
  | 0, _ => by simp
  | n + 1, f => by
      simp only [List.finRange_succ, List.map_cons, List.map_map, Function.comp_def, List.sum_cons, Fin.sum_univ_succ]
      exact congrArg (f 0 + ·) (list_sum_map_finRange n fun i => f i.succ)

private theorem nhInvariant_canon {R : Type} [CommRing R] {n r : ℕ}
    {ns : List (UCircNode R n)} {degs : List ℕ} {dummies : ℕ → ℕ}
    (hinv : NHInvariant n r ns degs dummies) :
    NHInvariant n r ns (nhDegs ns) dummies := by
  have h : degs = nhDegs ns := hinv.degs_eq; rwa [← h]

/-- In a locally valid node prefix starting at `k`, no internal edge targets index `v ≥ k + xs.length`. -/
theorem internalCount_eq_zero_of_valid {R : Type} {n : ℕ} :
    ∀ (k : ℕ) (xs : List (UCircNode R n)),
      uGraphNodesValidFrom k (xs.map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩) = true →
      ∀ v, k + xs.length ≤ v → internalCount xs v = 0
  | _, [], _, _, _ => rfl
  | k, x :: xs, hval, v, hv => by
      simp only [List.map_cons, uGraphNodesValidFrom, Bool.and_eq_true, UGraphNode.valid,
        List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at hval
      simp only [List.length_cons] at hv
      have hcnt : (x.edges.map Prod.fst).count v = 0 := by
        rw [List.count_eq_zero]; intro hmem; rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩; have hlt := hval.1.2 p hp
        omega
      have ih := internalCount_eq_zero_of_valid (k + 1) xs hval.2 v (by omega)
      simp only [internalCount, List.map_cons, List.sum_cons, hcnt, zero_add]; exact ih

private theorem nhSyntacticDeg_extend {n : ℕ} (xs ys : List (UGraphNode n)) {v : ℕ}
    (hv : v < xs.length) :
    ((xs ++ ys).foldl (fun sd x => sd ++ [x.syntacticDegStep sd]) []).getD v 0 =
      (xs.foldl (fun sd x => sd ++ [x.syntacticDegStep sd]) []).getD v 0 :=
  uGraphSyntacticDeg_append_eq xs ys hv

private theorem nhDegs_append_eq {R : Type} {n : ℕ} (ns ext : List (UCircNode R n)) {v : ℕ}
    (hv : v < ns.length) :
    (nhDegs (ns ++ ext)).getD v 0 = (nhDegs ns).getD v 0 := by
  unfold nhDegs; rw [List.map_append]; exact nhSyntacticDeg_extend _ _ (by simpa using hv)

private theorem nhRepOk_extend {R : Type} {n r : ℕ} {ns ext : List (UCircNode R n)}
    {degs degs' : List ℕ} {rep : NHRep R n}
    (hdegs : degs = nhDegs ns) (hdegs' : degs' = nhDegs (ns ++ ext))
    (hok : NHRepOk r ns degs rep) : NHRepOk r (ns ++ ext) degs' rep := by
  intro k hk2 hkr p hp; obtain ⟨hlt, nd, hnd, hkp, hdp⟩ := hok k hk2 hkr p hp
  refine ⟨by simp; omega, nd, by rwa [List.getElem?_append_left hlt], hkp, ?_⟩
  rw [hdegs', nhDegs_append_eq ns ext hlt, ← hdegs]; exact hdp

private theorem nhRepComp_extend {R : Type} [CommRing R] {n r : ℕ} {ns ext : List (UCircNode R n)}
    {degs : List ℕ} {rep : NHRep R n} (hok : NHRepOk r ns degs rep) :
    ∀ k ≤ r, nhRepComp (ns ++ ext) rep k = nhRepComp ns rep k
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hkr => by
      simp only [nhRepComp]; congr 1; refine List.map_congr_left fun p hp => ?_
      have hlt := (hok (k + 2) (by omega) hkr p hp).1; rw [uCircEvalWires_append_eq ns ext hlt]

private theorem nhInv_var_eval {R : Type} [CommRing R] {n r : ℕ} {ns : List (UCircNode R n)}
    {degs : List ℕ} {dummies : ℕ → ℕ} (hinv : NHInvariant n r ns degs dummies) (i : Fin n) :
    (uEvalList ns).getD i.val 0 = MvPolynomial.X i := by
  obtain ⟨hi_lt, hi_nd⟩ := hinv.vars_init i
  have hel : ns[i.val]'hi_lt = ⟨.var i, []⟩ := by
    rw [List.getElem?_eq_getElem hi_lt] at hi_nd; exact Option.some.inj hi_nd
  let vnd : UCircNode R n := ⟨.var i, []⟩
  have htake : (ns.take i.val ++ [vnd]) ++ ns.drop (i.val + 1) = ns := by
    change (ns.take i.val ++ [⟨.var i, []⟩]) ++ ns.drop (i.val + 1) = ns
    rw [← hel, ← List.take_succ_eq_append_getElem hi_lt, List.take_append_drop]
  have hlen : (ns.take i.val).length = i.val := List.length_take_of_le hi_lt.le
  have hlt1 : i.val < (ns.take i.val ++ [vnd]).length := by simp [hlen]
  rw [← htake, uCircEvalWires_append_eq _ _ hlt1]; have hsnoc := uEvalList_snoc_self (R := R) (ns.take i.val) vnd
  rw [hlen] at hsnoc; rw [hsnoc]; simp [vnd, UCircNode.evalStep]

private theorem nhDegs_snoc {R : Type} {n : ℕ} (ns : List (UCircNode R n)) (nd : UCircNode R n) :
    (nhDegs (ns ++ [nd])).getD ns.length 0 =
      UGraphNode.syntacticDegStep (nhDegs ns) ⟨nd.kind, nd.edges.map Prod.fst⟩ := by
  simpa [nhDegs, List.map_append] using
    uGraphFoldl_snoc_val_nil (UGraphNode.syntacticDegStep (n := n)) 0
      (ns.map fun x => ⟨x.kind, x.edges.map Prod.fst⟩) ⟨nd.kind, nd.edges.map Prod.fst⟩

private theorem nhInv_var_deg {R : Type} [CommRing R] {n r : ℕ} {ns : List (UCircNode R n)}
    {degs : List ℕ} {dummies : ℕ → ℕ} (hinv : NHInvariant n r ns degs dummies) (i : Fin n) :
    degs.getD i.val 0 = 1 := by
  obtain ⟨hi_lt, hi_nd⟩ := hinv.vars_init i
  have hel : ns[i.val]'hi_lt = ⟨.var i, []⟩ := by
    rw [List.getElem?_eq_getElem hi_lt] at hi_nd; exact Option.some.inj hi_nd
  let vnd : UCircNode R n := ⟨.var i, []⟩
  have htake : (ns.take i.val ++ [vnd]) ++ ns.drop (i.val + 1) = ns := by
    change (ns.take i.val ++ [⟨.var i, []⟩]) ++ ns.drop (i.val + 1) = ns
    rw [← hel, ← List.take_succ_eq_append_getElem hi_lt, List.take_append_drop]
  have hlen : (ns.take i.val).length = i.val := List.length_take_of_le hi_lt.le
  rw [hinv.degs_eq]; change (nhDegs ns).getD i.val 0 = 1
  rw [← htake, nhDegs_append_eq _ _ (by simp [hlen])]; nth_rw 2 [← hlen]
  rw [nhDegs_snoc]; simp [vnd, UGraphNode.syntacticDegStep]

private theorem nhZeroRep_ok {R : Type} [Zero R] {n r : ℕ} (ns : List (UCircNode R n))
    (degs : List ℕ) :
    NHRepOk r ns degs (nhZeroRep (R := R) (n := n)) :=
  fun _ _ _ _ hp => by simp [nhZeroRep] at hp

private theorem nhOneRep_ok {R : Type} [Zero R] [One R] {n r : ℕ} (ns : List (UCircNode R n))
    (degs : List ℕ) : NHRepOk r ns degs (nhOneRep (R := R) (n := n)) :=
  fun _ _ _ _ hp => by simp [nhOneRep] at hp

private theorem nhAddRep_ok {R : Type} [CommRing R] {n r : ℕ} {ns : List (UCircNode R n)}
    {degs : List ℕ} {A B : NHRep R n} (hA : NHRepOk r ns degs A) (hB : NHRepOk r ns degs B) :
    NHRepOk r ns degs (nhAddRep A B) := by
  intro k hk2 hkr p hp; rcases List.mem_append.mp hp with hpA | hpB
  · exact hA k hk2 hkr p hpA
  · exact hB k hk2 hkr p hpB

private theorem nhSmulRep_ok {R : Type} [CommRing R] {n r : ℕ} {ns : List (UCircNode R n)}
    {degs : List ℕ} (c : R) {A : NHRep R n} (hA : NHRepOk r ns degs A) :
    NHRepOk r ns degs (nhSmulRep c A) := by
  intro k hk2 hkr p hp; simp only [nhSmulRep, List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩; exact hA k hk2 hkr q hq

private theorem nhRepComp_zero {R : Type} [CommRing R] {n : ℕ} (ns : List (UCircNode R n)) :
    ∀ k, nhRepComp ns (nhZeroRep (R := R) (n := n)) k = 0
  | 0 => by simp [nhRepComp, nhZeroRep]
  | 1 => by simp [nhRepComp, nhZeroRep]
  | k + 2 => by simp [nhRepComp, nhZeroRep]

private theorem nhRepComp_one {R : Type} [CommRing R] {n : ℕ} (ns : List (UCircNode R n)) :
    ∀ k, nhRepComp ns (nhOneRep (R := R) (n := n)) k = if k = 0 then 1 else 0
  | 0 => by simp [nhRepComp, nhOneRep]
  | 1 => by simp [nhRepComp, nhOneRep]
  | k + 2 => by simp [nhRepComp, nhOneRep]

private theorem nhRepComp_add {R : Type} [CommRing R] {n : ℕ} (ns : List (UCircNode R n))
    (A B : NHRep R n) :
    ∀ k, nhRepComp ns (nhAddRep A B) k = nhRepComp ns A k + nhRepComp ns B k
  | 0 => by simp [nhRepComp, nhAddRep]
  | 1 => by simp [nhRepComp, nhAddRep, add_mul, Finset.sum_add_distrib]
  | k + 2 => by simp [nhRepComp, nhAddRep, List.map_append, List.sum_append]

private theorem nhRepComp_smul {R : Type} [CommRing R] {n : ℕ} (ns : List (UCircNode R n))
    (c : R) (A : NHRep R n) :
    ∀ k, nhRepComp ns (nhSmulRep c A) k = MvPolynomial.C c * nhRepComp ns A k
  | 0 => by simp [nhRepComp, nhSmulRep]
  | 1 => by
      simp only [nhRepComp, nhSmulRep, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
  | k + 2 => by
      simp only [nhRepComp, nhSmulRep, List.map_map, Function.comp_def]
      generalize A.prods (k + 2) = ps
      induction ps with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, map_mul, mul_add, mul_assoc]; rw [← ih]; simp [map_mul, mul_assoc]

private theorem nhNodeForDeg_spec {R : Type} [CommRing R] {n r k : ℕ} (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkr : k ≤ r) {ns : List (UCircNode R n)} {degs : List ℕ} {dummies : ℕ → ℕ}
    (hinv : NHInvariant n r ns degs dummies) {rep : NHRep R n} (hrep : NHRepOk r ns degs rep) :
    let nd := nhNodeForDeg hn dummies rep k
    nd.kind = .sum ∧ (∀ p ∈ nd.edges, p.1 < ns.length ∧ ∃ ndu, ns[p.1]? = some ndu ∧
      (ndu.kind = .prod ∨ ∃ i, ndu.kind = .var i)) ∧
    nd.edges ≠ [] ∧ (∀ p ∈ nd.edges, degs.getD p.1 0 = k) ∧
    nd.evalStep MvPolynomial.C MvPolynomial.X (uEvalList ns) = nhRepComp ns rep k := by
  by_cases hkle : k ≤ 1
  · have hk_eq : k = 1 := (by omega); subst hk_eq
    have hvar : ∀ p ∈ (List.finRange n).map (fun i => (i.val, rep.linVec i)), p.1 < ns.length ∧
        (∃ ndu, ns[p.1]? = some ndu ∧ (ndu.kind = .prod ∨ ∃ i, ndu.kind = .var i)) ∧
        degs.getD p.1 0 = 1 := fun p hp => by
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      obtain ⟨hlt, hnd⟩ := hinv.vars_init i; exact ⟨hlt, ⟨⟨.var i, []⟩, hnd, Or.inr ⟨i, rfl⟩⟩, nhInv_var_deg hinv i⟩
    refine ⟨by simp [nhNodeForDeg], fun p hp => ⟨(hvar p hp).1, (hvar p hp).2.1⟩, fun hnil => ?_,
      fun p hp => (hvar p hp).2.2, ?_⟩
    · have h0 : ((0 : ℕ), rep.linVec ⟨0, hn⟩) ∈ (nhNodeForDeg hn dummies rep 1).edges := by
        simp only [nhNodeForDeg, le_rfl, ↓reduceIte, List.mem_map, List.mem_finRange, true_and]; exact ⟨⟨0, hn⟩, rfl⟩
      rw [hnil] at h0; simp at h0
    · simp only [nhNodeForDeg, le_rfl, ↓reduceIte, UCircNode.evalStep, nhRepComp, List.map_map, Function.comp_def]
      rw [List.map_congr_left fun i _ => by rw [nhInv_var_eval hinv i], list_sum_map_finRange]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hnd_eq : nhNodeForDeg hn dummies rep (k' + 2) =
        ⟨.sum, if (rep.prods (k' + 2)).isEmpty then [(dummies (k' + 2), (0 : R))] else rep.prods (k' + 2)⟩ := by
      simp [nhNodeForDeg, hkle]
    by_cases hemp : (rep.prods (k' + 2)).isEmpty = true
    · obtain ⟨hdlt, nd, hnd, hknd, hdeg⟩ := hinv.dummies_ok (k' + 2) (by omega) hkr
      have hnil : rep.prods (k' + 2) = [] := List.isEmpty_iff.mp hemp; rw [hnd_eq]
      refine ⟨rfl, fun p hp => ?_, by simp [hemp], fun p hp => ?_, by simp [UCircNode.evalStep, nhRepComp, hnil]⟩
      · simp only [hemp, ↓reduceIte, List.mem_singleton] at hp; subst hp; exact ⟨hdlt, nd, hnd, Or.inl hknd⟩
      · simp only [hemp, ↓reduceIte, List.mem_singleton] at hp; subst hp; exact hdeg
    · have hne : rep.prods (k' + 2) ≠ [] := by simpa [List.isEmpty_iff] using hemp
      have heq_f : (if (rep.prods (k' + 2)).isEmpty then [(dummies (k' + 2), (0 : R))] else rep.prods (k' + 2)) =
          rep.prods (k' + 2) := by simp [hemp]
      rw [hnd_eq]
      refine ⟨rfl, fun p hp => ?_,
        by rw [heq_f]; exact hne, fun p hp => ?_, by simp [UCircNode.evalStep, hne, nhRepComp]⟩
      · rw [heq_f] at hp; obtain ⟨a, b, c, d, _⟩ := hrep _ (by omega) hkr p hp; exact ⟨a, b, c, Or.inl d⟩
      · rw [heq_f] at hp; obtain ⟨_, _, _, _, hdeg⟩ := hrep _ (by omega) hkr p hp; exact hdeg

private theorem nhNodeForDeg_deg {n : ℕ} (sd : List ℕ) (nd : UGraphNode n) (hk : nd.kind = .sum)
    (d : ℕ) (hne : nd.children ≠ []) (hd : ∀ u ∈ nd.children, sd.getD u 0 = d) :
    nd.syntacticDegStep sd = d := by
  rw [uGraphSyntacticDegStep_sum sd nd hk]; exact list_foldl_max_eq nd.children (fun u => sd.getD u 0) d hd hne

private theorem nhInvariant_initVars {R : Type} [CommRing R] {n : ℕ} :
    let initVars : List (UCircNode R n) := (List.finRange n).map fun i => ⟨.var i, []⟩
    NHInvariant n 0 initVars (nhDegs initVars) (fun _ => 0) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, fun d hd2 hd0 => by omega⟩
  · have hval : ∀ (pref : List (Fin n)) (k : ℕ),
        uGraphNodesValidFrom k (pref.map fun i => (⟨.var i, []⟩ : UGraphNode n)) = true := by
      intro pref; induction pref with
      | nil => intro _; rfl
      | cons i pref ih => intro k; simp [uGraphNodesValidFrom, UGraphNode.valid, ih (k + 1)]
    simpa [List.map_map, Function.comp_def] using hval (List.finRange n) 0
  · intro nd hnd; rcases List.mem_map.mp hnd with ⟨i, _, rfl⟩; simp
  · intro nd hnd hkp; rcases List.mem_map.mp hnd with ⟨i, _, rfl⟩; simp at hkp
  · intro nd hnd hks; rcases List.mem_map.mp hnd with ⟨i, _, rfl⟩; simp at hks
  · intro v hv nd hnd hks; simp only [List.length_map, List.length_finRange] at hv
    rw [List.getElem?_eq_getElem (by simp [hv]), List.getElem_map] at hnd; have hnd' := Option.some.inj hnd
    simp [← hnd'] at hks
  · intro i; exact ⟨by simp, by simp⟩

private theorem nhInvariant_update_dummy {R : Type} [CommRing R] {n : ℕ}
    {ns : List (UCircNode R n)} {degs : List ℕ} {dummies : ℕ → ℕ} {d : ℕ}
    (hinv : NHInvariant n d ns degs dummies) (u : ℕ)
    (hu : u < ns.length ∧ ∃ nd, ns[u]? = some nd ∧ nd.kind = .prod ∧ degs.getD u 0 = d + 1) :
    NHInvariant n (d + 1) ns degs (fun m => if m = d + 1 then u else dummies m) := by
  refine ⟨hinv.nodes_valid, hinv.degs_eq, hinv.no_constOne, hinv.prod_spec, hinv.sum_spec,
    hinv.sum_out_le, hinv.vars_init, fun k hk2 hkd1 => ?_⟩
  by_cases hkeq : k = d + 1
  · subst hkeq; simpa using hu
  · simp only [hkeq, ↓reduceIte]; exact hinv.dummies_ok k hk2 (by omega)

private theorem nhInvariant_append_triad {R : Type} [CommRing R] {n r : ℕ}
    {ns : List (UCircNode R n)} {degs : List ℕ} {dummies : ℕ → ℕ}
    (hinv : NHInvariant n r ns degs dummies) (n1 n2 : UCircNode R n) (d1 d2 : ℕ)
    (hn1 : n1.kind = .sum ∧ (∀ p ∈ n1.edges, p.1 < ns.length ∧ ∃ ndu, ns[p.1]? = some ndu ∧
        (ndu.kind = .prod ∨ ∃ i, ndu.kind = .var i)) ∧
      n1.edges ≠ [] ∧ 1 ≤ d1 ∧ ∀ p ∈ n1.edges, degs.getD p.1 0 = d1)
    (hn2 : n2.kind = .sum ∧ (∀ p ∈ n2.edges, p.1 < ns.length ∧ ∃ ndu, ns[p.1]? = some ndu ∧
        (ndu.kind = .prod ∨ ∃ i, ndu.kind = .var i)) ∧
      n2.edges ≠ [] ∧ 1 ≤ d2 ∧ ∀ p ∈ n2.edges, degs.getD p.1 0 = d2) :
    let s1 := ns.length; let np : UCircNode R n := ⟨.prod, [(s1, 1), (s1 + 1, 1)]⟩
    let ns' := ns ++ [n1, n2, np]
    ns'.length = ns.length + 3 ∧ (nhDegs ns').getD s1 0 = d1 ∧ (nhDegs ns').getD (s1 + 1) 0 = d2 ∧
    (nhDegs ns').getD (s1 + 2) 0 = d1 + d2 ∧ (∀ v < ns.length, (nhDegs ns').getD v 0 = degs.getD v 0) ∧
    NHInvariant n r ns' (nhDegs ns') dummies := by
  set s1 := ns.length; set np : UCircNode R n := ⟨.prod, [(s1, (1 : R)), (s1 + 1, (1 : R))]⟩
  set ns' := ns ++ [n1, n2, np]
  have hdegs'_eq : ∀ v < ns.length, (nhDegs ns').getD v 0 = degs.getD v 0 := fun v hv => by
    rw [hinv.degs_eq]; exact nhDegs_append_eq ns [n1, n2, np] hv
  have hd_n1 : (nhDegs ns').getD s1 0 = d1 := by
    have hs : ns' = (ns ++ [n1]) ++ [n2, np] := by simp [ns', List.append_assoc]
    rw [hs, nhDegs_append_eq (ns ++ [n1]) [n2, np] (by simp [s1]), nhDegs_snoc]
    refine nhNodeForDeg_deg _ _ hn1.1 d1 (by simp [hn1.2.2.1]) fun u hu => ?_
    rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; simpa [nhDegs, ← hinv.degs_eq] using hn1.2.2.2.2 p hp
  have hd_n2 : (nhDegs ns').getD (s1 + 1) 0 = d2 := by
    have hs : ns' = (ns ++ [n1, n2]) ++ [np] := by simp [ns', List.append_assoc]
    have hs2 : ns ++ [n1, n2] = (ns ++ [n1]) ++ [n2] := by simp [List.append_assoc]
    rw [hs, nhDegs_append_eq (ns ++ [n1, n2]) [np] (by simp [s1]), hs2,
      show s1 + 1 = (ns ++ [n1]).length by simp [s1], nhDegs_snoc]
    refine nhNodeForDeg_deg _ _ hn2.1 d2 (by simp [hn2.2.2.1]) fun u hu => ?_
    rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; rw [nhDegs_append_eq ns [n1] (hn2.2.1 p hp).1]
    simpa [nhDegs, ← hinv.degs_eq] using hn2.2.2.2.2 p hp
  have hd_np : (nhDegs ns').getD (s1 + 2) 0 = d1 + d2 := by
    have hs : ns' = (ns ++ [n1, n2]) ++ [np] := by simp [ns', List.append_assoc]
    rw [hs, show s1 + 2 = (ns ++ [n1, n2]).length by simp [s1], nhDegs_snoc, uGraphSyntacticDegStep_prod _ _ rfl]
    simp only [np, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [← nhDegs_append_eq (ns ++ [n1, n2]) [np] (by simp [s1]),
      ← nhDegs_append_eq (ns ++ [n1, n2]) [np] (by simp [s1]), ← hs, hd_n1, hd_n2]
  refine ⟨by dsimp only [ns', s1]; simp, hd_n1, hd_n2, hd_np, hdegs'_eq, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, uGraphNodesValidFrom_append, hinv.nodes_valid, Bool.true_and]
    simp only [List.length_map, List.map_cons, List.map_nil, uGraphNodesValidFrom, Bool.and_eq_true, Bool.and_true]
    refine ⟨?_, ?_, by simp [UGraphNode.valid, s1]⟩
    · simp only [UGraphNode.valid, hn1.1, List.all_eq_true, List.mem_map, decide_eq_true_eq,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Bool.true_and]
      intro p hp; have := (hn1.2.1 p hp).1; omega
    · simp only [UGraphNode.valid, hn2.1, List.all_eq_true, List.mem_map, decide_eq_true_eq,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Bool.true_and]
      intro p hp; have := (hn2.2.1 p hp).1; omega
  · intro x hx; simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with hx | rfl | rfl | rfl <;> [exact hinv.no_constOne x hx; simp [hn1.1]; simp [hn2.1]; simp]
  · intro x hx hxp; simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with hx | rfl | rfl | rfl
    · obtain ⟨hlen2, hed⟩ := hinv.prod_spec x hx hxp
      exact ⟨hlen2, fun p hp => let ⟨ndu, hndu, hkus⟩ := hed p hp
        ⟨ndu, by rwa [List.getElem?_append_left (list_lt_of_getElem?_some hndu)], hkus⟩⟩
    · simp [hn1.1] at hxp
    · simp [hn2.1] at hxp
    · exact ⟨rfl, fun p hp => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl <;> [exact ⟨n1, by simp [s1], hn1.1⟩; exact ⟨n2, by simp [s1], hn2.1⟩]⟩
  · intro x hx hxs; simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with hx | rfl | rfl | rfl
    · obtain ⟨hed, d, hd1, hne, hdegs⟩ := hinv.sum_spec x hx hxs
      exact ⟨fun p hp => let ⟨ndu, hndu, hku⟩ := hed p hp
        ⟨ndu, by rwa [List.getElem?_append_left (list_lt_of_getElem?_some hndu)], hku⟩, d, hd1, hne,
        fun p hp => by rw [hdegs'_eq p.1 (list_lt_of_getElem?_some (hed p hp).choose_spec.1)]; exact hdegs p hp⟩
    · exact ⟨fun p hp => let ⟨hl, ndu, hndu, hku⟩ := hn1.2.1 p hp
        ⟨ndu, by rwa [List.getElem?_append_left hl], hku⟩, d1, hn1.2.2.2.1, hn1.2.2.1,
        fun p hp => by rw [hdegs'_eq p.1 (hn1.2.1 p hp).1]; exact hn1.2.2.2.2 p hp⟩
    · exact ⟨fun p hp => let ⟨hl, ndu, hndu, hku⟩ := hn2.2.1 p hp
        ⟨ndu, by rwa [List.getElem?_append_left hl], hku⟩, d2, hn2.2.2.2.1, hn2.2.2.1,
        fun p hp => by rw [hdegs'_eq p.1 (hn2.2.1 p hp).1]; exact hn2.2.2.2.2 p hp⟩
    · simp at hxs
  · intro v hv nd hnd hks; rw [internalCount_append]; rcases Nat.lt_or_ge v ns.length with hv0 | hv0
    · have hnd0 : ns[v]? = some nd := by rwa [List.getElem?_append_left hv0] at hnd
      have hnot : ∀ (m : UCircNode R n), (∀ p ∈ m.edges, ∃ ndu, ns[p.1]? = some ndu ∧
            (ndu.kind = .prod ∨ ∃ i, ndu.kind = .var i)) →
          (m.edges.map Prod.fst).count v = 0 := fun m hm => List.count_eq_zero.mpr fun hm' => by
        rcases List.mem_map.mp hm' with ⟨p, hp, rfl⟩; obtain ⟨ndu, hndu, hku⟩ := hm p hp
        rw [hnd0] at hndu; rcases Option.some.inj hndu ▸ hku with hk | ⟨_, hk⟩ <;> simp [hks] at hk
      have hnotp : [s1, s1 + 1].count v = 0 :=
        List.count_eq_zero.mpr fun hm => by simp [s1] at hm; omega
      simp only [internalCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hnot n1 fun p hp => (hn1.2.1 p hp).2, hnot n2 fun p hp => (hn2.2.1 p hp).2, hnotp]
      simpa [internalCount] using hinv.sum_out_le v hv0 nd hnd0 hks
    · have hz0 := internalCount_eq_zero_of_valid 0 ns hinv.nodes_valid v (by omega)
      have hnot : ∀ (m : UCircNode R n), (∀ p ∈ m.edges, p.1 < ns.length) →
          (m.edges.map Prod.fst).count v = 0 := fun m hm => List.count_eq_zero.mpr fun hm' => by
        rcases List.mem_map.mp hm' with ⟨p, hp, rfl⟩; have := hm p hp; omega
      have hnp_le : [s1, s1 + 1].count v ≤ 1 := by
        by_cases h1 : v = s1
        · subst h1; simp
        · by_cases h2 : v = s1 + 1
          · subst h2; simp [s1]
          · rw [List.count_eq_zero.mpr fun hm => by simp [s1] at hm; omega]; simp
      simp only [internalCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hnot n1 fun p hp => (hn1.2.1 p hp).1, hnot n2 fun p hp => (hn2.2.1 p hp).1]
      simp only [internalCount] at hz0; omega
  · intro i; obtain ⟨hi_lt, hi_nd⟩ := hinv.vars_init i
    exact ⟨by rw [List.length_append]; omega, by rwa [List.getElem?_append_left hi_lt]⟩
  · intro d hd2 hdr; obtain ⟨hd_lt, nd, hnd, hknd, hdeg⟩ := hinv.dummies_ok d hd2 hdr
    exact ⟨by rw [List.length_append]; omega, nd, by rwa [List.getElem?_append_left hd_lt], hknd,
      by rw [hdegs'_eq _ hd_lt]; exact hdeg⟩

private theorem nhAppendTriad_inv {R : Type} [CommRing R] {n r a b : ℕ} (hn : 1 ≤ n)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a + b ≤ r) {ns : List (UCircNode R n)}
    {degs : List ℕ} {dummies : ℕ → ℕ} (hinv : NHInvariant n r ns degs dummies)
    {repA repB : NHRep R n} (hrepA : NHRepOk r ns degs repA) (hrepB : NHRepOk r ns degs repB) :
    let res := nhEmitTriad hn (ns, dummies) repA repB a b
    res.1.length = ns.length + 3 ∧ res.2 < res.1.length ∧ (∃ np, res.1[res.2]? = some np ∧ np.kind = .prod) ∧
    NHInvariant n r res.1 (nhDegs res.1) dummies ∧ (nhDegs res.1).getD res.2 0 = a + b ∧
    (uEvalList res.1).getD res.2 0 = nhRepComp ns repA a * nhRepComp ns repB b := by
  have hn1s := nhNodeForDeg_spec hn ha1 (by omega) hinv hrepA
  have hn2s := nhNodeForDeg_spec hn hb1 (by omega) hinv hrepB; set s1 := ns.length
  set n1 := nhNodeForDeg hn dummies repA a; set n2 := nhNodeForDeg hn dummies repB b
  set np : UCircNode R n := ⟨.prod, [(s1, (1 : R)), (s1 + 1, (1 : R))]⟩; set ns' := ns ++ [n1, n2, np]
  have htri := nhInvariant_append_triad hinv n1 n2 a b ⟨hn1s.1, hn1s.2.1, hn1s.2.2.1, ha1, hn1s.2.2.2.1⟩
    ⟨hn2s.1, hn2s.2.1, hn2s.2.2.1, hb1, hn2s.2.2.2.1⟩
  dsimp only at htri; obtain ⟨hlen', _, _, hdp, _, hinv'⟩ := htri
  have hev_np : (uEvalList ns').getD (s1 + 2) 0 = nhRepComp ns repA a * nhRepComp ns repB b := by
    rw [show ns' = (ns ++ [n1, n2]) ++ [np] by simp [ns', List.append_assoc],
      show s1 + 2 = (ns ++ [n1, n2]).length by simp [s1], uEvalList_snoc_self, uCircEvalStep_prod _ _ _ _ rfl]
    simp only [np, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_one, one_mul]
    have he1 : (uEvalList (ns ++ [n1, n2])).getD s1 0 = nhRepComp ns repA a := by
      rw [show ns ++ [n1, n2] = (ns ++ [n1]) ++ [n2] by simp [List.append_assoc],
        uCircEvalWires_append_eq (ns ++ [n1]) [n2] (by simp [s1]), uEvalList_snoc_self]; exact hn1s.2.2.2.2
    have he2 : (uEvalList (ns ++ [n1, n2])).getD (s1 + 1) 0 = nhRepComp ns repB b := by
      rw [show ns ++ [n1, n2] = (ns ++ [n1]) ++ [n2] by simp [List.append_assoc]]
      have hl := uEvalList_snoc_self (R := R) (ns ++ [n1]) n2
      simp only [List.length_append, List.length_singleton] at hl; rw [hl, uCircEvalStep_sum _ _ _ _ hn2s.1]
      rw [List.map_congr_left fun p hp => by rw [uCircEvalWires_append_eq ns [n1] (hn2s.2.1 p hp).1],
        ← uCircEvalStep_sum _ _ _ _ hn2s.1]; exact hn2s.2.2.2.2
    rw [he1, he2]
  exact ⟨hlen', by simp [nhEmitTriad],
    ⟨⟨.prod, [(ns.length, (1 : R)), (ns.length + 1, (1 : R))]⟩, by simp [nhEmitTriad], rfl⟩, hinv', hdp, hev_np⟩

private noncomputable def nhInnerSum {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) (repA repB : NHRep R n) (K : ℕ) :
    ℕ → MvPolynomial (Fin n) R
  | 0 => 0
  | rem + 1 =>
      let a := K - (rem + 1)
      let b := K - a
      nhInnerSum ns repA repB K rem + (if 1 ≤ a ∧ 1 ≤ b then nhRepComp ns repA a * nhRepComp ns repB b else 0)

private theorem nhInnerSum_eq_sum {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) (repA repB : NHRep R n) :
    ∀ k m : ℕ, m ≤ k → nhInnerSum ns repA repB (k + 1) m =
        ∑ j ∈ Finset.range m, nhRepComp ns repA (k - j) * nhRepComp ns repB (j + 1)
  | _, 0, _ => by simp [nhInnerSum]
  | k, m + 1, hm => by
      have ih := nhInnerSum_eq_sum ns repA repB k m (Nat.le_of_succ_le hm)
      have ha : (k + 1) - (m + 1) = k - m := (by omega); have hb : (k + 1) - (k - m) = m + 1 := by omega
      have h1 : 1 ≤ k - m ∧ 1 ≤ m + 1 := by omega
      rw [nhInnerSum, ha, hb, ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ih, Finset.sum_range_succ]

private theorem nhInnerSum_full {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) (repA repB : NHRep R n) (k : ℕ) (_hk : 1 ≤ k) :
    nhRepComp ns repA 0 * nhRepComp ns repB (k + 1) + nhRepComp ns repA (k + 1) * nhRepComp ns repB 0 +
      nhInnerSum ns repA repB (k + 1) k =
      ∑ a ∈ Finset.range (k + 2), nhRepComp ns repA a * nhRepComp ns repB (k + 1 - a) := by
  rw [nhInnerSum_eq_sum ns repA repB k k le_rfl]
  have hflip : (∑ j ∈ Finset.range k, nhRepComp ns repA (k - j) * nhRepComp ns repB (j + 1)) =
      ∑ i ∈ Finset.range k, nhRepComp ns repA (i + 1) * nhRepComp ns repB (k - i) := by
    have hr := Finset.sum_range_reflect
      (fun j => nhRepComp ns repA (j + 1) * nhRepComp ns repB (k - j)) k
    refine (Finset.sum_congr rfl fun j hj => ?_).trans hr
    have hjk : j < k := Finset.mem_range.mp hj
    rw [show k - (k - 1 - j) = j + 1 by omega, show k - 1 - j + 1 = k - j by omega]
  rw [hflip, Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero]
  simp_rw [Nat.succ_sub_succ_eq_sub]; ring

private theorem nhInnerSum_congr {R : Type} [CommRing R] {n : ℕ}
    (ns₁ ns₂ : List (UCircNode R n)) (repA repB : NHRep R n) (K : ℕ)
    (hA : ∀ k ≤ K, nhRepComp ns₁ repA k = nhRepComp ns₂ repA k)
    (hB : ∀ k ≤ K, nhRepComp ns₁ repB k = nhRepComp ns₂ repB k) :
    ∀ m ≤ K, nhInnerSum ns₁ repA repB K m = nhInnerSum ns₂ repA repB K m
  | 0, _ => rfl
  | m + 1, hm => by
      simp only [nhInnerSum, nhInnerSum_congr ns₁ ns₂ repA repB K hA hB m (Nat.le_of_succ_le hm)]
      split_ifs with hc
      · rw [hA _ (Nat.sub_le _ _), hB _ (Nat.sub_le _ _)]
      · rfl

private theorem nhList_smul_eval_sum {R : Type} [CommRing R] {n : ℕ}
    (ns ns' : List (UCircNode R n)) (a : R) (ps : List (ℕ × R))
    (hps : ∀ q ∈ ps, q.1 < ns.length) (hext : ∃ ext, ns' = ns ++ ext) :
    (ps.map fun q => MvPolynomial.C (a * q.2) * (uEvalList ns').getD q.1 0).sum =
      MvPolynomial.C a * (ps.map fun q => MvPolynomial.C q.2 * (uEvalList ns).getD q.1 0).sum := by
  rcases hext with ⟨ext, rfl⟩; induction ps with
  | nil => simp
  | cons q ps ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih fun p hp => hps p (List.mem_cons_of_mem q hp),
        uCircEvalWires_append_eq ns ext (hps q List.mem_cons_self), map_mul]
      ring

private theorem nhMulInner_spec {R : Type} [CommRing R] {n r K : ℕ} (hn : 1 ≤ n)
    (hK2 : 2 ≤ K) (hKr : K ≤ r) (repA repB : NHRep R n) :
    ∀ (rem : ℕ) (ns : List (UCircNode R n)) (degs : List ℕ) (dummies : ℕ → ℕ) (acc : List (ℕ × R)),
      rem < K → NHInvariant n r ns degs dummies → NHRepOk r ns degs repA → NHRepOk r ns degs repB →
      (∀ p ∈ acc, p.1 < ns.length ∧ ∃ nd, ns[p.1]? = some nd ∧ nd.kind = .prod ∧ degs.getD p.1 0 = K) →
      let res := nhMulInner hn repA repB K rem (ns, dummies, acc)
      res.2.1 = dummies ∧ (∃ ext, res.1 = ns ++ ext ∧ ext.length ≤ 3 * rem) ∧
      NHInvariant n r res.1 (nhDegs res.1) dummies ∧
      (∀ p ∈ res.2.2, p.1 < res.1.length ∧ ∃ nd, res.1[p.1]? = some nd ∧ nd.kind = .prod ∧
        (nhDegs res.1).getD p.1 0 = K) ∧
      (res.2.2.map fun p => MvPolynomial.C p.2 * (uEvalList res.1).getD p.1 0).sum =
        (acc.map fun p => MvPolynomial.C p.2 * (uEvalList ns).getD p.1 0).sum + nhInnerSum ns repA repB K rem
  | 0, ns, degs, dummies, acc, _, hinv, _, _, hacc => by
      dsimp only [nhMulInner, nhInnerSum]; have hd : degs = nhDegs ns := hinv.degs_eq
      exact ⟨rfl, ⟨[], by simp⟩, nhInvariant_canon hinv, fun p hp => by simpa [← hd] using hacc p hp, by simp⟩
  | rem + 1, ns, degs, dummies, acc, hrem, hinv, hrepA, hrepB, hacc => by
      dsimp only [nhMulInner]; set a := K - (rem + 1); set b := K - a; by_cases hcond : 1 ≤ a ∧ 1 ≤ b
      · rw [ite_eq_left_iff.mpr fun hn => absurd hcond hn]
        have hab_eq : a + b = K := by omega
        have htri := nhAppendTriad_inv hn hcond.1 hcond.2 (hab_eq.symm ▸ hKr) hinv hrepA hrepB
        dsimp only at htri; obtain ⟨hlen1, hidx_lt, ⟨np, hnp, hnpk⟩, hinv1, hdeg1, hev1⟩ := htri
        set resT := nhEmitTriad hn (ns, dummies) repA repB a b; set extT := resT.1.drop ns.length
        have hdrop : resT.1 = ns ++ extT := by simp [resT, nhEmitTriad, extT]
        have hextT_len : extT.length = 3 := by simp [extT, List.length_drop, hlen1]
        have hrepA1 : NHRepOk r resT.1 (nhDegs resT.1) repA :=
          by rw [hdrop]; exact nhRepOk_extend hinv.degs_eq rfl hrepA
        have hrepB1 : NHRepOk r resT.1 (nhDegs resT.1) repB :=
          by rw [hdrop]; exact nhRepOk_extend hinv.degs_eq rfl hrepB
        have hacc1 : ∀ p ∈ (resT.2, (1 : R)) :: acc, p.1 < resT.1.length ∧ ∃ nd, resT.1[p.1]? = some nd ∧
            nd.kind = .prod ∧ (nhDegs resT.1).getD p.1 0 = K := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hidx_lt, np, hnp, hnpk, hab_eq ▸ hdeg1⟩
          · obtain ⟨hlt, nd, hnd, hknd, hdp⟩ := hacc p hp'; have hd : degs = nhDegs ns := hinv.degs_eq
            exact ⟨by omega, nd, by rw [hdrop, List.getElem?_append_left hlt]; exact hnd, hknd,
              by rw [hdrop, nhDegs_append_eq ns extT hlt, ← hd]; exact hdp⟩
        have ih := nhMulInner_spec hn hK2 hKr repA repB rem resT.1 (nhDegs resT.1) dummies
          ((resT.2, 1) :: acc) (by omega) hinv1 hrepA1 hrepB1 hacc1
        dsimp only at ih; obtain ⟨hdum, ⟨ext2, hext2, hext2_len⟩, hinv2, hacc2, hev2⟩ := ih
        refine ⟨hdum, ⟨extT ++ ext2,
          by rw [hext2, hdrop, List.append_assoc], by simp [hextT_len]; omega⟩, hinv2, hacc2, ?_⟩
        rw [hev2, List.map_cons, List.sum_cons, map_one, one_mul, hev1]
        have hacc_ext : (acc.map fun p => MvPolynomial.C p.2 * (uEvalList resT.1).getD p.1 0).sum =
            (acc.map fun p => MvPolynomial.C p.2 * (uEvalList ns).getD p.1 0).sum := congrArg List.sum
          (List.map_congr_left fun p hp => by rw [hdrop, uCircEvalWires_append_eq ns extT (hacc p hp).1])
        have hinner_ext := nhInnerSum_congr resT.1 ns repA repB K
          (fun k hk => by rw [hdrop]; exact nhRepComp_extend hrepA k (hk.trans hKr))
          (fun k hk => by rw [hdrop]; exact nhRepComp_extend hrepB k (hk.trans hKr)) rem (by omega)
        rw [hacc_ext, hinner_ext, nhInnerSum, ite_eq_left_iff.mpr fun hn => absurd hcond hn]; ring
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc hcond]
        obtain ⟨hdum, ⟨ext, hext, hext_len⟩, hinv1, hacc1, hev1⟩ :=
          nhMulInner_spec hn hK2 hKr repA repB rem ns degs dummies acc (by omega) hinv hrepA hrepB hacc
        exact ⟨hdum, ⟨ext, hext, by omega⟩, hinv1, hacc1,
          by rw [hev1, nhInnerSum, ite_eq_right_iff.mpr fun hc => absurd hc hcond, add_zero]⟩

private theorem nhMulOuter_spec {R : Type} [CommRing R] {n r : ℕ} (hn : 1 ≤ n) (repA repB : NHRep R n) :
    ∀ (k : ℕ) (ns : List (UCircNode R n)) (degs : List ℕ) (dummies : ℕ → ℕ) (prodsAcc : ℕ → List (ℕ × R)),
      k ≤ r → NHInvariant n r ns degs dummies → NHRepOk r ns degs repA → NHRepOk r ns degs repB →
      (∀ m, 2 ≤ m → m ≤ k → ∀ p ∈ prodsAcc m,
        p.1 < ns.length ∧ ∃ nd, ns[p.1]? = some nd ∧ nd.kind = .prod ∧ degs.getD p.1 0 = m) →
      let res := nhMulOuter hn repA repB k (ns, dummies, prodsAcc)
      res.2.1 = dummies ∧ (∃ ext, res.1 = ns ++ ext ∧ ext.length ≤ 3 * k * k) ∧
      NHInvariant n r res.1 (nhDegs res.1) dummies ∧
      (∀ m, 2 ≤ m → m ≤ k → (∀ p ∈ res.2.2 m, p.1 < res.1.length ∧ ∃ nd, res.1[p.1]? = some nd ∧
          nd.kind = .prod ∧ (nhDegs res.1).getD p.1 0 = m) ∧
        ((res.2.2 m).map fun p => MvPolynomial.C p.2 * (uEvalList res.1).getD p.1 0).sum =
          ∑ a ∈ Finset.range (m + 1), nhRepComp ns repA a * nhRepComp ns repB (m - a))
  | 0, ns, degs, dummies, prodsAcc, _, hinv, _, _, _ =>
      ⟨rfl, ⟨[], by simp [nhMulOuter]⟩, nhInvariant_canon hinv, fun m hm2 hm0 => by omega⟩
  | k + 1, ns, degs, dummies, prodsAcc, hkr, hinv, hrepA, hrepB, hacc => by
      dsimp only [nhMulOuter]
      have ih := nhMulOuter_spec hn repA repB k ns degs dummies prodsAcc (by omega) hinv hrepA hrepB
        fun m hm2 hmk => hacc m hm2 (by omega)
      dsimp only at ih; obtain ⟨hdum1, ⟨ext1, hext1, hext1_len⟩, hinv1, hmap1⟩ := ih
      set res1 := nhMulOuter hn repA repB k (ns, dummies, prodsAcc); by_cases hk2 : 2 ≤ k + 1
      · rw [ite_eq_left_iff.mpr fun hn => absurd hk2 hn]
        have hrepA1 : NHRepOk r res1.1 (nhDegs res1.1) repA :=
          (by rw [hext1]; exact nhRepOk_extend hinv.degs_eq rfl hrepA)
        have hrepB1 : NHRepOk r res1.1 (nhDegs res1.1) repB :=
          (by rw [hext1]; exact nhRepOk_extend hinv.degs_eq rfl hrepB)
        have hin := nhMulInner_spec (K := k + 1) hn hk2 hkr repA repB k res1.1 (nhDegs res1.1)
          res1.2.1 [] (by omega) (by simpa [hdum1] using hinv1) hrepA1 hrepB1 (fun _ hp => by simp at hp)
        dsimp only at hin; obtain ⟨hdum2, ⟨ext2, hext2, hext2_len⟩, hinv2, hacc2, hev2⟩ := hin
        set res2 := nhMulInner hn repA repB (k + 1) k (res1.1, res1.2.1, [])
        refine ⟨hdum2.trans hdum1, ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc],
          by rw [List.length_append]; nlinarith⟩, by simpa [hdum1] using hinv2, fun m hm2 hmk1 => ?_⟩
        by_cases hmeq : m = k + 1
        · subst hmeq; simp only [↓reduceIte]
          have hokA2 : NHRepOk r res2.1 (nhDegs res2.1) repA := by rw [hext2]; exact nhRepOk_extend rfl rfl hrepA1
          have hokB2 : NHRepOk r res2.1 (nhDegs res2.1) repB := by rw [hext2]; exact nhRepOk_extend rfl rfl hrepB1
          refine ⟨fun p hp => ?_, ?_⟩
          · simp only [List.mem_append, List.mem_map] at hp; rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | hp2
            · exact hokB2 (k + 1) hk2 hkr q hq
            · exact hokA2 (k + 1) hk2 hkr q hq
            · exact hacc2 p hp2
          · simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
              List.map_nil, List.sum_nil, zero_add] at hev2 ⊢
            have heB := nhList_smul_eval_sum ns res2.1 repA.constVal (repB.prods (k + 1))
              (fun q hq => (hrepB (k + 1) hk2 hkr q hq).1) ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩
            have heA := nhList_smul_eval_sum ns res2.1 repB.constVal (repA.prods (k + 1))
              (fun q hq => (hrepA (k + 1) hk2 hkr q hq).1) ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩
            have hinner_ext := nhInnerSum_congr res1.1 ns repA repB (k + 1)
              (fun m hm => by rw [hext1]; exact nhRepComp_extend hrepA m (hm.trans hkr))
              (fun m hm => by rw [hext1]; exact nhRepComp_extend hrepB m (hm.trans hkr)) k (by omega)
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            change _ = nhRepComp ns repA 0 * nhRepComp ns repB (k' + 2) at heB
            change _ = nhRepComp ns repB 0 * nhRepComp ns repA (k' + 2) at heA
            rw [hev2, heB, heA, hinner_ext, mul_comm (nhRepComp ns repB 0)]
            exact nhInnerSum_full ns repA repB (k' + 1) (by omega)
        · simp only [hmeq, ↓reduceIte]; obtain ⟨hpm, hevm⟩ := hmap1 m hm2 (by omega)
          refine ⟨fun p hp => let ⟨hlt, nd, hnd, hknd, hdm⟩ := hpm p hp; ⟨by rw [hext2]; simp; omega, nd,
            by rw [hext2, List.getElem?_append_left hlt]; exact hnd, hknd,
            by rw [hext2, nhDegs_append_eq res1.1 ext2 hlt]; exact hdm⟩, ?_⟩
          rw [List.map_congr_left fun p hp => by rw [hext2, uCircEvalWires_append_eq res1.1 ext2 (hpm p hp).1]]
          exact hevm
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc hk2]
        have hk0 : k = 0 := by omega
        exact ⟨hdum1, ⟨ext1, hext1, by rw [hk0] at hext1_len ⊢; omega⟩, hinv1, fun m hm2 hmk1 => by omega⟩

private theorem nhMulTwo_spec {R : Type} [CommRing R] {n r : ℕ} (hn : 1 ≤ n)
    (repA repB : NHRep R n) (ns : List (UCircNode R n)) (degs : List ℕ) (dummies : ℕ → ℕ)
    (hinv : NHInvariant n r ns degs dummies) (hrepA : NHRepOk r ns degs repA)
    (hrepB : NHRepOk r ns degs repB) (pA pB : MvPolynomial (Fin n) R)
    (hpA : ∀ k ≤ r, nhRepComp ns repA k = MvPolynomial.homogeneousComponent k pA)
    (hpB : ∀ k ≤ r, nhRepComp ns repB k = MvPolynomial.homogeneousComponent k pB) :
    let res := nhMulTwo hn r repA repB ns dummies
    (∃ ext, res.1 = ns ++ ext ∧ ext.length ≤ 3 * r ^ 2) ∧
    NHInvariant n r res.1 (nhDegs res.1) dummies ∧
    NHRepOk r res.1 (nhDegs res.1) res.2 ∧
    (∀ k ≤ r, nhRepComp res.1 res.2 k = MvPolynomial.homogeneousComponent k (pA * pB)) := by
  have hmul := nhMulOuter_spec hn repA repB r ns degs dummies (fun _ => []) le_rfl hinv hrepA hrepB
    fun m hm2 hmr p hp => by simp at hp
  dsimp only at hmul; obtain ⟨hdum, ⟨ext, hext, hext_len⟩, hinv', hmap⟩ := hmul; dsimp only [nhMulTwo]
  refine ⟨⟨ext, hext, by simpa [Nat.mul_assoc, sq] using hext_len⟩, by simpa [hdum] using hinv',
    fun m hm2 hmr p hp => (hmap m hm2 hmr).1 p hp, fun k hkr => ?_⟩
  rw [nh_homogeneousComponent_mul]; rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have hk_eq : k = 0 := (by omega); subst hk_eq; have h0A := hpA 0 (Nat.zero_le _); have h0B := hpB 0 (Nat.zero_le _)
    simp only [nhRepComp] at h0A h0B ⊢
    rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, ← h0A, ← h0B, map_mul]
  · subst hk1; rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0A := hpA 0 (Nat.zero_le _); have h1A := hpA 1 hkr; have h0B := hpB 0 (Nat.zero_le _); have h1B := hpB 1 hkr
    simp only [nhRepComp] at h0A h1A h0B h1B ⊢
    rw [Nat.sub_zero, Nat.sub_self, ← h0A, ← h1A, ← h0B, ← h1B, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp only [map_add, map_mul]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩; dsimp only [nhRepComp, nhMulTwo]
    rw [(hmap (m + 2) (by omega) hkr).2]; refine Finset.sum_congr rfl fun a ha => ?_
    rw [hpA a ((Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)).trans hkr), hpB (m + 2 - a) ((Nat.sub_le _ _).trans hkr)]

private theorem nhInitDummies_spec {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∀ (d : ℕ) (initVars : List (UCircNode R n)), initVars = (List.finRange n).map (fun i => ⟨.var i, []⟩) →
      let st := nhInitDummies d (initVars, fun _ => 0)
      st.1.length ≤ n + 3 * d ∧ NHInvariant n d st.1 (nhDegs st.1) st.2
  | 0, _, rfl => ⟨by simp [nhInitDummies], nhInvariant_initVars⟩
  | 1, _, rfl => ⟨by simp [nhInitDummies], nhInvariant_initVars.nodes_valid, nhInvariant_initVars.degs_eq,
      nhInvariant_initVars.no_constOne, nhInvariant_initVars.prod_spec, nhInvariant_initVars.sum_spec,
      nhInvariant_initVars.sum_out_le, nhInvariant_initVars.vars_init, fun k hk2 hk1 => by omega⟩
  | d + 2, initVars, hinit => by
      obtain ⟨hlen1, hinv1⟩ := nhInitDummies_spec hn (d + 1) initVars hinit
      set st1 := nhInitDummies (d + 1) (initVars, fun _ => 0); set s1 := st1.1.length
      set u2 := if d = 0 then 0 else st1.2 (d + 1); set n1 : UCircNode R n := ⟨.sum, [(0, 0)]⟩
      set n2 : UCircNode R n := ⟨.sum, [(u2, 0)]⟩; have h0 := hinv1.vars_init ⟨0, hn⟩
      have hu2_spec : u2 < st1.1.length ∧ (∃ ndu, st1.1[u2]? = some ndu ∧ (ndu.kind = .prod ∨ ∃ i, ndu.kind = .var i)) ∧
          (nhDegs st1.1).getD u2 0 = d + 1 := by
        by_cases hd0 : d = 0
        · subst hd0; refine ⟨h0.1, ⟨⟨.var ⟨0, hn⟩, []⟩, h0.2, Or.inr ⟨⟨0, hn⟩, rfl⟩⟩, ?_⟩
          simpa [u2] using nhInv_var_deg hinv1 ⟨0, hn⟩
        · obtain ⟨hlt, nd, hnd, hknd, hdeg⟩ := hinv1.dummies_ok (d + 1) (by omega) le_rfl
          have hu2 : u2 = st1.2 (d + 1) := (by simp [u2, hd0]); rw [hu2]; exact ⟨hlt, ⟨nd, hnd, Or.inl hknd⟩, hdeg⟩
      have htri := nhInvariant_append_triad hinv1 n1 n2 1 (d + 1)
        ⟨rfl, (fun p hp => by
          simp only [n1, List.mem_singleton] at hp; subst hp
          exact ⟨h0.1, _, h0.2, Or.inr ⟨_, rfl⟩⟩), by simp [n1], le_rfl, (fun p hp => by
          simp only [n1, List.mem_singleton] at hp; subst hp; exact nhInv_var_deg hinv1 ⟨0, hn⟩)⟩
        ⟨rfl, (fun p hp => by
          simp only [n2, List.mem_singleton] at hp; subst hp; exact ⟨hu2_spec.1, hu2_spec.2.1⟩),
          by simp [n2], by omega, (fun p hp => by
          simp only [n2, List.mem_singleton] at hp; subst hp; exact hu2_spec.2.2)⟩
      dsimp only at htri; obtain ⟨hlen', _, _, hdp, _, hinv'⟩ := htri
      have hs1_bound : st1.1.length ≤ n + 3 * (d + 1) := hlen1
      refine ⟨?_, nhInvariant_update_dummy hinv' (s1 + 2) ⟨by simp [hlen', s1],
        ⟨.prod, [(s1, 1), (s1 + 1, 1)]⟩, by simp [s1], rfl, by rw [show d + 1 + 1 = 1 + (d + 1) by omega]; exact hdp⟩⟩
      dsimp [nhInitDummies]; rw [List.length_append, List.length_cons, List.length_cons, List.length_singleton]
      change st1.1.length + 3 ≤ n + 3 * (d + 2); omega

private def isNonVarNode {R : Type} {n : ℕ} (nd : UCircNode R n) : Bool :=
  match nd.kind with
  | .var _ => false
  | _ => true

private theorem nhInitDummies_nonvar {R : Type} [CommRing R] {n : ℕ} :
    ∀ (d : ℕ) (initVars : List (UCircNode R n)), initVars = (List.finRange n).map (fun i => ⟨.var i, []⟩) →
      (nhInitDummies d (initVars, fun _ => 0)).1.countP isNonVarNode ≤ 3 * d
  | 0, _, rfl => by simp [nhInitDummies, List.countP_map, Function.comp_def, isNonVarNode]
  | 1, _, rfl => by simp [nhInitDummies, List.countP_map, Function.comp_def, isNonVarNode]
  | d + 2, initVars, hinit => by
      have ih := nhInitDummies_nonvar (d + 1) initVars hinit; dsimp only [nhInitDummies]
      rw [List.countP_append]; change _ + 3 ≤ 3 * (d + 2); omega

private def nhVarRep {R : Type} [Zero R] [One R] {n : ℕ} (i : Fin n) : NHRep R n where
  constVal := 0
  linVec := fun j => if j = i then 1 else 0
  prods := fun _ => []

private def nhCompileNodes {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    List (UCircNode R n) → List (UCircNode R n) × (ℕ → ℕ) × List (NHRep R n) →
    List (UCircNode R n) × List (NHRep R n)
  | [], st => (st.1, st.2.2)
  | nd :: rest, st =>
      let rep : List (UCircNode R n) × NHRep R n := match nd.kind with
        | .constOne => (st.1, nhOneRep)
        | .var i => (st.1, nhVarRep i)
        | .sum =>
            (st.1, nd.edges.foldl (fun acc p => nhAddRep acc (nhSmulRep p.2 (st.2.2.getD p.1 nhZeroRep))) nhZeroRep)
        | .prod =>
            nd.edges.foldl (fun (acc : List (UCircNode R n) × NHRep R n) p =>
              nhMulTwo hn r acc.2 (nhSmulRep p.2 (st.2.2.getD p.1 nhZeroRep)) acc.1 st.2.1)
              (st.1, nhOneRep)
      nhCompileNodes hn r rest (rep.1, st.2.1, st.2.2 ++ [rep.2])

private theorem nhCompileNodes_spec {R : Type} [CommRing R] {n r : ℕ} (hn : 1 ≤ n) :
    ∀ (rest origPref : List (UCircNode R n)) (ns : List (UCircNode R n))
      (degs : List ℕ) (dummies : ℕ → ℕ) (reps : List (NHRep R n)),
      reps.length = origPref.length →
      uGraphNodesValidFrom origPref.length (rest.map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩) = true →
      NHInvariant n r ns degs dummies →
      (∀ v < reps.length, NHRepOk r ns degs (reps.getD v nhZeroRep) ∧ ∀ k ≤ r, nhRepComp ns (reps.getD v nhZeroRep) k =
          MvPolynomial.homogeneousComponent k ((uEvalList origPref).getD v 0)) →
      let comp := nhCompileNodes hn r rest (ns, dummies, reps)
      comp.2.length = origPref.length + rest.length ∧
      (∃ ext, comp.1 = ns ++ ext ∧ ext.length ≤ 3 * (rest.map fun nd => nd.edges.length).sum * r ^ 2) ∧
      NHInvariant n r comp.1 (nhDegs comp.1) dummies ∧
      (∀ v < comp.2.length, NHRepOk r comp.1 (nhDegs comp.1) (comp.2.getD v nhZeroRep) ∧
        ∀ k ≤ r, nhRepComp comp.1 (comp.2.getD v nhZeroRep) k =
          MvPolynomial.homogeneousComponent k ((uEvalList (origPref ++ rest)).getD v 0))
  | [], origPref, ns, degs, dummies, reps, hlen, _, hinv, hreps => by
      simp only [nhCompileNodes, List.length_nil, add_zero, List.append_nil, List.map_nil, List.sum_nil, Nat.mul_zero]
      exact ⟨hlen, ⟨[], by simp, Nat.zero_le _⟩, nhInvariant_canon hinv,
        fun v hv => by have hd : degs = nhDegs ns := hinv.degs_eq; rw [← hd]; exact hreps v hv⟩
  | nd :: rest, origPref, ns, degs, dummies, reps, hlen, hval, hinv, hreps => by
      simp only [List.map_cons, uGraphNodesValidFrom, Bool.and_eq_true, UGraphNode.valid,
        List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at hval
      have hch : ∀ p ∈ nd.edges, p.1 < reps.length := fun p hp => by rw [hlen]; exact hval.1.2 p hp
      have hnd_step :
          let repPair : List (UCircNode R n) × NHRep R n := match nd.kind with
            | .constOne => (ns, nhOneRep)
            | .var i => (ns, nhVarRep i)
            | .sum => (ns, nd.edges.foldl
                (fun acc p => nhAddRep acc (nhSmulRep p.2 (reps.getD p.1 nhZeroRep))) nhZeroRep)
            | .prod => nd.edges.foldl (fun (acc : List (UCircNode R n) × NHRep R n) p =>
                nhMulTwo hn r acc.2 (nhSmulRep p.2 (reps.getD p.1 nhZeroRep)) acc.1 dummies) (ns, nhOneRep)
          (∃ ext, repPair.1 = ns ++ ext ∧ ext.length ≤ 3 * nd.edges.length * r ^ 2) ∧
          NHInvariant n r repPair.1 (nhDegs repPair.1) dummies ∧ NHRepOk r repPair.1 (nhDegs repPair.1) repPair.2 ∧
          ∀ k ≤ r, nhRepComp repPair.1 repPair.2 k =
            MvPolynomial.homogeneousComponent k (nd.evalStep MvPolynomial.C MvPolynomial.X (uEvalList origPref)) := by
        cases hk : nd.kind with
        | constOne =>
            refine ⟨⟨[], by simp⟩, nhInvariant_canon hinv, nhOneRep_ok _ _, fun k hkr => ?_⟩
            rw [nhRepComp_one, UCircNode.evalStep, hk]; cases k with
            | zero => simp
            | succ k' =>
                simp [MvPolynomial.homogeneousComponent_eq_zero (k' + 1) (1 : MvPolynomial (Fin n) R) (by simp)]
        | var i =>
            refine ⟨⟨[], by simp⟩, nhInvariant_canon hinv,
              (fun _ _ _ _ hp => by simp [nhVarRep] at hp), fun k hkr => ?_⟩
            simp only [UCircNode.evalStep, hk]; rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
            · obtain rfl : k = 0 := (by omega); simp [nhRepComp, nhVarRep]
            · simp [nhRepComp, nhVarRep,
                MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X R i), ite_mul]
            · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
              simp only [nhRepComp, nhVarRep, List.map_nil, List.sum_nil]; symm
              refine MvPolynomial.homogeneousComponent_eq_zero (m + 2) (MvPolynomial.X i) ?_
              by_cases hnt : Nontrivial R
              · simp [MvPolynomial.totalDegree_X]
              · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
                simp [Subsingleton.elim (MvPolynomial.X i : MvPolynomial (Fin n) R) 0]
        | sum =>
            have hfold : ∀ (es : List (ℕ × R)) (acc : NHRep R n) (p0 : MvPolynomial (Fin n) R),
                (∀ p ∈ es, p.1 < reps.length) → NHRepOk r ns (nhDegs ns) acc →
                (∀ k ≤ r, nhRepComp ns acc k = MvPolynomial.homogeneousComponent k p0) →
                let res := es.foldl (fun a p => nhAddRep a (nhSmulRep p.2 (reps.getD p.1 nhZeroRep))) acc
                NHRepOk r ns (nhDegs ns) res ∧ ∀ k ≤ r, nhRepComp ns res k = MvPolynomial.homogeneousComponent k
                  (p0 + (es.map fun p => MvPolynomial.C p.2 * (uEvalList origPref).getD p.1 0).sum) := by
              intro es; induction es with
              | nil => intro acc p0 _ hacc hpa; simpa using ⟨hacc, hpa⟩
              | cons e es ihes =>
                  intro acc p0 hes hacc hpa; have hr_e := hreps e.1 (hes e List.mem_cons_self)
                  have hd : degs = nhDegs ns := hinv.degs_eq
                  have hadd_ok := nhAddRep_ok hacc (nhSmulRep_ok e.2 (hd ▸ hr_e.1))
                  have hadd_eq : ∀ k ≤ r, nhRepComp ns
                      (nhAddRep acc (nhSmulRep e.2 (reps.getD e.1 nhZeroRep))) k =
                      MvPolynomial.homogeneousComponent k
                        (p0 + MvPolynomial.C e.2 * (uEvalList origPref).getD e.1 0) := fun k hkr => by
                    rw [nhRepComp_add, nhRepComp_smul, hpa k hkr, hr_e.2 k hkr, map_add,
                      MvPolynomial.homogeneousComponent_C_mul]
                  simpa [List.foldl_cons, add_assoc] using
                    ihes (nhAddRep acc (nhSmulRep e.2 (reps.getD e.1 nhZeroRep)))
                      (p0 + MvPolynomial.C e.2 * (uEvalList origPref).getD e.1 0)
                      (fun p hp => hes p (List.mem_cons_of_mem e hp)) hadd_ok hadd_eq
            have hres := hfold nd.edges nhZeroRep 0 hch (nhZeroRep_ok _ _) (fun k _ => by simp [nhRepComp_zero])
            exact ⟨⟨[], by simp⟩, nhInvariant_canon hinv, hres.1,
              fun k hkr => by rw [UCircNode.evalStep, hk, hres.2 k hkr, zero_add]⟩
        | prod =>
            have hfold : ∀ (es : List (ℕ × R)) (accNs : List (UCircNode R n)) (accR : NHRep R n)
                (p0 : MvPolynomial (Fin n) R), (∀ p ∈ es, p.1 < reps.length) →
                NHInvariant n r accNs (nhDegs accNs) dummies → NHRepOk r accNs (nhDegs accNs) accR →
                (∀ k ≤ r, nhRepComp accNs accR k = MvPolynomial.homogeneousComponent k p0) →
                (∃ extA, accNs = ns ++ extA) →
                let res := es.foldl (fun (acc : List (UCircNode R n) × NHRep R n) p =>
                  nhMulTwo hn r acc.2 (nhSmulRep p.2 (reps.getD p.1 nhZeroRep)) acc.1 dummies) (accNs, accR)
                (∃ ext, res.1 = accNs ++ ext ∧ ext.length ≤ 3 * es.length * r ^ 2) ∧
                NHInvariant n r res.1 (nhDegs res.1) dummies ∧ NHRepOk r res.1 (nhDegs res.1) res.2 ∧
                ∀ k ≤ r, nhRepComp res.1 res.2 k = MvPolynomial.homogeneousComponent k
                  (p0 * (es.map fun p => MvPolynomial.C p.2 * (uEvalList origPref).getD p.1 0).prod) := by
              intro es; induction es with
              | nil =>
                  intro accNs accR p0 _ haccI haccO haccP _
                  refine ⟨⟨[], by simp, by simp⟩, haccI, haccO, fun k hk => by simpa using haccP k hk⟩
              | cons e es ihes =>
                  intro accNs accR p0 hes haccI haccO haccP ⟨extA, hextA⟩
                  have hr_e := hreps e.1 (hes e List.mem_cons_self)
                  have hm2 := nhMulTwo_spec hn accR (nhSmulRep e.2 (reps.getD e.1 nhZeroRep))
                    accNs (nhDegs accNs) dummies haccI haccO
                    (by rw [hextA]; exact nhRepOk_extend hinv.degs_eq rfl (nhSmulRep_ok e.2 hr_e.1)) p0
                    (MvPolynomial.C e.2 * (uEvalList origPref).getD e.1 0) haccP fun k hkr => by
                      rw [nhRepComp_smul, hextA, nhRepComp_extend hr_e.1 k hkr, hr_e.2 k hkr,
                        MvPolynomial.homogeneousComponent_C_mul]
                  dsimp only at hm2; obtain ⟨⟨extM, hextM, hextM_len⟩, hinvM, hokM, hpM⟩ := hm2
                  set pairM := nhMulTwo hn r accR (nhSmulRep e.2 (reps.getD e.1 nhZeroRep)) accNs dummies
                  have ih2 := ihes pairM.1 pairM.2 (p0 * (MvPolynomial.C e.2 * (uEvalList origPref).getD e.1 0))
                    (fun p hp => hes p (List.mem_cons_of_mem e hp)) hinvM hokM hpM
                    ⟨extA ++ extM, by rw [hextM, hextA, List.append_assoc]⟩
                  dsimp only at ih2; obtain ⟨⟨extR, hextR, hextR_len⟩, hinvR, hokR, hpR⟩ := ih2
                  have hpair : nhMulTwo hn r accR (nhSmulRep e.2 (reps.getD e.1 nhZeroRep)) accNs dummies =
                      (pairM.1, pairM.2) := rfl
                  refine ⟨⟨extM ++ extR, by rw [List.foldl_cons, hpair, hextR, hextM, List.append_assoc], ?_⟩,
                    hinvR, hokR, ?_⟩
                  · rw [List.length_append, List.length_cons]
                    calc extM.length + extR.length ≤ 3 * r ^ 2 + 3 * es.length * r ^ 2 :=
                          Nat.add_le_add hextM_len hextR_len
                      _ = 3 * (es.length + 1) * r ^ 2 := by ring
                  · rw [List.foldl_cons, hpair]; simpa [List.prod_cons, mul_assoc] using hpR
            have hres := hfold nd.edges ns nhOneRep 1 hch (nhInvariant_canon hinv) (nhOneRep_ok _ _)
              (fun k _ => by
                rw [nhRepComp_one]; cases k with
                | zero => simp
                | succ k' =>
                    simp [MvPolynomial.homogeneousComponent_eq_zero (k' + 1) (1 : MvPolynomial (Fin n) R) (by simp)])
              ⟨[], by simp⟩
            simpa [UCircNode.evalStep, hk, one_mul] using hres
      dsimp only at hnd_step; set repPair : List (UCircNode R n) × NHRep R n := match nd.kind with
        | .constOne => (ns, nhOneRep) | .var i => (ns, nhVarRep i)
        | .sum => (ns, nd.edges.foldl (fun acc p => nhAddRep acc (nhSmulRep p.2 (reps.getD p.1 nhZeroRep))) nhZeroRep)
        | .prod => nd.edges.foldl (fun (acc : List (UCircNode R n) × NHRep R n) p =>
            nhMulTwo hn r acc.2 (nhSmulRep p.2 (reps.getD p.1 nhZeroRep)) acc.1 dummies) (ns, nhOneRep)
      obtain ⟨⟨ext1, hext1, hext1_len⟩, hinv1, hok1, hcomp1⟩ := hnd_step
      have hreps1 : ∀ v < (reps ++ [repPair.2]).length,
          NHRepOk r repPair.1 (nhDegs repPair.1) ((reps ++ [repPair.2]).getD v nhZeroRep) ∧
          ∀ k ≤ r, nhRepComp repPair.1 ((reps ++ [repPair.2]).getD v nhZeroRep) k =
            MvPolynomial.homogeneousComponent k ((uEvalList (origPref ++ [nd])).getD v 0) := fun v hv => by
        rw [List.length_append, List.length_singleton] at hv; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · have hget_r : (reps ++ [repPair.2]).getD v nhZeroRep = reps.getD v nhZeroRep := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]; rfl
          rw [hget_r, uCircEvalWires_append_eq origPref [nd] (by omega)]; obtain ⟨hokv, hcv⟩ := hreps v hlt
          exact ⟨by rw [hext1]; exact nhRepOk_extend hinv.degs_eq rfl hokv,
            fun k hkr => by rw [hext1, nhRepComp_extend hokv k hkr]; exact hcv k hkr⟩
        · have hget_r : (reps ++ [repPair.2]).getD reps.length nhZeroRep = repPair.2 := by
            simp [List.getD_eq_getElem?_getD]
          rw [hget_r, hlen, uEvalList_snoc_self]; exact ⟨hok1, hcomp1⟩
      have ih := nhCompileNodes_spec hn rest (origPref ++ [nd]) repPair.1 (nhDegs repPair.1) dummies
        (reps ++ [repPair.2]) (by simp [hlen])
        (by simpa [List.length_append, List.length_singleton] using hval.2) hinv1 hreps1
      dsimp only at ih; obtain ⟨hlen2, ⟨ext2, hext2, hext2_len⟩, hinv2, hcomp2⟩ := ih
      have hdef : nhCompileNodes hn r (nd :: rest) (ns, dummies, reps) =
          nhCompileNodes hn r rest (repPair.1, dummies, reps ++ [repPair.2]) := rfl
      refine ⟨by rw [hdef, hlen2]; simp; omega, ⟨ext1 ++ ext2, by rw [hdef, hext2, hext1, List.append_assoc],
          by simp only [List.map_cons, List.sum_cons, List.length_append]; nlinarith⟩,
        by rw [hdef]; exact hinv2, fun v hv => ?_⟩
      rw [hdef]; have hc := hcomp2 v (hdef ▸ hv); simp only [List.append_assoc] at hc; exact hc

private theorem raz_prop_2_3_normalHomogForm_core {R : Type} [CommRing R] {n m r : ℕ}
    (hr : 1 ≤ r) (hn : 1 ≤ n) (Φ : UArithCircuit R n m) (hWF : Φ.WellFormed = true)
    (hhom : ∀ j : Fin m, MvPolynomial.IsHomogeneous (Φ.toMvPolyVec j) r) :
    ∃ Ψ : UArithCircuit R n m, InNormalHomogForm Ψ.toGraph r ∧ Ψ.nodes.length ≤ n + 3 * r + 3 * Φ.size * r ^ 2 + m ∧
      Ψ.nodes.countP isNonVarNode ≤ 3 * r + 3 * Φ.size * r ^ 2 + m ∧
      ∀ j : Fin m, Ψ.toMvPolyVec j = Φ.toMvPolyVec j := by
  classical
  let initVars : List (UCircNode R n) := (List.finRange n).map fun i => ⟨.var i, []⟩
  let st0 := nhInitDummies r (initVars, fun _ => 0)
  obtain ⟨hst0_len, hinv0⟩ := nhInitDummies_spec (R := R) hn r initVars rfl
  have hst0_nv := nhInitDummies_nonvar (R := R) r initVars rfl
  have hWF' := hWF; simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, Bool.and_eq_true,
    UArithCircuit.toGraph, List.all_eq_true, List.mem_finRange, true_implies] at hWF'
  have hcomp := nhCompileNodes_spec hn Φ.nodes [] st0.1 (nhDegs st0.1) st0.2 [] rfl
    (by simpa using hWF'.1) hinv0 (fun v hv => by cases hv)
  dsimp only at hcomp; obtain ⟨hcomp_len, ⟨extC, hextC, hextC_len⟩, hinvC, hrepsC⟩ := hcomp
  set comp := nhCompileNodes hn r Φ.nodes (st0.1, st0.2, [])
  let outFn (j : Fin m) := nhNodeForDeg hn st0.2 (comp.2.getD (Φ.outputs j) nhZeroRep) r
  let outNodes := (List.finRange m).map outFn
  let Ψ : UArithCircuit R n m := { nodes := comp.1 ++ outNodes, outputs := fun j => comp.1.length + j.val }
  let gOf (nd : UCircNode R n) : UGraphNode n := ⟨nd.kind, nd.edges.map Prod.fst⟩
  have hout_spec : ∀ j : Fin m, let nd := outFn j; nd.kind = .sum ∧ (∀ p ∈ nd.edges, p.1 < comp.1.length ∧
      ∃ ndu, comp.1[p.1]? = some ndu ∧ (ndu.kind = .prod ∨ ∃ i, ndu.kind = .var i)) ∧ nd.edges ≠ [] ∧
      (∀ p ∈ nd.edges, (nhDegs comp.1).getD p.1 0 = r) ∧
      nd.evalStep MvPolynomial.C MvPolynomial.X (uEvalList comp.1) =
        MvPolynomial.homogeneousComponent r (Φ.toMvPolyVec j) := fun j => by
    have hj_lt : Φ.outputs j < comp.2.length := by
      have h := decide_eq_true_eq.mp (hWF'.2 j)
      simp only [List.length_map, List.length_nil, zero_add] at h hcomp_len ⊢; omega
    have hrj := hrepsC (Φ.outputs j) hj_lt; have hs := nhNodeForDeg_spec hn hr le_rfl hinvC hrj.1
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, by rw [hs.2.2.2.2, hrj.2 r le_rfl]; rfl⟩
  have hdegsΨ_ext : ∀ v < comp.1.length, Ψ.toGraph.syntacticDeg v = (nhDegs comp.1).getD v 0 :=
    fun v hv => nhDegs_append_eq comp.1 outNodes hv
  have hΨ_valid : uGraphNodesValidFrom 0 Ψ.toGraph.nodes = true := by
    simp only [Ψ, UArithCircuit.toGraph, List.map_append, uGraphNodesValidFrom_append, hinvC.nodes_valid, Bool.true_and]
    have hval_suff : ∀ (k : ℕ) (xs : List (Fin m)), comp.1.length ≤ k →
        uGraphNodesValidFrom k ((xs.map outFn).map gOf) = true := by
      intro k xs hk; induction xs generalizing k with
      | nil => rfl
      | cons j xs ih =>
          simp only [List.map_cons, uGraphNodesValidFrom, Bool.and_eq_true, gOf, UGraphNode.valid, (hout_spec j).1,
            List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂, Bool.true_and]
          exact ⟨fun p hp => Nat.lt_of_lt_of_le ((hout_spec j).2.1 p hp).1 hk, ih (k + 1) (by omega)⟩
    simpa [outNodes, gOf] using hval_suff comp.1.length (List.finRange m) le_rfl
  have hΨ_wf : Ψ.toGraph.WellFormed = true := by
    simp only [UArithGraph.WellFormed, Bool.and_eq_true, hΨ_valid, List.all_eq_true, List.mem_finRange,
      decide_eq_true_eq, true_implies, true_and]
    intro j; simp only [Ψ, UArithCircuit.toGraph, List.length_map, List.length_append, outNodes, List.length_finRange]
    exact Nat.add_lt_add_left j.isLt _
  have hout_deg : ∀ j : Fin m, Ψ.toGraph.syntacticDeg (comp.1.length + j.val) = r := fun j => by
    have hj_lt : comp.1.length + j.val < Ψ.toGraph.nodes.length := by simp [Ψ, UArithCircuit.toGraph, outNodes]
    rw [uGraphSyntacticDeg_step_prefix Ψ.toGraph _ hj_lt,
      show (Ψ.toGraph.nodes[comp.1.length + j.val]'hj_lt) = gOf (outFn j)
        by simp [Ψ, UArithCircuit.toGraph, outNodes, gOf]]
    refine nhNodeForDeg_deg _ _ (hout_spec j).1 r
      (by simpa [gOf, ne_eq, List.map_eq_nil_iff] using (hout_spec j).2.2.1) fun u hu => ?_
    rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
    rw [uGraphSyntacticDeg_take Ψ.toGraph hj_lt (Nat.lt_of_lt_of_le ((hout_spec j).2.1 p hp).1 (Nat.le_add_right _ _)),
      hdegsΨ_ext p.1 ((hout_spec j).2.1 p hp).1]
    exact (hout_spec j).2.2.2.1 p hp
  have hgmem : ∀ {nd}, nd ∈ Ψ.toGraph.nodes →
      (∃ nd0 ∈ comp.1, nd = gOf nd0) ∨ (∃ j : Fin m, nd = gOf (outFn j)) := fun hnd => by
    simp only [Ψ, UArithCircuit.toGraph, List.mem_map, List.mem_append] at hnd; rcases hnd with ⟨nd0, h0 | h0, rfl⟩
    · exact Or.inl ⟨nd0, h0, rfl⟩
    · rcases List.mem_map.mp h0 with ⟨j, _, rfl⟩; exact Or.inr ⟨j, rfl⟩
  have hinh : InNormalHomogForm Ψ.toGraph r := by
    refine ⟨hΨ_wf, hr, ⟨?_, hout_deg⟩, ?_, ?_, ?_,
      fun j => ⟨gOf (outFn j), by simp [Ψ, UArithCircuit.toGraph, outNodes, gOf], (hout_spec j).1⟩, ?_⟩
    · intro nd hnd hks; rcases hgmem hnd with ⟨nd0, h0, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨hed, d, _, _, hdegs⟩ := hinvC.sum_spec nd0 h0 hks
        refine ⟨d, fun u hu => ?_⟩; rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
        obtain ⟨ndu, hndu, _⟩ := hed p hp; rw [hdegsΨ_ext p.1 (list_lt_of_getElem?_some hndu)]; exact hdegs p hp
      · refine ⟨r, fun u hu => ?_⟩; rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
        rw [hdegsΨ_ext p.1 ((hout_spec j).2.1 p hp).1]; exact (hout_spec j).2.2.2.1 p hp
    · intro nd hnd; rcases hgmem hnd with ⟨nd0, h0, rfl⟩ | ⟨j, rfl⟩
      · exact hinvC.no_constOne nd0 h0
      · change (outFn j).kind ≠ .constOne; rw [(hout_spec j).1]; simp
    · intro nd hnd hkp; rcases hgmem hnd with ⟨nd0, h0, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨hlen2, hed⟩ := hinvC.prod_spec nd0 h0 hkp; refine ⟨by simpa [gOf] using hlen2, fun u hu => ?_⟩
        rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; obtain ⟨ndu, hndu, hkus⟩ := hed p hp; refine ⟨gOf ndu, ?_, hkus⟩
        simp only [Ψ, UArithCircuit.toGraph, List.map_append]
        rw [List.getElem?_append_left (by simp [list_lt_of_getElem?_some hndu]), List.getElem?_map, hndu]; rfl
      · change (outFn j).kind = .prod at hkp; rw [(hout_spec j).1] at hkp; simp at hkp
    · intro nd hnd hks; rcases hgmem hnd with ⟨nd0, h0, rfl⟩ | ⟨j, rfl⟩
      · intro u hu; rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
        obtain ⟨ndu, hndu, hku⟩ := (hinvC.sum_spec nd0 h0 hks).1 p hp; refine ⟨gOf ndu, ?_, hku⟩
        simp only [Ψ, UArithCircuit.toGraph, List.map_append]
        rw [List.getElem?_append_left (by simp [list_lt_of_getElem?_some hndu]), List.getElem?_map, hndu]; rfl
      · intro u hu; rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; obtain ⟨hl, ndu, hndu, hku⟩ := (hout_spec j).2.1 p hp
        refine ⟨gOf ndu, ?_, hku⟩
        simp only [Ψ, UArithCircuit.toGraph, List.map_append]
        rw [List.getElem?_append_left (by simp [hl]), List.getElem?_map, hndu]; rfl
    · intro v hv nd hnd hks
      dsimp only [UArithGraph.sumOutCount, Ψ, UArithCircuit.toGraph]; simp only [List.map_map, Function.comp_def]
      have hic : ((comp.1 ++ outNodes).map fun x => (x.edges.map Prod.fst).count v).sum =
          internalCount comp.1 v + internalCount outNodes v := by
        rw [← internalCount_append]; simp [internalCount]
      have hc2_0 : (∀ j : Fin m, ∀ p ∈ (outFn j).edges, p.1 ≠ v) → internalCount outNodes v = 0 := fun hne => by
        simp only [internalCount, outNodes, List.map_map, Function.comp_def, List.sum_eq_zero_iff,
          List.mem_map, List.mem_finRange, true_and, forall_exists_index]
        rintro _ j rfl; exact List.count_eq_zero.mpr fun hm => let ⟨p, hp, hpe⟩ := List.mem_map.mp hm; hne j p hp hpe
      rw [hic]; simp only [Ψ, UArithCircuit.toGraph, List.length_map, List.length_append] at hv
      rcases Nat.lt_or_ge v comp.1.length with hv0 | hv0
      · simp only [Ψ, UArithCircuit.toGraph, List.getElem?_map, List.getElem?_append_left hv0,
          Option.map_eq_some_iff] at hnd
        rcases hnd with ⟨nd0, hnd0', rfl⟩
        have hc2 := hc2_0 fun j p hp hpe => by
          obtain ⟨_, ndu, hndu, hku⟩ := (hout_spec j).2.1 p hp; subst hpe; rw [hnd0'] at hndu
          have h1 := Option.some.inj hndu; rw [← h1] at hku
          rcases hku with hk | ⟨_, hk⟩ <;> simp at hks <;> simp [hks] at hk
        have hout_f : ((List.finRange m).filter fun j => comp.1.length + j.val = v) = [] :=
          List.filter_eq_nil_iff.mpr fun j _ => by simp; omega
        rw [hc2, hout_f]; simpa [internalCount] using hinvC.sum_out_le v hv0 nd0 hnd0' hks
      · have hc1 := internalCount_eq_zero_of_valid 0 comp.1 hinvC.nodes_valid v (by omega)
        have hc2 := hc2_0 fun j p hp _ => by have := ((hout_spec j).2.1 p hp).1; omega
        have hlen_le : ((List.finRange m).filter fun j => comp.1.length + j.val = v).length ≤ 1 := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
          exact Finset.card_le_one.mpr fun a ha b hb => by
            simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
            exact Fin.ext (by omega)
        rw [hc1, hc2]; omega
  have hsz : (Φ.nodes.map fun nd => nd.edges.length).sum = Φ.size := by
    simp [UArithCircuit.size, UArithGraph.size, UArithCircuit.toGraph, List.map_map, Function.comp_def]
  rw [hsz] at hextC_len; have hst0_len' : st0.1.length ≤ n + 3 * r := hst0_len
  have hst0_nv' : st0.1.countP isNonVarNode ≤ 3 * r := hst0_nv
  have hΨ_len : Ψ.nodes.length ≤ n + 3 * r + 3 * Φ.size * r ^ 2 + m := by
    simp only [Ψ, List.length_append, hextC, outNodes, List.length_map, List.length_finRange]; omega
  have hΨ_nv : Ψ.nodes.countP isNonVarNode ≤ 3 * r + 3 * Φ.size * r ^ 2 + m := by
    simp only [Ψ, List.countP_append, hextC]; have h1 := List.countP_le_length (p := isNonVarNode) (l := extC)
    have h2 := List.countP_le_length (p := isNonVarNode) (l := outNodes)
    have hout_len : outNodes.length = m := (by simp [outNodes]); omega
  refine ⟨Ψ, hinh, hΨ_len, hΨ_nv, fun j => ?_⟩
  have hj_out : j.val < outNodes.length := by simp [outNodes]
  have hsplit : comp.1 ++ outNodes = (comp.1 ++ outNodes.take j.val ++ [outFn j]) ++ outNodes.drop (j.val + 1) := by
    have ht := List.take_succ_eq_append_getElem hj_out
    rw [show outNodes[j.val]'hj_out = outFn j by simp [outNodes]] at ht
    conv_lhs => rw [← List.take_append_drop (j.val + 1) outNodes, ht]
    simp [List.append_assoc]
  have hlt1 : comp.1.length + j.val < (comp.1 ++ outNodes.take j.val ++ [outFn j]).length := by
    simp [List.length_take_of_le hj_out.le]
  have hlen_pref : (comp.1 ++ outNodes.take j.val).length = comp.1.length + j.val := by
    simp [List.length_take_of_le hj_out.le]
  change (uEvalList (comp.1 ++ outNodes)).getD (comp.1.length + j.val) 0 = Φ.toMvPolyVec j
  conv_lhs => rw [hsplit]
  rw [uCircEvalWires_append_eq _ _ hlt1, ← hlen_pref, uEvalList_snoc_self]
  have hcongr : (outFn j).evalStep MvPolynomial.C MvPolynomial.X (uEvalList (comp.1 ++ outNodes.take j.val)) =
      (outFn j).evalStep MvPolynomial.C MvPolynomial.X (uEvalList comp.1) := by
    rw [uCircEvalStep_sum _ _ _ _ (hout_spec j).1, uCircEvalStep_sum _ _ _ _ (hout_spec j).1]
    exact congrArg List.sum (List.map_congr_left fun p hp =>
      by rw [uCircEvalWires_append_eq comp.1 (outNodes.take j.val) ((hout_spec j).2.1 p hp).1])
  rw [hcongr, (hout_spec j).2.2.2.2]; exact MvPolynomial.homogeneousComponent_eq_self (hhom j)

/-- **Raz Proposition 2.3 (`raz_prop_2_3_normalHomogForm`):**
Every well-formed circuit `Φ` of size `s` computing `m` homogeneous polynomials of degree `r ≥ 1`
over `n ≥ 1` variables compiles into an equivalent circuit `Ψ` in `InNormalHomogForm` of degree `r`
with `Ψ.nodes.length ≤ n + 3 * r + 3 * Φ.size * r ^ 2 + m` nodes. -/
theorem raz_prop_2_3_normalHomogForm {R : Type} [CommRing R] {n m r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (Φ : UArithCircuit R n m) (hWF : Φ.WellFormed = true)
    (hhom : ∀ j : Fin m, MvPolynomial.IsHomogeneous (Φ.toMvPolyVec j) r) :
    ∃ Ψ : UArithCircuit R n m, InNormalHomogForm Ψ.toGraph r ∧ Ψ.nodes.length ≤ n + 3 * r + 3 * Φ.size * r ^ 2 + m ∧
      ∀ j : Fin m, Ψ.toMvPolyVec j = Φ.toMvPolyVec j := by
  obtain ⟨Ψ, h1, h2, _, h4⟩ := raz_prop_2_3_normalHomogForm_core hr hn Φ hWF hhom; exact ⟨Ψ, h1, h2, h4⟩

/-- Predicate returning `true` iff `nd` is not a variable leaf. -/
def UGraphNode.isNonVar {n : ℕ} (nd : UGraphNode n) : Bool :=
  match nd.kind with
  | .var _ => false
  | _ => true

/-- Variant of `raz_prop_2_3_normalHomogForm` also bounding non-variable nodes by
`3 * r + 3 * Φ.size * r ^ 2 + m` (independent of `n`). -/
theorem raz_prop_2_3_normalHomogForm_nonvar {R : Type} [CommRing R] {n m r : ℕ}
    (hr : 1 ≤ r) (hn : 1 ≤ n) (Φ : UArithCircuit R n m) (hWF : Φ.WellFormed = true)
    (hhom : ∀ j : Fin m, MvPolynomial.IsHomogeneous (Φ.toMvPolyVec j) r) :
    ∃ Ψ : UArithCircuit R n m, InNormalHomogForm Ψ.toGraph r ∧ Ψ.nodes.length ≤ n + 3 * r + 3 * Φ.size * r ^ 2 + m ∧
      Ψ.toGraph.nodes.countP UGraphNode.isNonVar ≤ 3 * r + 3 * Φ.size * r ^ 2 + m ∧
      ∀ j : Fin m, Ψ.toMvPolyVec j = Φ.toMvPolyVec j := by
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := raz_prop_2_3_normalHomogForm_core hr hn Φ hWF hhom; refine ⟨Ψ, h1, h2, ?_, h4⟩
  have hfn : (UGraphNode.isNonVar ∘ fun nd : UCircNode R n => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n)) =
      isNonVarNode := rfl
  rw [UArithCircuit.toGraph, List.countP_map, hfn]; exact h3

/-! ### Part 3B: Homogeneous Monomial Support Cardinality Bound (`Nat.choose (n + r - 1) r`) -/

/-- Prepend exponent `c` at coordinate `0` of a monomial over `Fin n`. -/
noncomputable def finsCons {n : ℕ} (c : ℕ) (m : Fin n →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.cons c m

@[simp] private theorem finsCons_zero {n : ℕ} (c : ℕ) (m : Fin n →₀ ℕ) :
    finsCons c m 0 = c := Finsupp.cons_zero c m

@[simp] private theorem finsCons_succ {n : ℕ} (c : ℕ) (m : Fin n →₀ ℕ) (i : Fin n) :
    finsCons c m i.succ = m i := Finsupp.cons_succ i c m

private noncomputable def finsTail {n : ℕ} (m : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m i.succ)

private theorem finsCons_self {n : ℕ} (m : Fin (n + 1) →₀ ℕ) :
    finsCons (m 0) (finsTail m) = m := by
  ext j
  refine Fin.cases (by simp) (fun i => by simp [finsTail]) j

private theorem finsCons_sum {n : ℕ} (c : ℕ) (m : Fin n →₀ ℕ) :
    (∑ i : Fin (n + 1), finsCons c m i) = c + ∑ i : Fin n, m i := by
  rw [Fin.sum_univ_succ]; simp

private noncomputable def homogMonomFinset : (n r : ℕ) → Finset (Fin n →₀ ℕ)
  | 0, 0 => {0}
  | 0, _ + 1 => ∅
  | n + 1, r => (Finset.range (r + 1)).biUnion fun c =>
      (homogMonomFinset n (r - c)).image (finsCons c)

private theorem hockeyStick_choose (k : ℕ) :
    ∀ r : ℕ, ∑ j ∈ Finset.range (r + 1), Nat.choose (k + j) j = Nat.choose (k + 1 + r) r
  | 0 => by simp
  | r + 1 => by
      rw [Finset.sum_range_succ, hockeyStick_choose k r,
        show k + 1 + (r + 1) = (k + 1 + r).succ by omega, show r + 1 = r.succ by rfl,
        Nat.choose_succ_succ, show k + (r + 1) = k + 1 + r by omega]

private theorem homogMonomFinset_card_le :
    ∀ (n r : ℕ), 1 ≤ n → (homogMonomFinset n r).card ≤ Nat.choose (n + r - 1) r
  | 0, _, hn => by omega
  | 1, r, _ => by
      dsimp only [homogMonomFinset]; refine (Finset.card_biUnion_le).trans ?_; rw [Finset.sum_range_succ]
      have h0 : ∑ c ∈ Finset.range r, ((homogMonomFinset 0 (r - c)).image (finsCons c)).card = 0 :=
        Finset.sum_eq_zero fun c hc => by
          obtain ⟨k, hk⟩ : ∃ k, r - c = k + 1 := ⟨r - c - 1, by have := Finset.mem_range.mp hc; omega⟩
          simp [hk, homogMonomFinset]
      rw [h0, zero_add, Nat.sub_self]; simp [homogMonomFinset]
  | n + 2, r, _ => by
      dsimp only [homogMonomFinset]; refine (Finset.card_biUnion_le).trans ?_
      have h1 : ∀ c ∈ Finset.range (r + 1), ((homogMonomFinset (n + 1) (r - c)).image (finsCons c)).card ≤
            Nat.choose (n + (r - c)) (r - c) := fun c _ => (Finset.card_image_le).trans <| by
        simpa [show n + 1 + (r - c) - 1 = n + (r - c) by omega] using
          homogMonomFinset_card_le (n + 1) (r - c) (by omega)
      refine (Finset.sum_le_sum h1).trans ?_
      have hrefl := Finset.sum_range_reflect (fun c => Nat.choose (n + c) c) (r + 1)
      have hcon : ∑ j ∈ Finset.range (r + 1), Nat.choose (n + (r + 1 - 1 - j)) (r + 1 - 1 - j) =
          ∑ j ∈ Finset.range (r + 1), Nat.choose (n + (r - j)) (r - j) := Finset.sum_congr rfl fun j _ => by simp
      rw [← hcon, hrefl]; simpa [show n + 2 + r - 1 = n + 1 + r by omega] using (hockeyStick_choose n r).le

private theorem mem_homogMonomFinset_iff :
    ∀ {n r : ℕ} (m : Fin n →₀ ℕ), m ∈ homogMonomFinset n r ↔ (∑ i : Fin n, m i) = r
  | 0, 0, m => by simp [homogMonomFinset, Subsingleton.elim m 0]
  | 0, r + 1, _ => by simp [homogMonomFinset]
  | n + 1, r, m => by
      simp only [homogMonomFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]; constructor
      · rintro ⟨c, _, m', hm', rfl⟩; rw [finsCons_sum, (mem_homogMonomFinset_iff m').mp hm']; omega
      · intro hsum; refine ⟨m 0, ?_, finsTail m, (mem_homogMonomFinset_iff (finsTail m)).mpr ?_, finsCons_self m⟩
        · have := Finset.single_le_sum (f := fun i : Fin (n + 1) => m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
          omega
        · have h1 := finsCons_sum (m 0) (finsTail m); rw [finsCons_self m] at h1; omega

/-- Every homogeneous polynomial `H` of degree `d ≤ r₀` over `n ≥ 1` variables has at most
`Nat.choose (n + r₀ - 1) r₀` nonzero monomials in its support. -/
theorem isHomogeneous_support_card_le {R : Type} [CommRing R] {n d r₀ : ℕ}
    (hn : 1 ≤ n) (hdr : d ≤ r₀) {H : MvPolynomial (Fin n) R} (hH : H.IsHomogeneous d) :
    H.support.card ≤ Nat.choose (n + r₀ - 1) r₀ := by
  have hsub : H.support ⊆ homogMonomFinset n d := fun m hm => by
    rw [mem_homogMonomFinset_iff]
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hH (MvPolynomial.mem_support_iff.mp hm)
  refine ((Finset.card_le_card hsub).trans (homogMonomFinset_card_le n d hn)).trans ?_
  have h1 := Nat.choose_symm (n := n + d - 1) (k := d) (by omega)
  have h2 := Nat.choose_symm (n := n + r₀ - 1) (k := r₀) (by omega); rw [show n + d - 1 - d = n - 1 by omega] at h1
  rw [show n + r₀ - 1 - r₀ = n - 1 by omega] at h2; rw [← h1, ← h2]; exact Nat.choose_le_choose (n - 1) (by omega)

/-! ### Part 3C: Normal-Depth-4 Form & `[r/3, 2r/3]` Cut Decomposition (Def 2.6 & Prop 2.7) -/

/-- `G` is in **Normal-Depth-4-Form** of degree `r ≥ 3` (Definition 2.6 of Raz 2010): a tree
(`sumOutCount ≤ 1`) with a single `.sum` output at depth `4`, alternating `.var → .prod (≤ 2r/3) →
.sum → .prod (fanin 2) → .sum (output)` layers where every leaf-to-output path has exact length
`4` and no `.constOne` leaves appear. -/
def InNormalDepth4Form {n : ℕ} (G : UArithGraph n 1) (r : ℕ) : Prop :=
  G.WellFormed = true ∧ 3 ≤ r ∧ G.IsHomogOfDeg r ∧ G.depth = 4 ∧
  (∀ nd ∈ G.nodes, nd.kind ≠ .constOne) ∧
  (∀ v < G.nodes.length, G.sumOutCount v ≤ 1) ∧
  G.nodeDepths.getD (G.outputs 0) 0 = 4 ∧
  (∀ v < G.nodes.length, ∀ nd, G.nodes[v]? = some nd → let dv := G.nodeDepths.getD v 0
    (dv = 0 ∧ ∃ i, nd.kind = .var i) ∨
    (dv = 1 ∧ nd.kind = .prod ∧ nd.children ≠ [] ∧ G.syntacticDeg v ≤ 2 * r / 3 ∧
      ∀ u ∈ nd.children, G.nodeDepths.getD u 0 = 0) ∨
    (dv = 2 ∧ nd.kind = .sum ∧ nd.children ≠ [] ∧ ∀ u ∈ nd.children, G.nodeDepths.getD u 0 = 1) ∨
    (dv = 3 ∧ nd.kind = .prod ∧ nd.children.length = 2 ∧ ∀ u ∈ nd.children, G.nodeDepths.getD u 0 = 2) ∨
    (dv = 4 ∧ v = G.outputs 0 ∧ nd.kind = .sum ∧ nd.children ≠ [] ∧ ∀ u ∈ nd.children, G.nodeDepths.getD u 0 = 3))

private noncomputable def monomToVars {n : ℕ} (m : Fin n →₀ ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (m i) i

private theorem monomToVars_len {n : ℕ} (m : Fin n →₀ ℕ) : (monomToVars m).length = ∑ i : Fin n, m i := by
  simp only [monomToVars, List.length_flatMap, List.length_replicate]; exact list_sum_map_finRange n m

private theorem list_prod_replicate_map {α M : Type} [CommMonoid M] (f : α → M) (e : α → ℕ) :
    ∀ xs : List α, ((xs.flatMap fun i => List.replicate (e i) i).map f).prod = (xs.map fun i => f i ^ e i).prod
  | [] => by simp
  | x :: xs => by simp [List.flatMap_cons, list_prod_replicate_map f e xs]

private theorem list_prod_map_finRange {M : Type} [CommMonoid M] :
    ∀ (n : ℕ) (f : Fin n → M), ((List.finRange n).map f).prod = ∏ i : Fin n, f i
  | 0, _ => by simp
  | n + 1, f => by
      simp only [List.finRange_succ, List.map_cons, List.map_map, Function.comp_def, List.prod_cons, Fin.prod_univ_succ]
      exact congrArg (f 0 * ·) (list_prod_map_finRange n fun i => f i.succ)

private theorem monomToVars_prod {R : Type} [CommRing R] {n : ℕ} (m : Fin n →₀ ℕ) :
    ((monomToVars m).map fun i => (MvPolynomial.X i : MvPolynomial (Fin n) R)).prod = MvPolynomial.monomial m 1 := by
  rw [monomToVars, list_prod_replicate_map, list_prod_map_finRange n]
  have h1 : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ m i) =
      ∏ i : Fin n, MvPolynomial.monomial (Finsupp.single i (m i)) (1 : R) :=
    Finset.prod_congr rfl fun i _ => by simp [MvPolynomial.X_pow_eq_monomial]
  rw [h1, prod_monomial_one Finset.univ (fun i => Finsupp.single i (m i))]; congr 1; ext j; simp

private def d4ToG {R : Type} {n : ℕ} (ns : List (UCircNode R n)) : List (UGraphNode n) :=
  ns.map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩

private theorem d4_internalCount_ge {R : Type} {n : ℕ} (ns : List (UCircNode R n))
    (h : uGraphNodesValidFrom 0 (d4ToG ns) = true) {v : ℕ} (hv : ns.length ≤ v) :
    internalCount ns v = 0 := internalCount_eq_zero_of_valid 0 ns h v (by omega)

private def d4Depths {R : Type} {n : ℕ} (ns : List (UCircNode R n)) : List ℕ :=
  (⟨d4ToG ns, fun _ => 0⟩ : UArithGraph n 1).nodeDepths

private def d4Degs {R : Type} {n : ℕ} (ns : List (UCircNode R n)) : List ℕ :=
  (⟨d4ToG ns, fun _ => 0⟩ : UArithGraph n 1).syntacticDegWires

private theorem d4Depths_len {R : Type} {n : ℕ} (ns : List (UCircNode R n)) : (d4Depths ns).length = ns.length := by
  simpa [d4Depths, UArithGraph.nodeDepths, d4ToG] using uGraphFoldl_len UGraphNode.depthStep (d4ToG ns) []

private theorem d4Depths_append_left {R : Type} {n : ℕ} (ns ext : List (UCircNode R n))
    {v : ℕ} (hv : v < ns.length) : (d4Depths (ns ++ ext)).getD v 0 = (d4Depths ns).getD v 0 := by
  simpa [d4Depths, UArithGraph.nodeDepths, d4ToG, List.map_append] using
    uGraphFoldl_take_nil UGraphNode.depthStep 0 (d4ToG ns) (d4ToG ext) v (by simpa [d4ToG] using hv)

private theorem d4Degs_append_left {R : Type} {n : ℕ} (ns ext : List (UCircNode R n))
    {v : ℕ} (hv : v < ns.length) : (d4Degs (ns ++ ext)).getD v 0 = (d4Degs ns).getD v 0 := by
  simpa [d4Degs, UArithGraph.syntacticDegWires, d4ToG, List.map_append] using
    uGraphFoldl_take_nil UGraphNode.syntacticDegStep 0 (d4ToG ns) (d4ToG ext) v (by simpa [d4ToG] using hv)

private theorem d4Depths_snoc {R : Type} {n : ℕ} (ns : List (UCircNode R n)) (nd : UCircNode R n) :
    (d4Depths (ns ++ [nd])).getD ns.length 0 = UGraphNode.depthStep (d4Depths ns) ⟨nd.kind, nd.edges.map Prod.fst⟩ := by
  simpa [d4Depths, UArithGraph.nodeDepths, d4ToG, List.map_append] using
    uGraphFoldl_snoc_val_nil UGraphNode.depthStep 0 (d4ToG ns) ⟨nd.kind, nd.edges.map Prod.fst⟩

private theorem d4Degs_snoc {R : Type} {n : ℕ} (ns : List (UCircNode R n)) (nd : UCircNode R n) :
    (d4Degs (ns ++ [nd])).getD ns.length 0 = UGraphNode.syntacticDegStep (d4Degs ns) ⟨nd.kind,
      nd.edges.map Prod.fst⟩ := by
  simpa [d4Degs, UArithGraph.syntacticDegWires, d4ToG, List.map_append] using
    uGraphFoldl_snoc_val_nil UGraphNode.syntacticDegStep 0 (d4ToG ns) ⟨nd.kind, nd.edges.map Prod.fst⟩

private theorem d4_internalCount_snoc {R : Type} {n : ℕ} (ns : List (UCircNode R n))
    (nd : UCircNode R n) (hval : uGraphNodesValidFrom 0 (d4ToG ns) = true) (hed : ∀ p ∈ nd.edges, p.1 < ns.length) :
    internalCount (ns ++ [nd]) ns.length = 0 ∧ ∀ base u, u < base → base ≤ ns.length → (∀ p ∈ nd.edges, base ≤ p.1) →
        internalCount ns u = 0 → internalCount (ns ++ [nd]) u = 0 := by
  refine ⟨?_, ?_⟩
  · rw [internalCount_append, d4_internalCount_ge ns hval le_rfl, zero_add]
    simp only [internalCount, List.map_singleton, List.sum_singleton, List.count_eq_zero, List.mem_map]
    rintro ⟨p, hp, hpe⟩; have := hed p hp; omega
  · intro base u hub hbn hedge hu0; rw [internalCount_append, hu0, zero_add]
    simp only [internalCount, List.map_singleton, List.sum_singleton, List.count_eq_zero, List.mem_map]
    rintro ⟨p, hp, rfl⟩; have := hedge p hp; omega

private def D4LayerProp {R : Type} {n : ℕ} (r : ℕ) (ns : List (UCircNode R n)) (v : ℕ) : Prop :=
  match ns[v]? with
  | none => True
  | some nd =>
      let dv := (d4Depths ns).getD v 0
      (dv = 0 ∧ ∃ i, nd.kind = .var i) ∨
      (dv = 1 ∧ nd.kind = .prod ∧ nd.edges ≠ [] ∧ (d4Degs ns).getD v 0 ≤ 2 * r / 3 ∧
        ∀ p ∈ nd.edges, (d4Depths ns).getD p.1 0 = 0) ∨
      (dv = 2 ∧ nd.kind = .sum ∧ nd.edges ≠ [] ∧ (∃ d0, ∀ p ∈ nd.edges, (d4Degs ns).getD p.1 0 = d0) ∧
        ∀ p ∈ nd.edges, (d4Depths ns).getD p.1 0 = 1) ∨
      (dv = 3 ∧ nd.kind = .prod ∧ nd.edges.length = 2 ∧ ∀ p ∈ nd.edges, (d4Depths ns).getD p.1 0 = 2)

private def D4PrefOk {R : Type} {n : ℕ} (r : ℕ) (ns : List (UCircNode R n)) : Prop :=
  uGraphNodesValidFrom 0 (d4ToG ns) = true ∧ (∀ v < ns.length, D4LayerProp r ns v) ∧ (∀ v < ns.length,
    internalCount ns v ≤ 1)

private theorem d4LayerProp_snoc_left {R : Type} {n : ℕ} (r : ℕ)
    (ns : List (UCircNode R n)) (nd : UCircNode R n) (hval : uGraphNodesValidFrom 0 (d4ToG ns) = true)
    {v : ℕ} (hv : v < ns.length) (hl : D4LayerProp r ns v) : D4LayerProp r (ns ++ [nd]) v := by
  dsimp only [D4LayerProp] at hl ⊢; rw [List.getElem?_append_left hv]
  have hget : ns[v]? = some (ns[v]'hv) := List.getElem?_eq_getElem hv; rw [hget] at hl ⊢
  have hch : ∀ p ∈ (ns[v]'hv).edges, p.1 < ns.length := fun p hp => by
    have hloc := uGraphNodesValidFrom_take_elem (d4ToG ns) 0 v hval (by simpa [d4ToG] using hv)
    simp only [d4ToG, List.getElem_map, UGraphNode.valid, Nat.zero_add, Bool.and_eq_true,
      List.all_eq_true, List.mem_map, decide_eq_true_eq] at hloc
    exact (hloc.2 p.1 ⟨p, hp, rfl⟩).trans hv
  have hdv := d4Depths_append_left ns [nd] hv; have hsv := d4Degs_append_left ns [nd] hv
  have hdc : ∀ p ∈ (ns[v]'hv).edges, (d4Depths (ns ++ [nd])).getD p.1 0 = (d4Depths ns).getD p.1 0 :=
    fun p hp => d4Depths_append_left ns [nd] (hch p hp)
  have hsc : ∀ p ∈ (ns[v]'hv).edges, (d4Degs (ns ++ [nd])).getD p.1 0 = (d4Degs ns).getD p.1 0 :=
    fun p hp => d4Degs_append_left ns [nd] (hch p hp)
  rcases hl with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, ⟨d0, h4⟩, h5⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨by rw [hdv, h1], h2⟩
  · exact Or.inr (Or.inl ⟨by rw [hdv, h1], h2, h3, by rw [hsv]; exact h4, fun p hp => by rw [hdc p hp, h5 p hp]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by rw [hdv, h1], h2, h3,
      ⟨d0, fun p hp => by rw [hsc p hp, h4 p hp]⟩, fun p hp => by rw [hdc p hp, h5 p hp]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [hdv, h1], h2, h3, fun p hp => by rw [hdc p hp, h4 p hp]⟩))

private theorem d4_append_single {R : Type} {n : ℕ} (r : ℕ) (ns : List (UCircNode R n)) (nd : UCircNode R n)
    (hok : D4PrefOk r ns) (hnv : nd.kind = .sum ∨ nd.kind = .prod)
    (hed : ∀ p ∈ nd.edges, p.1 < ns.length ∧ internalCount ns p.1 = 0)
    (hnodup : (nd.edges.map Prod.fst).Nodup) (hprop : D4LayerProp r (ns ++ [nd]) ns.length) :
    D4PrefOk r (ns ++ [nd]) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [d4ToG, List.map_append, List.map_singleton, uGraphNodesValidFrom_append, Bool.and_eq_true,
      uGraphNodesValidFrom, UGraphNode.valid, List.all_eq_true, List.mem_map, decide_eq_true_eq]
    refine ⟨hok.1, ⟨⟨by rcases hnv with hk | hk <;> simp [hk],
      fun u ⟨p, hp, hpe⟩ => hpe ▸ by simpa [d4ToG] using (hed p hp).1⟩, trivial⟩⟩
  · intro v hv; rw [List.length_append, List.length_singleton] at hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
    · exact d4LayerProp_snoc_left r ns nd hok.1 hlt (hok.2.1 v hlt)
    · exact hprop
  · intro v hv; rw [List.length_append, List.length_singleton] at hv; rw [internalCount_append]
    have hic1 : internalCount [nd] v = (nd.edges.map Prod.fst).count v := by simp [internalCount]
    rw [hic1]; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
    · by_cases hmem : v ∈ nd.edges.map Prod.fst
      · rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩; rw [(hed p hp).2, zero_add, hnodup.count]; simp [hmem]
      · rw [List.count_eq_zero.mpr hmem, add_zero]; exact hok.2.2 v hlt
    · have hc0 := d4_internalCount_ge ns hok.1 le_rfl
      have hnm : ns.length ∉ nd.edges.map Prod.fst :=
        fun hm => by rcases List.mem_map.mp hm with ⟨p, hp, hpe⟩; have := (hed p hp).1; omega
      rw [hc0, List.count_eq_zero.mpr hnm]; exact Nat.zero_le _

private theorem d4_append_vars {R : Type} [CommRing R] {n r : ℕ} (ns : List (UCircNode R n)) (vs : List (Fin n)) :
    let ns' := ns ++ vs.map fun i => (⟨.var i, []⟩ : UCircNode R n)
    (D4PrefOk r ns → D4PrefOk r ns') ∧
    (∀ u < ns.length, (d4Depths ns').getD u 0 = (d4Depths ns).getD u 0 ∧ (d4Degs ns').getD u 0 = (d4Degs ns).getD u 0) ∧
    (∀ j (hj : j < vs.length), (d4Depths ns').getD (ns.length + j) 0 = 0 ∧ (d4Degs ns').getD (ns.length + j) 0 = 1 ∧
      (uEvalList ns').getD (ns.length + j) 0 = MvPolynomial.X (vs[j]'hj)) ∧
    (∀ u, internalCount ns' u = internalCount ns u) := by
  induction vs using List.reverseRecOn with
  | nil => simp
  | append_singleton vs i ih =>
      have hsub : vs.map (fun k => (⟨.var k, []⟩ : UCircNode R n)) ++ [⟨.var i, []⟩] =
          (vs ++ [i]).map fun k => ⟨.var k, []⟩ := by simp
      have hlen : (ns ++ vs.map (fun k => (⟨.var k, []⟩ : UCircNode R n))).length = ns.length + vs.length := by simp
      refine ⟨fun hok => ?_, fun u hu => ?_, fun j hj => ?_, fun u => ?_⟩
      · have hok0 := ih.1 hok; set ns0 := ns ++ vs.map fun k => (⟨.var k, []⟩ : UCircNode R n)
        let nv : UCircNode R n := ⟨.var i, []⟩
        have hval' : uGraphNodesValidFrom 0 (d4ToG (ns0 ++ [nv])) = true := by
          rw [d4ToG, List.map_append, List.map_singleton, uGraphNodesValidFrom_append, Bool.and_eq_true]
          exact ⟨hok0.1, by simp [uGraphNodesValidFrom, UGraphNode.valid, nv]⟩
        rw [← hsub, ← List.append_assoc]; refine ⟨hval', fun v hv => ?_, fun v hv => ?_⟩
        · rw [List.length_append, List.length_singleton] at hv; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · exact d4LayerProp_snoc_left r ns0 nv hok0.1 hlt (hok0.2.1 v hlt)
          · dsimp only [D4LayerProp]; rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
            exact Or.inl ⟨by rw [d4Depths_snoc]; simp [UGraphNode.depthStep], i, rfl⟩
        · rw [internalCount_append]
          simp only [internalCount, List.map_singleton, List.sum_singleton, List.map_nil, List.count_nil, add_zero]
          rw [List.length_append, List.length_singleton] at hv; rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · exact hok0.2.2 v hlt
          · have hc0 : internalCount ns0 ns0.length = 0 := d4_internalCount_ge ns0 hok0.1 le_rfl
            change internalCount ns0 ns0.length ≤ 1; omega
      · rw [← hsub, ← List.append_assoc, d4Depths_append_left _ [⟨.var i, []⟩] (by omega),
          d4Degs_append_left _ [⟨.var i, []⟩] (by omega)]; exact ih.2.1 u hu
      · rw [List.length_append, List.length_singleton] at hj; rw [← hsub, ← List.append_assoc]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact ⟨by rw [d4Depths_append_left _ [⟨.var i, []⟩] (by omega)]; exact (ih.2.2.1 j hlt).1,
            by rw [d4Degs_append_left _ [⟨.var i, []⟩] (by omega)]; exact (ih.2.2.1 j hlt).2.1, by
              rw [uCircEvalWires_append_eq _ [⟨.var i, []⟩] (by omega)]
              simpa [List.getElem_append_left hlt] using (ih.2.2.1 j hlt).2.2⟩
        · exact ⟨by rw [← hlen, d4Depths_snoc]; simp [UGraphNode.depthStep],
            by rw [← hlen, d4Degs_snoc]; simp [UGraphNode.syntacticDegStep],
            by rw [← hlen, uEvalList_snoc_self]; simp [UCircNode.evalStep]⟩
      · rw [← hsub, ← List.append_assoc, internalCount_append, ih.2.2.2 u]; simp [internalCount]

private def d4ProdCount {R : Type} {n : ℕ} (ns : List (UCircNode R n)) : ℕ :=
  ns.countP fun nd => decide (nd.kind = .prod)

private def d4EdgeSize {R : Type} {n : ℕ} (ns : List (UCircNode R n)) : ℕ :=
  (ns.map fun nd => nd.edges.length).sum

private def d4AddMonom {R : Type} [One R] {n : ℕ} (ns : List (UCircNode R n)) (vs : List (Fin n)) :
    List (UCircNode R n) × ℕ :=
  ((ns ++ vs.map fun i => ⟨.var i, []⟩) ++ [⟨.prod, (List.range vs.length).map fun j => (ns.length + j, 1)⟩],
    ns.length + vs.length)

private theorem d4AddMonom_spec {R : Type} [CommRing R] {n r : ℕ} (ns : List (UCircNode R n))
    (hok : D4PrefOk r ns) (vs : List (Fin n)) (hne : 1 ≤ vs.length) (hle : vs.length ≤ 2 * r / 3) :
    let res := d4AddMonom ns vs
    (∃ e, res.1 = ns ++ e) ∧ ns.length < res.1.length ∧ res.2 = res.1.length - 1 ∧ D4PrefOk r res.1 ∧
    (d4Depths res.1).getD res.2 0 = 1 ∧ (d4Degs res.1).getD res.2 0 = vs.length ∧
    (uEvalList res.1).getD res.2 0 = (vs.map fun i => (MvPolynomial.X i : MvPolynomial (Fin n) R)).prod ∧
    internalCount res.1 res.2 = 0 ∧ (∀ u < ns.length, internalCount ns u = 0 → internalCount res.1 u = 0) ∧
    d4ProdCount res.1 = d4ProdCount ns + 1 ∧ d4EdgeSize res.1 = d4EdgeSize ns + vs.length := by
  let ns1 := ns ++ vs.map fun i => (⟨.var i, []⟩ : UCircNode R n)
  let np : UCircNode R n := ⟨.prod, (List.range vs.length).map fun j => (ns.length + j, 1)⟩
  have h1 := d4_append_vars (r := r) ns vs; dsimp only at h1
  have hok1 := h1.1 hok; have hns1_len : ns1.length = ns.length + vs.length := by simp [ns1]
  have hed : ∀ p ∈ np.edges, p.1 < ns1.length ∧ internalCount ns1 p.1 = 0 := fun p hp => by
    simp only [np, List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, _, rfl⟩
    exact ⟨by omega, by rw [h1.2.2.2]; exact d4_internalCount_ge ns hok.1 (by omega)⟩
  have hnodup : (np.edges.map Prod.fst).Nodup := by
    simp only [np, List.map_map, Function.comp_def]; exact List.nodup_range.map fun a b h => by omega
  have hne_r : (List.range vs.length).map (ns.length + ·) ≠ [] := fun h => by
    have hl := congrArg List.length h; simp only [List.length_map, List.length_range, List.length_nil] at hl; omega
  have hdep : (d4Depths (ns1 ++ [np])).getD ns1.length 0 = 1 := by
    rw [d4Depths_snoc]; simp only [np, UGraphNode.depthStep, List.map_map, Function.comp_def,
      List.isEmpty_eq_false_iff.mpr hne_r, Bool.false_eq_true, ↓reduceIte]
    have hch0 : ∀ x ∈ (List.range vs.length).map (ns.length + ·), (d4Depths ns1).getD x 0 = 0 := fun x hx => by
      rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩; exact (h1.2.2.1 j (List.mem_range.mp hj)).1
    rw [list_foldl_max_eq _ (fun u => (d4Depths ns1).getD u 0) 0 hch0 hne_r]
  have hdeg : (d4Degs (ns1 ++ [np])).getD ns1.length 0 = vs.length := by
    rw [d4Degs_snoc]; simp only [np, UGraphNode.syntacticDegStep, List.map_map, Function.comp_def]
    have hones : ((List.range vs.length).map fun j => (d4Degs ns1).getD (ns.length + j) 0) =
        List.replicate vs.length 1 :=
      List.ext_getElem (by simp) fun j hj _ => by simpa using (h1.2.2.1 j (by simpa using hj)).2.1
    rw [hones, List.sum_replicate, smul_eq_mul, mul_one]
  have hnp_ne : np.edges ≠ [] := fun h => by
    dsimp only [np] at h; simp [List.map_eq_nil_iff, List.range_eq_nil] at h; simp [h] at hne
  have hprop : D4LayerProp r (ns1 ++ [np]) ns1.length := by
    dsimp only [D4LayerProp]; rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    refine Or.inr (Or.inl ⟨hdep, rfl, hnp_ne, by rw [hdeg]; exact hle, fun p hp => ?_⟩)
    simp only [np, List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, hj, rfl⟩
    rw [d4Depths_append_left _ [np] (by omega)]; exact (h1.2.2.1 j hj).1
  have hic := d4_internalCount_snoc ns1 np hok1.1 (fun p hp => (hed p hp).1)
  have heval : (uEvalList (ns1 ++ [np])).getD ns1.length 0 =
      (vs.map fun i => (MvPolynomial.X i : MvPolynomial (Fin n) R)).prod := by
    rw [uEvalList_snoc_self]; simp only [np, UCircNode.evalStep, List.map_map, Function.comp_def]
    congr 1; refine List.ext_getElem (by simp) fun j hj _ => ?_; have hev_j := (h1.2.2.1 j (by simpa using hj)).2.2
    simp only [List.getD_eq_getElem?_getD] at hev_j; simp [ns1, hev_j]
  have hres_eq : d4AddMonom ns vs = (ns1 ++ [np], ns1.length) := by simp [d4AddMonom, ns1, np, hns1_len]
  rw [hres_eq]; refine ⟨⟨(vs.map fun i => ⟨.var i, []⟩) ++ [np], by simp [ns1, List.append_assoc]⟩,
    by simp [ns1], by simp [ns1], d4_append_single r ns1 np hok1 (Or.inr rfl) hed hnodup hprop,
    hdep, hdeg, heval, hic.1, fun u hu h0 => hic.2 ns.length u hu (by omega)
      (fun p hp => by simp only [np, List.mem_map, List.mem_range] at hp; rcases hp with ⟨j, _, rfl⟩; omega)
      (by rw [h1.2.2.2 u]; exact h0),
    by simp [d4ProdCount, ns1, np, List.countP_append, List.countP_map, Function.comp_def], ?_⟩
  simp only [d4EdgeSize, ns1, np, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    List.map_singleton, List.sum_singleton, List.length_map, List.length_range]
  have h0 : (vs.map fun _ : Fin n => (([] : List (ℕ × R)).length : ℕ)).sum = 0 := by clear h1; induction vs <;> simp [*]
  rw [h0]; omega

private noncomputable def msOf {R : Type} [CommRing R] {n : ℕ}
    (H : MvPolynomial (Fin n) R) (hn : 1 ≤ n) (d : ℕ) : List (Fin n →₀ ℕ) :=
  by classical exact if H.support.Nonempty then H.support.toList else [Finsupp.single ⟨0, hn⟩ d]

private theorem msOf_spec {R : Type} [CommRing R] {n d r₀ : ℕ}
    (H : MvPolynomial (Fin n) R) (hn : 1 ≤ n) (hdr : d ≤ r₀) (hH : H.IsHomogeneous d) :
    msOf H hn d ≠ [] ∧ (msOf H hn d).length ≤ Nat.choose (n + r₀ - 1) r₀ ∧
    (∀ m ∈ msOf H hn d, (∑ i : Fin n, m i) = d) ∧
    ((msOf H hn d).map fun m => MvPolynomial.C (H.coeff m) * MvPolynomial.monomial m 1).sum = H := by
  classical
  dsimp only [msOf]; split_ifs with hs
  · refine ⟨Finset.Nonempty.toList_ne_nil hs, ?_, ?_, ?_⟩
    · rw [Finset.length_toList]; exact isHomogeneous_support_card_le hn hdr hH
    · intro m hm; rw [Finset.mem_toList] at hm
      have hwt : (Finsupp.weight 1 m : ℕ) = ∑ i : Fin n, m i := by simp [Finsupp.weight_apply, Finsupp.sum_fintype]
      rw [← hwt]; exact hH (MvPolynomial.mem_support_iff.mp hm)
    · have hmap : (H.support.toList.map fun m => MvPolynomial.C (H.coeff m) * MvPolynomial.monomial m 1) =
          H.support.toList.map fun m => MvPolynomial.monomial m (H.coeff m) :=
        List.map_congr_left fun m _ => by rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hmap, ← List.sum_toFinset _ H.support.nodup_toList, Finset.toList_toFinset]; exact H.as_sum.symm
  · have hH0 : H = 0 := by rw [← MvPolynomial.support_eq_empty]; exact Finset.not_nonempty_iff_eq_empty.mp hs
    refine ⟨by simp, by simp; exact Nat.choose_pos (by omega), fun m hm => by simp_all, by simp [hH0]⟩

private noncomputable def d4AddMonomList {R : Type} [One R] {n : ℕ} (c : (Fin n →₀ ℕ) → R)
    (ns : List (UCircNode R n)) : List (Fin n →₀ ℕ) → List (UCircNode R n) × List (ℕ × R)
  | [] => (ns, [])
  | m :: ms => let r1 := d4AddMonom ns (monomToVars m); let r2 := d4AddMonomList c r1.1 ms; (r2.1, (r1.2, c m) :: r2.2)

private theorem d4AddMonomList_spec {R : Type} [CommRing R] {n r d : ℕ}
    (c : (Fin n →₀ ℕ) → R) (hd1 : 1 ≤ d) (hdr : d ≤ 2 * r / 3) :
    ∀ (ms : List (Fin n →₀ ℕ)) (ns : List (UCircNode R n)), D4PrefOk r ns → (∀ m ∈ ms, (∑ i : Fin n, m i) = d) →
      let res := d4AddMonomList c ns ms
      (∃ e, res.1 = ns ++ e) ∧ ns.length ≤ res.1.length ∧ D4PrefOk r res.1 ∧
      res.2.length = ms.length ∧ (res.2.map Prod.fst).Nodup ∧
      (∀ p ∈ res.2, ns.length ≤ p.1 ∧ p.1 < res.1.length ∧ (d4Depths res.1).getD p.1 0 = 1 ∧
        (d4Degs res.1).getD p.1 0 = d ∧ internalCount res.1 p.1 = 0) ∧
      (∀ u < ns.length, internalCount ns u = 0 → internalCount res.1 u = 0) ∧
      (res.2.map fun p => MvPolynomial.C p.2 * (uEvalList res.1).getD p.1 0).sum =
        (ms.map fun m => MvPolynomial.C (c m) * MvPolynomial.monomial m 1).sum ∧
      d4ProdCount res.1 ≤ d4ProdCount ns + ms.length ∧ d4EdgeSize res.1 ≤ d4EdgeSize ns + ms.length * d := by
  intro ms; induction ms with
  | nil =>
      intro ns hok _
      refine ⟨⟨[], by simp [d4AddMonomList]⟩, le_rfl, hok, rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
        fun _ _ h => h, by simp [d4AddMonomList], by simp [d4AddMonomList], by simp [d4AddMonomList]⟩
  | cons m ms ih =>
      intro ns hok hms; have hm : (∑ i : Fin n, m i) = d := hms m List.mem_cons_self
      have hvs_len : (monomToVars m).length = d := (monomToVars_len m).trans hm
      obtain ⟨⟨e1, he1⟩, h1_lt0, h1_eq, h1_ok, h1_dep, h1_deg, h1_ev, h1_ic0, h1_icold, h1_pc, h1_es⟩ :=
        d4AddMonom_spec ns hok (monomToVars m) (by omega) (by omega)
      set r1 := d4AddMonom ns (monomToVars m)
      obtain ⟨⟨e2, he2⟩, h2_le, h2_ok, h2_len, h2_nd, h2_p, h2_ic, h2_ev, h2_pc, h2_es⟩ :=
        ih r1.1 h1_ok fun x hx => hms x (List.mem_cons_of_mem m hx)
      set r2 := d4AddMonomList c r1.1 ms; have h1_lt : r1.2 < r2.1.length := by omega
      have hr2_1 : (d4AddMonomList c ns (m :: ms)).1 = r2.1 := rfl
      have hr2_2 : (d4AddMonomList c ns (m :: ms)).2 = (r1.2, c m) :: r2.2 := rfl
      refine ⟨⟨e1 ++ e2, by rw [hr2_1, he2, he1, List.append_assoc]⟩, by rw [hr2_1]; omega,
        by rw [hr2_1]; exact h2_ok, by rw [hr2_2]; simp [h2_len],
        by rw [hr2_2, List.map_cons, List.nodup_cons]
           exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨p, hp, _⟩; have := (h2_p p hp).1; omega, h2_nd⟩,
        ?_, ?_, ?_, by rw [hr2_1]; simp only [List.length_cons]; omega,
        by rw [hr2_1]; simp only [List.length_cons, Nat.add_mul, one_mul, hvs_len] at *; omega⟩
      · intro p hp; rw [hr2_1]; rw [hr2_2] at hp; rcases List.mem_cons.mp hp with rfl | hp2
        · refine ⟨by omega, h1_lt, ?_, ?_, h2_ic r1.2 (by omega) h1_ic0⟩
          · rw [he2, d4Depths_append_left _ _ (by omega)]; exact h1_dep
          · rw [he2, d4Degs_append_left _ _ (by omega), h1_deg, hvs_len]
        · obtain ⟨ha, hb, hc, hd, he⟩ := h2_p p hp2; exact ⟨by omega, hb, hc, hd, he⟩
      · intro u hu hu0; rw [hr2_1]; exact h2_ic u (by omega) (h1_icold u hu hu0)
      · rw [hr2_1, hr2_2]; simp only [List.map_cons, List.sum_cons]
        rw [he2, uCircEvalWires_append_eq _ _ (by omega), h1_ev, monomToVars_prod, ← he2, h2_ev]

private noncomputable def d4AddSum2 {R : Type} [One R] {n : ℕ} (c : (Fin n →₀ ℕ) → R)
    (ns : List (UCircNode R n)) (ms : List (Fin n →₀ ℕ)) : List (UCircNode R n) × ℕ :=
  let r1 := d4AddMonomList c ns ms; (r1.1 ++ [⟨.sum, r1.2⟩], r1.1.length)

private theorem d4AddSum2_spec {R : Type} [CommRing R] {n r d : ℕ}
    (c : (Fin n →₀ ℕ) → R) (hd1 : 1 ≤ d) (hdr : d ≤ 2 * r / 3) (ns : List (UCircNode R n))
    (hok : D4PrefOk r ns) (ms : List (Fin n →₀ ℕ)) (hne : ms ≠ []) (hms : ∀ m ∈ ms, (∑ i : Fin n, m i) = d) :
    let res := d4AddSum2 c ns ms
    (∃ e, res.1 = ns ++ e) ∧ ns.length < res.1.length ∧ res.2 = res.1.length - 1 ∧
    D4PrefOk r res.1 ∧ (d4Depths res.1).getD res.2 0 = 2 ∧ (d4Degs res.1).getD res.2 0 = d ∧
    (uEvalList res.1).getD res.2 0 = (ms.map fun m => MvPolynomial.C (c m) * MvPolynomial.monomial m 1).sum ∧
    internalCount res.1 res.2 = 0 ∧ (∀ u < ns.length, internalCount ns u = 0 → internalCount res.1 u = 0) ∧
    d4ProdCount res.1 ≤ d4ProdCount ns + ms.length ∧ d4EdgeSize res.1 ≤ d4EdgeSize ns + ms.length * (d + 1) := by
  obtain ⟨⟨e1, he1⟩, h1_le, h1_ok, h1_len, h1_nd, h1_p, h1_ic, h1_ev, h1_pc, h1_es⟩ :=
    d4AddMonomList_spec c hd1 hdr ms ns hok hms
  set r1 := d4AddMonomList c ns ms; let nsum : UCircNode R n := ⟨.sum, r1.2⟩
  have h1_ne : r1.2 ≠ [] := by cases ms with | nil => exact absurd rfl hne | cons _ _ => simp [r1, d4AddMonomList]
  have hdep : (d4Depths (r1.1 ++ [nsum])).getD r1.1.length 0 = 2 := by
    rw [d4Depths_snoc]; simp only [nsum, UGraphNode.depthStep, List.isEmpty_map,
      List.isEmpty_eq_false_iff.mpr h1_ne, Bool.false_eq_true, ↓reduceIte]
    rw [list_foldl_max_eq _ (fun u => (d4Depths r1.1).getD u 0) 1
      (fun u hu => by rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact (h1_p p hp).2.2.1) (by simp [h1_ne])]
  have hdeg : (d4Degs (r1.1 ++ [nsum])).getD r1.1.length 0 = d := by
    rw [d4Degs_snoc]; simp only [nsum, UGraphNode.syntacticDegStep]
    exact list_foldl_max_eq _ (fun u => (d4Degs r1.1).getD u 0) d
      (fun u hu => by rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact (h1_p p hp).2.2.2.1)
      (by simpa [List.map_eq_nil_iff] using h1_ne)
  have hprop : D4LayerProp r (r1.1 ++ [nsum]) r1.1.length := by
    dsimp only [D4LayerProp]; rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    exact Or.inr (Or.inr (Or.inl ⟨hdep, rfl, h1_ne,
      ⟨d, fun p hp => by rw [d4Degs_append_left _ [nsum] (h1_p p hp).2.1]; exact (h1_p p hp).2.2.2.1⟩,
      fun p hp => by rw [d4Depths_append_left _ [nsum] (h1_p p hp).2.1]; exact (h1_p p hp).2.2.1⟩))
  have hic := d4_internalCount_snoc r1.1 nsum h1_ok.1 (fun p hp => (h1_p p hp).2.1)
  refine ⟨⟨e1 ++ [nsum], by simp [d4AddSum2, r1, he1, nsum, List.append_assoc]⟩,
    by simp [d4AddSum2]; omega, by simp [d4AddSum2],
    d4_append_single r r1.1 nsum h1_ok (Or.inl rfl) (fun p hp => ⟨(h1_p p hp).2.1, (h1_p p hp).2.2.2.2⟩) h1_nd hprop,
    hdep, hdeg, by change (uEvalList (r1.1 ++ [nsum])).getD r1.1.length 0 = _; rw [uEvalList_snoc_self]; exact h1_ev,
    hic.1, fun u hu hu0 => hic.2 ns.length u hu h1_le (fun p hp => (h1_p p hp).1) (h1_ic u hu hu0),
    by simp [d4AddSum2, d4ProdCount, List.countP_append]; exact h1_pc, ?_⟩
  simp only [d4AddSum2, d4EdgeSize, r1, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    h1_len]
  calc d4EdgeSize r1.1 + ms.length ≤ (d4EdgeSize ns + ms.length * d) + ms.length := Nat.add_le_add_right h1_es _
    _ = d4EdgeSize ns + ms.length * (d + 1) := by ring

private noncomputable def d4AddPair {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (ns : List (UCircNode R n)) (P Q : MvPolynomial (Fin n) R) (d : ℕ) : List (UCircNode R n) × ℕ :=
  let rP := d4AddSum2 P.coeff ns (msOf P hn d); let rQ := d4AddSum2 Q.coeff rP.1 (msOf Q hn (r - d))
  (rQ.1 ++ [⟨.prod, [(rP.2, 1), (rQ.2, 1)]⟩], rQ.1.length)

private theorem d4AddPair_spec {R : Type} [CommRing R] {n r : ℕ} (hn : 1 ≤ n)
    (ns : List (UCircNode R n)) (hok : D4PrefOk r ns) (P Q : MvPolynomial (Fin n) R) (d : ℕ)
    (hd1 : 1 ≤ d) (hdr1 : d ≤ 2 * r / 3) (hd2 : 1 ≤ r - d) (hdr2 : r - d ≤ 2 * r / 3)
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous (r - d)) :
    let res := d4AddPair hn r ns P Q d
    (∃ e, res.1 = ns ++ e) ∧ ns.length < res.1.length ∧ res.2 = res.1.length - 1 ∧
    D4PrefOk r res.1 ∧ (d4Depths res.1).getD res.2 0 = 3 ∧ (d4Degs res.1).getD res.2 0 = d + (r - d) ∧
    (uEvalList res.1).getD res.2 0 = P * Q ∧ internalCount res.1 res.2 = 0 ∧
    (∀ u < ns.length, internalCount ns u = 0 → internalCount res.1 u = 0) ∧
    d4ProdCount res.1 ≤ d4ProdCount ns + 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) + 1 ∧
    d4EdgeSize res.1 ≤ d4EdgeSize ns + Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 2) + 2 := by
  obtain ⟨hPne, hPlen, hPm, hPev⟩ := msOf_spec P hn hdr1 hP; obtain ⟨hQne, hQlen, hQm, hQev⟩ := msOf_spec Q hn hdr2 hQ
  obtain ⟨⟨eP, heP⟩, hP_lt, hP_eq, hP_ok, hP_dep, hP_deg, hP_ev, hP_ic, hP_icold, hP_pc, hP_es⟩ :=
    d4AddSum2_spec P.coeff hd1 hdr1 ns hok (msOf P hn d) hPne hPm
  set rP := d4AddSum2 P.coeff ns (msOf P hn d)
  obtain ⟨⟨extQ, hextQ⟩, hQ_lt, hQ_eq, hQ_ok, hQ_dep, hQ_deg, hQ_ev, hQ_ic, hQ_icold, hQ_pc, hQ_es⟩ :=
    d4AddSum2_spec Q.coeff hd2 hdr2 rP.1 hP_ok (msOf Q hn (r - d)) hQne hQm
  set rQ := d4AddSum2 Q.coeff rP.1 (msOf Q hn (r - d)); let np : UCircNode R n := ⟨.prod, [(rP.2, 1), (rQ.2, 1)]⟩
  have hrP_lt : rP.2 < rP.1.length := (by omega); have hrQ_lt : rQ.2 < rQ.1.length := (by omega)
  have hP_depQ : (d4Depths rQ.1).getD rP.2 0 = 2 := by rw [hextQ, d4Depths_append_left _ _ hrP_lt]; exact hP_dep
  have hP_degQ : (d4Degs rQ.1).getD rP.2 0 = d := by rw [hextQ, d4Degs_append_left _ _ hrP_lt]; exact hP_deg
  have hdep : (d4Depths (rQ.1 ++ [np])).getD rQ.1.length 0 = 3 := by
    rw [d4Depths_snoc]; simp only [np, UGraphNode.depthStep, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [hP_depQ, hQ_dep]; decide
  have hdeg : (d4Degs (rQ.1 ++ [np])).getD rQ.1.length 0 = d + (r - d) := by
    rw [d4Degs_snoc]; simp only [np, UGraphNode.syntacticDegStep, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [hP_degQ, hQ_deg]
  have hed_np : ∀ p ∈ np.edges, p.1 < rQ.1.length ∧ internalCount rQ.1 p.1 = 0 := fun p hp => by
    simp only [np, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl
    · exact ⟨by omega, hQ_icold rP.2 hrP_lt hP_ic⟩
    · exact ⟨by omega, hQ_ic⟩
  have hprop : D4LayerProp r (rQ.1 ++ [np]) rQ.1.length := by
    dsimp only [D4LayerProp]; rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    refine Or.inr (Or.inr (Or.inr ⟨hdep, rfl, by simp [np], fun p hp => ?_⟩))
    simp only [np, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> [rw [d4Depths_append_left _ [np] (by omega), hP_depQ];
      rw [d4Depths_append_left _ [np] (by omega), hQ_dep]]
  have hev : (uEvalList (rQ.1 ++ [np])).getD rQ.1.length 0 = P * Q := by
    rw [uEvalList_snoc_self]; simp only [np, UCircNode.evalStep, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_one, one_mul]
    rw [hextQ, uCircEvalWires_append_eq _ _ hrP_lt, hP_ev, hPev, ← hextQ, hQ_ev, hQev]
  have hic := d4_internalCount_snoc rQ.1 np hQ_ok.1 (fun p hp => (hed_np p hp).1)
  have hsum_es : (msOf P hn d).length * (d + 1) + (msOf Q hn (r - d)).length * (r - d + 1) ≤
      Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 2) := by
    calc (msOf P hn d).length * (d + 1) + (msOf Q hn (r - d)).length * (r - d + 1)
        ≤ Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (d + 1) +
          Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r - d + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hPlen) (Nat.mul_le_mul_right _ hQlen)
      _ = Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (d + 1 + (r - d + 1)) := (mul_add _ _ _).symm
      _ = Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 2) := by rw [show d + 1 + (r - d + 1) = r + 2 by omega]
  have hres_eq : d4AddPair hn r ns P Q d = (rQ.1 ++ [np], rQ.1.length) := rfl; rw [hres_eq]
  refine ⟨⟨eP ++ extQ ++ [np], by rw [hextQ, heP]; simp [List.append_assoc]⟩, by simp; omega, by simp,
    d4_append_single r rQ.1 np hQ_ok (Or.inr rfl) hed_np (by simp [np]; omega) hprop, hdep, hdeg, hev, hic.1,
    fun u hu hu0 => hic.2 ns.length u hu (by omega) (fun p hp => by
      simp only [np, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)
      (hQ_icold u (by omega) (hP_icold u hu hu0)),
    by dsimp only [d4ProdCount] at hP_pc hQ_pc ⊢; simp [np, List.countP_append]; omega,
    by have : d4EdgeSize (rQ.1 ++ [np]) = d4EdgeSize rQ.1 + 2 := (by simp [d4EdgeSize, np]); rw [this]; omega⟩

private noncomputable def d4AddPairsList {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (ns : List (UCircNode R n)) : List (MvPolynomial (Fin n) R × MvPolynomial (Fin n) R × ℕ) →
    List (UCircNode R n) × List ℕ
  | [] => (ns, [])
  | t :: ts => let r1 := d4AddPair hn r ns t.1 t.2.1 t.2.2; let r2 := d4AddPairsList hn r r1.1 ts; (r2.1, r1.2 :: r2.2)

private theorem d4AddPairsList_spec {R : Type} [CommRing R] {n r : ℕ} (hn : 1 ≤ n) :
    ∀ (ts : List (MvPolynomial (Fin n) R × MvPolynomial (Fin n) R × ℕ)) (ns : List (UCircNode R n)),
      D4PrefOk r ns → (∀ t ∈ ts, 1 ≤ t.2.2 ∧ t.2.2 ≤ 2 * r / 3 ∧ 1 ≤ r - t.2.2 ∧ r - t.2.2 ≤ 2 * r / 3 ∧
        t.1.IsHomogeneous t.2.2 ∧ t.2.1.IsHomogeneous (r - t.2.2)) →
      let res := d4AddPairsList hn r ns ts
      (∃ e, res.1 = ns ++ e) ∧ ns.length ≤ res.1.length ∧ D4PrefOk r res.1 ∧ res.2.length = ts.length ∧ res.2.Nodup ∧
      (∀ u ∈ res.2, ns.length ≤ u ∧ u < res.1.length ∧ (d4Depths res.1).getD u 0 = 3 ∧
        (d4Degs res.1).getD u 0 = r ∧ internalCount res.1 u = 0) ∧
      (∀ u < ns.length, internalCount ns u = 0 → internalCount res.1 u = 0) ∧
      (res.2.map fun u => (uEvalList res.1).getD u 0).sum = (ts.map fun t => t.1 * t.2.1).sum ∧
      d4ProdCount res.1 ≤ d4ProdCount ns + ts.length * (2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) + 1) ∧
      d4EdgeSize res.1 ≤ d4EdgeSize ns + ts.length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 2) + 2) := by
  intro ts; induction ts with
  | nil =>
      intro ns hok _
      refine ⟨⟨[], by simp [d4AddPairsList]⟩, le_rfl, hok, rfl, List.nodup_nil,
        fun _ h => absurd h List.not_mem_nil, fun _ _ h => h,
        by simp [d4AddPairsList], by simp [d4AddPairsList], by simp [d4AddPairsList]⟩
  | cons t ts ih =>
      intro ns hok hts; obtain ⟨h1d, hdr1, h2d, hdr2, hP, hQ⟩ := hts t List.mem_cons_self
      obtain ⟨⟨e1, he1⟩, h1_lt0, h1_eq, h1_ok, h1_dep, h1_deg, h1_ev, h1_ic0, h1_icold, h1_pc, h1_es⟩ :=
        d4AddPair_spec hn ns hok t.1 t.2.1 t.2.2 h1d hdr1 h2d hdr2 hP hQ
      set r1 := d4AddPair hn r ns t.1 t.2.1 t.2.2
      obtain ⟨⟨e2, he2⟩, h2_le, h2_ok, h2_len, h2_nd, h2_p, h2_ic, h2_ev, h2_pc, h2_es⟩ :=
        ih r1.1 h1_ok fun x hx => hts x (List.mem_cons_of_mem t hx)
      set r2 := d4AddPairsList hn r r1.1 ts
      have hr_deg : t.2.2 + (r - t.2.2) = r := (by omega); have h1_lt : r1.2 < r2.1.length := by omega
      have hr2_1 : (d4AddPairsList hn r ns (t :: ts)).1 = r2.1 := rfl
      have hr2_2 : (d4AddPairsList hn r ns (t :: ts)).2 = r1.2 :: r2.2 := rfl
      refine ⟨⟨e1 ++ e2, by rw [hr2_1, he2, he1, List.append_assoc]⟩, by rw [hr2_1]; omega,
        by rw [hr2_1]; exact h2_ok, by rw [hr2_2]; simp [h2_len],
        by rw [hr2_2, List.nodup_cons]; exact ⟨fun hm => by have := (h2_p _ hm).1; omega, h2_nd⟩,
        ?_, ?_, ?_, by rw [hr2_1]; simp only [List.length_cons, Nat.add_mul, one_mul]; omega,
        by rw [hr2_1]; simp only [List.length_cons, Nat.add_mul, one_mul]; omega⟩
      · intro u hu; rw [hr2_1]; rw [hr2_2] at hu; rcases List.mem_cons.mp hu with rfl | hu2
        · exact ⟨by omega, h1_lt, by rw [he2, d4Depths_append_left _ _ (by omega)]; exact h1_dep,
            by rw [he2, d4Degs_append_left _ _ (by omega), h1_deg, hr_deg], h2_ic r1.2 (by omega) h1_ic0⟩
        · obtain ⟨ha, hb, hc, hd, he⟩ := h2_p u hu2; exact ⟨by omega, hb, hc, hd, he⟩
      · intro u hu hu0; rw [hr2_1]; exact h2_ic u (by omega) (h1_icold u hu hu0)
      · rw [hr2_1, hr2_2]; simp only [List.map_cons, List.sum_cons]
        rw [he2, uCircEvalWires_append_eq _ _ (by omega), h1_ev, ← he2, h2_ev]

private theorem d4_depth_eq_4 (xs : List ℕ) (h4 : 4 ∈ xs) (hle : ∀ x ∈ xs, x ≤ 4) : xs.foldl max 0 = 4 := by
  suffices ∀ (ys : List ℕ) (acc : ℕ), acc ≤ 4 → (∀ y ∈ ys, y ≤ 4) → (4 ∈ ys ∨ acc = 4) → ys.foldl max acc = 4 from
    this xs 0 (by omega) hle (Or.inl h4)
  intro ys; induction ys with
  | nil => intro acc _ _ h; rcases h with h | h <;> simp_all
  | cons y ys ih =>
      intro acc ha hys hor; have hy4 := hys y List.mem_cons_self; simp only [List.foldl_cons]
      refine ih (max acc y) (max_le ha hy4) (fun z hz => hys z (List.mem_cons_of_mem y hz)) ?_
      rcases hor with hm | rfl
      · rcases List.mem_cons.mp hm with rfl | hm' <;> [exact Or.inr (by omega); exact Or.inl hm']
      · exact Or.inr (by omega)

private theorem d4Build_circuit_spec {R : Type} [CommRing R] {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r)
    (ts : List (MvPolynomial (Fin n) R × MvPolynomial (Fin n) R × ℕ)) (hne : ts ≠ [])
    (hts : ∀ t ∈ ts, 1 ≤ t.2.2 ∧ t.2.2 ≤ 2 * r / 3 ∧ 1 ≤ r - t.2.2 ∧ r - t.2.2 ≤ 2 * r / 3 ∧
      t.1.IsHomogeneous t.2.2 ∧ t.2.1.IsHomogeneous (r - t.2.2)) :
    let res := d4AddPairsList hn r [] ts; let nout : UCircNode R n := ⟨.sum, res.2.map fun u => (u, (1 : R))⟩
    let Ψ : UArithCircuit R n 1 := { nodes := res.1 ++ [nout], outputs := fun _ => res.1.length }
    InNormalDepth4Form Ψ.toGraph r ∧ Ψ.toMvPolyVec 0 = (ts.map fun t => t.1 * t.2.1).sum ∧
    d4ProdCount Ψ.nodes ≤ ts.length * (2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) + 1) ∧
    Ψ.size ≤ ts.length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 2) + 3) := by
  have hok0 : D4PrefOk (R := R) (n := n) r [] := ⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨_, _, hok, hlen_r, hnd, hp, _, hev, hpc, hes⟩ := d4AddPairsList_spec hn ts [] hok0 hts
  set res := d4AddPairsList hn r [] ts; let nout : UCircNode R n := ⟨.sum, res.2.map fun u => (u, (1 : R))⟩
  let Ψ : UArithCircuit R n 1 := { nodes := res.1 ++ [nout], outputs := fun _ => res.1.length }
  have hne_r : res.2 ≠ [] := fun h => by rw [h] at hlen_r; exact absurd (List.length_eq_zero_iff.mp hlen_r.symm) hne
  have hed_nout : ∀ p ∈ nout.edges, p.1 < res.1.length ∧ internalCount res.1 p.1 = 0 := fun p h => by
    simp only [nout, List.mem_map] at h; rcases h with ⟨u, hu, rfl⟩; exact ⟨(hp u hu).2.1, (hp u hu).2.2.2.2⟩
  have hnodup_nout : (nout.edges.map Prod.fst).Nodup := by simpa [nout, List.map_map, Function.comp_def] using hnd
  have hdep_out : (d4Depths Ψ.nodes).getD res.1.length 0 = 4 := by
    rw [show Ψ.nodes = res.1 ++ [nout] from rfl, d4Depths_snoc]
    simp only [nout, UGraphNode.depthStep, List.map_map, Function.comp_def, List.map_id',
      List.isEmpty_eq_false_iff.mpr hne_r, Bool.false_eq_true, ↓reduceIte]
    rw [list_foldl_max_eq _ (fun u => (d4Depths res.1).getD u 0) 3 (fun u hu => (hp u hu).2.2.1) hne_r]
  have hdeg_out : (d4Degs Ψ.nodes).getD res.1.length 0 = r := by
    rw [show Ψ.nodes = res.1 ++ [nout] from rfl, d4Degs_snoc]
    simp only [nout, UGraphNode.syntacticDegStep, List.map_map, Function.comp_def, List.map_id']
    exact list_foldl_max_eq res.2 (fun u => (d4Degs res.1).getD u 0) r (fun u hu => (hp u hu).2.2.2.1) hne_r
  have hWF : Ψ.toGraph.WellFormed = true := by
    simp only [Ψ, UArithGraph.WellFormed, UArithCircuit.toGraph, Bool.and_eq_true, List.map_append,
      List.map_singleton, uGraphNodesValidFrom_append, uGraphNodesValidFrom, UGraphNode.valid, List.all_eq_true,
      List.mem_map, decide_eq_true_eq, List.mem_finRange, true_implies]
    refine ⟨⟨by simpa [d4ToG] using hok.1, ⟨⟨rfl, fun u ⟨p, h, hpe⟩ =>
      hpe ▸ by simpa [d4ToG] using (hed_nout p h).1⟩, trivial⟩⟩, fun _ => by simp⟩
  have hlayer_old : ∀ v < res.1.length, D4LayerProp r Ψ.nodes v := fun v hv =>
    d4LayerProp_snoc_left r res.1 nout hok.1 hv (hok.2.1 v hv)
  have hdepth4 : Ψ.toGraph.depth = 4 := by
    change (d4Depths Ψ.nodes).foldl max 0 = 4; refine d4_depth_eq_4 _ ?_ fun x hx => ?_
    · rw [← hdep_out, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [d4Depths_len]; simp [Ψ])]
      exact List.getElem_mem _
    · rcases List.mem_iff_getElem.mp hx with ⟨v, hv, rfl⟩; let ds := d4Depths Ψ.nodes
      have hx_eq : ds[v] = ds.getD v 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
      rw [hx_eq]; dsimp only [ds]; rw [d4Depths_len] at hv
      simp only [Ψ, List.length_append, List.length_singleton] at hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
      · have hl := hlayer_old v hlt; dsimp only [D4LayerProp] at hl
        rw [show Ψ.nodes[v]? = some (res.1[v]'hlt) from by simp [Ψ, List.getElem?_append_left hlt]] at hl
        rcases hl with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · exact hdep_out.le
  have hg_mem : ∀ {nd}, nd ∈ Ψ.toGraph.nodes → (∃ v, ∃ (hlt : v < res.1.length), nd = ⟨(res.1[v]'hlt).kind,
      (res.1[v]'hlt).edges.map Prod.fst⟩ ∧ D4LayerProp r Ψ.nodes v ∧ Ψ.nodes[v]? = some (res.1[v]'hlt)) ∨
      nd = ⟨nout.kind, nout.edges.map Prod.fst⟩ := fun hnd => by
    simp only [Ψ, UArithCircuit.toGraph, List.mem_map] at hnd; rcases hnd with ⟨nd0, hnd0, rfl⟩
    rcases List.mem_iff_getElem.mp hnd0 with ⟨v, hv, hveq⟩; simp only [List.length_append, List.length_singleton] at hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
    · have hnd_eq : nd0 = res.1[v]'hlt := by rw [← hveq]; simp [List.getElem_append_left hlt]
      exact Or.inl ⟨v, hlt, by rw [hnd_eq], hlayer_old v hlt, by simp [Ψ, List.getElem?_append_left hlt]⟩
    · exact Or.inr (by rw [← hveq]; simp)
  have hhom : Ψ.toGraph.IsHomogOfDeg r := by
    refine ⟨fun nd hnd hks => ?_, fun _ => hdeg_out⟩
    rcases hg_mem hnd with ⟨v, hlt, rfl, hl, hnv⟩ | rfl
    · dsimp only [D4LayerProp] at hl; rw [hnv] at hl
      rcases hl with ⟨_, _, hk⟩ | ⟨_, hk, _⟩ | ⟨_, _, _, ⟨d0, hd0⟩, _⟩ | ⟨_, hk, _⟩
      · simp [hk] at hks
      · simp [hk] at hks
      · exact ⟨d0, fun u hu => by rcases List.mem_map.mp hu with ⟨p, hp', rfl⟩; exact hd0 p hp'⟩
      · simp [hk] at hks
    · exact ⟨r, fun u hu => by
        rcases List.mem_map.mp hu with ⟨p, hp', rfl⟩
        rcases List.mem_map.mp (by simpa [nout] using hp') with ⟨w, hw, rfl⟩
        change (d4Degs Ψ.nodes).getD w 0 = r; rw [d4Degs_append_left _ _ (hp w hw).2.1]; exact (hp w hw).2.2.2.1⟩
  have hin4 : InNormalDepth4Form Ψ.toGraph r := by
    refine ⟨hWF, hr, hhom, hdepth4, fun nd hnd => ?_, fun v hv => ?_, hdep_out, fun v hv nd hnd => ?_⟩
    · rcases hg_mem hnd with ⟨_, _, rfl, hl, hnv⟩ | rfl
      · dsimp only [D4LayerProp] at hl; rw [hnv] at hl
        rcases hl with ⟨_, _, hk⟩ | ⟨_, hk, _⟩ | ⟨_, hk, _⟩ | ⟨_, hk, _⟩ <;> simp [hk]
      · simp [nout]
    · dsimp only [UArithGraph.sumOutCount, Ψ, UArithCircuit.toGraph] at hv ⊢
      simp only [List.map_map, Function.comp_def]; change internalCount Ψ.nodes v + _ ≤ 1
      rw [List.length_map, List.length_append, List.length_singleton] at hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
      · have hout0 : ((List.finRange 1).filter fun _ => res.1.length = v) = [] :=
          List.filter_eq_nil_iff.mpr fun _ _ => by simp; omega
        rw [hout0, List.length_nil, add_zero, show Ψ.nodes = res.1 ++ [nout] from rfl, internalCount_append]
        have hic1 : internalCount [nout] v = (nout.edges.map Prod.fst).count v := by simp [internalCount]
        rw [hic1]; by_cases hmem : v ∈ nout.edges.map Prod.fst
        · rcases List.mem_map.mp hmem with ⟨p, h, rfl⟩; rw [(hed_nout p h).2, zero_add, hnodup_nout.count]; simp [hmem]
        · rw [List.count_eq_zero.mpr hmem, add_zero]; exact hok.2.2 v hlt
      · have hic := d4_internalCount_snoc res.1 nout hok.1 (fun p h => (hed_nout p h).1)
        rw [show Ψ.nodes = res.1 ++ [nout] from rfl, hic.1, zero_add]; exact (List.length_filter_le _ _).trans (by simp)
    · simp only [Ψ, UArithCircuit.toGraph, List.length_map, List.length_append, List.length_singleton] at hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
      · simp only [Ψ, UArithCircuit.toGraph, List.getElem?_map, List.getElem?_append_left hlt,
          Option.map_eq_some_iff] at hnd
        rcases hnd with ⟨nd0, hnd0, rfl⟩; have hl := hlayer_old v hlt; dsimp only [D4LayerProp] at hl
        rw [show Ψ.nodes[v]? = some nd0 from by simpa [Ψ, List.getElem?_append_left hlt] using hnd0] at hl
        rcases hl with ⟨a, b⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, _, e⟩ | ⟨a, b, c, d⟩
        · exact Or.inl ⟨a, b⟩
        · exact Or.inr (Or.inl ⟨a, b, by simpa [ne_eq, List.map_eq_nil_iff] using c, d,
            fun u hu => by rcases List.mem_map.mp hu with ⟨p, h, rfl⟩; exact e p h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨a, b, by simpa [ne_eq, List.map_eq_nil_iff] using c,
            fun u hu => by rcases List.mem_map.mp hu with ⟨p, h, rfl⟩; exact e p h⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, by simpa using c,
            fun u hu => by rcases List.mem_map.mp hu with ⟨p, h, rfl⟩; exact d p h⟩)))
      · have hnd_eq : nd = ⟨nout.kind, nout.edges.map Prod.fst⟩ := by
          simp only [Ψ, UArithCircuit.toGraph, List.getElem?_map, List.getElem?_append_right le_rfl,
            Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hnd; exact hnd.symm
        subst hnd_eq
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hdep_out, rfl, rfl, by simp [nout, hne_r], fun u hu => ?_⟩)))
        simp only [nout, List.mem_map] at hu; rcases hu with ⟨p, ⟨w, hw, rfl⟩, rfl⟩
        change (d4Depths Ψ.nodes).getD w 0 = 3; rw [d4Depths_append_left _ _ (hp w hw).2.1]; exact (hp w hw).2.2.1
  refine ⟨hin4, ?_, by simpa [Ψ, d4ProdCount, nout, List.countP_append] using hpc, ?_⟩
  · change (uEvalList (res.1 ++ [nout])).getD res.1.length 0 = _; rw [uEvalList_snoc_self]
    simp only [nout, UCircNode.evalStep, List.map_map, Function.comp_def]; simpa using hev
  · simp only [UArithCircuit.size, UArithGraph.size, UArithCircuit.toGraph, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, List.length_map, List.map_singleton, List.sum_singleton, hlen_r]
    have hes0 : d4EdgeSize ([] : List (UCircNode R n)) = 0 := rfl; rw [hes0, zero_add] at hes
    change d4EdgeSize res.1 + ts.length ≤ _
    calc d4EdgeSize res.1 + ts.length
        ≤ ts.length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 2) + 2) + ts.length :=
          Nat.add_le_add_right hes _
      _ = ts.length * (Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 2) + 3) := by ring

private noncomputable def uEvalMasked {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) (mask : ℕ → Bool) : List (MvPolynomial (Fin n) R) :=
  ns.foldl (fun vals nd => vals ++ [if mask vals.length then 0 else nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []

private noncomputable def uEvalWithY {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) (mask : ℕ → Bool) (u : ℕ) :
    List (MvPolynomial (Fin (n + 1)) R) :=
  ns.foldl (fun vals nd => vals ++ [if mask vals.length then 0 else if vals.length = u then MvPolynomial.X 0 else
      nd.evalStep MvPolynomial.C (fun i => MvPolynomial.X i.succ) vals]) []

private theorem uEvalMasked_false {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) : uEvalMasked ns (fun _ => false) = uEvalList ns := by
  simp [uEvalMasked, uEvalList]

private theorem uGraphFoldl_at_index {α β : Type} (step : List β → α → β) (dflt : β) :
    ∀ (xs : List α) (v : ℕ) (hv : v < xs.length), (xs.foldl (fun zs x => zs ++ [step zs x]) []).getD v dflt =
        step ((xs.take v).foldl (fun zs x => zs ++ [step zs x]) []) (xs[v]'hv) := by
  intro xs v hv
  have hsplit : xs = (xs.take v ++ [xs[v]'hv]) ++ xs.drop (v + 1) := by
    rw [← List.take_succ_eq_append_getElem hv, List.take_append_drop]
  have hlt : v < (xs.take v ++ [xs[v]'hv]).length := by simp; omega
  conv_lhs => rw [hsplit]
  rw [uGraphFoldl_take_nil step dflt _ _ v hlt]; have hs := uGraphFoldl_snoc_val_nil step dflt (xs.take v) (xs[v]'hv)
  rwa [List.length_take_of_le hv.le] at hs

private theorem uEvalMasked_step {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) (mask : ℕ → Bool) {v : ℕ} (hv : v < ns.length)
    (hch : ∀ p ∈ (ns[v]'hv).edges, p.1 < v) :
    (uEvalMasked ns mask).getD v 0 =
      if mask v then 0 else (ns[v]'hv).evalStep MvPolynomial.C MvPolynomial.X (uEvalMasked ns mask) := by
  let step : List (MvPolynomial (Fin n) R) → UCircNode R n → MvPolynomial (Fin n) R :=
    fun vals nd => if mask vals.length then 0 else nd.evalStep MvPolynomial.C MvPolynomial.X vals
  have h0 := uGraphFoldl_at_index step 0 ns v hv
  have hlen : ((ns.take v).foldl (fun zs x => zs ++ [step zs x]) []).length = v := by
    rw [uGraphFoldl_len, List.length_nil, Nat.zero_add]; exact List.length_take_of_le hv.le
  change (uEvalMasked ns mask).getD v 0 = _
  rw [show uEvalMasked ns mask = ns.foldl (fun zs x => zs ++ [step zs x]) [] from rfl, h0]
  dsimp only [step]; rw [hlen]; by_cases hm : mask v
  · simp [hm]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    have htake : ∀ p ∈ (ns[v]'hv).edges, ((ns.take v).foldl (fun zs x => zs ++ [step zs x]) []).getD p.1 0 =
          (ns.foldl (fun zs x => zs ++ [step zs x]) []).getD p.1 0 := fun p hp => by
      conv_rhs => rw [← List.take_append_drop v ns]
      rw [uGraphFoldl_take_nil step 0 _ _ p.1 (by simp [hv.le, hch p hp])]
    cases hk : (ns[v]'hv).kind with
    | constOne => simp [UCircNode.evalStep, hk]
    | var i => simp [UCircNode.evalStep, hk]
    | sum =>
        simp only [UCircNode.evalStep, hk]
        exact congrArg List.sum (List.map_congr_left fun p hp => by
          dsimp only [step, UCircNode.evalStep] at htake; rw [htake p hp])
    | prod =>
        simp only [UCircNode.evalStep, hk]
        exact congrArg List.prod (List.map_congr_left fun p hp => congrArg (MvPolynomial.C p.2 * ·) (htake p hp))

private theorem uEvalMasked_isHomogeneous {R : Type} [CommRing R] {n r : ℕ}
    (Φ₀ : UArithCircuit R n 1) (hinh : InNormalHomogForm Φ₀.toGraph r) (mask : ℕ → Bool) :
    ∀ v < Φ₀.nodes.length,
      MvPolynomial.IsHomogeneous ((uEvalMasked Φ₀.nodes mask).getD v 0) (Φ₀.toGraph.syntacticDeg v) := by
  intro v; induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv; have hGWF := hinh.1; simp only [UArithGraph.WellFormed, Bool.and_eq_true] at hGWF
      have hvG : v < Φ₀.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hv
      have hloc := uGraphNodesValidFrom_take_elem Φ₀.toGraph.nodes 0 v hGWF.1 hvG
      simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
      have hch : ∀ p ∈ (Φ₀.nodes[v]'hv).edges, p.1 < v := fun p hp =>
        hloc.2 p.1 (by rw [(uGraphNodes_getElem_toGraph Φ₀ hv).2]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [uEvalMasked_step Φ₀.nodes mask hv hch]; by_cases hm : mask v
      · simp [hm, MvPolynomial.isHomogeneous_zero]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]; rw [uGraphSyntacticDeg_step_prefix Φ₀.toGraph v hvG]
        have hgk := (uGraphNodes_getElem_toGraph Φ₀ hv).1; cases hk : (Φ₀.nodes[v]'hv).kind with
        | constOne => rw [hk] at hgk; exact absurd hgk (hinh.2.2.2.1 _ (List.getElem_mem hvG))
        | var i =>
            rw [hk] at hgk
            simp [UCircNode.evalStep, UGraphNode.syntacticDegStep, hk, hgk, MvPolynomial.isHomogeneous_X]
        | sum =>
            rw [hk] at hgk; rw [uCircEvalStep_sum _ _ _ _ hk, uGraphSyntacticDegStep_sum _ _ hgk]
            obtain ⟨d0, hd0⟩ := hinh.2.2.1.1 (Φ₀.toGraph.nodes[v]'hvG) (List.getElem_mem hvG) hgk
            cases hch_eq : (Φ₀.toGraph.nodes[v]'hvG).children with
            | nil =>
                simp [List.map_eq_nil_iff.mp ((uGraphNodes_getElem_toGraph Φ₀ hv).2.symm.trans hch_eq),
                  MvPolynomial.isHomogeneous_zero]
            | cons u0 us0 =>
                have hd_all : ∀ u ∈ u0 :: us0, ((Φ₀.toGraph.nodes.take v).foldl
                    (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []).getD u 0 = d0 := fun u hu => by
                  rw [uGraphSyntacticDeg_take Φ₀.toGraph hvG (hloc.2 u (hch_eq ▸ hu))]; exact hd0 u (hch_eq ▸ hu)
                rw [list_foldl_max_eq (u0 :: us0) _ d0 hd_all (by simp)]
                refine list_sum_isHomogeneous _ fun q hq => ?_; rcases List.mem_map.mp hq with ⟨⟨u, w⟩, he, rfl⟩
                have hu := hch ⟨u, w⟩ he
                have hu_mem : u ∈ (Φ₀.toGraph.nodes[v]'hvG).children :=
                  (uGraphNodes_getElem_toGraph Φ₀ hv).2 ▸ List.mem_map.mpr ⟨(u, w), he, rfl⟩
                rw [← hd0 u hu_mem]
                simpa using MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_C _ w) (ih u hu (hu.trans hv))
        | prod =>
            rw [hk] at hgk; rw [uCircEvalStep_prod _ _ _ _ hk, uGraphSyntacticDegStep_prod _ _ hgk]
            refine list_prod_isHomogeneous _ _ (by simp [(uGraphNodes_getElem_toGraph Φ₀ hv).2]) fun k hk_lt => ?_
            simp only [List.length_map] at hk_lt; have he_u := hch _ (List.getElem_mem hk_lt)
            have hchild_k : (Φ₀.toGraph.nodes[v]'hvG).children[k]'(by
                rw [(uGraphNodes_getElem_toGraph Φ₀ hv).2, List.length_map]; exact hk_lt) =
                ((Φ₀.nodes[v]'hv).edges[k]'hk_lt).1 := by simp [(uGraphNodes_getElem_toGraph Φ₀ hv).2]
            simp only [List.getElem_map, hchild_k]; rw [uGraphSyntacticDeg_take Φ₀.toGraph hvG he_u]
            simpa using MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_C _ _) (ih _ he_u (he_u.trans hv))

private def wdeg {n : ℕ} (du : ℕ) (m : Fin (n + 1) →₀ ℕ) : ℕ :=
  m 0 * du + ∑ i : Fin n, m i.succ

private theorem wdeg_add {n : ℕ} (du : ℕ) (m₁ m₂ : Fin (n + 1) →₀ ℕ) :
    wdeg du (m₁ + m₂) = wdeg du m₁ + wdeg du m₂ := by
  simp only [wdeg, Finsupp.coe_add, Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib]; omega

private theorem uEvalWithY_step {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) (mask : ℕ → Bool) (u : ℕ) {v : ℕ} (hv : v < ns.length)
    (hch : ∀ p ∈ (ns[v]'hv).edges, p.1 < v) :
    (uEvalWithY ns mask u).getD v 0 = if mask v then 0 else if v = u then MvPolynomial.X 0 else
        (ns[v]'hv).evalStep MvPolynomial.C (fun i => MvPolynomial.X i.succ) (uEvalWithY ns mask u) := by
  let stepY : List (MvPolynomial (Fin (n + 1)) R) → UCircNode R n → MvPolynomial (Fin (n + 1)) R :=
    fun vals nd => if mask vals.length then 0 else if vals.length = u then MvPolynomial.X 0 else
      nd.evalStep MvPolynomial.C (fun i => MvPolynomial.X i.succ) vals
  have hlenY : ((ns.take v).foldl (fun zs x => zs ++ [stepY zs x]) []).length = v := by
    rw [uGraphFoldl_len, List.length_nil, Nat.zero_add]; exact List.length_take_of_le hv.le
  conv_lhs => rw [show uEvalWithY ns mask u = ns.foldl (fun zs x => zs ++ [stepY zs x]) [] from rfl,
      uGraphFoldl_at_index stepY 0 ns v hv]
  dsimp only [stepY]; rw [hlenY]; by_cases hmv : mask v
  · simp [hmv]
  · simp only [hmv, Bool.false_eq_true, ↓reduceIte]
    by_cases hvu : v = u
    · simp [hvu]
    · simp only [hvu, ↓reduceIte]
      have htake : ∀ p ∈ (ns[v]'hv).edges,
          ((ns.take v).foldl (fun zs x => zs ++ [stepY zs x]) []).getD p.1 0 = (uEvalWithY ns mask u).getD p.1 0 :=
        fun p hp => by
          change _ = (ns.foldl (fun zs x => zs ++ [stepY zs x]) []).getD p.1 0
          conv_rhs => rw [← List.take_append_drop v ns]
          exact (uGraphFoldl_take_nil stepY 0 _ _ p.1 (by rw [List.length_take_of_le hv.le]; exact hch p hp)).symm
      cases hk : (ns[v]'hv).kind
      · simp [UCircNode.evalStep, hk]
      · simp [UCircNode.evalStep, hk]
      · rw [uCircEvalStep_sum _ _ _ _ hk, uCircEvalStep_sum _ _ _ _ hk]
        exact congrArg List.sum (List.map_congr_left fun p hp => by rw [htake p hp])
      · rw [uCircEvalStep_prod _ _ _ _ hk, uCircEvalStep_prod _ _ _ _ hk]
        exact congrArg List.prod (List.map_congr_left fun p hp => congrArg (MvPolynomial.C p.2 * ·) (htake p hp))

private theorem uEvalWithY_wdeg {R : Type} [CommRing R] {n r : ℕ}
    (Φ₀ : UArithCircuit R n 1) (hinh : InNormalHomogForm Φ₀.toGraph r) (mask : ℕ → Bool) (u : ℕ) :
    ∀ v < Φ₀.nodes.length, ∀ m ∈ ((uEvalWithY Φ₀.nodes mask u).getD v 0).support,
      wdeg (Φ₀.toGraph.syntacticDeg u) m = Φ₀.toGraph.syntacticDeg v := by
  intro v; induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv m hm; have hGWF := hinh.1; simp only [UArithGraph.WellFormed, Bool.and_eq_true] at hGWF
      have hvG : v < Φ₀.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hv
      have hloc := uGraphNodesValidFrom_take_elem Φ₀.toGraph.nodes 0 v hGWF.1 hvG
      simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
      have hch : ∀ p ∈ (Φ₀.nodes[v]'hv).edges, p.1 < v := fun p hp =>
        hloc.2 p.1 (by rw [(uGraphNodes_getElem_toGraph Φ₀ hv).2]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [uEvalWithY_step Φ₀.nodes mask u hv hch] at hm; by_cases hmv : mask v
      · simp [hmv] at hm
      · simp only [hmv, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases hvu : v = u
        · subst hvu; simp only [↓reduceIte, MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
          have hm1 : m = Finsupp.single 0 1 := (by by_contra hne; simp [Ne.symm hne] at hm); subst hm1; simp [wdeg]
        · simp only [hvu, ↓reduceIte] at hm; rw [uGraphSyntacticDeg_step_prefix Φ₀.toGraph v hvG]
          have hgk := (uGraphNodes_getElem_toGraph Φ₀ hv).1; cases hk : (Φ₀.nodes[v]'hv).kind with
          | constOne =>
              have := hinh.2.2.2.1 ⟨.constOne, (Φ₀.nodes[v]'hv).edges.map Prod.fst⟩
                (List.mem_map.mpr ⟨Φ₀.nodes[v]'hv, List.getElem_mem hv, by simp [hk]⟩); simp at this
          | var i =>
              rw [hk] at hgk; simp only [UCircNode.evalStep, UGraphNode.syntacticDegStep, hk, hgk,
                MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm ⊢
              have hm1 : m = Finsupp.single i.succ 1 := by by_contra hne; simp [Ne.symm hne] at hm
              subst hm1; simp [wdeg, Finsupp.single_apply]
          | sum =>
              rw [hk] at hgk; rw [uCircEvalStep_sum _ _ _ _ hk] at hm; rw [uGraphSyntacticDegStep_sum _ _ hgk]
              obtain ⟨d0, hd0⟩ := hinh.2.2.1.1 (Φ₀.toGraph.nodes[v]'hvG) (List.getElem_mem hvG) hgk
              have hlist : ∃ p ∈ (Φ₀.nodes[v]'hv).edges,
                  m ∈ (MvPolynomial.C p.2 * (uEvalWithY Φ₀.nodes mask u).getD p.1 0).support := by
                by_contra hall; push Not at hall; apply MvPolynomial.mem_support_iff.mp hm
                have h0 : ∀ xs : List (MvPolynomial (Fin (n + 1)) R), (∀ x ∈ xs, x.coeff m = 0) → xs.sum.coeff m = 0 :=
                  fun xs hxs => by induction xs with | nil => simp | cons a as iha =>
                    simp only [List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
                    rw [hxs a List.mem_cons_self, iha fun z hz => hxs z (List.mem_cons_of_mem a hz), add_zero]
                exact h0 _ fun x hx => by
                  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact MvPolynomial.notMem_support_iff.mp (hall p hp)
              rcases hlist with ⟨p, hp, hmp⟩; have hp_lt : p.1 < v := hch p hp
              have hpm : m ∈ ((uEvalWithY Φ₀.nodes mask u).getD p.1 0).support := by
                rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hmp
                rw [MvPolynomial.mem_support_iff]; intro hz; rw [hz, mul_zero] at hmp; exact hmp rfl
              have hp_mem : p.1 ∈ (Φ₀.toGraph.nodes[v]'hvG).children := by
                rw [(uGraphNodes_getElem_toGraph Φ₀ hv).2]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
              have hd_all : ∀ q ∈ (Φ₀.toGraph.nodes[v]'hvG).children, ((Φ₀.toGraph.nodes.take v).foldl
                  (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []).getD q 0 = d0 := fun q hq => by
                rw [uGraphSyntacticDeg_take Φ₀.toGraph hvG (hloc.2 q hq)]; exact hd0 q hq
              rw [list_foldl_max_eq _ _ d0 hd_all (fun h => by simp [h] at hp_mem), ← hd0 p.1 hp_mem]
              exact ih p.1 hp_lt (hp_lt.trans hv) m hpm
          | prod =>
              rw [hk] at hgk; rw [uCircEvalStep_prod _ _ _ _ hk] at hm; rw [uGraphSyntacticDegStep_prod _ _ hgk]
              obtain ⟨hlen2, _⟩ := hinh.2.2.2.2.1 (Φ₀.toGraph.nodes[v]'hvG) (List.getElem_mem hvG) hgk
              have hed_len : (Φ₀.nodes[v]'hv).edges.length = 2 := by
                have h2 := congrArg List.length (uGraphNodes_getElem_toGraph Φ₀ hv).2
                simp only [List.length_map] at h2; omega
              match hed_eq : (Φ₀.nodes[v]'hv).edges with
              | [p₁, p₂] =>
                  have hp₁_lt := hch p₁ (by rw [hed_eq]; simp); have hp₂_lt := hch p₂ (by rw [hed_eq]; simp)
                  rw [hed_eq] at hm
                  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hm
                  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
                  have hcm₁ : m₁ ∈ ((uEvalWithY Φ₀.nodes mask u).getD p₁.1 0).support := by
                    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm₁
                    rw [MvPolynomial.mem_support_iff]; intro hz; rw [hz, mul_zero] at hm₁; exact hm₁ rfl
                  have hcm₂ : m₂ ∈ ((uEvalWithY Φ₀.nodes mask u).getD p₂.1 0).support := by
                    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm₂
                    rw [MvPolynomial.mem_support_iff]; intro hz; rw [hz, mul_zero] at hm₂; exact hm₂ rfl
                  have hch_eq : (Φ₀.toGraph.nodes[v]'hvG).children = [p₁.1, p₂.1] := by
                    rw [(uGraphNodes_getElem_toGraph Φ₀ hv).2, hed_eq]; simp
                  rw [hch_eq, wdeg_add, ih p₁.1 hp₁_lt (hp₁_lt.trans hv) m₁ hcm₁,
                    ih p₂.1 hp₂_lt (hp₂_lt.trans hv) m₂ hcm₂]
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                    uGraphSyntacticDeg_take Φ₀.toGraph hvG hp₁_lt,
                    uGraphSyntacticDeg_take Φ₀.toGraph hvG hp₂_lt]
              | [] | [_] | _ :: _ :: _ :: _ => simp [hed_eq] at hed_len

private theorem uEvalWithY_subst_eq {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) (hval : uGraphNodesValidFrom 0 (d4ToG ns) = true) (mask : ℕ → Bool) (u : ℕ) :
    let P := (uEvalMasked ns mask).getD u 0
    ∀ v < ns.length, MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases P MvPolynomial.X)
        ((uEvalWithY ns mask u).getD v 0) = (uEvalMasked ns mask).getD v 0 ∧
      MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases (0 : MvPolynomial (Fin n) R) MvPolynomial.X)
        ((uEvalWithY ns mask u).getD v 0) = (uEvalMasked ns (fun w => mask w || decide (w = u))).getD v 0 := by
  intro P v; induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv
      have hloc :=
        uGraphNodesValidFrom_take_elem (d4ToG ns) 0 v (by simpa [d4ToG] using hval) (by simpa [d4ToG] using hv)
      simp only [d4ToG, List.getElem_map, UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true,
        List.mem_map, decide_eq_true_eq] at hloc
      have hch : ∀ p ∈ (ns[v]'hv).edges, p.1 < v := fun p hp => hloc.2 p.1 ⟨p, hp, rfl⟩
      rw [uEvalWithY_step ns mask u hv hch, uEvalMasked_step ns mask hv hch, uEvalMasked_step ns _ hv hch]
      by_cases hmv : mask v
      · simp [hmv]
      · simp only [hmv, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
        by_cases hvu : v = u
        · subst hvu; simp only [↓reduceIte, MvPolynomial.eval₂Hom_X', Fin.cases_zero, decide_true]
          exact ⟨by dsimp only [P]; rw [uEvalMasked_step ns mask hv hch]; simp [hmv], trivial⟩
        · simp only [hvu, decide_false, ↓reduceIte]
          cases hk : (ns[v]'hv).kind with
          | constOne => simp [UCircNode.evalStep, hk]
          | var i => simp [UCircNode.evalStep, hk]
          | sum =>
              simp only [UCircNode.evalStep, hk, map_list_sum, List.map_map, Function.comp_def, map_mul,
                MvPolynomial.eval₂Hom_C]
              constructor <;> congr 1 <;> refine List.map_congr_left fun p hp => ?_
              · rw [(ih p.1 (hch p hp) ((hch p hp).trans hv)).1]
              · rw [(ih p.1 (hch p hp) ((hch p hp).trans hv)).2]
          | prod =>
              simp only [UCircNode.evalStep, hk, map_list_prod, List.map_map, Function.comp_def, map_mul,
                MvPolynomial.eval₂Hom_C]
              constructor <;> congr 1 <;> refine List.map_congr_left fun p hp => ?_
              · rw [(ih p.1 (hch p hp) ((hch p hp).trans hv)).1]
              · rw [(ih p.1 (hch p hp) ((hch p hp).trans hv)).2]

private theorem eval_finSuccEquiv_eq {R : Type} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (p : MvPolynomial (Fin (n + 1)) R) :
    Polynomial.eval P (MvPolynomial.finSuccEquiv R n p) =
      MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases P MvPolynomial.X) p := by
  let f := (Polynomial.evalRingHom P).comp (MvPolynomial.finSuccEquiv R n).toRingHom
  change f p = _; suffices f = MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases P MvPolynomial.X) from by rw [this]
  exact MvPolynomial.ringHom_ext (fun c => by simp [f, MvPolynomial.finSuccEquiv_apply])
    (Fin.cases (by simp [f, MvPolynomial.finSuccEquiv_X_zero]) fun j => by simp [f, MvPolynomial.finSuccEquiv_X_succ])

private def maskScore {n : ℕ} (G : UArithGraph n 1) (r : ℕ) (mask : ℕ → Bool) : ℕ :=
  (Finset.univ.filter fun v : Fin G.nodes.length => !mask v.val && decide (r / 3 < G.syntacticDeg v.val)).card

private theorem raz_cut_step {R : Type} [CommRing R] {n r : ℕ} (hr : 3 ≤ r)
    (Φ₀ : UArithCircuit R n 1) (hinh : InNormalHomogForm Φ₀.toGraph r) (mask : ℕ → Bool)
    (hne : (uEvalMasked Φ₀.nodes mask).getD (Φ₀.outputs 0) 0 ≠ 0) :
    ∃ (P Q : MvPolynomial (Fin n) R) (du : ℕ) (mask' : ℕ → Bool),
      1 ≤ du ∧ du ≤ 2 * r / 3 ∧ 1 ≤ r - du ∧ r - du ≤ 2 * r / 3 ∧ P.IsHomogeneous du ∧ Q.IsHomogeneous (r - du) ∧
      (uEvalMasked Φ₀.nodes mask).getD (Φ₀.outputs 0) 0 = (uEvalMasked Φ₀.nodes mask').getD (Φ₀.outputs 0) 0 + P * Q ∧
      maskScore Φ₀.toGraph r mask' < maskScore Φ₀.toGraph r mask := by
  classical
  have hWF := hinh.1; simp only [UArithGraph.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF
  have hout_ltG : Φ₀.outputs 0 < Φ₀.toGraph.nodes.length := hWF.2 0
  have hout_lt : Φ₀.outputs 0 < Φ₀.nodes.length := by simpa [UArithCircuit.toGraph] using hout_ltG
  have hout_deg : Φ₀.toGraph.syntacticDeg (Φ₀.outputs 0) = r := hinh.2.2.1.2 0
  have hch_all : ∀ v (hv : v < Φ₀.nodes.length), ∀ p ∈ (Φ₀.nodes[v]'hv).edges, p.1 < v := fun v hv p hp => by
    have hvG : v < Φ₀.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hv
    have hloc := uGraphNodesValidFrom_take_elem Φ₀.toGraph.nodes 0 v hWF.1 hvG
    simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
    exact hloc.2 p.1 (by rw [(uGraphNodes_getElem_toGraph Φ₀ hv).2]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hnmask : ∀ w (hw : w < Φ₀.nodes.length),
      (uEvalMasked Φ₀.nodes mask).getD w 0 ≠ 0 → mask w = false := fun w hw hwne => by
    by_contra hm; have hz := uEvalMasked_step Φ₀.nodes mask hw (hch_all w hw)
    rw [Bool.eq_true_of_not_eq_false hm] at hz; simp at hz; exact hwne hz
  let S : Finset (Fin Φ₀.nodes.length) := Finset.univ.filter fun v =>
    !mask v.val && decide (r / 3 < Φ₀.toGraph.syntacticDeg v.val) &&
      decide ((uEvalMasked Φ₀.nodes mask).getD v.val 0 ≠ 0)
  have hSne : S.Nonempty := ⟨⟨Φ₀.outputs 0, hout_lt⟩, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨⟨hnmask _ hout_lt hne, by rw [hout_deg]; omega⟩, hne⟩⟩
  let uFin := S.min' hSne; let u := uFin.val; have hu_lt : u < Φ₀.nodes.length := uFin.isLt
  have huG : u < Φ₀.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hu_lt
  have hu_mem := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hu_mem
  obtain ⟨⟨hu_nmask, hu_gt⟩, hu_ne⟩ := hu_mem
  have hu_min : ∀ w < u, (hwt : w < Φ₀.nodes.length) → mask w = false → r / 3 < Φ₀.toGraph.syntacticDeg w →
      (uEvalMasked Φ₀.nodes mask).getD w 0 = 0 := fun w hwu hwt hwm hwd => by
    by_contra hwne; refine absurd (Finset.min'_le S ⟨w, hwt⟩ ?_) (Nat.not_le_of_lt hwu)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨⟨hwm, hwd⟩, hwne⟩
  let du := Φ₀.toGraph.syntacticDeg u; have hdu_gt : r / 3 < du := hu_gt; have hu_nmask' : mask u = false := hu_nmask
  have hdu_le : du ≤ 2 * r / 3 := by
    dsimp only [du]; rw [uGraphSyntacticDeg_step_prefix Φ₀.toGraph u huG]
    have hgk := (uGraphNodes_getElem_toGraph Φ₀ hu_lt).1; cases hk : (Φ₀.nodes[u]'hu_lt).kind with
    | constOne =>
        have := hinh.2.2.2.1 ⟨.constOne, (Φ₀.nodes[u]'hu_lt).edges.map Prod.fst⟩
          (List.mem_map.mpr ⟨Φ₀.nodes[u]'hu_lt, List.getElem_mem hu_lt, by simp [hk]⟩); simp at this
    | var i =>
        rw [hk] at hgk; have hsd1 : Φ₀.toGraph.syntacticDeg u = 1 := by
          rw [uGraphSyntacticDeg_step_prefix Φ₀.toGraph u huG]; simp [UGraphNode.syntacticDegStep, hgk]
        rw [hsd1] at hu_gt; omega
    | sum =>
        have hu_ev := uEvalMasked_step Φ₀.nodes mask hu_lt (hch_all u hu_lt)
        rw [hu_nmask] at hu_ev; simp only [Bool.false_eq_true, ↓reduceIte] at hu_ev
        rw [uCircEvalStep_sum _ _ _ _ hk] at hu_ev
        have hex : ∃ p ∈ (Φ₀.nodes[u]'hu_lt).edges,
            MvPolynomial.C p.2 * (uEvalMasked Φ₀.nodes mask).getD p.1 0 ≠ 0 := by
          by_contra hall; push Not at hall
          exact hu_ne (hu_ev.trans (List.sum_eq_zero fun x hx => by
            rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hall p hp))
        rcases hex with ⟨p, hp, hpne⟩; have hp_lt := hch_all u hu_lt p hp
        have hp_ev_ne : (uEvalMasked Φ₀.nodes mask).getD p.1 0 ≠ 0 :=
          fun hz => by rw [hz, mul_zero] at hpne; exact hpne rfl
        rw [hk] at hgk; obtain ⟨d0, hd0⟩ := hinh.2.2.1.1 (Φ₀.toGraph.nodes[u]'huG) (List.getElem_mem huG) hgk
        have hp_mem : p.1 ∈ (Φ₀.toGraph.nodes[u]'huG).children :=
          (uGraphNodes_getElem_toGraph Φ₀ hu_lt).2 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
        have hloc := uGraphNodesValidFrom_take_elem Φ₀.toGraph.nodes 0 u hWF.1 huG
        simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
        have hdu_eq : Φ₀.toGraph.syntacticDeg u = Φ₀.toGraph.syntacticDeg p.1 := by
          rw [uGraphSyntacticDeg_step_prefix Φ₀.toGraph u huG, uGraphSyntacticDegStep_sum _ _ hgk,
            list_foldl_max_eq _ _ d0
              (fun q hq => by rw [uGraphSyntacticDeg_take Φ₀.toGraph huG (hloc.2 q hq)]; exact hd0 q hq)
              (fun h => by simp [h] at hp_mem), ← hd0 p.1 hp_mem]
        exact absurd (hu_min p.1 hp_lt (hp_lt.trans hu_lt) (hnmask p.1 (hp_lt.trans hu_lt) hp_ev_ne)
          (by rw [← hdu_eq]; exact hu_gt)) hp_ev_ne
    | prod =>
        rw [hk] at hgk; obtain ⟨hlen2, _⟩ := hinh.2.2.2.2.1 (Φ₀.toGraph.nodes[u]'huG) (List.getElem_mem huG) hgk
        have hed_len : (Φ₀.nodes[u]'hu_lt).edges.length = 2 := by
          have h2 := congrArg List.length (uGraphNodes_getElem_toGraph Φ₀ hu_lt).2; simp only [List.length_map] at h2
          omega
        match hed_eq : (Φ₀.nodes[u]'hu_lt).edges with
        | [p₁, p₂] =>
            have hp₁_lt := hch_all u hu_lt p₁ (by rw [hed_eq]; simp)
            have hp₂_lt := hch_all u hu_lt p₂ (by rw [hed_eq]; simp)
            have hu_ev := uEvalMasked_step Φ₀.nodes mask hu_lt (hch_all u hu_lt)
            rw [hu_nmask] at hu_ev; simp only [Bool.false_eq_true, ↓reduceIte] at hu_ev
            rw [uCircEvalStep_prod _ _ _ _ hk, hed_eq] at hu_ev
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hu_ev
            have hp₁_ne : (uEvalMasked Φ₀.nodes mask).getD p₁.1 0 ≠ 0 :=
              fun hz => by rw [hz, mul_zero, zero_mul] at hu_ev; exact hu_ne hu_ev
            have hp₂_ne : (uEvalMasked Φ₀.nodes mask).getD p₂.1 0 ≠ 0 :=
              fun hz => by rw [hz, mul_zero, mul_zero] at hu_ev; exact hu_ne hu_ev
            have hc₁_le : Φ₀.toGraph.syntacticDeg p₁.1 ≤ r / 3 := by
              by_contra hgt; exact hp₁_ne (hu_min p₁.1 hp₁_lt (hp₁_lt.trans hu_lt)
                (hnmask p₁.1 (hp₁_lt.trans hu_lt) hp₁_ne) (by omega))
            have hc₂_le : Φ₀.toGraph.syntacticDeg p₂.1 ≤ r / 3 := by
              by_contra hgt; exact hp₂_ne (hu_min p₂.1 hp₂_lt (hp₂_lt.trans hu_lt)
                (hnmask p₂.1 (hp₂_lt.trans hu_lt) hp₂_ne) (by omega))
            have hch_eq : (Φ₀.toGraph.nodes[u]'huG).children = [p₁.1,
              p₂.1] := by rw [(uGraphNodes_getElem_toGraph Φ₀ hu_lt).2, hed_eq]; simp
            rw [uGraphSyntacticDegStep_prod _ _ hgk, hch_eq]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              uGraphSyntacticDeg_take Φ₀.toGraph huG hp₁_lt, uGraphSyntacticDeg_take Φ₀.toGraph huG hp₂_lt]; omega
        | [] | [_] | _ :: _ :: _ :: _ => simp [hed_eq] at hed_len
  let P := (uEvalMasked Φ₀.nodes mask).getD u 0; let gy := (uEvalWithY Φ₀.nodes mask u).getD (Φ₀.outputs 0) 0
  let F := MvPolynomial.finSuccEquiv R n gy; let g₀ := F.coeff 0; let g₁ := F.coeff 1; let g₂ := F.coeff 2
  let Q := g₁ + g₂ * P; let mask' : ℕ → Bool := fun w => mask w || decide (w = u)
  have hP_hom : P.IsHomogeneous du := uEvalMasked_isHomogeneous Φ₀ hinh mask u hu_lt
  have hcoeff : ∀ k : ℕ, (r < k * du → F.coeff k = 0) ∧ (k * du ≤ r →
    (F.coeff k).IsHomogeneous (r - k * du)) := fun k => by
    have hm_deg : ∀ m' : Fin n →₀ ℕ, (F.coeff k).coeff m' ≠ 0 → k * du + ∑ i : Fin n, m' i = r := fun m' hm' => by
      have hw := uEvalWithY_wdeg Φ₀ hinh mask u (Φ₀.outputs 0) hout_lt (Finsupp.cons k m')
        (by rw [MvPolynomial.mem_support_iff, ← MvPolynomial.finSuccEquiv_coeff_coeff]; exact hm')
      simp only [wdeg, Finsupp.cons_zero, Finsupp.cons_succ] at hw; rw [hout_deg] at hw; exact hw
    refine ⟨fun hgt => by ext m'; by_contra hm'; have := hm_deg m' hm'; omega, fun hle m' hm' => ?_⟩
    have hcm' := hm_deg m' hm'
    have hwt : (Finsupp.weight 1 m' : ℕ) = ∑ i : Fin n, m' i := by simp [Finsupp.weight_apply, Finsupp.sum_fintype]
    rw [hwt]; omega
  have hF_eq : F = Polynomial.C g₀ + Polynomial.C g₁ * Polynomial.X + Polynomial.C g₂ * Polynomial.X ^ 2 := by
    ext k m'; rcases k with _ | _ | _ | k <;> [simp [g₀]; simp [g₁]; simp [g₂]; skip]
    have h3 : 3 * du ≤ (k + 3) * du := Nat.mul_le_mul_right du (by omega)
    have hk0 : F.coeff (k + 3) = 0 := (hcoeff (k + 3)).1 (by omega); simp [hk0, g₀, g₁, g₂]
  have hsubst :=
    uEvalWithY_subst_eq Φ₀.nodes (by simpa [d4ToG, UArithCircuit.toGraph] using hWF.1) mask u (Φ₀.outputs 0) hout_lt
  have hg_mask : (uEvalMasked Φ₀.nodes mask).getD (Φ₀.outputs 0) 0 =
      (uEvalMasked Φ₀.nodes mask').getD (Φ₀.outputs 0) 0 + P * Q := by
    have he1 := eval_finSuccEquiv_eq P gy; rw [hsubst.1] at he1
    have he0 := eval_finSuccEquiv_eq (0 : MvPolynomial (Fin n) R) gy; rw [hsubst.2] at he0
    have hg0_eq : g₀ = (uEvalMasked Φ₀.nodes mask').getD (Φ₀.outputs 0) 0 := by
      rw [← he0]; change g₀ = Polynomial.eval 0 F; rw [hF_eq]; simp
    change (uEvalMasked Φ₀.nodes mask).getD (Φ₀.outputs 0) 0 = _
    rw [← he1]; change Polynomial.eval P F = _; rw [hF_eq, hg0_eq]; simp only [Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]; dsimp only [Q]; ring
  have hQ_hom : Q.IsHomogeneous (r - du) := MvPolynomial.IsHomogeneous.add (by simpa using (hcoeff 1).2 (by omega))
    (by by_cases h2le : 2 * du ≤ r
        · simpa [show r - 2 * du + du = r - du by omega] using ((hcoeff 2).2 h2le).mul hP_hom
        · have h2z : g₂ = 0 := (hcoeff 2).1 (by omega); simp [h2z, MvPolynomial.isHomogeneous_zero])
  have hscore_lt : maskScore Φ₀.toGraph r mask' < maskScore Φ₀.toGraph r mask :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
        Bool.or_eq_false_iff, mask'] at hv ⊢; exact ⟨hv.1.1, hv.2⟩,
      fun heq => by
        have hu_in : (⟨u,
          huG⟩ : Fin Φ₀.toGraph.nodes.length) ∈ Finset.univ.filter fun v : Fin Φ₀.toGraph.nodes.length =>
            !mask v.val && decide (r / 3 < Φ₀.toGraph.syntacticDeg v.val) := by
          simp [hu_nmask', show r / 3 < Φ₀.toGraph.syntacticDeg u from hdu_gt]
        rw [← heq] at hu_in; simp [mask'] at hu_in⟩)
  exact ⟨P, Q, du, mask', by omega, hdu_le, by omega, by omega, hP_hom, hQ_hom, hg_mask, hscore_lt⟩

/-- Pair-sum decomposition backing Raz Proposition 2.7 (`raz_prop_2_7_pair_decomp`):
every well-formed circuit `Φ` of size `s` computing a degree-`r ≥ 3` homogeneous polynomial
decomposes as `∑ t ∈ ts, t.1 * t.2.1` with `1 ≤ ts.length ≤ 3 * (s + 1) * r ^ 2` pairs of
homogeneous factors each of degree `∈ [1, ⌊2r/3⌋]`. -/
theorem raz_prop_2_7_pair_decomp {R : Type} [CommRing R] {n r : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n)
    (Φ : UArithCircuit R n 1) (hWF : Φ.WellFormed = true)
    (hhom : MvPolynomial.IsHomogeneous (Φ.toMvPolyVec 0) r) :
    ∃ ts : List (MvPolynomial (Fin n) R × MvPolynomial (Fin n) R × ℕ), ts ≠ [] ∧ ts.length ≤ 3 * (Φ.size + 1) * r ^ 2 ∧
      (∀ t ∈ ts, 1 ≤ t.2.2 ∧ t.2.2 ≤ 2 * r / 3 ∧ 1 ≤ r - t.2.2 ∧ r - t.2.2 ≤ 2 * r / 3 ∧
        t.1.IsHomogeneous t.2.2 ∧ t.2.1.IsHomogeneous (r - t.2.2)) ∧
      (ts.map fun t => t.1 * t.2.1).sum = Φ.toMvPolyVec 0 := by
  obtain ⟨Φ₀, hinh, _, hnv, hΦ₀⟩ :=
    raz_prop_2_3_normalHomogForm_nonvar (by omega : 1 ≤ r) hn Φ hWF fun j => by fin_cases j; exact hhom
  have hdecomp : ∀ (k : ℕ) (mask : ℕ → Bool), maskScore Φ₀.toGraph r mask ≤ k →
      ∃ ts : List (MvPolynomial (Fin n) R × MvPolynomial (Fin n) R × ℕ), ts.length ≤ k ∧
        (∀ t ∈ ts, 1 ≤ t.2.2 ∧ t.2.2 ≤ 2 * r / 3 ∧ 1 ≤ r - t.2.2 ∧ r - t.2.2 ≤ 2 * r / 3 ∧
          t.1.IsHomogeneous t.2.2 ∧ t.2.1.IsHomogeneous (r - t.2.2)) ∧
        (ts.map fun t => t.1 * t.2.1).sum = (uEvalMasked Φ₀.nodes mask).getD (Φ₀.outputs 0) 0 := by
    intro k; induction k with
    | zero =>
        intro mask hle; have hWF' := hinh.1
        simp only [UArithGraph.WellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
          decide_eq_true_eq, true_implies] at hWF'
        have hout_ltG := hWF'.2 0
        have hout_lt : Φ₀.outputs 0 < Φ₀.nodes.length := by simpa [UArithCircuit.toGraph] using hout_ltG
        have hz : (uEvalMasked Φ₀.nodes mask).getD (Φ₀.outputs 0) 0 = 0 := by
          by_cases hm : mask (Φ₀.outputs 0)
          · have hch : ∀ p ∈ (Φ₀.nodes[Φ₀.outputs 0]'hout_lt).edges, p.1 < Φ₀.outputs 0 := fun p hp => by
              have hloc := uGraphNodesValidFrom_take_elem Φ₀.toGraph.nodes 0 _ hWF'.1 hout_ltG
              simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
              exact hloc.2 p.1 (by
                simp only [UArithCircuit.toGraph, List.getElem_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
            rw [uEvalMasked_step Φ₀.nodes mask hout_lt hch, hm]; rfl
          · have hmem : (⟨Φ₀.outputs 0, hout_ltG⟩ : Fin Φ₀.toGraph.nodes.length) ∈
                Finset.univ.filter fun v : Fin Φ₀.toGraph.nodes.length =>
                  !mask v.val && decide (r / 3 < Φ₀.toGraph.syntacticDeg v.val) := by
              have hdeg0 : Φ₀.toGraph.syntacticDeg (Φ₀.outputs 0) = r := hinh.2.2.1.2 0; simp [hm]; rw [hdeg0]; omega
            have := Finset.card_pos.mpr ⟨_, hmem⟩; change 0 < maskScore Φ₀.toGraph r mask at this; omega
        exact ⟨[], le_rfl, fun _ h => absurd h List.not_mem_nil, by rw [List.map_nil, List.sum_nil, hz]⟩
    | succ k ih =>
        intro mask hle; by_cases hz : (uEvalMasked Φ₀.nodes mask).getD (Φ₀.outputs 0) 0 = 0
        · exact ⟨[], Nat.zero_le _, fun _ h => absurd h List.not_mem_nil, by rw [List.map_nil, List.sum_nil, hz]⟩
        · obtain ⟨P, Q, du, mask', h1, h2, h3, h4, hP, hQ, hstep, hsc⟩ := raz_cut_step hr Φ₀ hinh mask hz
          obtain ⟨ts, hts_len, hts_ok, hts_sum⟩ := ih mask' (by omega)
          exact ⟨(P, Q, du) :: ts, by simp; omega,
            fun t ht =>
              by rcases List.mem_cons.mp ht with rfl | ht' <;> [exact ⟨h1, h2, h3, h4, hP, hQ⟩; exact hts_ok t ht'],
            by simp only [List.map_cons, List.sum_cons, hstep, hts_sum, add_comm]⟩
  have hsc0 : maskScore Φ₀.toGraph r (fun _ => false) ≤ 3 * r + 3 * Φ.size * r ^ 2 + 1 := by
    have hsub : (Finset.univ.filter fun v : Fin Φ₀.toGraph.nodes.length =>
        !false && decide (r / 3 < Φ₀.toGraph.syntacticDeg v.val)) ⊆
        Finset.univ.filter fun v : Fin Φ₀.toGraph.nodes.length => (Φ₀.toGraph.nodes[v.val]).isNonVar := fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_false, Bool.true_and, decide_eq_true_eq] at hv ⊢
      by_contra hnv_v; cases hkv : (Φ₀.toGraph.nodes[v.val]'v.isLt).kind with
      | var i =>
          have hsd1 : Φ₀.toGraph.syntacticDeg v.val = 1 := by
            rw [uGraphSyntacticDeg_step_prefix Φ₀.toGraph v.val v.isLt]; simp [UGraphNode.syntacticDegStep, hkv]
          omega
      | constOne | sum | prod => simp [UGraphNode.isNonVar, hkv] at hnv_v
    have hcard_eq : (Finset.univ.filter fun v : Fin Φ₀.toGraph.nodes.length =>
        (Φ₀.toGraph.nodes[v.val]).isNonVar).card = Φ₀.toGraph.nodes.countP UGraphNode.isNonVar := by
      have hmap : Φ₀.toGraph.nodes = (List.finRange Φ₀.toGraph.nodes.length).map fun v => Φ₀.toGraph.nodes[v.val] := by
        apply List.ext_getElem <;> simp
      have hin : (Finset.univ.filter fun v : Fin Φ₀.toGraph.nodes.length => (Φ₀.toGraph.nodes[v.val]).isNonVar) =
          ((List.finRange Φ₀.toGraph.nodes.length).filter fun v => (Φ₀.toGraph.nodes[v.val]).isNonVar).toFinset := by
        ext v; simp
      rw [hin, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      conv_rhs => rw [hmap, List.countP_map]
      rw [List.countP_eq_length_filter]; simp only [Function.comp_def]
    exact ((Finset.card_le_card hsub).trans hcard_eq.le).trans hnv
  obtain ⟨ts0, hts0_len, hts0_ok, hts0_sum⟩ := hdecomp _ (fun _ => false) hsc0
  have hΦ₀_eq : (uEvalMasked Φ₀.nodes (fun _ => false)).getD (Φ₀.outputs 0) 0 = Φ.toMvPolyVec 0 := by
    rw [uEvalMasked_false]; exact hΦ₀ 0
  let ts : List (MvPolynomial (Fin n) R × MvPolynomial (Fin n) R × ℕ) :=
    if ts0.isEmpty then [(0, 0, 2 * r / 3)] else ts0
  have hts_ne : ts ≠ [] := by dsimp only [ts]; cases ts0 <;> simp
  have hts_len : ts.length ≤ 3 * (Φ.size + 1) * r ^ 2 := by
    dsimp only [ts]; have hr3_le : 3 * r + 1 ≤ 3 * r ^ 2 := by nlinarith
    split_ifs with he
    · simp only [List.length_singleton]; nlinarith
    · have : 3 * r + 3 * Φ.size * r ^ 2 + 1 ≤ 3 * (Φ.size + 1) * r ^ 2 := (by nlinarith); omega
  have hts_ok : ∀ t ∈ ts, 1 ≤ t.2.2 ∧ t.2.2 ≤ 2 * r / 3 ∧ 1 ≤ r - t.2.2 ∧ r - t.2.2 ≤ 2 * r / 3 ∧
      t.1.IsHomogeneous t.2.2 ∧ t.2.1.IsHomogeneous (r - t.2.2) := fun t ht => by
    dsimp only [ts] at ht; split_ifs at ht with he
    · simp only [List.mem_singleton] at ht; subst ht; dsimp only
      exact ⟨by omega, le_rfl, by omega, by omega, MvPolynomial.isHomogeneous_zero (Fin n) R (2 * r / 3),
        MvPolynomial.isHomogeneous_zero (Fin n) R (r - 2 * r / 3)⟩
    · exact hts0_ok t ht
  have hts_sum : (ts.map fun t => t.1 * t.2.1).sum = Φ.toMvPolyVec 0 := by
    rw [← hΦ₀_eq, ← hts0_sum]; dsimp only [ts]; split_ifs with he <;> [rw [List.isEmpty_iff.mp he]; rfl]; simp
  exact ⟨ts, hts_ne, hts_len, hts_ok, hts_sum⟩

/-- **Raz Proposition 2.7 (`raz_prop_2_7_normalDepth4`):**
Every well-formed circuit `Φ` of size `s` computing a homogeneous polynomial `g` of degree
`r ≥ 3` over `n ≥ 1` variables compiles into an equivalent tree circuit `Ψ` in `InNormalDepth4Form`
of degree `r` with `≤ 18 * (Φ.size + 1) * r ^ 3 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)`
total edges (`Ψ.size`) and `≤ 12 * (Φ.size + 1) * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3)`
`.prod` gates (matching `O(s · C(n + r₀ - 1, r₀) · r³)` size and `O(s · C(n + r₀ - 1, r₀) · r²)`
product gates where `r₀ = ⌊2r/3⌋`). -/
theorem raz_prop_2_7_normalDepth4 {R : Type} [CommRing R] {n r : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n)
    (Φ : UArithCircuit R n 1) (hWF : Φ.WellFormed = true)
    (hhom : MvPolynomial.IsHomogeneous (Φ.toMvPolyVec 0) r) :
    ∃ Ψ : UArithCircuit R n 1, InNormalDepth4Form Ψ.toGraph r ∧
      Ψ.size ≤ 18 * (Φ.size + 1) * r ^ 3 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) ∧
      (Ψ.nodes.countP fun nd => decide (nd.kind = .prod)) ≤
        12 * (Φ.size + 1) * r ^ 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) ∧
      Ψ.toMvPolyVec 0 = Φ.toMvPolyVec 0 := by
  obtain ⟨ts, hts_ne, hts_len, hts_ok, hts_sum⟩ := raz_prop_2_7_pair_decomp hr hn Φ hWF hhom
  obtain ⟨hin4, hev, hpc, hsz⟩ := d4Build_circuit_spec hn hr ts hts_ne hts_ok
  have hC_pos : 1 ≤ Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := Nat.choose_pos (by omega)
  refine ⟨_, hin4, ?_, ?_, hev.trans hts_sum⟩
  · have h1 : Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) * (r + 2) + 3 ≤
        6 * r * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := (by nlinarith)
    exact hsz.trans ((Nat.mul_le_mul hts_len h1).trans (by ring_nf; exact le_rfl))
  · have h1 : 2 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) + 1 ≤
        4 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) := (by omega)
    exact hpc.trans ((Nat.mul_le_mul hts_len h1).trans (by ring_nf; exact le_rfl))

end RazNormalForms

end PNP.Raz10CutObstructionAndNormalForms
