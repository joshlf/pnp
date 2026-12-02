/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GrigorievLinearNSAndPCLowerBound

/-!
# Grigoriev's Positivstellensatz Degree Lower Bound for Tseitin and Characteristic Separation

This module proves Grigoriev's (2001) linear degree lower bound for Positivstellensatz
(sum-of-squares plus ideal) refutations of Tseitin tautologies over every ordered field, and
contrasts it with constant-degree Nullstellensatz refutations over `𝔽₂`.

1. **Positive semidefiniteness of Grigoriev's functional.** For every `h` of weight `≤ D` with
   `2D ≤ d`, `L(h²) ≥ 0` (`grigorievFunctional_mul_self_nonneg`). The characters of weight `≤ D`
   fall into the coset classes of the small-cut relation, `L(Z^u Z^w)` equals
   `(-1)^{σ(u)} (-1)^{σ(w)}` when `u` and `w` lie in the same class and `0` otherwise, so
   `L(h²) = ∑_{classes C} (∑_{u ∈ C} h_u (-1)^{σ(u)})²`, a finite sum of squares.
2. **Positivstellensatz refutations.** `PsatzRefutation F bools axioms` is an identity
   `∑_t c_t q_t² + ∑_j p_j f_j + ∑_i r_i b_i = -1` with `c_t ≥ 0` over an ordered field. A
   PSD degree annihilator (`PsdAnnihilator`) rules out every such identity of degree `≤ d`
   (`PsdAnnihilator.psatz_deg_gt`).
3. **Grigoriev's bound.** Under `GrigorievHyp G E d` with vertex degrees `≤ d`, every
   Positivstellensatz refutation of the `{±1}`, parity, and CNF encodings of Tseitin has degree
   `> d` (`grigoriev_tseitin_sos_degree_lb`); on the explicit expander this is `> n / 200`
   (`grigoriev_explicit_tseitin_sos_degree_lb`).
4. **Characteristic separation.** Over `ZMod 2` the CNF encoding of every odd-charge Tseitin
   formula has a Nullstellensatz refutation with constant multipliers and degree at most the
   maximum vertex degree (`tseitin_zmod2_algNS_deg_le`), whereas over every field of
   characteristic `≠ 2` Nullstellensatz and Polynomial Calculus need degree `> n / 200`, and so do
   Positivstellensatz refutations over `ℚ` (`ns_f2_not_simulated_by_sos_or_charNe2_pc`).

## References

- Dima Grigoriev (2001), *Linear lower bound on degrees of Positivstellensatz calculus proofs for
  the parity*, Theor. Comput. Sci. 259(1–2), 613–622.
- Dima Grigoriev and Nicolai Vorobjov (2001), *Complexity of Null- and Positivstellensatz proofs*,
  Ann. Pure Appl. Logic 113(1–3), 153–160.
- Grant Schoenebeck (2008), *Linear level Lasserre lower bounds for certain k-CSPs*, FOCS 2008,
  593–602.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GrigorievPositivstellensatzAndCharSep

open PNP.PigeonholeTreeResolution (Lit Clause CNF Clause.eval CNF.eval)
open PNP.DAGResolutionWidthSize (TseitinGraph incEdges totalCharge tseitinCNF parityClausesAux
  xorList)
open PNP.ExpanderCosetROperatorCore (ZModGroupAlg zmodWt)
open PNP.ExpanderCosetROperatorCore.ZModGroupAlg (basis ofScalar algSupportWtLe as_sum_basis
  coeff_basis coeff_sum coeff_smul coeff_add smul_mul_assoc_alg ofScalar_mul_eq_smul)
open PNP.AlgebraicProofCore (polyDeg clausePoly litPoly AlgNSRefutation PCProof
  polyDeg_clausePoly_le)
open PNP.GrigorievTseitinFourierCosetCore
open PNP.GrigorievLinearNSAndPCLowerBound

/-! ## Section 1: Positive Semidefiniteness of Grigoriev's Functional -/

section PSD

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **Fiberwise sum of squares.** For any labelling `ρ` and weights `c`,
`∑_u ∑_w [ρ u = ρ w] c_u c_w = ∑_r (∑_{ρ u = r} c_u)² ≥ 0`. -/
theorem sum_sum_ite_eq_nonneg {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (ρ : ι → κ)
    (c : ι → F) : 0 ≤ ∑ u, ∑ w, (if ρ u = ρ w then c u * c w else 0) := by
  classical
  let S : κ → F := fun r => ∑ w, if ρ w = r then c w else 0
  have h1 : (∑ u, ∑ w, (if ρ u = ρ w then c u * c w else 0)) = ∑ u, c u * S (ρ u) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : ρ u = ρ w
    · simp [h]
    · simp [h, Ne.symm h]
  have h2 : (∑ u, c u * S (ρ u)) = ∑ r, S r * S r := by
    rw [← Finset.sum_fiberwise Finset.univ ρ (fun u => c u * S (ρ u))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]),
      ← Finset.sum_mul, Finset.sum_filter]
  rw [h1, h2]
  exact Finset.sum_nonneg fun r _ => mul_self_nonneg _

variable {G : TseitinGraph} {χ : Fin G.numV → Bool} {E d : Nat}

/-- **The functional on a product of two low-weight characters.** For `u`, `w` of weight `≤ d`
with `wt(u + w) ≤ d`, `L(Z^{u+w}) = (-1)^{σ(u)} (-1)^{σ(w)}` if `ρ(u) = ρ(w)` and `0`
otherwise. -/
theorem cosetImage_add_coeff_zero (hyp : GrigorievHyp G E d) {u w : EVec G}
    (hu : zmodWt u ≤ d) (hw : zmodWt w ≤ d) (huw : zmodWt (u + w) ≤ d) :
    (cosetImage F χ d (u + w)).coeff 0 =
      if cosetRep χ d u = cosetRep χ d w then
        parSign F (cosetSign χ d u) * parSign F (cosetSign χ d w) else 0 := by
  rw [cosetImage_of_le huw, coeff_smul, coeff_basis]
  by_cases hr : cosetRep χ d u = cosetRep χ d w
  · have hrw : CosetRel χ (cosetRep χ d u) w (cosetSign χ d w) := by
      rw [hr]; exact cosetRel_symm (cosetSign_spec hw)
    have hrel : CosetRel χ u w (cosetSign χ d u + cosetSign χ d w) :=
      cosetRel_trans hyp (cosetSign_spec hu) hrw hu hw
    have hrel0 : CosetRel χ 0 (u + w) (cosetSign χ d u + cosetSign χ d w) := by
      obtain ⟨U, hU, hc, hp⟩ := hrel
      exact ⟨U, hU, by rw [zero_add]; exact hc, hp⟩
    have hrep : cosetRep χ d (u + w) = 0 :=
      (cosetRep_eq_of_rel hyp (by simp) huw hrel0).symm.trans (cosetRep_zero d)
    have hsgn : cosetSign χ d (u + w) = cosetSign χ d u + cosetSign χ d w := by
      rw [cosetSign_of_rel hyp (by simp) huw hrel0, cosetSign_zero hyp, add_zero]
    simp [hrep, hsgn, hr, parSign_add]
  · have hne : (0 : EVec G) ≠ cosetRep χ d (u + w) := by
      intro h0
      obtain ⟨a, ha⟩ := (cosetRep_eq_zero_iff hyp huw).mp h0.symm
      have hrel : CosetRel χ u w a := by
        obtain ⟨U, hU, hc, hp⟩ := ha
        exact ⟨U, hU, by rw [hc, add_zero], hp⟩
      exact hr (cosetRep_eq_of_rel hyp hu hw hrel)
    simp [hne, hr]

/-- **Grigoriev's pseudo-expectation is positive semidefinite
(`grigorievFunctional_mul_self_nonneg`).** Over every ordered field, if `GrigorievHyp G E d`
holds, then `L(h · h) ≥ 0` for every `h` of support weight `≤ D` with `2D ≤ d`. -/
theorem grigorievFunctional_mul_self_nonneg (hyp : GrigorievHyp G E d) {D : Nat} (hD : 2 * D ≤ d)
    (h : ZModGroupAlg F 2 G.numE) (hh : algSupportWtLe D h) :
    0 ≤ grigorievFunctional F G χ d (h * h) := by
  classical
  have hprod : h * h = ∑ u, h.coeff u • (basis u * h) := by
    calc h * h = (∑ u, h.coeff u • basis u) * h := by rw [← as_sum_basis h]
      _ = ∑ u, h.coeff u • (basis u * h) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => smul_mul_assoc_alg _ _ _
  have hexp : grigorievFunctional F G χ d (h * h) =
      ∑ u, ∑ w, h.coeff u * (h.coeff w * (cosetImage F χ d (u + w)).coeff 0) := by
    unfold grigorievFunctional
    rw [hprod, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, grigorievR_basis_mul, coeff_smul, coeff_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [coeff_smul]
  let c : EVec G → F := fun u => h.coeff u * parSign F (cosetSign χ d u)
  have hterm : ∀ u w, h.coeff u * (h.coeff w * (cosetImage F χ d (u + w)).coeff 0) =
      if cosetRep χ d u = cosetRep χ d w then c u * c w else 0 := by
    intro u w
    by_cases hu0 : h.coeff u = 0
    · simp [c, hu0]
    by_cases hw0 : h.coeff w = 0
    · simp [c, hw0]
    have hu := hh u hu0
    have hw := hh w hw0
    have huw := PNP.ExpanderCosetROperatorCore.zmodWt_add_le u w
    rw [cosetImage_add_coeff_zero hyp (by omega) (by omega) (by omega)]
    split_ifs
    · simp only [c]; ring
    · simp
  rw [hexp]
  simp only [hterm]
  exact sum_sum_ite_eq_nonneg (cosetRep χ d) c

end PSD

/-! ## Section 2: Positivstellensatz Refutations and PSD Annihilators -/

section Psatz

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}

/-- A **Positivstellensatz refutation** of `axioms` with Boolean axioms `bools` over an ordered
field: `∑_t c_t q_t² + ∑_j p_j f_j + ∑_i r_i b_i = -1` with every `c_t ≥ 0`. -/
structure PsatzRefutation (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    (bools : Fin n → MvPolynomial (Fin n) F) (axioms : List (MvPolynomial (Fin n) F)) where
  sq : List (F × MvPolynomial (Fin n) F)
  sq_nonneg : ∀ t ∈ sq, 0 ≤ t.1
  axPolys : List (MvPolynomial (Fin n) F)
  axLen : axPolys.length = axioms.length
  boolPolys : Fin n → MvPolynomial (Fin n) F
  identity : (sq.map fun t => MvPolynomial.C t.1 * t.2 ^ 2).sum +
    (∑ j : Fin axioms.length, (axPolys[j.val]'(by rw [axLen]; exact j.isLt)) * axioms[j.val]) +
    (∑ i : Fin n, boolPolys i * bools i) = -1

open Classical in
/-- Degree of a `PsatzRefutation`: the maximum of `2 deg q_t`, `deg p_j + deg f_j`, and
`deg r_i + deg b_i` over nonzero products. -/
noncomputable def PsatzRefutation.deg {bools : Fin n → MvPolynomial (Fin n) F}
    {axioms : List (MvPolynomial (Fin n) F)} (π : PsatzRefutation F bools axioms) : Nat :=
  max ((π.sq.map fun t => 2 * polyDeg t.2).foldl max 0)
    (max ((Finset.univ : Finset (Fin axioms.length)).sup fun j =>
      let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
      if p = 0 ∨ axioms[j.val] = 0 then 0 else polyDeg p + polyDeg axioms[j.val])
      ((Finset.univ : Finset (Fin n)).sup fun i =>
        if π.boolPolys i = 0 then 0 else polyDeg (π.boolPolys i) + polyDeg (bools i)))

/-- Soundness of `PsatzRefutation`: no refutation exists if some point zeroes all axioms and
Boolean axioms. -/
theorem psatz_sound {bools : Fin n → MvPolynomial (Fin n) F}
    {axioms : List (MvPolynomial (Fin n) F)} (π : PsatzRefutation F bools axioms) (x : Fin n → F)
    (hax : ∀ f ∈ axioms, MvPolynomial.eval x f = 0)
    (hbool : ∀ i, MvPolynomial.eval x (bools i) = 0) : False := by
  have h := congrArg (MvPolynomial.eval x) π.identity
  have hsq : ∀ l : List (F × MvPolynomial (Fin n) F), (∀ t ∈ l, 0 ≤ t.1) →
      0 ≤ MvPolynomial.eval x ((l.map fun t => MvPolynomial.C t.1 * t.2 ^ 2).sum) := by
    intro l hl
    induction l with
    | nil => simp
    | cons t l ih =>
        rw [List.map_cons, List.sum_cons, map_add]
        refine add_nonneg ?_ (ih fun s hs => hl s (List.mem_cons_of_mem _ hs))
        rw [map_mul, MvPolynomial.eval_C, map_pow]
        exact mul_nonneg (hl t List.mem_cons_self) (sq_nonneg _)
  have h1 : MvPolynomial.eval x (∑ j : Fin axioms.length,
      (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, hax _ (List.getElem_mem j.isLt), mul_zero]
  have h2 : MvPolynomial.eval x (∑ i : Fin n, π.boolPolys i * bools i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hbool i, mul_zero]
  rw [map_add, map_add, h1, h2, add_zero, add_zero, map_neg, map_one] at h
  have h3 := hsq π.sq π.sq_nonneg
  rw [h] at h3
  linarith

/-- A **PSD degree annihilator**: a degree annihilator whose functional `[Z^0] R(·)` is
nonnegative on squares of weight `≤ d / 2` and positive at `1`. -/
structure PsdAnnihilator (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (n m d : Nat) (axioms : List (MvPolynomial (Fin n) F))
    extends DegreeAnnihilator F n m d axioms where
  psd : ∀ (D : Nat) (g : ZModGroupAlg F 2 m), 2 * D ≤ d → algSupportWtLe D g →
    0 ≤ (R (g * g)).coeff 0
  one_pos : 0 < (R 1).coeff 0

namespace PsdAnnihilator

variable {m d : Nat} {axioms : List (MvPolynomial (Fin n) F)} (A : PsdAnnihilator F n m d axioms)

-- Helper: every element of a list is bounded by its `foldl max`.
private theorem le_foldl_max' : ∀ (xs : List Nat) (init : Nat),
    init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init
  | [], init => ⟨le_rfl, fun _ h => nomatch h⟩
  | a :: as, init => by
      obtain ⟨h1, h2⟩ := le_foldl_max' as (max init a)
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx

/-- **Positivstellensatz degree lower bound from a PSD annihilator.** -/
theorem psatz_deg_gt {bools : Fin n → MvPolynomial (Fin n) F}
    (hbool : ∀ i, A.eval (bools i) = 0) (π : PsatzRefutation F bools axioms) : d < π.deg := by
  by_contra hle_not
  have hle : π.deg ≤ d := Nat.le_of_not_lt hle_not
  let L : MvPolynomial (Fin n) F → F := fun p => (A.R (A.eval p)).coeff 0
  have hL_add : ∀ p q, L (p + q) = L p + L q := by
    intro p q; simp only [L, map_add, coeff_add]
  have hsq_deg : ∀ t ∈ π.sq, 2 * polyDeg t.2 ≤ d := fun t ht =>
    le_trans ((le_foldl_max' _ 0).2 _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
      (le_trans (le_max_left _ _) hle)
  have hsq : ∀ l : List (F × MvPolynomial (Fin n) F), (∀ t ∈ l, 0 ≤ t.1 ∧ 2 * polyDeg t.2 ≤ d) →
      0 ≤ L ((l.map fun t => MvPolynomial.C t.1 * t.2 ^ 2).sum) := by
    intro l hl
    induction l with
    | nil => simp [L]
    | cons t l ih =>
        rw [List.map_cons, List.sum_cons, hL_add]
        refine add_nonneg ?_ (ih fun s hs => hl s (List.mem_cons_of_mem _ hs))
        obtain ⟨hc, hdeg⟩ := hl t List.mem_cons_self
        simp only [L]
        rw [map_mul, A.eval_C, map_pow, pow_two, ofScalar_mul_eq_smul, map_smul, coeff_smul]
        exact mul_nonneg hc (A.psd _ _ hdeg (A.eval_wt _ le_rfl))
  have hax : L (∑ j : Fin axioms.length,
      (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]) = 0 := by
    simp only [L]
    rw [map_sum, map_sum]
    have hz : ∀ j : Fin axioms.length,
        A.R (A.eval ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val])) = 0 := by
      intro j
      rw [map_mul]
      by_cases hp : π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) = 0
      · rw [hp, map_zero, zero_mul, map_zero]
      by_cases hf : axioms[j.val] = 0
      · rw [hf, map_zero, mul_zero, map_zero]
      have h1 := Finset.sup_le_iff.mp (le_of_max_le_left (le_of_max_le_right hle)) j
        (Finset.mem_univ j)
      have hc : ¬ (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) = 0 ∨ axioms[j.val] = 0) := by
        rintro (hc | hc)
        · exact hp hc
        · exact hf hc
      simp only [hc, ↓reduceIte] at h1
      exact A.poly_mul_zero _ _ h1 (A.eval_wt _ le_rfl)
        (A.ax _ (List.getElem_mem j.isLt) (by omega))
    rw [Finset.sum_eq_zero fun j _ => hz j]
    rfl
  have hbz : L (∑ i : Fin n, π.boolPolys i * bools i) = 0 := by
    simp only [L]
    rw [map_sum, map_sum]
    rw [Finset.sum_eq_zero fun i _ => by rw [map_mul, hbool i, mul_zero, map_zero]]
    rfl
  have hid := congrArg L π.identity
  rw [hL_add, hL_add, hax, hbz, add_zero, add_zero] at hid
  have hneg : L (-1) = -(A.R 1).coeff 0 := by
    simp only [L, map_neg, map_one, PNP.ExpanderCosetROperatorCore.ZModGroupAlg.coeff_neg]
  rw [hneg] at hid
  have h3 := hsq π.sq fun t ht => ⟨π.sq_nonneg t ht, hsq_deg t ht⟩
  have h4 := A.one_pos
  linarith

end PsdAnnihilator

end Psatz

/-! ## Section 3: Grigoriev's Linear Positivstellensatz Lower Bound for Tseitin -/

section TseitinSoS

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {G : TseitinGraph} {χ : Fin G.numV → Bool} {E d : Nat}

/-- `2 ≠ 0` in an ordered field. -/
theorem two_ne_zero_of_ordered : (2 : F) ≠ 0 := two_pos.ne'

/-- `(R 1).coeff 0 = 1 > 0` for Grigoriev's operator. -/
theorem grigorievR_one_coeff_pos (hyp : GrigorievHyp G E d) :
    0 < (grigorievR F G χ d 1).coeff 0 := by
  rw [grigorievR_one hyp]
  simp

/-- PSD annihilator for the `{±1}` Tseitin system. -/
noncomputable def fourierPsdAnnihilator (hyp : GrigorievHyp G E d)
    (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    PsdAnnihilator F G.numE G.numE d (tseitinFourierSys F G χ) :=
  { fourierAnnihilator hyp hΔ with
    psd := fun _ g hD hg => grigorievFunctional_mul_self_nonneg hyp hD g hg
    one_pos := grigorievR_one_coeff_pos hyp }

/-- PSD annihilator for the parity Tseitin system. -/
noncomputable def boolPsdAnnihilator (hyp : GrigorievHyp G E d)
    (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    PsdAnnihilator F G.numE G.numE d (tseitinPolySys F G χ) :=
  { boolAnnihilator two_ne_zero_of_ordered hyp hΔ with
    psd := fun _ g hD hg => grigorievFunctional_mul_self_nonneg hyp hD g hg
    one_pos := grigorievR_one_coeff_pos hyp }

/-- PSD annihilator for the CNF clause polynomials of Tseitin. -/
noncomputable def cnfPsdAnnihilator (hyp : GrigorievHyp G E d)
    (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    PsdAnnihilator F G.numE G.numE d ((tseitinCNF G χ).map (clausePoly F)) :=
  { cnfAnnihilator two_ne_zero_of_ordered hyp hΔ with
    psd := fun _ g hD hg => grigorievFunctional_mul_self_nonneg hyp hD g hg
    one_pos := grigorievR_one_coeff_pos hyp }

/-- The Boolean axioms `x_i² - x_i`. -/
noncomputable def boolBools (F : Type) [Field F] (n : Nat) : Fin n → MvPolynomial (Fin n) F :=
  fun i => MvPolynomial.X i ^ 2 - MvPolynomial.X i

/-- **Grigoriev's (2001) linear Positivstellensatz degree lower bound for Tseitin
(`grigoriev_tseitin_sos_degree_lb`).** Over every ordered field (in particular `ℚ` and `ℝ`), if
`GrigorievHyp G E d` holds and all vertex degrees are `≤ d`, every Positivstellensatz refutation
of the `{±1}` system (Boolean axioms `y² - 1`), of the parity system, and of the CNF clause
polynomials (Boolean axioms `x² - x`) has degree `> d`. -/
theorem grigoriev_tseitin_sos_degree_lb (hyp : GrigorievHyp G E d)
    (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    (∀ π : PsatzRefutation F (fourierBools F G.numE) (tseitinFourierSys F G χ), d < π.deg) ∧
    (∀ π : PsatzRefutation F (boolBools F G.numE) (tseitinPolySys F G χ), d < π.deg) ∧
    (∀ π : PsatzRefutation F (boolBools F G.numE) ((tseitinCNF G χ).map (clausePoly F)),
      d < π.deg) :=
  ⟨fun π => (fourierPsdAnnihilator hyp hΔ).psatz_deg_gt (fun i => fourierEval_edge i) π,
    fun π => (boolPsdAnnihilator hyp hΔ).psatz_deg_gt
      (fun i => boolEval_boolAxiom two_ne_zero_of_ordered i) π,
    fun π => (cnfPsdAnnihilator hyp hΔ).psatz_deg_gt
      (fun i => boolEval_boolAxiom two_ne_zero_of_ordered i) π⟩

/-- **Explicit linear Positivstellensatz lower bound
(`grigoriev_explicit_tseitin_sos_degree_lb`).** For every ordered field `F`, every `n ≥ 4200`,
and every odd charge on the explicit expander, every Positivstellensatz refutation of each
encoding has degree `> (n / 93 - 1) / 2 ≥ n / 200`. -/
theorem grigoriev_explicit_tseitin_sos_degree_lb (n : Nat) (hn : 4200 ≤ n)
    (χ : Fin (explicitTseitinGraph n).numV → Bool)
    (hodd : totalCharge (explicitTseitinGraph n) χ = true) :
    (∀ π : PsatzRefutation F (fourierBools F (explicitTseitinGraph n).numE)
      (tseitinFourierSys F (explicitTseitinGraph n) χ), n / 200 < π.deg) ∧
    (∀ π : PsatzRefutation F (boolBools F (explicitTseitinGraph n).numE)
      (tseitinPolySys F (explicitTseitinGraph n) χ), n / 200 < π.deg) ∧
    (∀ π : PsatzRefutation F (boolBools F (explicitTseitinGraph n).numE)
      ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly F)), n / 200 < π.deg) := by
  have hyp := explicit_grigorievHyp n (by omega) ((n / 93 - 1) / 2) (by omega)
  have hΔ : ∀ v, (incEdges (explicitTseitinGraph n) v).length ≤ (n / 93 - 1) / 2 := fun v =>
    le_trans ((PNP.AlekhnovichRazborovTseitinWidthLB.explicit_mgt_tseitin_dagRes_exp_lb n
      (by omega) χ hodd).1 v) (by omega)
  obtain ⟨h1, h2, h3⟩ := grigoriev_tseitin_sos_degree_lb (F := F) (χ := χ) hyp hΔ
  have hle : n / 200 ≤ (n / 93 - 1) / 2 := by omega
  exact ⟨fun π => lt_of_le_of_lt hle (h1 π), fun π => lt_of_le_of_lt hle (h2 π),
    fun π => lt_of_le_of_lt hle (h3 π)⟩

end TseitinSoS

/-! ## Section 4: Constant-Degree `NS_{𝔽₂}` Refutations and Characteristic Separation -/

section CharSep

-- Helper: `2 = 0` in `ZMod 2`-polynomials.
private theorem zmod2_poly_two_eq_zero {k : Nat} : (2 : MvPolynomial (Fin k) (ZMod 2)) = 0 := by
  change ((2 : Nat) : MvPolynomial (Fin k) (ZMod 2)) = 0
  rw [← map_natCast MvPolynomial.C 2]
  have hz : ((2 : Nat) : ZMod 2) = 0 := by decide
  rw [hz, map_zero]

/-- Over `ZMod 2`, the clause polynomials of the CNF encoding of `⊕_{e ∈ vs} x_e = t` sum to the
linear polynomial `∑_{e ∈ vs} x_e + t`. -/
theorem zmod2_parityClauses_sum {m : Nat} :
    ∀ (vs : List (Fin m)) (t : Bool),
      ((parityClausesAux vs t).map (clausePoly (ZMod 2))).sum =
        (vs.map (MvPolynomial.X : Fin m → MvPolynomial (Fin m) (ZMod 2))).sum +
          (if t then 1 else 0)
  | [], t => by cases t <;> simp [parityClausesAux, clausePoly]
  | v :: vs, t => by
      dsimp only [parityClausesAux]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      have hmap_mul : ∀ (s : Bool) (cs : CNF m),
          (cs.map (clausePoly (ZMod 2) ∘ fun c => ⟨v, s⟩ :: c)).sum =
            litPoly (ZMod 2) ⟨v, s⟩ * (cs.map (clausePoly (ZMod 2))).sum := by
        intro s cs
        induction cs with
        | nil => simp
        | cons c cs ih =>
            rw [List.map_cons, List.sum_cons, Function.comp_apply, List.map_cons, List.sum_cons,
              ih, mul_add]
            simp [clausePoly]
      rw [hmap_mul false, hmap_mul true, zmod2_parityClauses_sum vs (!t),
        zmod2_parityClauses_sum vs t]
      dsimp only [litPoly]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have h2 := zmod2_poly_two_eq_zero (k := m)
      cases t
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        ring
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        linear_combination (-(MvPolynomial.X v)) * h2

/-- Over `ZMod 2`, `∑_v ∑_{e ∋ v} x_e = 0` (every edge has two endpoints). -/
theorem zmod2_sum_incEdges_X_eq_zero (G : TseitinGraph) :
    (∑ v : Fin G.numV, ((incEdges G v).map
      (MvPolynomial.X : Fin G.numE → MvPolynomial (Fin G.numE) (ZMod 2))).sum) = 0 := by
  classical
  have h1 : ∀ v : Fin G.numV,
      ((incEdges G v).map (MvPolynomial.X : Fin G.numE → MvPolynomial (Fin G.numE) (ZMod 2))).sum =
        ∑ e : Fin G.numE, if e ∈ incEdges G v then MvPolynomial.X e else 0 := by
    intro v
    rw [← Finset.sum_filter, ← List.sum_toFinset _ (incEdges_nodup' G v)]
    congr 1
    ext e
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hne := G.no_self_loop e
  have hcount : (∑ v : Fin G.numV,
      (if e ∈ incEdges G v then (MvPolynomial.X e : MvPolynomial (Fin G.numE) (ZMod 2)) else 0)) =
      (∑ v : Fin G.numV, if v = (G.endpoints e).1 then MvPolynomial.X e else 0) +
        ∑ v : Fin G.numV, if v = (G.endpoints e).2 then MvPolynomial.X e else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1v : v = (G.endpoints e).1 <;> by_cases h2v : v = (G.endpoints e).2
    · exact False.elim (hne (h1v.symm.trans h2v))
    · have hm : e ∈ incEdges G v := (mem_incEdges_iff v e).mpr (Or.inl h1v.symm)
      simp only [hm, ↓reduceIte]
      simp [h1v, hne]
    · have hm : e ∈ incEdges G v := (mem_incEdges_iff v e).mpr (Or.inr h2v.symm)
      simp only [hm, ↓reduceIte]
      simp [h2v, Ne.symm hne]
    · have hm : e ∉ incEdges G v := fun h =>
        ((mem_incEdges_iff v e).mp h).elim (fun h' => h1v h'.symm) (fun h' => h2v h'.symm)
      simp [hm, h1v, h2v]
  rw [hcount]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← two_mul, zmod2_poly_two_eq_zero, zero_mul]

/-- Over `ZMod 2`, the clause polynomials of any odd-charge Tseitin CNF sum to `1`. -/
theorem zmod2_tseitin_sum_eq_one (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hodd : totalCharge G χ = true) :
    ((tseitinCNF G χ).map (clausePoly (ZMod 2))).sum = 1 := by
  classical
  have hsum_flat : ∀ (g : Fin G.numV → List (MvPolynomial (Fin G.numE) (ZMod 2)))
      (l : List (Fin G.numV)), (l.flatMap g).sum = (l.map fun v => (g v).sum).sum := by
    intro g l
    induction l with
    | nil => rfl
    | cons v vs ih => rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
  rw [tseitinCNF, List.map_flatMap, hsum_flat]
  have hmap : ((List.finRange G.numV).map fun v =>
        ((parityClausesAux (incEdges G v) (χ v)).map (clausePoly (ZMod 2))).sum) =
      (List.finRange G.numV).map fun v =>
        ((incEdges G v).map (MvPolynomial.X : Fin G.numE → MvPolynomial (Fin G.numE) (ZMod 2))).sum +
          (if χ v then 1 else 0) :=
    List.map_congr_left fun v _ => zmod2_parityClauses_sum (incEdges G v) (χ v)
  rw [hmap, ← Fin.sum_univ_def, Finset.sum_add_distrib, zmod2_sum_incEdges_X_eq_zero, zero_add]
  have hchg : (∑ v : Fin G.numV, (if χ v then (1 : MvPolynomial (Fin G.numE) (ZMod 2)) else 0)) =
      MvPolynomial.C (boolPar (totalCharge G χ)) := by
    rw [← chargePar_univ]
    simp only [chargePar, ind, Finset.mem_univ, ↓reduceIte, one_mul, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases χ v <;> simp [boolPar]
  rw [hchg, hodd]
  simp [boolPar]

/-- **Constant-degree `NS_{𝔽₂}` refutation of Tseitin (`tseitin_zmod2_algNS_deg_le`).** For every
odd-charge Tseitin graph of maximum degree `≤ Δ`, the CNF clause polynomials have an
`AlgNSRefutation (ZMod 2)` with all multipliers equal to `1` and degree `≤ Δ`. -/
theorem tseitin_zmod2_algNS_deg_le (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hodd : totalCharge G χ = true) (Δ : Nat) (hΔ : ∀ v, (incEdges G v).length ≤ Δ) :
    ∃ π : AlgNSRefutation (ZMod 2) ((tseitinCNF G χ).map (clausePoly (ZMod 2))), π.deg ≤ Δ := by
  classical
  set axioms := (tseitinCNF G χ).map (clausePoly (ZMod 2)) with haxioms
  let ones : List (MvPolynomial (Fin G.numE) (ZMod 2)) := axioms.map fun _ => 1
  have hlen : ones.length = axioms.length := by simp [ones]
  have hsum : (∑ j : Fin axioms.length, (ones[j.val]'(by rw [hlen]; exact j.isLt)) *
        axioms[j.val]) + (∑ i : Fin G.numE, (0 : MvPolynomial (Fin G.numE) (ZMod 2)) *
          (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 1 := by
    simp only [ones, List.getElem_map, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← List.sum_ofFn, List.ofFn_getElem]
    exact zmod2_tseitin_sum_eq_one G χ hodd
  refine ⟨⟨ones, hlen, fun _ => 0, hsum⟩, ?_⟩
  unfold AlgNSRefutation.deg
  refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => by simp)
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · have hmem : axioms[j.val] ∈ (tseitinCNF G χ).map (clausePoly (ZMod 2)) :=
      List.getElem_mem j.isLt
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hmem
    rw [tseitinCNF, List.mem_flatMap] at hc
    obtain ⟨v, _, hcv⟩ := hc
    have h1 : polyDeg (ones[j.val]'(by rw [hlen]; exact j.isLt)) = 0 := by
      simp [ones, polyDeg]
    rw [h1, zero_add]
    have h2 : axioms[j.val] = clausePoly (ZMod 2) c := hce.symm
    rw [h2]
    exact le_trans (polyDeg_clausePoly_le _ c)
      (le_trans (parityClausesAux_length_le' _ _ c hcv) (hΔ v))

/-- **Sharp characteristic separation (`ns_f2_not_simulated_by_sos_or_charNe2_pc`).** For every
`n ≥ 4200` and every odd charge on the explicit expander `G`:
1. over `ZMod 2` the Tseitin CNF has a Nullstellensatz refutation of degree `≤ 22`;
2. over every field with `2 ≠ 0`, every Nullstellensatz and every Polynomial Calculus
   refutation of the same CNF has degree `> n / 200`;
3. over `ℚ`, every Positivstellensatz refutation of the same CNF has degree `> n / 200`. -/
theorem ns_f2_not_simulated_by_sos_or_charNe2_pc (n : Nat) (hn : 4200 ≤ n)
    (χ : Fin (explicitTseitinGraph n).numV → Bool)
    (hodd : totalCharge (explicitTseitinGraph n) χ = true) :
    (∃ π : AlgNSRefutation (ZMod 2)
      ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly (ZMod 2))), π.deg ≤ 22) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      (∀ π : AlgNSRefutation F ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly F)),
        n / 200 < π.deg) ∧
      (∀ π : PCProof F ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly F)),
        n / 200 < π.deg)) ∧
    (∀ π : PsatzRefutation ℚ (boolBools ℚ (explicitTseitinGraph n).numE)
      ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly ℚ)), n / 200 < π.deg) := by
  refine ⟨tseitin_zmod2_algNS_deg_le _ χ hodd 22
      (PNP.AlekhnovichRazborovTseitinWidthLB.explicit_mgt_tseitin_dagRes_exp_lb n (by omega) χ
        hodd).1,
    fun F _ h2 => ?_, (grigoriev_explicit_tseitin_sos_degree_lb (F := ℚ) n hn χ hodd).2.2⟩
  obtain ⟨_, _, h3, _, _, h6, _⟩ := grigoriev_explicit_tseitin_degree_lb h2 n hn χ hodd
  have hle : n / 200 ≤ (n / 93 - 1) / 2 := by omega
  exact ⟨fun π => lt_of_le_of_lt hle (h3 π), fun π => lt_of_le_of_lt hle (h6 π)⟩

end CharSep

end PNP.GrigorievPositivstellensatzAndCharSep
