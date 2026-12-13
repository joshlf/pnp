/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RT22CommAlgebraBezoutCore
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Explicit Dual Polynomial, Repaired Waring-Interpolation Lemma, & `Theorem 1.10` (`RT22`)

This module proves the main structural collapse `commROABP ⊆ diagROABP` for C. Ramya and Anamay
Tengse, *"On Finer Separations Between Subclasses of Read-Once Oblivious ABPs"*, *STACS 2022*,
LIPIcs Vol. 219, pp. 53:1–53:18 (`doi:10.4230/LIPIcs.STACS.2022.53`, `arXiv:2201.06432`,
`doi:10.48550/arXiv.2201.06432`), entirely without `[MMM93]` or `[MS95]` black boxes:

1. **Taylor Shift & Explicit Local-Factor Dual Polynomial (`Section 1`):**
   - Defines `shiftAlg β` and `expFact μ := ∏ j, (μ j)!`, proving `diffAct_shiftAlg`,
     `eval_shiftAlg`, and `totalDegree_shiftAlg_le`.
   - Constructs the explicit dual polynomial `dualPoly B hcomm b f : MvPolynomial (Fin m) F` for
     each local-scalar factor `f` from `RT22CommAlgebraBezoutCore.LocalScalarDecomp`, proving exact
     Taylor duality (`dualPoly_diffAct_eval_recover`) and `DPD(h_u) ≤ dim_F R_u ≤ w^2`
     (`dualPoly_pdDimAll_le`, `Lemma 4.4`).
2. **Dummy-Variable Padding & Waring-Rank Restriction (`Section 2`):**
   - Formalizes padding `m ≤ w^2` via `MvPolynomial.rename (Fin.castLE hm)`, proving
     `rename_castLE_pdDimAll_le` and Waring-circuit restriction `PureDiagCircuit.restrictCastLE`,
     eliminating any unverified monotonicity assumption on `S(r, m)`.
3. **Repaired `Lemma 4.5` via Lagrange/Vandermonde Interpolation on `D' + 1` Points (`Section 3`):**
   - Formalizes `HasWaringRankLe` and `WaringBoundByDPD F r m S` using
     `SaxenaDiagonalDualityPITCore.PureDiagCircuit` (preserving scalar weights `β_k`).
   - Reuses `NisanWigdersonESymDepth3LB.lagrange_coeff_extract_mvPoly` on `D' + 1` points (`0 ≤ ℓ ≤ D'`)
     together with explicit negative controls showing `D'` points fail (including `D' = 0`),
     converting `D_{h}(G)(α)` into a `SumOfUnivProds F n` of size `≤ s * (D' + 1)` even when
     `deg(h) > D'`.
4. **Main Conversion Theorems & Contrapositive (`Section 4`):**
   - Proves `rt22_commROABP_to_diagROABP_tight` (`w^2 * (n + 1) * S` width bound, covering `n = 0`
     and `w = 0, 1`), `rt22_theorem_1_10_printed_bound` (`S * n * w^4` for `1 ≤ n`), and
     `rt22_remark_4_6_contrapositive`.
-/

set_option autoImplicit false

namespace PNP.RT22DualPolyAndDiagROABPTheorem

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.PartialDerivMatrixRankBounds
open PNP.NW97PartialDerivativeDimCore
open PNP.DGIJL24LocalBorderWaringCore
open PNP.DGIJL24GADLinearIndepAndSplitCore
open PNP.ROABPAndEvalDimension
open PNP.CommROABPFiniteDiffOperatorCore
open PNP.SaxenaDiagonalDualityPITCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.RT22CommAlgebraBezoutCore

/-! ## Section 1: Taylor Shift, Explicit Dual Polynomial `h_u`, & `DPD(h_u) ≤ m_u` -/

section DualPolyAndDPD

/-- Multivariable factorial product `μ! := ∏ j : Fin m, (μ j)!`. -/
def expFact {m : Nat} (μ : Fin m →₀ Nat) : Nat :=
  ∏ j : Fin m, (μ j).factorial

/-- Every `expFact μ` is strictly positive (`≥ 1`). -/
theorem expFact_pos {m : Nat} (μ : Fin m →₀ Nat) : 0 < expFact μ := by
  unfold expFact
  exact Finset.prod_pos fun j _ => Nat.factorial_pos (μ j)

/-- `expFact (μ + ν) = ∏ j, (μ j + ν j)!`. -/
theorem expFact_add_apply {m : Nat} (μ ν : Fin m →₀ Nat) :
    (expFact (μ + ν) : Nat) = ∏ j : Fin m, (μ j + ν j).factorial := by
  unfold expFact
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

private theorem descFactorial_add_mul_factorial : ∀ (k a : Nat),
    (a + k).descFactorial k * a.factorial = (a + k).factorial
  | 0, a => by simp
  | k + 1, a => by
      have ih := descFactorial_add_mul_factorial k (a + 1)
      have hsub : a + (k + 1) - k = a + 1 := by omega
      calc (a + (k + 1)).descFactorial (k + 1) * a.factorial
          = (a + 1) * (a + (k + 1)).descFactorial k * a.factorial := by
              rw [Nat.descFactorial_succ, hsub]
        _ = (a + 1 + k).descFactorial k * (a + 1).factorial := by
              rw [Nat.factorial_succ a, show a + (k + 1) = a + 1 + k by omega]
              ring
        _ = (a + (k + 1)).factorial := by
              rw [ih, show a + 1 + k = a + (k + 1) by omega]

/-- Factorial ratio `expFact (μ + β) = (∏ j, (μ j + β j).descFactorial (β j)) * expFact μ`
matching `coeff_monomialDiffAct` and `expFact`. -/
theorem expFact_add_eq_descFactorial_mul {m : Nat} (μ β : Fin m →₀ Nat) :
    expFact (μ + β) =
      (∏ j : Fin m, (μ j + β j).descFactorial (β j)) * expFact μ := by
  unfold expFact
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Finsupp.add_apply]
  exact (descFactorial_add_mul_factorial (β j) (μ j)).symm

/-- `S`-algebra shift automorphism `X j ↦ X j + C (β j)` on `MvPolynomial (Fin m) S`. -/
noncomputable def shiftAlg {S : Type} [CommRing S] {m : Nat} (β : Fin m → S) :
    MvPolynomial (Fin m) S →ₐ[S] MvPolynomial (Fin m) S :=
  MvPolynomial.aeval fun j => MvPolynomial.X j + MvPolynomial.C (β j)

/-- `shiftAlg β` fixes constants `MvPolynomial.C c`. -/
@[simp] theorem shiftAlg_C {S : Type} [CommRing S] {m : Nat} (β : Fin m → S) (c : S) :
    shiftAlg β (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [shiftAlg]

/-- `shiftAlg β` maps variable `MvPolynomial.X j` to `MvPolynomial.X j + MvPolynomial.C (β j)`. -/
@[simp] theorem shiftAlg_X {S : Type} [CommRing S] {m : Nat} (β : Fin m → S) (j : Fin m) :
    shiftAlg β (MvPolynomial.X j) = MvPolynomial.X j + MvPolynomial.C (β j) := by
  simp [shiftAlg]

/-- `shiftAlg (-β)` is inverse to `shiftAlg β`. -/
theorem shiftAlg_comp_neg {S : Type} [CommRing S] {m : Nat} (β : Fin m → S)
    (p : MvPolynomial (Fin m) S) :
    shiftAlg (-β) (shiftAlg β p) = p := by
  change (shiftAlg (-β)).comp (shiftAlg β) p = AlgHom.id S (MvPolynomial (Fin m) S) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  simp

/-- Evaluating `shiftAlg β p` at `γ` equals evaluating `p` at `γ + β`. -/
theorem eval_shiftAlg {S : Type} [CommRing S] {m : Nat} (β γ : Fin m → S)
    (p : MvPolynomial (Fin m) S) :
    MvPolynomial.eval γ (shiftAlg β p) = MvPolynomial.eval (fun j => γ j + β j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

/-- Formal partial derivative commutes with `shiftAlg β`. -/
theorem pderiv_shiftAlg {S : Type} [CommRing S] {m : Nat} (β : Fin m → S) (i : Fin m)
    (p : MvPolynomial (Fin m) S) :
    MvPolynomial.pderiv i (shiftAlg β p) = shiftAlg β (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_mul, map_mul, shiftAlg_X, MvPolynomial.pderiv_X, hp]
      have hderiv_shift : MvPolynomial.pderiv i (MvPolynomial.X j + MvPolynomial.C (β j)) =
          if j = i then (1 : MvPolynomial (Fin m) S) else 0 := by
        rw [map_add, MvPolynomial.pderiv_C, add_zero, MvPolynomial.pderiv_X]
        simp [Pi.single_apply, eq_comm]
      rw [hderiv_shift]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]

/-- Iterated partial derivative `iterPDeriv` commutes with `shiftAlg β`. -/
theorem iterPDeriv_shiftAlg {S : Type} [CommRing S] {m : Nat} (β : Fin m → S) :
    ∀ (e : Fin m → Nat) (p : MvPolynomial (Fin m) S),
      iterPDeriv e (shiftAlg β p) = shiftAlg β (iterPDeriv e p) := by
  have hpow : ∀ (i : Fin m) (k : Nat) (p : MvPolynomial (Fin m) S),
      ((fun q : MvPolynomial (Fin m) S => MvPolynomial.pderiv i q)^[k]) (shiftAlg β p) =
      shiftAlg β (((fun q : MvPolynomial (Fin m) S => MvPolynomial.pderiv i q)^[k]) p) := by
    intro i k
    induction k with
    | zero => intro p; simp
    | succ k ih =>
        intro p
        simp only [Function.iterate_succ_apply']
        rw [ih, pderiv_shiftAlg]
  intro e p
  unfold iterPDeriv
  have hfold : ∀ (ks : List (Fin m)) (q : MvPolynomial (Fin m) S),
      (ks.foldl (fun acc i => (fun f => MvPolynomial.pderiv i f)^[e i] acc) (shiftAlg β q)) =
      shiftAlg β (ks.foldl (fun acc i => (fun f => MvPolynomial.pderiv i f)^[e i] acc) q) := by
    intro ks q
    induction ks generalizing q with
    | nil => rfl
    | cons a as ih =>
        simp only [List.foldl_cons, hpow a (e a) q, ih]
  exact hfold (List.finRange m) p

/-- Differential operator `diffAct h` commutes with `shiftAlg β`. -/
theorem diffAct_shiftAlg {S : Type} [CommRing S] {m : Nat} (β : Fin m → S)
    (h p : MvPolynomial (Fin m) S) :
    diffAct h (shiftAlg β p) = shiftAlg β (diffAct h p) := by
  unfold diffAct
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hμ : μ = expToFinsupp (fun j => μ j) := by
    ext j; simp [expToFinsupp_apply]
  rw [map_mul, shiftAlg_C, hμ, monomialDiffAct_expToFinsupp_eq_iterPDeriv,
    monomialDiffAct_expToFinsupp_eq_iterPDeriv, iterPDeriv_shiftAlg]

/-- `shiftAlg β` never increases `totalDegree`. -/
theorem totalDegree_shiftAlg_le {S : Type} [CommRing S] {m : Nat} (β : Fin m → S)
    (p : MvPolynomial (Fin m) S) :
    (shiftAlg β p).totalDegree ≤ p.totalDegree := by
  have hp : p = ∑ μ ∈ p.support, MvPolynomial.C (p.coeff μ) * ∏ j : Fin m, MvPolynomial.X j ^ μ j := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ μ.support)]
    intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]
  conv_lhs => rw [hp, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum p.support _).trans (Finset.sup_le fun μ hμ => ?_)
  rw [map_mul, shiftAlg_C, map_prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (∏ j : Fin m, shiftAlg β (MvPolynomial.X j ^ μ j)).totalDegree ≤
      ∑ j : Fin m, μ j := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [map_pow, shiftAlg_X]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hlin : (MvPolynomial.X j + MvPolynomial.C (β j) : MvPolynomial (Fin m) S).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left (μ j) hlin).trans (by simp)
  have hsum_eq : (∑ j : Fin m, μ j) = μ.sum fun _ k => k := by
    rw [Finsupp.sum, ← Finset.sum_subset (Finset.subset_univ μ.support)]
    intro j _ hj
    exact Finsupp.notMem_support_iff.mp hj
  exact hprod.trans (hsum_eq ▸ MvPolynomial.le_totalDegree hμ)

/-- Evaluating `diffAct (MvPolynomial.map MvPolynomial.C h) p` at `C ∘ α` reduces to
`MvPolynomial.eval 0 (diffAct (MvPolynomial.map MvPolynomial.C h) (shiftAlg (C ∘ α) p))`. -/
theorem eval_diffAct_map_eq_eval_zero_shift {F : Type} [Field F] {n m : Nat}
    (h : MvPolynomial (Fin m) F) (α : Fin m → F)
    (p : MvPolynomial (Fin m) (MvPolynomial (Fin n) F)) :
    MvPolynomial.eval (fun j => MvPolynomial.C (α j))
        (diffAct (MvPolynomial.map MvPolynomial.C h) p) =
      MvPolynomial.eval 0
        (diffAct (MvPolynomial.map MvPolynomial.C h)
          (shiftAlg (fun j => MvPolynomial.C (α j)) p)) := by
  let β : Fin m → MvPolynomial (Fin n) F := fun j => MvPolynomial.C (α j)
  have hp : p = shiftAlg (-β) (shiftAlg β p) := (shiftAlg_comp_neg β p).symm
  conv_lhs => rw [hp, diffAct_shiftAlg, eval_shiftAlg]
  have hfun : (fun j => MvPolynomial.C (α j) + (-β) j) =
      (0 : Fin m → MvPolynomial (Fin n) F) := by
    funext j; simp [β]
  rw [hfun]

private theorem shiftAlg_eval₂_basis {F R : Type} [Field F] [CommRing R] [Algebra F R]
    {n m : Nat} (α : Fin m → F) (b : Fin m → R)
    (p : MvPolynomial (Fin m) (MvPolynomial (Fin n) F)) :
    let ι : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) R := MvPolynomial.map (algebraMap F R)
    let q := shiftAlg (fun j => MvPolynomial.C (α j)) p
    MvPolynomial.eval₂ ι (fun j => MvPolynomial.C (b j)) p =
      ∑ μ ∈ q.support,
        ι (q.coeff μ) * MvPolynomial.C (∏ j : Fin m, (b j - algebraMap F R (α j)) ^ μ j) := by
  intro ι q
  let β : Fin m → MvPolynomial (Fin n) F := fun j => MvPolynomial.C (α j)
  have hp : p = shiftAlg (-β) q := (shiftAlg_comp_neg β p).symm
  have hq : q = ∑ μ ∈ q.support, MvPolynomial.C (q.coeff μ) *
      ∏ j : Fin m, MvPolynomial.X j ^ μ j := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ μ.support)]
    intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]
  let ev := MvPolynomial.eval₂Hom ι (fun j => MvPolynomial.C (b j))
  conv_lhs => rw [hp, hq]
  change ev (shiftAlg (-β) _) = _
  rw [map_sum (shiftAlg (-β)), map_sum ev]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_mul (shiftAlg (-β)), shiftAlg_C, map_mul ev, MvPolynomial.eval₂Hom_C,
    map_prod (shiftAlg (-β)), map_prod ev]
  congr 1
  rw [map_prod MvPolynomial.C]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow (shiftAlg (-β)), map_pow ev, shiftAlg_X, map_pow MvPolynomial.C, map_add,
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
  have hι_neg : ι ((-β) j) = MvPolynomial.C (-algebraMap F R (α j)) := by
    simp [ι, β, MvPolynomial.map_C]
  rw [hι_neg, ← MvPolynomial.C_add, sub_eq_add_neg]

private theorem expSum_eq_fin_sum : ∀ {m : Nat} (e : Fin m → Nat),
    expSum e = ∑ j : Fin m, e j
  | 0, _ => by simp [expSum]
  | m + 1, e => by
      rw [expSum, Fin.sum_univ_succ, expSum_eq_fin_sum (Fin.tail e)]
      rfl

/-- `Finset` of all exponent `Finsupp`s `μ : Fin m →₀ Nat` of total degree `≤ d`. -/
noncomputable def boundedExpFinset (m d : Nat) : Finset (Fin m →₀ Nat) :=
  ((allBoundedExps m d).map expToFinsupp).toFinset

/-- Exact membership criterion for `boundedExpFinset m d`. -/
theorem mem_boundedExpFinset_iff (m d : Nat) (μ : Fin m →₀ Nat) :
    μ ∈ boundedExpFinset m d ↔ (μ.sum fun _ k => k) ≤ d := by
  simp only [boundedExpFinset, List.mem_toFinset, List.mem_map, mem_allBoundedExps_iff,
    expSum_eq_fin_sum]
  constructor
  · rintro ⟨e, he, rfl⟩
    have hsum : (expToFinsupp e).sum (fun _ k => k) = ∑ j : Fin m, e j := by
      rw [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _) (f := fun j => (expToFinsupp e) j)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [expToFinsupp_apply]
      · intro j _ hj
        exact Finsupp.notMem_support_iff.mp hj
    rwa [hsum]
  · intro hle
    refine ⟨fun j => μ j, ?_, ?_⟩
    · have hsum : (∑ j : Fin m, μ j) = μ.sum fun _ k => k := by
        rw [Finsupp.sum, ← Finset.sum_subset (Finset.subset_univ μ.support)]
        intro j _ hj
        exact Finsupp.notMem_support_iff.mp hj
      rwa [hsum]
    · ext j
      simp [expToFinsupp_apply]

/-- Canonical scalar point `α_u : Fin m → F` associated with local-scalar factor `f`. -/
noncomputable def localFactorPoint {F : Type} [Field F] {n w m : Nat}
    {B : ROABP F n w} {hcomm : IsCommutativeROABP B}
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm))
    (f : LocalFactor F (CommROABPAlg B hcomm)) : Fin m → F :=
  fun j => localScalarHom f.isLocal (f.proj (b j))

/-- Explicit `RT22` dual polynomial
`h_u(t) := ∑_{|e| < m_u} (λ₀(e_u * y_{u,R}^e) / e!) * t^e` in `MvPolynomial (Fin m) F`. -/
noncomputable def dualPoly {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm))
    (f : LocalFactor F (CommROABPAlg B hcomm)) : MvPolynomial (Fin m) F :=
  let α : Fin m → F := localFactorPoint b f
  let yR : Fin m → CommROABPAlg B hcomm := fun j => b j - algebraMap F _ (α j)
  let mu := Module.finrank F f.localRing
  ∑ μ ∈ boundedExpFinset m (mu - 1),
    MvPolynomial.monomial μ
      (roabpEvalFunctional B hcomm (f.idem * ∏ j : Fin m, yR j ^ μ j) / (expFact μ : F))

/-- Coefficient formula for `dualPoly`: equals `λ₀(e_u * y_{u,R}^μ) / μ!` for `|μ| < m_u`
and `0` otherwise. -/
theorem coeff_dualPoly {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm))
    (f : LocalFactor F (CommROABPAlg B hcomm)) (μ : Fin m →₀ Nat) :
    let α := localFactorPoint b f
    let yR : Fin m → CommROABPAlg B hcomm := fun j => b j - algebraMap F _ (α j)
    let mu := Module.finrank F f.localRing
    (dualPoly B hcomm b f).coeff μ =
      if μ.sum (fun _ k => k) ≤ mu - 1 then
        roabpEvalFunctional B hcomm (f.idem * ∏ j : Fin m, yR j ^ μ j) / (expFact μ : F)
      else 0 := by
  intro α yR mu
  unfold dualPoly
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : μ ∈ boundedExpFinset m (mu - 1)
  · have hle : μ.sum (fun _ k => k) ≤ mu - 1 := (mem_boundedExpFinset_iff m (mu - 1) μ).mp hmem
    simp only [hle, ↓reduceIte]
    rw [Finset.sum_eq_single μ]
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
      rfl
    · intro ν _ hν; simp [MvPolynomial.coeff_monomial, hν]
    · intro hnot; exact absurd hmem hnot
  · have hgt : ¬ μ.sum (fun _ k => k) ≤ mu - 1 := by
      intro hle
      exact hmem ((mem_boundedExpFinset_iff m (mu - 1) μ).mpr hle)
    simp only [hgt, ↓reduceIte]
    refine Finset.sum_eq_zero fun ν hν => ?_
    have hne : ν ≠ μ := fun h => hmem (h ▸ hν)
    simp [MvPolynomial.coeff_monomial, hne]

private theorem dualPoly_nilpotent_kill {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm))
    (f : LocalFactor F (CommROABPAlg B hcomm)) (μ : Fin m →₀ Nat)
    (hdeg : Module.finrank F f.localRing ≤ μ.sum fun _ k => k) :
    f.idem * ∏ j : Fin m, (b j - algebraMap F _ (localFactorPoint b f j)) ^ μ j = 0 := by
  let yR : Fin m → CommROABPAlg B hcomm := fun j => b j - algebraMap F _ (localFactorPoint b f j)
  let yu : Fin m → f.localRing := fun j => f.proj (yR j)
  have hyu_mem : ∀ j : Fin m, yu j ∈ localMaxIdeal f.isLocal := by
    intro j
    change localScalarHom f.isLocal (yu j) = 0
    simp [yu, yR, localFactorPoint]
  have hproj0 : f.proj (∏ j : Fin m, yR j ^ μ j) = 0 := by
    rw [map_prod]
    have hprod_eq : (∏ j : Fin m, f.proj (yR j ^ μ j)) = ∏ j : Fin m, yu j ^ μ j := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
    rw [hprod_eq]
    exact localScalarAlg_prod_nilpotent_eq_zero f.isLocal yu hyu_mem hdeg
  exact (f.proj_ker_idem _).mp hproj0

private theorem coeff_applyAlgCoeffLinear {F R : Type} [Field F] [CommRing R] [Algebra F R]
    {n : Nat} (ψ : R →ₗ[F] F) (P : MvPolynomial (Fin n) R) (μ : Fin n →₀ Nat) :
    (applyAlgCoeffLinear ψ P).coeff μ = ψ (P.coeff μ) := by
  classical
  unfold applyAlgCoeffLinear
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hμ : μ ∈ P.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν; simp [hν]
    · intro h; exact absurd hμ h
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
      rw [h0, map_zero]
    · intro ν hν
      have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
      simp [hne]

/-- **Exact Taylor Duality (`dualPoly_diffAct_eval_recover`):**
For every `p : MvPolynomial (Fin m) (MvPolynomial (Fin n) F)`, evaluating
`diffAct (MvPolynomial.map MvPolynomial.C (dualPoly B hcomm b f)) p` at `t = C ∘ localFactorPoint`
equals the `e_u`-projected basis evaluation of `p`. -/
theorem dualPoly_diffAct_eval_recover {F : Type} [Field F] [CharZero F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm))
    (f : LocalFactor F (CommROABPAlg B hcomm))
    (p : MvPolynomial (Fin m) (MvPolynomial (Fin n) F)) :
    MvPolynomial.eval (fun j => MvPolynomial.C (localFactorPoint b f j))
        (diffAct (MvPolynomial.map MvPolynomial.C (dualPoly B hcomm b f)) p) =
      ∑ ν ∈ p.support,
        roabpEvalFunctional B hcomm (f.idem * ∏ j : Fin m, b j ^ ν j) • (p.coeff ν) := by
  let S := MvPolynomial (Fin n) F
  let R := CommROABPAlg B hcomm
  let RS := MvPolynomial (Fin n) R
  let α := localFactorPoint b f
  let yR : Fin m → R := fun j => b j - algebraMap F R (α j)
  let h := dualPoly B hcomm b f
  let H : MvPolynomial (Fin m) S := MvPolynomial.map MvPolynomial.C h
  let q : MvPolynomial (Fin m) S := shiftAlg (fun j => MvPolynomial.C (α j)) p
  have hcoeff_all : ∀ μ : Fin m →₀ Nat,
      h.coeff μ * (expFact μ : F) = roabpEvalFunctional B hcomm (f.idem * ∏ j : Fin m, yR j ^ μ j) := by
    intro μ
    rw [coeff_dualPoly]
    have hm_pos : 1 ≤ Module.finrank F f.localRing := f.finrank_pos
    by_cases hle : μ.sum (fun _ k => k) ≤ Module.finrank F f.localRing - 1
    · simp only [hle, ↓reduceIte]
      have hne : (expFact μ : F) ≠ 0 := Nat.cast_ne_zero.mpr (expFact_pos μ).ne'
      exact div_mul_cancel₀ _ hne
    · simp only [hle, ↓reduceIte, zero_mul]
      have hge : Module.finrank F f.localRing ≤ μ.sum (fun _ k => k) := by omega
      rw [dualPoly_nilpotent_kill B hcomm b f μ hge, map_zero]
  have hlhs : MvPolynomial.eval (fun j => MvPolynomial.C (α j)) (diffAct H p) =
      ∑ μ ∈ q.support, roabpEvalFunctional B hcomm (f.idem * ∏ j : Fin m, yR j ^ μ j) • (q.coeff μ) := by
    rw [eval_diffAct_map_eq_eval_zero_shift, diffAct_eval_zero_symm]
    have hdiff_q : diffAct q H = ∑ μ ∈ q.support, MvPolynomial.C (q.coeff μ) * monomialDiffAct μ H :=
      rfl
    have hev : MvPolynomial.eval 0 (diffAct q H) =
        ∑ μ ∈ q.support, q.coeff μ * MvPolynomial.eval 0 (monomialDiffAct μ H) := by
      rw [hdiff_q, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_mul, MvPolynomial.eval_C]
    rw [hev]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hev_mon : MvPolynomial.eval 0 (monomialDiffAct μ H) =
        MvPolynomial.C ((expFact μ : F) * h.coeff μ) := by
      rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, coeff_monomialDiffAct, zero_add]
      have hcoe : H.coeff μ = MvPolynomial.C (h.coeff μ) := MvPolynomial.coeff_map _ _ _
      have hfact_coe : ((∏ i : Fin m, ((0 : Fin m →₀ Nat) i + μ i).descFactorial (μ i) : Nat) : S) =
          MvPolynomial.C (expFact μ : F) := by
        have hnat : (∏ i : Fin m, ((0 : Fin m →₀ Nat) i + μ i).descFactorial (μ i) : Nat) = expFact μ := by
          unfold expFact
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [Nat.descFactorial_self]
        rw [hnat, ← map_natCast MvPolynomial.C]
      rw [hcoe, hfact_coe, ← MvPolynomial.C_mul]
    rw [hev_mon, mul_comm (expFact μ : F) (h.coeff μ), hcoeff_all μ, MvPolynomial.smul_eq_C_mul,
      mul_comm]
  have hrhs_ev : ∀ r : MvPolynomial (Fin m) S,
      let ι : S →+* RS := MvPolynomial.map (algebraMap F R)
      let evB : MvPolynomial (Fin m) S →+* RS := MvPolynomial.eval₂Hom ι (fun j => MvPolynomial.C (b j))
      let φf : R →ₗ[F] F :=
        { toFun := fun z => roabpEvalFunctional B hcomm (f.idem * z)
          map_add' := fun x y => by rw [mul_add, map_add]
          map_smul' := fun _ _ => by simp }
      applyAlgCoeffLinear φf (evB r) =
        ∑ ν ∈ r.support, roabpEvalFunctional B hcomm (f.idem * ∏ j : Fin m, b j ^ ν j) • (r.coeff ν) := by
    intro r ι evB φf
    let fMap : MvPolynomial (Fin m) S →ₗ[F] S :=
      { toFun := fun w0 => applyAlgCoeffLinear φf (evB w0)
        map_add' := fun w1 w2 => by
          apply MvPolynomial.ext; intro τ
          rw [coeff_applyAlgCoeffLinear, map_add evB, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, map_add φf, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            coeff_applyAlgCoeffLinear, coeff_applyAlgCoeffLinear]
        map_smul' := fun c w0 => by
          apply MvPolynomial.ext; intro τ
          rw [coeff_applyAlgCoeffLinear]
          have hsm : evB (c • w0) = c • evB w0 := by
            rw [Algebra.smul_def, map_mul, Algebra.smul_def]
            congr 1
            change evB (MvPolynomial.C (MvPolynomial.C c)) = MvPolynomial.C (algebraMap F R c)
            rw [MvPolynomial.eval₂Hom_C]
            exact MvPolynomial.map_C (algebraMap F R) c
          rw [hsm, MvPolynomial.coeff_smul, map_smul, MvPolynomial.coeff_smul,
            coeff_applyAlgCoeffLinear]
          simp }
    conv_lhs => rw [show applyAlgCoeffLinear φf (evB r) = fMap r from rfl,
      MvPolynomial.as_sum r, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    change applyAlgCoeffLinear φf (evB (MvPolynomial.monomial ν (r.coeff ν))) =
      φf (∏ j : Fin m, b j ^ ν j) • r.coeff ν
    have hev_mon : evB (MvPolynomial.monomial ν (r.coeff ν)) =
        ι (r.coeff ν) * MvPolynomial.C (∏ j : Fin m, b j ^ ν j) := by
      have hm : MvPolynomial.monomial ν (r.coeff ν) =
          MvPolynomial.C (r.coeff ν) * ∏ j : Fin m, MvPolynomial.X j ^ ν j := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod]
        congr 1
        rw [← Finset.prod_subset (Finset.subset_univ ν.support)]
        intro j _ hj
        simp [Finsupp.notMem_support_iff.mp hj]
      rw [hm, map_mul, MvPolynomial.eval₂Hom_C, map_prod, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by
        rw [map_pow, MvPolynomial.eval₂Hom_X', map_pow]
    rw [hev_mon]
    apply MvPolynomial.ext; intro τ
    rw [coeff_applyAlgCoeffLinear, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul,
      smul_eq_mul]
    have hιc : (ι (r.coeff ν)).coeff τ = algebraMap F R ((r.coeff ν).coeff τ) :=
      MvPolynomial.coeff_map (algebraMap F R) (r.coeff ν) τ
    rw [hιc, mul_comm _ (algebraMap F R _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  let ι : S →+* RS := MvPolynomial.map (algebraMap F R)
  let evB : MvPolynomial (Fin m) S →+* RS := MvPolynomial.eval₂Hom ι (fun j => MvPolynomial.C (b j))
  let φf : R →ₗ[F] F :=
    { toFun := fun z => roabpEvalFunctional B hcomm (f.idem * z)
      map_add' := fun x y => by rw [mul_add, map_add]
      map_smul' := fun _ _ => by simp }
  have hshift_eq : applyAlgCoeffLinear φf (evB p) =
      ∑ μ ∈ q.support, φf (∏ j : Fin m, yR j ^ μ j) • (q.coeff μ) := by
    have hev_sh := shiftAlg_eval₂_basis α b p
    change evB p = ∑ μ ∈ q.support, ι (q.coeff μ) * MvPolynomial.C (∏ j : Fin m, yR j ^ μ j) at hev_sh
    have happ_add : ∀ s : Finset (Fin m →₀ Nat), ∀ g : (Fin m →₀ Nat) → RS,
        applyAlgCoeffLinear φf (∑ μ ∈ s, g μ) = ∑ μ ∈ s, applyAlgCoeffLinear φf (g μ) := by
      intro s g
      induction s using Finset.induction_on with
      | empty =>
          apply MvPolynomial.ext; intro τ
          simp [coeff_applyAlgCoeffLinear]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          apply MvPolynomial.ext; intro τ
          rw [coeff_applyAlgCoeffLinear, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add,
            ← coeff_applyAlgCoeffLinear φf (g a) τ, ← coeff_applyAlgCoeffLinear φf (∑ μ ∈ s, g μ) τ,
            ← ih, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hev_sh, happ_add]
    refine Finset.sum_congr rfl fun μ _ => ?_
    apply MvPolynomial.ext; intro τ
    rw [coeff_applyAlgCoeffLinear, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul,
      smul_eq_mul]
    have hιc : (ι (q.coeff μ)).coeff τ = algebraMap F R ((q.coeff μ).coeff τ) :=
      MvPolynomial.coeff_map (algebraMap F R) (q.coeff μ) τ
    rw [hιc, mul_comm _ (algebraMap F R _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  change applyAlgCoeffLinear φf (evB p) =
      ∑ μ ∈ q.support, roabpEvalFunctional B hcomm (f.idem * ∏ j : Fin m, yR j ^ μ j) • (q.coeff μ)
    at hshift_eq
  rw [hlhs, ← hshift_eq]
  exact hrhs_ev p

/-- **Dual Polynomial `DPD` Bound (`dualPoly_pdDimAll_le`):**
Every local-factor dual polynomial satisfies `pdDimAll F (dualPoly B hcomm b f) ≤ dim_F R_u`
(`Lemma 4.4`), proved by embedding `pdSpaceAll` into the range of a linear map from
`Module.Dual F (LinearMap.range f.proj.toLinearMap)`. -/
theorem dualPoly_pdDimAll_le {F : Type} [Field F] [CharZero F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm))
    (f : LocalFactor F (CommROABPAlg B hcomm)) :
    pdDimAll F (dualPoly B hcomm b f) ≤ Module.finrank F f.localRing := by
  let R := CommROABPAlg B hcomm
  let α := localFactorPoint b f
  let yR : Fin m → R := fun j => b j - algebraMap F R (α j)
  let yu : Fin m → f.localRing := fun j => f.proj (yR j)
  let V : Submodule F f.localRing := LinearMap.range f.proj.toLinearMap
  let mu := Module.finrank F f.localRing
  have hyu_V : ∀ j : Fin m, yu j ∈ V := fun j => ⟨yR j, rfl⟩
  have hprod_V : ∀ μ : Fin m →₀ Nat, (∏ j : Fin m, yu j ^ μ j) ∈ V := by
    intro μ
    refine ⟨∏ j : Fin m, yR j ^ μ j, ?_⟩
    change f.proj (∏ j : Fin m, yR j ^ μ j) = ∏ j : Fin m, yu j ^ μ j
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => map_pow _ _ _
  let Ψ : Module.Dual F V →ₗ[F] MvPolynomial (Fin m) F :=
    { toFun := fun ψ =>
        ∑ μ ∈ boundedExpFinset m (mu - 1),
          MvPolynomial.monomial μ (ψ ⟨∏ j : Fin m, yu j ^ μ j, hprod_V μ⟩ / (expFact μ : F))
      map_add' := fun ψ₁ ψ₂ => by
        apply MvPolynomial.ext; intro μ
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, LinearMap.add_apply,
          add_div, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν _ => ?_
        split_ifs <;> ring
      map_smul' := fun c ψ => by
        apply MvPolynomial.ext; intro μ
        simp only [RingHom.id_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
          LinearMap.smul_apply, smul_eq_mul, MvPolynomial.coeff_smul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        split_ifs <;> simp [mul_div_assoc] }
  let hchoose : ∀ (w : V) (y : R), f.proj y = w.1 →
      roabpEvalFunctional B hcomm (f.idem * Classical.choose (w.2 : ∃ x, f.proj x = w.1)) =
        roabpEvalFunctional B hcomm (f.idem * y) := by
    intro w y hy
    have hspec : f.proj (Classical.choose (w.2 : ∃ x, f.proj x = w.1)) = w.1 :=
      Classical.choose_spec (w.2 : ∃ x, f.proj x = w.1)
    have hker : f.idem * (Classical.choose (w.2 : ∃ x, f.proj x = w.1) - y) = 0 := by
      refine (f.proj_ker_idem _).mp ?_
      rw [map_sub, hspec, hy, sub_self]
    have heq : f.idem * Classical.choose (w.2 : ∃ x, f.proj x = w.1) = f.idem * y := by
      rw [mul_sub] at hker
      exact sub_eq_zero.mp hker
    rw [heq]
  let φV : Module.Dual F V :=
    { toFun := fun v => roabpEvalFunctional B hcomm (f.idem * Classical.choose (v.2 : ∃ x, f.proj x = v.1))
      map_add' := fun v₁ v₂ => by
        let x₁ := Classical.choose (v₁.2 : ∃ x, f.proj x = v₁.1)
        let x₂ := Classical.choose (v₂.2 : ∃ x, f.proj x = v₂.1)
        have hx1 : f.proj x₁ = v₁.1 := Classical.choose_spec (v₁.2 : ∃ x, f.proj x = v₁.1)
        have hx2 : f.proj x₂ = v₂.1 := Classical.choose_spec (v₂.2 : ∃ x, f.proj x = v₂.1)
        have hsum := hchoose (v₁ + v₂) (x₁ + x₂) (by rw [map_add, hx1, hx2]; rfl)
        simpa [x₁, x₂, mul_add, map_add] using hsum
      map_smul' := fun c v => by
        let x := Classical.choose (v.2 : ∃ x, f.proj x = v.1)
        have hx : f.proj x = v.1 := Classical.choose_spec (v.2 : ∃ x, f.proj x = v.1)
        have hsm := hchoose (c • v) (c • x) (by rw [map_smul, hx]; rfl)
        simpa [x, mul_smul_comm, map_smul] using hsm }
  have hφV_spec : ∀ z : R, ∀ hz : f.proj z ∈ V,
      φV ⟨f.proj z, hz⟩ = roabpEvalFunctional B hcomm (f.idem * z) := by
    intro z hz
    exact hchoose ⟨f.proj z, hz⟩ z rfl
  have hderiv_mem : ∀ e : Fin m → Nat,
      iterPDeriv e (dualPoly B hcomm b f) ∈ LinearMap.range Ψ := by
    intro e
    let β : Fin m →₀ Nat := expToFinsupp e
    have hprod_mul_V : ∀ z : R, (∏ j : Fin m, yu j ^ β j) * f.proj z ∈ V := by
      intro z
      refine ⟨(∏ j : Fin m, yR j ^ β j) * z, ?_⟩
      change f.proj ((∏ j : Fin m, yR j ^ β j) * z) = (∏ j : Fin m, yu j ^ β j) * f.proj z
      rw [map_mul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => map_pow _ _ _
    let ψ_e : Module.Dual F V :=
      { toFun := fun v =>
          φV ⟨(∏ j : Fin m, yu j ^ β j) * v.1, by
            obtain ⟨z, hz⟩ := v.2
            change f.proj z = v.1 at hz
            simpa [hz] using hprod_mul_V z⟩
        map_add' := fun v₁ v₂ => by
          have := map_add φV
            ⟨(∏ j : Fin m, yu j ^ β j) * v₁.1, by
              obtain ⟨z, hz⟩ := v₁.2; change f.proj z = v₁.1 at hz; simpa [hz] using hprod_mul_V z⟩
            ⟨(∏ j : Fin m, yu j ^ β j) * v₂.1, by
              obtain ⟨z, hz⟩ := v₂.2; change f.proj z = v₂.1 at hz; simpa [hz] using hprod_mul_V z⟩
          rw [← this]
          congr 1
          apply Subtype.ext
          simp [mul_add]
        map_smul' := fun c v => by
          have hms : c • φV ⟨(∏ j : Fin m, yu j ^ β j) * v.1, by
                obtain ⟨z, hz⟩ := v.2; change f.proj z = v.1 at hz; simpa [hz] using hprod_mul_V z⟩ =
              φV (c • ⟨(∏ j : Fin m, yu j ^ β j) * v.1, by
                obtain ⟨z, hz⟩ := v.2; change f.proj z = v.1 at hz; simpa [hz] using hprod_mul_V z⟩) :=
            (map_smul φV c _).symm
          simp only [RingHom.id_apply]
          rw [hms]
          congr 1
          apply Subtype.ext
          simp }
    refine ⟨ψ_e, ?_⟩
    apply MvPolynomial.ext; intro μ
    rw [← monomialDiffAct_expToFinsupp_eq_iterPDeriv e, coeff_monomialDiffAct]
    have hΨ_coeff : (Ψ ψ_e).coeff μ =
        if μ.sum (fun _ k => k) ≤ mu - 1 then
          ψ_e ⟨∏ j : Fin m, yu j ^ μ j, hprod_V μ⟩ / (expFact μ : F)
        else 0 := by
      dsimp [Ψ]
      rw [MvPolynomial.coeff_sum]
      by_cases hmem : μ ∈ boundedExpFinset m (mu - 1)
      · have hle : μ.sum (fun _ k => k) ≤ mu - 1 := (mem_boundedExpFinset_iff m (mu - 1) μ).mp hmem
        simp only [hle, ↓reduceIte]
        rw [Finset.sum_eq_single μ]
        · simp
        · intro ν _ hν; simp [MvPolynomial.coeff_monomial, hν]
        · intro hnot; exact absurd hmem hnot
      · have hgt : ¬ μ.sum (fun _ k => k) ≤ mu - 1 := by
          intro hle; exact hmem ((mem_boundedExpFinset_iff m (mu - 1) μ).mpr hle)
        simp only [hgt, ↓reduceIte]
        refine Finset.sum_eq_zero fun ν hν => ?_
        have hne : ν ≠ μ := fun h => hmem (h ▸ hν)
        simp [MvPolynomial.coeff_monomial, hne]
    rw [hΨ_coeff]
    have hψ_val : ψ_e ⟨∏ j : Fin m, yu j ^ μ j, hprod_V μ⟩ =
        roabpEvalFunctional B hcomm (f.idem * ∏ j : Fin m, yR j ^ (μ + β) j) := by
      dsimp [ψ_e]
      trans φV ⟨f.proj (∏ j : Fin m, yR j ^ (μ + β) j),
        ⟨∏ j : Fin m, yR j ^ (μ + β) j, rfl⟩⟩
      · congr 1
        apply Subtype.ext
        dsimp only
        rw [map_prod]
        calc (∏ j : Fin m, yu j ^ β j) * (∏ j : Fin m, yu j ^ μ j)
            = ∏ j : Fin m, (yu j ^ μ j * yu j ^ β j) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun j _ => mul_comm _ _
          _ = ∏ j : Fin m, f.proj (yR j ^ (μ + β) j) := by
                refine Finset.prod_congr rfl fun j _ => ?_
                rw [map_pow, Finsupp.add_apply, pow_add]
      · exact hφV_spec _ _
    have hhm : 1 ≤ mu := f.finrank_pos
    by_cases hsum_le : (μ + β).sum (fun _ k => k) ≤ mu - 1
    · have hμ_le : μ.sum (fun _ k => k) ≤ mu - 1 := by
        have hsum_add : (μ + β).sum (fun _ k => k) =
            (μ.sum fun _ k => k) + (β.sum fun _ k => k) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        omega
      have hsum_eq : (μ + expToFinsupp e).sum (fun _ k => k) ≤ Module.finrank F f.localRing - 1 :=
        hsum_le
      rw [coeff_dualPoly]
      simp only [hμ_le, hsum_eq, ↓reduceIte, hψ_val]
      have hdesc : ((∏ i : Fin m, (μ i + β i).descFactorial (β i) : Nat) : F) *
          (roabpEvalFunctional B hcomm (f.idem * ∏ j : Fin m, yR j ^ (μ + β) j) /
            (expFact (μ + β) : F)) =
          roabpEvalFunctional B hcomm (f.idem * ∏ j : Fin m, yR j ^ (μ + β) j) /
            (expFact μ : F) := by
        have hfac := expFact_add_eq_descFactorial_mul μ β
        have hfac_F : (expFact (μ + β) : F) =
            ((∏ j : Fin m, (μ j + β j).descFactorial (β j) : Nat) : F) * (expFact μ : F) := by
          exact_mod_cast hfac
        have hne1 : ((∏ j : Fin m, (μ j + β j).descFactorial (β j) : Nat) : F) ≠ 0 := by
          rw [Ne, Nat.cast_eq_zero, Finset.prod_eq_zero_iff]
          rintro ⟨j, _, hj⟩
          have hmul := descFactorial_add_mul_factorial (β j) (μ j)
          rw [hj, zero_mul] at hmul
          exact (Nat.factorial_pos (μ j + β j)).ne' hmul.symm
        have hne2 : (expFact μ : F) ≠ 0 := Nat.cast_ne_zero.mpr (expFact_pos μ).ne'
        rw [hfac_F]
        field_simp [hne1, hne2]
      simpa [β, α, yR] using hdesc.symm
    · have hge : mu ≤ (μ + β).sum (fun _ k => k) := by omega
      have hkill := dualPoly_nilpotent_kill B hcomm b f (μ + β) hge
      have hnot_eq : ¬ (μ + expToFinsupp e).sum (fun _ k => k) ≤ Module.finrank F f.localRing - 1 :=
        hsum_le
      rw [coeff_dualPoly]
      simp only [hnot_eq, ↓reduceIte]
      split_ifs
      · rw [hψ_val, hkill, map_zero, zero_div, mul_zero]
      · rw [mul_zero]
  have hsp_le : pdSpaceAll F (dualPoly B hcomm b f) ≤ LinearMap.range Ψ := by
    rw [pdSpaceAll_eq_span_iterPDeriv, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    exact hderiv_mem e
  have hfin_V : Module.Finite F V := inferInstance
  have hfin_dual : Module.Finite F (Module.Dual F V) := inferInstance
  have hle1 : pdDimAll F (dualPoly B hcomm b f) ≤ Module.finrank F (LinearMap.range Ψ) :=
    Submodule.finrank_mono hsp_le
  have hle2 : Module.finrank F (LinearMap.range Ψ) ≤ Module.finrank F (Module.Dual F V) :=
    LinearMap.finrank_range_le Ψ
  have hle3 : Module.finrank F (Module.Dual F V) = Module.finrank F V :=
    Subspace.dual_finrank_eq
  have hle4 : Module.finrank F V ≤ Module.finrank F f.localRing :=
    Submodule.finrank_le V
  exact hle1.trans (hle2.trans (hle3 ▸ hle4))

end DualPolyAndDPD

/-! ## Section 2: Dummy-Variable Padding (`m → w^2`) & Waring-Circuit Restriction -/

section DummyPadding

private theorem pderiv_rename_of_notMem_range {F : Type} [CommSemiring F] {m W : Nat}
    (ι : Fin m → Fin W) (j : Fin W) (hj : ∀ i : Fin m, ι i ≠ j)
    (h : MvPolynomial (Fin m) F) :
    MvPolynomial.pderiv j (MvPolynomial.rename ι h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, Derivation.leibniz, MvPolynomial.rename_X, MvPolynomial.pderiv_X, hp,
        smul_zero, add_zero, smul_eq_mul]
      have hne : j ≠ ι i := fun h => hj i h.symm
      simp [hne]

private theorem pderiv_rename_comp {F : Type} [CommSemiring F] {m W : Nat}
    (ι : Fin m → Fin W) (hι : Function.Injective ι) (i : Fin m)
    (h : MvPolynomial (Fin m) F) :
    MvPolynomial.pderiv (ι i) (MvPolynomial.rename ι h) =
      MvPolynomial.rename ι (MvPolynomial.pderiv i h) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
      conv_lhs => rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      conv_rhs => rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      rw [MvPolynomial.rename_X, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, hp]
      by_cases hik : k = i
      · subst hik; simp
      · have hne : ι k ≠ ι i := fun h => hik (hι h)
        simp [hik, hne]

/-- **Dummy-Variable Padding Invariance (`rename_castLE_pdDimAll_le`):**
Padding `h : MvPolynomial (Fin m) F` with `W - m` unused variables via `Fin.castLE hm`
never increases `pdDimAll` (`[RT22-E4]`), eliminating any monotonicity assumption on `S(r, m)`. -/
theorem rename_castLE_pdDimAll_le {F : Type} [Field F] {m W : Nat} (hm : m ≤ W)
    (h : MvPolynomial (Fin m) F) :
    pdDimAll F (MvPolynomial.rename (Fin.castLE hm) h) ≤ pdDimAll F h := by
  let ι : Fin m → Fin W := Fin.castLE hm
  have hι : Function.Injective ι := fun a b hab => by simpa [ι, Fin.ext_iff] using hab
  have hmon : ∀ β : Fin W →₀ Nat,
      monomialDiffAct β (MvPolynomial.rename ι h) ∈
        Submodule.map (MvPolynomial.rename ι).toLinearMap (pdSpaceAll F h) := by
    intro β
    induction β using Finsupp.induction with
    | zero =>
        rw [show monomialDiffAct (0 : Fin W →₀ Nat) (MvPolynomial.rename ι h) =
            MvPolynomial.rename ι h by simp [monomialDiffAct]]
        refine Submodule.mem_map.mpr ⟨h, ?_, rfl⟩
        rw [pdSpaceAll_eq_span_iterPDeriv]
        exact Submodule.subset_span ⟨fun _ => 0, by simp [iterPDeriv_zero]⟩
    | @single_add j k β' hj hk ih =>
        have hstep : monomialDiffAct (Finsupp.single j k + β') (MvPolynomial.rename ι h) =
            diffAct (MvPolynomial.X j ^ k) (monomialDiffAct β' (MvPolynomial.rename ι h)) := by
          have h1 : monomialDiffAct (Finsupp.single j k + β') (MvPolynomial.rename ι h) =
              diffAct (MvPolynomial.monomial (Finsupp.single j k + β') (1 : F))
                (MvPolynomial.rename ι h) := by
            simp [diffAct_monomial]
          have h2 : MvPolynomial.monomial (Finsupp.single j k + β') (1 : F) =
              MvPolynomial.X j ^ k * MvPolynomial.monomial β' 1 := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
          have h3 : monomialDiffAct β' (MvPolynomial.rename ι h) =
              diffAct (MvPolynomial.monomial β' (1 : F)) (MvPolynomial.rename ι h) := by
            simp [diffAct_monomial]
          rw [h1, h2, diffAct_mul, h3]
        rw [hstep]
        rcases ih with ⟨q, hq, hq_eq⟩
        change MvPolynomial.rename ι q = _ at hq_eq
        rw [← hq_eq]
        have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk
        by_cases hj_ran : ∃ i : Fin m, ι i = j
        · obtain ⟨i, rfl⟩ := hj_ran
          have hp_pow : ∀ (r : Nat) (p : MvPolynomial (Fin m) F),
              diffAct (MvPolynomial.X (ι i) ^ r) (MvPolynomial.rename ι p) =
                MvPolynomial.rename ι (diffAct (MvPolynomial.X i ^ r) p) := by
            intro r
            induction r with
            | zero => intro p; simp [diffAct_one]
            | succ r ihr =>
                intro p
                rw [pow_succ, diffAct_mul, diffAct_X, pderiv_rename_comp ι hι i, ihr,
                  ← diffAct_X, ← diffAct_mul, ← pow_succ]
          rw [hp_pow k q]
          refine Submodule.mem_map.mpr ⟨diffAct (MvPolynomial.X i ^ k) q, ?_, rfl⟩
          clear hp_pow hq_eq hstep hk
          induction k with
          | zero => omega
          | succ k ihk =>
              by_cases hk0 : k = 0
              · subst hk0; simp [diffAct_X, pderiv_mem_pdSpaceAll i hq]
              · rw [pow_succ', diffAct_mul, diffAct_X]
                exact pderiv_mem_pdSpaceAll i (ihk (Nat.pos_of_ne_zero hk0))
        · push Not at hj_ran
          have hk_eq : k = (k - 1) + 1 := by omega
          rw [hk_eq, pow_succ, diffAct_mul, diffAct_X,
            pderiv_rename_of_notMem_range ι j hj_ran, diffAct_zero_right]
          exact Submodule.zero_mem _
  have hsp : pdSpaceAll F (MvPolynomial.rename ι h) ≤
      Submodule.map (MvPolynomial.rename ι).toLinearMap (pdSpaceAll F h) := by
    rw [pdSpaceAll_eq_span_iterPDeriv, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    dsimp only
    rw [← monomialDiffAct_expToFinsupp_eq_iterPDeriv]
    exact hmon (expToFinsupp e)
  let _ : Module.Finite F (pdSpaceAll F h) := pdSpaceAll_finite F h
  let _ : Module.Finite F (Submodule.map (MvPolynomial.rename ι).toLinearMap (pdSpaceAll F h)) :=
    Module.Finite.map _ _
  exact (Submodule.finrank_mono hsp).trans (Submodule.finrank_map_le _ _)

/-- Restrict a `PureDiagCircuit F W` (`[RT22-E4]`) down to `Fin m` (`m ≤ W`) by projecting
each linear form onto the first `m` coordinates (`X j ↦ 0` for `j ≥ m`). -/
def restrictPureDiagCastLE {F : Type} {m W : Nat} (hm : m ≤ W)
    (C : PureDiagCircuit F W) : PureDiagCircuit F m where
  terms := C.terms.map fun T =>
    { coeff := T.coeff
      form := ⟨T.form.const, fun i => T.form.coeffs (Fin.castLE hm i)⟩
      powExp := T.powExp }

/-- Restricting preserves exact term count (`PureDiagCircuit.terms.length`). -/
@[simp] theorem restrictPureDiagCastLE_length {F : Type} {m W : Nat} (hm : m ≤ W)
    (C : PureDiagCircuit F W) :
    (restrictPureDiagCastLE hm C).terms.length = C.terms.length := by
  simp [restrictPureDiagCastLE]

/-- Restricting a `PureDiagCircuit F W` computing `MvPolynomial.rename (Fin.castLE hm) h`
computes `h` identically. -/
theorem restrictPureDiagCastLE_toMvPoly {F : Type} [CommRing F] {m W : Nat} (hm : m ≤ W)
    (C : PureDiagCircuit F W) {h : MvPolynomial (Fin m) F}
    (hC : C.toMvPoly = MvPolynomial.rename (Fin.castLE hm) h) :
    (restrictPureDiagCastLE hm C).toMvPoly = h := by
  let proj : Fin W → MvPolynomial (Fin m) F := fun j =>
    if hj : j.val < m then MvPolynomial.X ⟨j.val, hj⟩ else 0
  have hproj_eval : MvPolynomial.aeval proj (MvPolynomial.rename (Fin.castLE hm) h) = h := by
    have hcomp : (MvPolynomial.aeval proj).comp (MvPolynomial.rename (Fin.castLE hm)) =
        AlgHom.id F (MvPolynomial (Fin m) F) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [proj]
    exact AlgHom.congr_fun hcomp h
  have hproj_C : MvPolynomial.aeval proj C.toMvPoly = (restrictPureDiagCastLE hm C).toMvPoly := by
    unfold PureDiagCircuit.toMvPoly restrictPureDiagCastLE
    rw [map_list_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun T _ => ?_
    simp only [Function.comp_apply, PureDiagTerm.toMvPoly, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, map_pow, LinearForm.toMvPoly, map_add, map_sum,
      MvPolynomial.aeval_X]
    have hsum : (∑ j : Fin W, MvPolynomial.C (T.form.coeffs j) * proj j) =
        ∑ i : Fin m, MvPolynomial.C (T.form.coeffs (Fin.castLE hm i)) * MvPolynomial.X i := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin W => j.val < m) Finset.univ)]
      · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin m => x.val) h))
          (fun i _ => ⟨Fin.castLE hm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
          (fun j hj => by
            have hlt := (Finset.mem_filter.mp hj).2
            simp [proj, hlt])
      · intro j _ hj
        have hnlt : ¬ j.val < m := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [proj, hnlt]
    rw [hsum]
  rw [← hproj_eval, ← hC, hproj_C]

end DummyPadding

/-! ## Section 3: Waring Rank, Lagrange Interpolation on `D' + 1` Nodes, & Repaired `Lemma 4.5` -/

section WaringInterpolationAndLemma45

/-- Waring rank (`Σ∧Σ` pure diagonal circuit term bound) using `SaxenaDiagonalDualityPITCore.PureDiagCircuit`,
preserving arbitrary scalar weights (`[RT22-E1]`). -/
def HasWaringRankLe (F : Type) [CommSemiring F] {m : Nat}
    (h : MvPolynomial (Fin m) F) (s : Nat) : Prop :=
  ∃ C : PureDiagCircuit F m, C.terms.length ≤ s ∧ C.toMvPoly = h

/-- Monotonicity of `HasWaringRankLe` in the term-count ceiling `s`. -/
theorem HasWaringRankLe.mono {F : Type} [CommSemiring F] {m : Nat}
    {h : MvPolynomial (Fin m) F} {s₁ s₂ : Nat} (hs : s₁ ≤ s₂)
    (hh : HasWaringRankLe F h s₁) : HasWaringRankLe F h s₂ := by
  obtain ⟨C, hlen, hC⟩ := hh
  exact ⟨C, hlen.trans hs, hC⟩

/-- RT22 Waring-rank ceiling `S` for all `m`-variate polynomials with `pdDimAll F h ≤ r`. -/
def WaringBoundByDPD (F : Type) [Field F] (r m S : Nat) : Prop :=
  ∀ h : MvPolynomial (Fin m) F, pdDimAll F h ≤ r → HasWaringRankLe F h S

/-- Negative control (`[RT22-E2]`): `0` interpolation nodes cannot recover `(1 : Polynomial F).coeff 0`. -/
theorem lagrange_d_nodes_fail_at_zero {F : Type} [Field F] :
    ¬ ∃ w : Fin 0 → F,
      (1 : Polynomial F).coeff 0 =
        ∑ ℓ : Fin 0, w ℓ * (1 : Polynomial F).eval (Fin.elim0 ℓ) := by
  rintro ⟨w, hw⟩
  simp at hw

/-- Negative control (`[RT22-E2]`): for every `D' : Nat` and any `D'` nodes `ν : Fin D' → F`, no
linear combination of evaluations at `ν` recovers `P.coeff D'` for all univariate polynomials `P`
of degree `≤ D'`. -/
theorem lagrange_d_nodes_fail {F : Type} [Field F] (D' : Nat) (ν : Fin D' → F) :
    ¬ ∃ w : Fin D' → F,
      ∀ P : Polynomial F, P.degree ≤ (D' : WithBot Nat) →
        P.coeff D' = ∑ ℓ : Fin D', w ℓ * P.eval (ν ℓ) := by
  rintro ⟨w, hw⟩
  let P : Polynomial F := ∏ j : Fin D', (Polynomial.X - Polynomial.C (ν j))
  have hmonic : P.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun j _ => Polynomial.monic_X_sub_C (ν j)
  have hnatDeg : P.natDegree = D' := by
    have hprod := Polynomial.natDegree_prod_of_monic (s := Finset.univ)
      (f := fun j : Fin D' => Polynomial.X - Polynomial.C (ν j))
      (fun j _ => Polynomial.monic_X_sub_C (ν j))
    rw [hprod]
    simp
  have hdeg : P.degree ≤ (D' : WithBot Nat) := by
    simpa [hnatDeg] using (Polynomial.degree_le_natDegree (p := P))
  have hcoeff : P.coeff D' = 1 := by
    rw [← hnatDeg]
    exact hmonic.coeff_natDegree
  have heval : ∀ ℓ : Fin D', P.eval (ν ℓ) = 0 := by
    intro ℓ
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp)
  have heq := hw P hdeg
  simp only [hcoeff, heval, mul_zero, Finset.sum_const_zero] at heq
  exact one_ne_zero heq

private theorem diffAct_map_C {F : Type} [Field F] {n m : Nat}
    (a b : MvPolynomial (Fin m) F) :
    diffAct (MvPolynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) a)
        (MvPolynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) b) =
      MvPolynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) (diffAct a b) := by
  classical
  apply MvPolynomial.ext; intro γ
  rw [MvPolynomial.coeff_map, coeff_diffAct, coeff_diffAct, map_sum MvPolynomial.C,
    MvPolynomial.support_map_of_injective _ (MvPolynomial.C_injective (Fin n) F)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, map_mul, map_mul, map_natCast]

private theorem eval_zero_map_C {F : Type} [Field F] {n m : Nat}
    (p : MvPolynomial (Fin m) F) :
    MvPolynomial.eval (0 : Fin m → MvPolynomial (Fin n) F)
        (MvPolynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) p) =
      MvPolynomial.C (MvPolynomial.eval 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ _ _ => simp
  | mul_X _ _ _ => simp

private theorem monomial_isHomogeneous_degree {F : Type} [CommSemiring F] {m : Nat}
    (μ : Fin m →₀ Nat) (c : F) :
    (MvPolynomial.monomial μ c).IsHomogeneous μ.degree :=
  MvPolynomial.isHomogeneous_monomial c rfl

private theorem eval_zero_diffAct_monomial_linForm_pow {F : Type} [Field F] {m : Nat}
    (μ : Fin m →₀ Nat) (c : Fin m → F) (d : Nat) :
    MvPolynomial.eval 0 (diffAct (MvPolynomial.monomial μ (1 : F)) (linForm c ^ d)) =
      if μ.degree = d then (d.factorial : F) * ∏ j : Fin m, c j ^ μ j else 0 := by
  have hhom := monomial_isHomogeneous_degree μ (1 : F)
  have hlinPow : (linForm c ^ d).IsHomogeneous d := by
    have h1 := (linForm_isHomogeneous c).pow d
    simpa [one_mul] using h1
  by_cases hle : μ.degree ≤ d
  · have hd := diffAct_linForm_pow hhom hle c
    rw [hd]
    by_cases heq : μ.degree = d
    · subst heq
      simp only [↓reduceIte, tsub_self, pow_zero, mul_one, MvPolynomial.eval_C,
        Nat.descFactorial_self, MvPolynomial.eval_monomial, one_mul]
      congr 1
      rw [Finsupp.prod, ← Finset.prod_subset (Finset.subset_univ μ.support)]
      intro j _ hj
      simp [Finsupp.notMem_support_iff.mp hj]
    · have hlt : 0 < d - μ.degree := by omega
      have hev0 : MvPolynomial.eval 0 (linForm c) = 0 := by
        unfold linForm
        simp
      simp only [heq, ↓reduceIte, map_mul, map_pow, hev0, zero_pow hlt.ne', mul_zero]
  · have hlt : d < μ.degree := by omega
    have hzero := (diffAct_isHomogeneous hhom hlinPow).2 hlt
    have hne : μ.degree ≠ d := by omega
    simp [hne, hzero]

private noncomputable def slicePoly {F : Type} [CommSemiring F] {n m : Nat}
    (G' : MvPolynomial (Fin m) (MvPolynomial (Fin n) F)) (c : Fin m → F) :
    Polynomial (MvPolynomial (Fin n) F) :=
  MvPolynomial.eval₂ Polynomial.C
    (fun j => Polynomial.C (MvPolynomial.C (c j)) * Polynomial.X) G'

private theorem slicePoly_eq_sum {F : Type} [CommSemiring F] {n m : Nat}
    (G' : MvPolynomial (Fin m) (MvPolynomial (Fin n) F)) (c : Fin m → F) :
    slicePoly G' c =
      ∑ μ ∈ G'.support,
        Polynomial.C (G'.coeff μ * MvPolynomial.C (∏ j : Fin m, c j ^ μ j)) *
          Polynomial.X ^ μ.degree := by
  let S := MvPolynomial (Fin n) F
  let φ : MvPolynomial (Fin m) S →+* Polynomial S :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun j => Polynomial.C (MvPolynomial.C (c j)) * Polynomial.X)
  change φ G' = _
  conv_lhs => rw [MvPolynomial.as_sum G', map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hm : MvPolynomial.monomial μ (G'.coeff μ) =
      MvPolynomial.C (G'.coeff μ) * ∏ j : Fin m, MvPolynomial.X j ^ μ j := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ μ.support)]
    intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]
  rw [hm, map_mul, MvPolynomial.eval₂Hom_C, map_prod]
  have hprod : (∏ j : Fin m, φ (MvPolynomial.X j ^ μ j)) =
      Polynomial.C (MvPolynomial.C (∏ j : Fin m, c j ^ μ j)) * Polynomial.X ^ μ.degree := by
    have hterm : ∀ j : Fin m, φ (MvPolynomial.X j ^ μ j) =
        Polynomial.C (MvPolynomial.C (c j ^ μ j)) * Polynomial.X ^ μ j := by
      intro j
      rw [map_pow, MvPolynomial.eval₂Hom_X', mul_pow, ← map_pow, ← map_pow]
    simp_rw [hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finsupp.degree_apply, ← Finset.sum_subset (Finset.subset_univ μ.support)]
    intro j _ hj
    exact Finsupp.notMem_support_iff.mp hj
  rw [hprod, ← mul_assoc, ← Polynomial.C_mul]

private theorem slicePoly_coeff {F : Type} [CommSemiring F] {n m : Nat}
    (G' : MvPolynomial (Fin m) (MvPolynomial (Fin n) F)) (c : Fin m → F) (d : Nat) :
    (slicePoly G' c).coeff d =
      ∑ μ ∈ G'.support,
        if μ.degree = d then G'.coeff μ * MvPolynomial.C (∏ j : Fin m, c j ^ μ j) else 0 := by
  rw [slicePoly_eq_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : μ.degree = d
  · simp [h]
  · have h' : d ≠ μ.degree := Ne.symm h
    simp [h, h']

private theorem slicePoly_degree_lt {F : Type} [CommSemiring F] {n m D' : Nat}
    (G' : MvPolynomial (Fin m) (MvPolynomial (Fin n) F)) (hGdeg : G'.totalDegree ≤ D')
    (c : Fin m → F) :
    (slicePoly G' c).degree < ((D' + 1 : Nat) : WithBot Nat) := by
  rw [slicePoly_eq_sum]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (D' + 1))).mpr fun μ hμ => ?_
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  have hle_deg : μ.degree ≤ D' := by
    have h1 : μ.degree = μ.sum (fun _ k => k) := rfl
    exact h1 ▸ (MvPolynomial.le_totalDegree hμ).trans hGdeg
  calc (Polynomial.C (G'.coeff μ * MvPolynomial.C (∏ j : Fin m, c j ^ μ j))).degree +
        (Polynomial.X ^ μ.degree).degree
      ≤ 0 + (μ.degree : WithBot Nat) :=
          add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le μ.degree)
    _ = (μ.degree : WithBot Nat) := zero_add _
    _ < ((D' + 1 : Nat) : WithBot Nat) := by exact_mod_cast Nat.lt_succ_of_le hle_deg

private theorem slicePoly_eval {F : Type} [Field F] {n m : Nat}
    (G : MvPolynomial (Fin m) (MvPolynomial (Fin n) F)) (α c : Fin m → F) (z : F) :
    (slicePoly (shiftAlg (fun j => MvPolynomial.C (α j)) G) c).eval (MvPolynomial.C z) =
      G.eval (fun j => MvPolynomial.C (α j + z * c j)) := by
  let S := MvPolynomial (Fin n) F
  let G' := shiftAlg (fun j => (MvPolynomial.C (α j) : S)) G
  have heval_comp : (slicePoly G' c).eval (MvPolynomial.C z) =
      G'.eval (fun j => MvPolynomial.C (z * c j)) := by
    change (Polynomial.evalRingHom (MvPolynomial.C z)).comp
        (MvPolynomial.eval₂Hom Polynomial.C
          (fun j => Polynomial.C (MvPolynomial.C (c j)) * Polynomial.X)) G' =
      MvPolynomial.eval₂Hom (RingHom.id S) (fun j => MvPolynomial.C (z * c j)) G'
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro s; simp
    · intro j
      simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X',
        Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [← MvPolynomial.C_mul, mul_comm (c j) z]
  rw [heval_comp]
  dsimp [G']
  rw [eval_shiftAlg]
  refine congrArg (fun v => MvPolynomial.eval v G) ?_
  funext j
  simp [add_comm]

/-- Lagrange interpolation weights for a single `PureDiagTerm` (`[RT22-E3]`). -/
noncomputable def pureDiagTermWeight {F : Type} [Field F] {m : Nat} (D' : Nat)
    (T : PureDiagTerm F m) (ℓ : Fin (D' + 1)) : F :=
  let ν : Fin (D' + 1) → F := fun q => (q.val : F)
  ∑ d ∈ Finset.range (T.powExp + 1),
    T.coeff * (T.powExp.choose d : F) * T.form.const ^ (T.powExp - d) * (d.factorial : F) *
      ((Lagrange.basis Finset.univ ν ℓ).coeff d)

/-- Exact `[RT22-E3]` single-term expansion on `D' + 1` Lagrange/Vandermonde nodes
(`0 ≤ ℓ ≤ D'`), holding even when `T.powExp > D'`. -/
theorem eval_diffAct_pureDiagTerm {F : Type} [Field F] [CharZero F] {n m D' : Nat}
    (α : Fin m → F) (T : PureDiagTerm F m)
    (G : MvPolynomial (Fin m) (MvPolynomial (Fin n) F)) (hGdeg : G.totalDegree ≤ D') :
    MvPolynomial.eval (fun j => MvPolynomial.C (α j))
        (diffAct (MvPolynomial.map MvPolynomial.C T.toMvPoly) G) =
      ∑ ℓ : Fin (D' + 1),
        MvPolynomial.C (pureDiagTermWeight D' T ℓ) *
          G.eval (fun j => MvPolynomial.C (α j + (ℓ.val : F) * T.form.coeffs j)) := by
  let S := MvPolynomial (Fin n) F
  let G' : MvPolynomial (Fin m) S := shiftAlg (fun j => MvPolynomial.C (α j)) G
  let c := T.form.coeffs
  let A : F := T.form.const
  have hG'deg : G'.totalDegree ≤ D' := (totalDegree_shiftAlg_le _ G).trans hGdeg
  have hT_expand : T.toMvPoly =
      ∑ d ∈ Finset.range (T.powExp + 1),
        MvPolynomial.C (T.coeff * (T.powExp.choose d : F) * A ^ (T.powExp - d)) *
          linForm c ^ d := by
    have hform : T.form.toMvPoly = MvPolynomial.C A + linForm c := rfl
    unfold PureDiagTerm.toMvPoly
    rw [hform]
    have hbin : (MvPolynomial.C A + linForm c) ^ T.powExp =
        ∑ d ∈ Finset.range (T.powExp + 1),
          MvPolynomial.C ((T.powExp.choose d : F) * A ^ (T.powExp - d)) * linForm c ^ d := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← map_pow MvPolynomial.C, ← map_natCast MvPolynomial.C, mul_assoc, ← MvPolynomial.C_mul,
        mul_comm (linForm c ^ d), mul_comm (A ^ (T.powExp - d))]
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, ← MvPolynomial.C_mul, mul_assoc]
  have hdiff_sum : ∀ (s : Finset Nat) (g : Nat → MvPolynomial (Fin m) S),
      diffAct G' (∑ d ∈ s, g d) = ∑ d ∈ s, diffAct G' (g d) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, diffAct_add_right, ih]
  have heval_shift : MvPolynomial.eval (fun j => MvPolynomial.C (α j))
        (diffAct (MvPolynomial.map MvPolynomial.C T.toMvPoly) G) =
      ∑ d ∈ Finset.range (T.powExp + 1),
        MvPolynomial.C (T.coeff * (T.powExp.choose d : F) * A ^ (T.powExp - d)) *
          MvPolynomial.eval 0 (diffAct G' (MvPolynomial.map MvPolynomial.C (linForm c ^ d))) := by
    rw [eval_diffAct_map_eq_eval_zero_shift, diffAct_eval_zero_symm]
    change MvPolynomial.eval 0 (diffAct G' (MvPolynomial.map MvPolynomial.C T.toMvPoly)) = _
    rw [hT_expand, map_sum, hdiff_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, MvPolynomial.map_C, diffAct_C_mul_right, map_mul, MvPolynomial.eval_C]
  have hev_lin : ∀ d : Nat,
      MvPolynomial.eval 0 (diffAct G' (MvPolynomial.map MvPolynomial.C (linForm c ^ d))) =
        MvPolynomial.C (d.factorial : F) * (slicePoly G' c).coeff d := by
    intro d
    have hdiff_G' : diffAct G' (MvPolynomial.map MvPolynomial.C (linForm c ^ d)) =
        ∑ μ ∈ G'.support,
          MvPolynomial.C (G'.coeff μ) *
            diffAct (MvPolynomial.monomial μ (1 : S))
              (MvPolynomial.map MvPolynomial.C (linForm c ^ d)) := by
      conv_lhs => unfold diffAct
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [diffAct_monomial, map_one, one_mul]
    rw [hdiff_G', map_sum, slicePoly_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hmono : MvPolynomial.monomial μ (1 : S) =
        MvPolynomial.map (MvPolynomial.C : F →+* S) (MvPolynomial.monomial μ (1 : F)) := by
      simp [MvPolynomial.map_monomial]
    rw [map_mul, MvPolynomial.eval_C, hmono, diffAct_map_C, eval_zero_map_C,
      eval_zero_diffAct_monomial_linForm_pow]
    by_cases hdeg : μ.degree = d
    · simp only [hdeg, ↓reduceIte, MvPolynomial.C_mul]
      ring
    · simp only [hdeg, ↓reduceIte, MvPolynomial.C_0, mul_zero]
  let ν : Fin (D' + 1) → F := fun ℓ => (ℓ.val : F)
  have hν : Function.Injective ν := fun a b hab => Fin.ext (Nat.cast_injective hab)
  have hdeg_lt := slicePoly_degree_lt G' hG'deg c
  rw [heval_shift]
  have hsub1 : (∑ d ∈ Finset.range (T.powExp + 1),
      MvPolynomial.C (T.coeff * (T.powExp.choose d : F) * A ^ (T.powExp - d)) *
        MvPolynomial.eval 0 (diffAct G' (MvPolynomial.map MvPolynomial.C (linForm c ^ d)))) =
      ∑ d ∈ Finset.range (T.powExp + 1), ∑ ℓ : Fin (D' + 1),
        MvPolynomial.C
            (T.coeff * (T.powExp.choose d : F) * A ^ (T.powExp - d) * (d.factorial : F) *
              (Lagrange.basis Finset.univ ν ℓ).coeff d) *
          G.eval (fun j => MvPolynomial.C (α j + (ℓ.val : F) * c j)) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hev_lin d, lagrange_coeff_extract_mvPoly ν hν (slicePoly G' c) hdeg_lt d,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [slicePoly_eval G α c (ν ℓ)]
    simp only [ν, MvPolynomial.C_mul]
    ring
  rw [hsub1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  unfold pureDiagTermWeight
  rw [map_sum]

/-- Repaired `Lemma 4.5` (`diffAct_waring_to_sumOfUnivProds`): converts `D_{C}(liftROABPPoly)(α)`
into a `SumOfUnivProds F n` of at most `C.terms.length * (n + 1)` gates. -/
noncomputable def pureDiagLiftToSumOfUnivProds {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm))
    (α : Fin m → F) (C : PureDiagCircuit F m) : SumOfUnivProds F n where
  gates := C.terms.flatMap fun T =>
    (List.finRange (n + 1)).map fun ℓ =>
      let gate0 := liftPointGate B hcomm b (fun j => α j + (ℓ.val : F) * T.form.coeffs j)
      { coeff := pureDiagTermWeight n T ℓ * gate0.coeff
        factors := gate0.factors }

/-- Gate count of `pureDiagLiftToSumOfUnivProds` is exactly `C.terms.length * (n + 1)`. -/
theorem pureDiagLiftToSumOfUnivProds_length {F : Type} [Field F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm))
    (α : Fin m → F) (C : PureDiagCircuit F m) :
    (pureDiagLiftToSumOfUnivProds B hcomm b α C).gates.length = C.terms.length * (n + 1) := by
  simp [pureDiagLiftToSumOfUnivProds, List.length_flatMap]

/-- Repaired `Lemma 4.5` correctness: `pureDiagLiftToSumOfUnivProds` computes
`MvPolynomial.eval (C ∘ α) (diffAct (MvPolynomial.map MvPolynomial.C C.toMvPoly) (liftROABPPoly B hcomm b))`. -/
theorem diffAct_waring_to_sumOfUnivProds {F : Type} [Field F] [CharZero F] {n w m : Nat}
    (B : ROABP F n w) (hcomm : IsCommutativeROABP B)
    (b : Module.Basis (Fin m) F (CommROABPAlg B hcomm))
    (α : Fin m → F) (C : PureDiagCircuit F m) :
    (pureDiagLiftToSumOfUnivProds B hcomm b α C).toMvPoly =
      MvPolynomial.eval (fun j => MvPolynomial.C (α j))
        (diffAct (MvPolynomial.map MvPolynomial.C C.toMvPoly) (liftROABPPoly B hcomm b)) := by
  unfold pureDiagLiftToSumOfUnivProds SumOfUnivProds.toMvPoly PureDiagCircuit.toMvPoly
  have hflat : ∀ (ts : List (PureDiagTerm F m))
      (g : PureDiagTerm F m → List (UnivProdGate F n)),
      (List.map UnivProdGate.toMvPoly (ts.flatMap g)).sum =
        (ts.map (fun T => (List.map UnivProdGate.toMvPoly (g T)).sum)).sum := by
    intro ts g
    induction ts with
    | nil => simp
    | cons T Ts ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [hflat]
  have hdiff_sum : ∀ (l : List (MvPolynomial (Fin m) (MvPolynomial (Fin n) F))),
      diffAct l.sum (liftROABPPoly B hcomm b) =
        (l.map fun t => diffAct t (liftROABPPoly B hcomm b)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t ts ih => simp [diffAct_add_left, ih]
  have hmap_C_sum : MvPolynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
        (C.terms.map PureDiagTerm.toMvPoly).sum =
      (C.terms.map (fun T => MvPolynomial.map MvPolynomial.C T.toMvPoly)).sum := by
    rw [map_list_sum, List.map_map]
    rfl
  rw [hmap_C_sum, hdiff_sum, map_list_sum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun T _ => ?_
  simp only [Function.comp_apply]
  trans (∑ ℓ : Fin (n + 1),
      ({ coeff := pureDiagTermWeight n T ℓ *
            (liftPointGate B hcomm b (fun j => α j + (ℓ.val : F) * T.form.coeffs j)).coeff
         factors := (liftPointGate B hcomm b
            (fun j => α j + (ℓ.val : F) * T.form.coeffs j)).factors } :
          UnivProdGate F n).toMvPoly)
  · rw [Fin.sum_univ_def, List.map_map]
    rfl
  · rw [eval_diffAct_pureDiagTerm α T (liftROABPPoly B hcomm b)
      (liftROABPPoly_totalDegree_le B hcomm b)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [liftROABPPoly_eval_at_point]
    unfold UnivProdGate.toMvPoly
    dsimp only
    rw [MvPolynomial.C_mul, mul_assoc]

end WaringInterpolationAndLemma45

/-! ## Section 4: `RT22` Main Conversion Theorems (`Theorem 1.10`) & `Remark 4.6` -/

section MainTheoremsAndRemark46

private theorem pdDimAll_one_le_one {F : Type} [Field F] {m : Nat} :
    pdDimAll F (1 : MvPolynomial (Fin m) F) ≤ 1 := by
  have hsp : pdSpaceAll F (1 : MvPolynomial (Fin m) F) ≤ Submodule.span F {1} := by
    rw [pdSpaceAll_eq_span_iterPDeriv, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    by_cases he : e = 0
    · subst he
      dsimp only
      rw [show (0 : Fin m → Nat) = fun _ => 0 from rfl, iterPDeriv_zero]
      exact Submodule.subset_span (Set.mem_singleton 1)
    · have hex : ∃ i : Fin m, e i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact he (funext hall)
      obtain ⟨i, hi⟩ := hex
      have h0 : iterPDeriv e (1 : MvPolynomial (Fin m) F) = 0 := by
        rw [← monomialDiffAct_expToFinsupp_eq_iterPDeriv]
        ext γ
        rw [coeff_monomialDiffAct]
        have hne : γ + expToFinsupp e ≠ 0 := by
          intro hzero
          have hi0 := congrArg (fun f => f i) hzero
          simp [expToFinsupp_apply] at hi0
          omega
        have h1coeff : (1 : MvPolynomial (Fin m) F).coeff (γ + expToFinsupp e) = 0 := by
          rw [MvPolynomial.coeff_one]
          simp [hne.symm]
        rw [h1coeff, mul_zero]
        simp
      dsimp only
      rw [h0]
      exact Submodule.zero_mem _
  have hfin : Module.finrank F (Submodule.span F ({1} : Set (MvPolynomial (Fin m) F))) ≤ 1 :=
    finrank_span_singleton (one_ne_zero : (1 : MvPolynomial (Fin m) F) ≠ 0) |>.le
  exact (Submodule.finrank_mono hsp).trans hfin

/-- **Exact Tight `RT22 Theorem 1.10` Conversion (`commROABP ⊆ diagROABP`):**
Over any algebraically closed field of characteristic `0`, if every `w^2`-variate polynomial
of `pdDimAll ≤ w^2` has a pure diagonal circuit of size `≤ S`, then every width-`w`
commutative `ROABP` admits a diagonal `ROABP` of width `≤ w^2 * (n + 1) * S` (including
edge cases `n = 0` and `w = 0, 1`). -/
theorem rt22_commROABP_to_diagROABP_tight {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {n w S : Nat} {f : MvPolynomial (Fin n) F}
    (hWaring : WaringBoundByDPD F (w ^ 2) (w ^ 2) S)
    (hf : HasCommROABPWidth F f w) :
    HasDiagROABPWidth F f (w ^ 2 * (n + 1) * S) := by
  obtain ⟨B, hcomm, hB_eq⟩ := hf
  have ⟨hfinR, hdimR⟩ := commROABPAlg_finrank_le B hcomm
  let R := CommROABPAlg B hcomm
  let m := Module.finrank F R
  have hm : m ≤ w ^ 2 := hdimR
  let b : Module.Basis (Fin m) F R := Module.finBasis F R
  obtain ⟨D⟩ := commAlg_bezout_idempotent_split m R rfl
  let G := liftROABPPoly B hcomm b
  have hfactor : ∀ u ∈ D.factors, ∃ Su : SumOfUnivProds F n,
      Su.gates.length ≤ S * (n + 1) ∧
        Su.toMvPoly =
          ∑ ν ∈ G.support,
            roabpEvalFunctional B hcomm (u.idem * ∏ j : Fin m, b j ^ ν j) • G.coeff ν := by
    intro u hu
    have hfin_u : Module.finrank F u.localRing ≤ m := by
      change Module.finrank F u.localRing ≤ Module.finrank F R
      rw [← D.sum_finrank]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨u, hu, rfl⟩)
    have hpd : pdDimAll F (dualPoly B hcomm b u) ≤ w ^ 2 :=
      (dualPoly_pdDimAll_le B hcomm b u).trans (hfin_u.trans hm)
    have hpd_pad : pdDimAll F (MvPolynomial.rename (Fin.castLE hm) (dualPoly B hcomm b u)) ≤
        w ^ 2 :=
      (rename_castLE_pdDimAll_le hm _).trans hpd
    obtain ⟨Cu_pad, hlen_pad, hCu_pad⟩ := hWaring _ hpd_pad
    let Cu : PureDiagCircuit F m := restrictPureDiagCastLE hm Cu_pad
    have hlen_Cu : Cu.terms.length ≤ S := by simpa [Cu] using hlen_pad
    have hCu_eq : Cu.toMvPoly = dualPoly B hcomm b u :=
      restrictPureDiagCastLE_toMvPoly hm Cu_pad hCu_pad
    let αu := localFactorPoint b u
    let Su := pureDiagLiftToSumOfUnivProds B hcomm b αu Cu
    refine ⟨Su, ?_, ?_⟩
    · rw [pureDiagLiftToSumOfUnivProds_length]
      exact Nat.mul_le_mul_right (n + 1) hlen_Cu
    · rw [diffAct_waring_to_sumOfUnivProds, hCu_eq, dualPoly_diffAct_eval_recover]
  have hcombine : ∀ ls : List (LocalFactor F R),
      (∀ u ∈ ls, ∃ Su : SumOfUnivProds F n,
        Su.gates.length ≤ S * (n + 1) ∧
          Su.toMvPoly =
            ∑ ν ∈ G.support,
              roabpEvalFunctional B hcomm (u.idem * ∏ j : Fin m, b j ^ ν j) • G.coeff ν) →
      ∃ Sls : SumOfUnivProds F n,
        Sls.gates.length ≤ ls.length * (S * (n + 1)) ∧
          Sls.toMvPoly =
            (ls.map fun u =>
              ∑ ν ∈ G.support,
                roabpEvalFunctional B hcomm (u.idem * ∏ j : Fin m, b j ^ ν j) •
                  G.coeff ν).sum := by
    intro ls
    induction ls with
    | nil =>
        intro _
        exact ⟨⟨[]⟩, by simp, by simp [SumOfUnivProds.toMvPoly]⟩
    | cons u us ih =>
        intro hls
        obtain ⟨Su, hulen, huEq⟩ := hls u List.mem_cons_self
        obtain ⟨Sus, huslen, husEq⟩ := ih fun x hx => hls x (List.mem_cons_of_mem u hx)
        refine ⟨⟨Su.gates ++ Sus.gates⟩, ?_, ?_⟩
        · rw [List.length_append, List.length_cons, Nat.succ_mul,
            add_comm (us.length * (S * (n + 1)))]
          exact Nat.add_le_add hulen huslen
        · simp only [SumOfUnivProds.toMvPoly, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons] at huEq husEq ⊢
          rw [huEq, husEq]
  obtain ⟨Sall, hSall_len0, hSall_sum⟩ := hcombine D.factors hfactor
  have hSall_len : Sall.gates.length ≤ w ^ 2 * (n + 1) * S := by
    have hlen_D : D.factors.length ≤ w ^ 2 := D.factors_length_le.trans hm
    calc Sall.gates.length
        ≤ D.factors.length * (S * (n + 1)) := hSall_len0
      _ ≤ w ^ 2 * (S * (n + 1)) := Nat.mul_le_mul_right _ hlen_D
      _ = w ^ 2 * (n + 1) * S := by ring
  have hSall_eq : Sall.toMvPoly = f := by
    have hswap : (D.factors.map fun u =>
          ∑ ν ∈ G.support,
            roabpEvalFunctional B hcomm (u.idem * ∏ j : Fin m, b j ^ ν j) • G.coeff ν).sum =
        ∑ ν ∈ G.support,
          roabpEvalFunctional B hcomm ((D.factors.map LocalFactor.idem).sum *
            ∏ j : Fin m, b j ^ ν j) • G.coeff ν := by
      induction D.factors with
      | nil => simp
      | cons u us ih =>
          simp only [List.map_cons, List.sum_cons, add_mul, map_add, add_smul,
            Finset.sum_add_distrib, ih]
    rw [← hB_eq, ← liftROABPPoly_eval_basis_recover B hcomm b, hSall_sum, hswap, D.sum_idem]
    simp only [one_mul, G]
  obtain ⟨B', hB'diag, hB'eq⟩ := sumOfUnivProds_to_hasDiagROABPWidth Sall hSall_len
  exact ⟨B', hB'diag, hB'eq.trans hSall_eq⟩

/-- **Printed `RT22 Theorem 1.10` Bound (`S * n * w^4` for `1 ≤ n`):**
For `1 ≤ n`, handles `w = 0`, `w = 1` (via `HasDiagROABPWidth.of_width_le_one` and `1 ≤ S`
derived from `hWaring 1`), and `2 ≤ w` (`n + 1 ≤ w^2 * n`). -/
theorem rt22_theorem_1_10_printed_bound {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {n w S : Nat} {f : MvPolynomial (Fin n) F} (hn : 1 ≤ n)
    (hWaring : WaringBoundByDPD F (w ^ 2) (w ^ 2) S)
    (hf : HasCommROABPWidth F f w) :
    HasDiagROABPWidth F f (S * n * w ^ 4) := by
  by_cases hw0 : w = 0
  · subst hw0
    have ht := rt22_commROABP_to_diagROABP_tight hWaring hf
    simpa using ht
  · by_cases hw1 : w = 1
    · subst hw1
      have hdiag1 : HasDiagROABPWidth F f 1 := HasDiagROABPWidth.of_width_le_one (le_refl 1) hf
      have hS1 : 1 ≤ S := by
        have hpd1 : pdDimAll F (1 : MvPolynomial (Fin (1 ^ 2)) F) ≤ 1 ^ 2 :=
          pdDimAll_one_le_one
        obtain ⟨C, hlen, hC⟩ := hWaring 1 hpd1
        have hne : C.terms.length ≠ 0 := by
          intro h0
          have hnil : C.terms = [] := List.length_eq_zero_iff.mp h0
          have hC0 : C.toMvPoly = 0 := by simp [PureDiagCircuit.toMvPoly, hnil]
          rw [hC0] at hC
          exact zero_ne_one hC
        omega
      have hbound : 1 ≤ S * n * 1 ^ 4 := by
        simpa using Nat.mul_le_mul hS1 hn
      exact HasDiagROABPWidth.mono hbound hdiag1
    · have hw2 : 2 ≤ w := by omega
      have hw4 : 4 ≤ w ^ 2 := by nlinarith
      have hn_le : n + 1 ≤ w ^ 2 * n := by nlinarith
      have hmul : w ^ 2 * (n + 1) * S ≤ S * n * w ^ 4 := by
        calc w ^ 2 * (n + 1) * S
            ≤ w ^ 2 * (w ^ 2 * n) * S :=
                Nat.mul_le_mul_right S (Nat.mul_le_mul_left (w ^ 2) hn_le)
          _ = S * n * w ^ 4 := by ring
      exact HasDiagROABPWidth.mono hmul (rt22_commROABP_to_diagROABP_tight hWaring hf)

/-- **RT22 `Remark 4.6` Lower-Bound Contrapositive:**
Any width-`w` commutative `ROABP` function `f` whose diagonal `ROABP` width exceeds
`w^2 * (n + 1) * S` explicitly produces a `w^2`-variate polynomial `h` with
`pdDimAll F h ≤ w^2` and Waring rank `> S`. -/
theorem rt22_remark_4_6_contrapositive {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {n w S : Nat} {f : MvPolynomial (Fin n) F}
    (hf : HasCommROABPWidth F f w)
    (hno : ¬ HasDiagROABPWidth F f (w ^ 2 * (n + 1) * S)) :
    ∃ h : MvPolynomial (Fin (w ^ 2)) F, pdDimAll F h ≤ w ^ 2 ∧ ¬ HasWaringRankLe F h S := by
  by_contra hnone
  push Not at hnone
  exact hno (rt22_commROABP_to_diagROABP_tight hnone hf)

end MainTheoremsAndRemark46

end PNP.RT22DualPolyAndDiagROABPTheorem
