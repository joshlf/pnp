/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KLSSSupportTruncationCore
import PNP.FLMSShiftedPDIMMLowerBound
import PNP.IteratedMatrixMultCore
import PNP.ProjectedShiftedPartialDerivsCore
import PNP.KumarSarafSupportRestrictionCore
import PNP.ShiftedPartialDerivativesCore
import PNP.KayalShiftedPDDetPermLB

/-!
# Non-Homogeneous Multi-`r`-ic Depth-4 Lower Bounds for `IMM_{n,d}` (`KST '16/'18`)

This module formalizes the lower bound of Neeraj Kayal, Chandan Saha, and Sébastien Tavenas
(*On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree*, *Theory
of Computing* **14**(16):1–46, 2018, `doi:10.4086/toc.2018.v014a016`; conf. *STOC* 2016)
against **non-homogeneous multi-`r`-ic** depth-4 arithmetic circuits `ΣΠΣΠ` computing `IMM_{n,d}`.
This closes the non-homogeneous multi-`r`-ic depth-4 companion to the homogeneous `ΣΠΣΠ^{[t]}`
bounds of `PNP.FLMSShiftedPDIMMLowerBound` (*SIAM J. Comput.* **44**(5):1173–1201, 2015,
`doi:10.1137/140990280`) and the unrestricted homogeneous `NW` lower bound of
`PNP.KLSSUnrestrictedHomogDepth4LB` (*FOCS* 2014, `doi:10.1109/FOCS.2014.15`; *SIAM J. Comput.*
**46**(1):307–335, 2017, `doi:10.1137/151002423`).

1. **Syntactic multi-`r`-icity (Section 1).** `HasIndegBound r` requires at every product gate
   `G` that `∑_{Q ∈ G.factors} deg_v(Q) ≤ r` for every variable `v`. No homogeneity and no bottom
   fan-in or total-degree bound is imposed; an explicit multilinear (`r = 1`) non-homogeneous
   product `(1 + x_0) · (1 + x_1)` demonstrates that non-homogeneous multi-`1`-ic gates defeat
   plain degree bounds. Both `zeroOutVar` and `1`/`0` substitution preserve `HasIndegBound r` and
   bounded monomial support `suppLe F τ`.
2. **Shifted skewed partial derivatives `SSP_{ℓ, Y, k}` (Section 2).** Partitioning variables into
   `Y` (`isY v`) and `Z` (`¬ isY v`), `sspDim F isY k ℓ f` is the `F`-dimension of the span of
   `z^β · σ_Y(∂_{y^w} f)` (`|w| = k`, `deg_Z(β) ≤ ℓ`, `σ_Y` zeroing `Y`). Because any product
   gate `G` with `HasIndegBound r` has at most `r · |Z|` factors touching `Z` while pure-`Y`
   factors collapse to scalars under `σ_Y`, `sspDim` admits the upper bound
   `nSmall (r · |Z|) k · C(|Z| + ℓ + k · r · τ, |Z|)` once every factor lies in `suppLe F τ`—
   completely independent of unbounded pure-`Y` fan-in.
3. **Cluster restriction + second-moment survival (Sections 3–4).** Splitting `d` layers into
   `k = 8 m` blocks of length `64 r k + 1`, partitioning `n` vertices into `n₀ = n / B` disjoint
   clusters of width `B = 64 k b` (`b = ⌊(n / (128 k))^{1/4}⌋`), a random `1/b`-zeroing leaves
   `n₀' = n₀ / 2` surviving left and right cluster paths per block (via a Markov-chain second-moment
   bound) while simultaneously killing all circuit bottom monomials of support `> 4 k`.
4. **Main multi-`r`-ic lower bound (Section 5).** Selecting one canonical path per surviving
   cluster restricts `IMM_{n,d}` to `∏_{β < k} ∑_{u,v < n₀'} y_{β,u,v} L_{β,u} R_{β,v}`, whose
   `sspDim` lower bound (via Cauchy–Schwarz on `Z`-shifted cones) yields the unconditional
   `(n / (poly(r, d)))^{Ω(√(d/r))}` lower bound for non-homogeneous multi-`r`-ic `ΣΠΣΠ`
   circuits over every field.
-/

namespace PNP.KSTMultiRicDepth4IMMLowerBound

open scoped BigOperators
open MvPolynomial
open PNP.KLSSSupportTruncationCore
open PNP.FLMSShiftedPDIMMLowerBound
open PNP.IteratedMatrixMultCore
open PNP.ProjectedShiftedPartialDerivsCore
open PNP.KumarSarafSupportRestrictionCore
open PNP.ShiftedPartialDerivativesCore
open PNP.KayalShiftedPDDetPermLB
open PNP.PartialDerivMatrixRankBounds
  (subsetMono subsetMono_apply subsetMono_empty subsetMono_union subsetMono_injective)

/-! ## Section 1: Syntactic Multi-`r`-icity (`HasIndegBound`) and Restriction Stability -/

section MultiRIc

variable {F : Type} [Field F] {ι : Type}

/-- Syntactic multi-`r`-icity of an `HGate`: for every variable `v`, the sum of individual
degrees of `v` across all bottom factors of `G` is at most `r`. No homogeneity or total-degree
bound is required. -/
def HGate.HasIndegBound (r : ℕ) (G : HGate F ι) : Prop :=
  ∀ v : ι, (G.factors.map (MvPolynomial.degreeOf v)).sum ≤ r

/-- Syntactic multi-`r`-icity of a `D4Circuit`: every product gate satisfies
`HasIndegBound r`. -/
def D4Circuit.HasIndegBound (r : ℕ) (Φ : D4Circuit F ι) : Prop :=
  ∀ G ∈ Φ.gates, HGate.HasIndegBound r G

/-- Syntactic multi-`r`-icity on `SigmaPiSigmaPi F N`. -/
def SPSPGate.HasIndegBound {N : ℕ} (r : ℕ) (G : SPSPGate F N) : Prop :=
  ∀ v : Fin N, (G.factors.map (MvPolynomial.degreeOf v)).sum ≤ r

/-- Syntactic multi-`r`-icity on `SigmaPiSigmaPi F N`. -/
def SigmaPiSigmaPi.HasIndegBound {N : ℕ} (r : ℕ) (C : SigmaPiSigmaPi F N) : Prop :=
  ∀ G ∈ C.gates, SPSPGate.HasIndegBound r G

/-- Conversion to `D4Circuit` preserves `HasIndegBound r`. -/
theorem D4Circuit.ofSigmaPiSigmaPi_hasIndegBound {N r : ℕ} (C : SigmaPiSigmaPi F N)
    (hC : SigmaPiSigmaPi.HasIndegBound r C) :
    D4Circuit.HasIndegBound r (D4Circuit.ofSigmaPiSigmaPi C) := by
  intro G hG
  rw [D4Circuit.ofSigmaPiSigmaPi, List.mem_map] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  exact hC G₀ hG₀

/-- Monotonicity of `HasIndegBound` in `r`. -/
theorem HGate.hasIndegBound_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {G : HGate F ι}
    (hG : HGate.HasIndegBound r₁ G) : HGate.HasIndegBound r₂ G :=
  fun v => (hG v).trans h

/-- Every factor of a multi-`r`-ic gate has individual degree at most `r` in every variable. -/
theorem HGate.factor_degreeOf_le {r : ℕ} {G : HGate F ι} (hG : HGate.HasIndegBound r G)
    {Q : MvPolynomial ι F} (hQ : Q ∈ G.factors) (v : ι) : Q.degreeOf v ≤ r :=
  le_trans (List.le_sum_of_mem (List.mem_map_of_mem hQ)) (hG v)

/-- `HGate.normalize` drops constant factors and therefore preserves `HasIndegBound r`. -/
theorem HGate.normalize_hasIndegBound {r : ℕ} {G : HGate F ι} (hG : HGate.HasIndegBound r G) :
    HGate.HasIndegBound r G.normalize := by
  intro v
  have hsub : ∀ x ∈ (G.factors.filter fun Q => Q.totalDegree ≠ 0).map (MvPolynomial.degreeOf v),
      x ≤ (G.factors.map (MvPolynomial.degreeOf v)).sum := fun x hx =>
    List.le_sum_of_mem (by
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (List.mem_filter.mp hQ).1)
  have hle : ((G.factors.filter fun Q => Q.totalDegree ≠ 0).map (MvPolynomial.degreeOf v)).sum ≤
      (G.factors.map (MvPolynomial.degreeOf v)).sum := by
    clear hsub
    induction G.factors with
    | nil => simp
    | cons Q Qs ih =>
        by_cases hQ : Q.totalDegree ≠ 0
        · rw [List.filter_cons_of_pos (by simpa using hQ), List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons]
          exact Nat.add_le_add_left ih _
        · rw [List.filter_cons_of_neg (by simpa using hQ), List.map_cons, List.sum_cons]
          exact ih.trans (Nat.le_add_left _ _)
  exact hle.trans (hG v)

/-- `D4Circuit.normalize` preserves `HasIndegBound r`. -/
theorem D4Circuit.normalize_hasIndegBound {r : ℕ} {Φ : D4Circuit F ι}
    (hΦ : D4Circuit.HasIndegBound r Φ) : D4Circuit.HasIndegBound r Φ.normalize := by
  classical
  intro G hG
  rw [D4Circuit.normalize, List.mem_map] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  exact HGate.normalize_hasIndegBound (hΦ G₀ (List.mem_filter.mp hG₀).1)

/-- `zeroOutVar` preserves `HasIndegBound r` (syntactically at every gate). -/
theorem D4Circuit.zeroOutCircuit_hasIndegBound {r : ℕ} {Φ : D4Circuit F ι}
    (hΦ : D4Circuit.HasIndegBound r Φ) (keep : ι → Prop) :
    D4Circuit.HasIndegBound r (zeroOutCircuit keep Φ) := by
  intro G hG
  rw [zeroOutCircuit, D4Circuit.mapAlg, List.mem_map] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  intro v
  rw [List.map_map]
  refine le_trans ?_ (hΦ G₀ hG₀ v)
  clear hG₀
  induction G₀.factors with
  | nil => simp
  | cons Q Qs ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      exact Nat.add_le_add (zeroOutVar_degreeOf_le F keep Q v) ih

/-- `substZeroOne` preserves syntactic `HasIndegBound r`. -/
theorem D4Circuit.mapAlg_substZeroOne_hasIndegBound [DecidableEq ι] {r : ℕ}
    {Φ : D4Circuit F ι} (hΦ : D4Circuit.HasIndegBound r Φ) (setOne keep : ι → Prop)
    [DecidablePred setOne] [DecidablePred keep] :
    D4Circuit.HasIndegBound r (Φ.mapAlg (substZeroOne F setOne keep)) := by
  intro G hG
  rw [D4Circuit.mapAlg, List.mem_map] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  intro v
  rw [List.map_map]
  refine le_trans ?_ (hΦ G₀ hG₀ v)
  clear hG₀
  induction G₀.factors with
  | nil => simp
  | cons Q Qs ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      exact Nat.add_le_add (substZeroOne_degreeOf_le F setOne keep Q v) ih

/-- **Non-homogeneous multi-`1`-ic separating witness:** `(1 + x_0) · (1 + x_1)` is computed by
a single `HasIndegBound 1` (multilinear) `D4Circuit` gate, yet its gate evaluation is NOT
homogeneous of any degree `d` (over any field `F`, witnessing `1` at `0` and `1` at `{0, 1}`). -/
noncomputable def nonHomogMultiLinearGate (F : Type) [Field F] : HGate F (Fin 2) where
  coeff := 1
  factors := [1 + MvPolynomial.X 0, 1 + MvPolynomial.X 1]

/-- `nonHomogMultiLinearGate` is syntactically multi-`1`-ic (`HasIndegBound 1`). -/
theorem nonHomogMultiLinearGate_hasIndegBound (F : Type) [Field F] :
    HGate.HasIndegBound 1 (nonHomogMultiLinearGate F) := by
  have h1X : ∀ (v w : Fin 2), ((1 + MvPolynomial.X w : MvPolynomial (Fin 2) F).degreeOf v) ≤
      if v = w then 1 else 0 := by
    intro v w
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun μ hμ => ?_
    rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | hX
    · by_cases h0 : μ = 0
      · subst h0; simp
      · have hnz := MvPolynomial.mem_support_iff.mp h1
        rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm h0)] at hnz
        exact absurd rfl hnz
    · rw [MvPolynomial.X] at hX
      obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hX)
      simp [Finsupp.single_apply, eq_comm]
  intro v
  rw [nonHomogMultiLinearGate]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  fin_cases v
  · exact (Nat.add_le_add (h1X 0 0) (h1X 0 1)).trans (by simp)
  · exact (Nat.add_le_add (h1X 1 0) (h1X 1 1)).trans (by simp)

/-- `nonHomogMultiLinearGate` fails semantic homogeneity at every degree `d : ℕ` (defeating the
degree-based `IsHomog` hypothesis of `KLSS '14/'17` and `FLMS`!). -/
theorem nonHomogMultiLinearGate_not_isHomog (F : Type) [Field F] (d : ℕ) :
    ¬ (nonHomogMultiLinearGate F).eval.IsHomogeneous d := by
  intro hhom
  have hx01 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) * MvPolynomial.X 1 =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hev : (nonHomogMultiLinearGate F).eval =
      1 + MvPolynomial.X 0 + MvPolynomial.X 1 +
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) 1 := by
    rw [HGate.eval, nonHomogMultiLinearGate]
    simp only [List.prod_cons, List.prod_nil, mul_one, map_one, one_mul]
    rw [← hx01]
    ring
  have h0ne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 := by
    intro h; have := congrArg (fun f => f 0) h; simp at this
  have hne1 : Finsupp.single (0 : Fin 2) 1 ≠
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 := by
    intro h; have := congrArg (fun f => f 1) h; simp at this
  have hne2 : Finsupp.single (1 : Fin 2) 1 ≠
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 := by
    intro h; have := congrArg (fun f => f 0) h; simp at this
  have hc0 : ((nonHomogMultiLinearGate F).eval).coeff 0 = 1 := by
    have hx0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F).coeff 0 = 0 := by
      rw [MvPolynomial.coeff_X]; split_ifs with h <;> [exact absurd (congrArg (fun f => f 0) h) (by simp); rfl]
    have hx1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F).coeff 0 = 0 := by
      rw [MvPolynomial.coeff_X]; split_ifs with h <;> [exact absurd (congrArg (fun f => f 1) h) (by simp); rfl]
    have h1 : (1 : MvPolynomial (Fin 2) F).coeff 0 = 1 := by simp
    have hm : (MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (1 : F)).coeff 0 = 0 := by
      rw [MvPolynomial.coeff_monomial]; exact ite_eq_right h0ne.symm
    have hsplit : ((nonHomogMultiLinearGate F).eval).coeff 0 =
        (1 : MvPolynomial (Fin 2) F).coeff 0 +
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F).coeff 0 +
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F).coeff 0 +
          (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (1 : F)).coeff 0 := by
      rw [hev]; rfl
    rw [hsplit, h1, hx0, hx1, hm]; ring
  have hc2 : ((nonHomogMultiLinearGate F).eval).coeff
      (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) = 1 := by
    let μ := Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1
    have h1 : (1 : MvPolynomial (Fin 2) F).coeff μ = 0 := by
      rw [MvPolynomial.coeff_one]; exact ite_eq_right h0ne
    have hx0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F).coeff μ = 0 := by
      rw [MvPolynomial.coeff_X]; exact ite_eq_right hne1
    have hx1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F).coeff μ = 0 := by
      rw [MvPolynomial.coeff_X]; exact ite_eq_right hne2
    have hm : (MvPolynomial.monomial μ (1 : F)).coeff μ = 1 := by simp
    have hsplit : ((nonHomogMultiLinearGate F).eval).coeff μ =
        (1 : MvPolynomial (Fin 2) F).coeff μ +
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F).coeff μ +
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F).coeff μ +
          (MvPolynomial.monomial μ (1 : F)).coeff μ := by
      rw [hev]; rfl
    rw [hsplit, h1, hx0, hx1, hm]; ring
  have hd0 : d = 0 := by
    have h0 := hhom (by rw [hc0]; exact one_ne_zero)
    simpa using h0.symm
  have hd2 : d = 2 := by
    have h2 := hhom (by rw [hc2]; exact one_ne_zero)
    have hdeg : Finsupp.weight (1 : Fin 2 → ℕ)
        (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) = 2 := by
      rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      norm_num
    exact h2.symm.trans hdeg
  omega

end MultiRIc

/-! ## Section 2: Shifted Skewed Partial Derivatives (`SSP_{ℓ, Y, k}`) and Gate Upper Bound -/

section SSP

variable (F : Type) [Field F]

/-- The `Z`-zeroing specialization `σ_Y` sending all `Y`-variables (`isY v`) to `0` while fixing
all `Z`-variables (`¬ isY v`). -/
noncomputable def sigmaY {ι : Type} (isY : ι → Prop) [DecidablePred isY] :
    MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
  zeroOutVar F (fun v => ¬ isY v)

private theorem zeroOutVar_eq_C_of_forall_not {ι : Type} (keep : ι → Prop) [DecidablePred keep]
    (p : MvPolynomial ι F) (hp : ∀ v, keep v → p.degreeOf v = 0) :
    ∃ c : F, zeroOutVar F keep p = MvPolynomial.C c := by
  classical
  have hdeg : (zeroOutVar F keep p).totalDegree ≤ 0 := by
    unfold MvPolynomial.totalDegree
    rw [Finset.sup_le_iff]
    intro μ hμ
    rw [MvPolynomial.as_sum p, map_sum] at hμ
    obtain ⟨ν, hν, hνμ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ)
    by_cases hkeep : ∀ v ∈ ν.support, keep v
    · have hm : zeroOutVar F keep (MvPolynomial.monomial ν (p.coeff ν)) =
          MvPolynomial.monomial ν (p.coeff ν) :=
        zeroOutVar_monomial_of_forall F keep hkeep (p.coeff ν)
      rw [hm] at hνμ
      obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hνμ)
      refine (Finset.sum_eq_zero fun v hv => ?_).le
      have hkv : keep v := hkeep v hv
      have h0 : p.degreeOf v = 0 := hp v hkv
      rw [MvPolynomial.degreeOf_eq_sup] at h0
      exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun m : ι →₀ ℕ => m v) hν).trans h0.le)
    · push Not at hkeep
      rw [zeroOutVar_monomial_of_exists F keep hkeep] at hνμ
      simp at hνμ
  exact ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hdeg)⟩

private theorem zeroOutVar_degreeOf_eq_zero_of_not_keep {ι : Type} [DecidableEq ι]
    (keep : ι → Prop) (p : MvPolynomial ι F) (v : ι) (hn : ¬ keep v) :
    (zeroOutVar F keep p).degreeOf v = 0 := by
  classical
  have hkeep_eq : zeroOutVar F keep = keepRename F keep id := by
    ext w
    simp [zeroOutVar, keepRename]
  rw [hkeep_eq]
  exact keepRename_degreeOf_eq_zero F keep id p v fun w hw heq => hn (heq ▸ hw)

/-- `ZVars isY` is the finite set of `Z`-variables (`¬ isY v`) in `Fin N`. -/
def ZVars {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] : Finset (Fin N) :=
  Finset.univ.filter fun v => ¬ isY v

open Classical in
/-- Polynomials supported strictly on `ZVars isY` of total degree at most `D`. -/
noncomputable def zDegLe {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (D : ℕ) :
    Submodule F (MvPolynomial (Fin N) F) :=
  Submodule.span F (((monosLE (ZVars isY) D).image fun β => MvPolynomial.monomial β (1 : F) :
    Finset (MvPolynomial (Fin N) F)) : Set (MvPolynomial (Fin N) F))

/-- `zDegLe` is finite-dimensional. -/
instance zDegLe_finite {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (D : ℕ) :
    Module.Finite F (zDegLe F isY D) :=
  Module.Finite.span_of_finite F (Finset.finite_toSet _)

/-- Any polynomial with `degreeOf y p = 0` for all `isY y` and `totalDegree p ≤ D` belongs to
`zDegLe F isY D`. -/
theorem mem_zDegLe_of_forall_isY {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] {D : ℕ}
    {p : MvPolynomial (Fin N) F} (hY : ∀ v, isY v → p.degreeOf v = 0)
    (hdeg : p.totalDegree ≤ D) : p ∈ zDegLe F isY D := by
  classical
  rw [MvPolynomial.as_sum p]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [show MvPolynomial.monomial μ (p.coeff μ) = p.coeff μ • MvPolynomial.monomial μ (1 : F) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Finset.coe_image, Set.mem_image]
  refine ⟨μ, mem_monosLE.mpr ⟨?_, ?_⟩, rfl⟩
  · intro v hv
    rw [ZVars, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun hvy => ?_⟩
    have h0 := hY v hvy
    rw [MvPolynomial.degreeOf_eq_sup] at h0
    have hle : μ v ≤ 0 := (Finset.le_sup (f := fun m : Fin N →₀ ℕ => m v) hμ).trans h0.le
    exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
  · exact (MvPolynomial.le_totalDegree hμ).trans hdeg

/-- Monomial multiplication in `zDegLe`: `monomial β 1 * sigmaY F isY R ∈ zDegLe F isY (ℓ + D)`
whenever `β ∈ monosLE (ZVars isY) ℓ` and `R.totalDegree ≤ D`. -/
theorem monomial_mul_sigmaY_mem_zDegLe {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    {ℓ D : ℕ} {β : Fin N →₀ ℕ} (hβ : β ∈ monosLE (ZVars isY) ℓ)
    {R : MvPolynomial (Fin N) F} (hR : R.totalDegree ≤ D) :
    MvPolynomial.monomial β (1 : F) * sigmaY F isY R ∈ zDegLe F isY (ℓ + D) := by
  have hmem := mem_monosLE.mp hβ
  have hY : ∀ v, isY v → (MvPolynomial.monomial β (1 : F) * sigmaY F isY R).degreeOf v = 0 := by
    intro v hv
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le v _ _).trans ?_)
    have h1 : (MvPolynomial.monomial β (1 : F)).degreeOf v = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun ν hν => ?_)
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      by_contra hnz
      have hmemv : v ∈ β.support := Finsupp.mem_support_iff.mpr (by omega)
      exact ((Finset.mem_filter.mp (hmem.1 hmemv)).2) hv
    have h2 : (sigmaY F isY R).degreeOf v = 0 := by
      rw [sigmaY, zeroOutVar_degreeOf_eq_zero_of_not_keep F _ R v (by simp [hv])]
    rw [h1, h2]
  have hdeg : (MvPolynomial.monomial β (1 : F) * sigmaY F isY R).totalDegree ≤ ℓ + D := by
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (MvPolynomial.totalDegree_monomial_le β (1 : F)).trans hmem.2
    · exact (zeroOutVar_totalDegree_le F _ R).trans hR
  exact mem_zDegLe_of_forall_isY F isY hY hdeg

/-- **Dimension bound on `Z`-polynomials:** `dim (zDegLe F isY D) ≤ C(#Z + D, #Z)`. -/
theorem finrank_zDegLe_le {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (D : ℕ) :
    Module.finrank F (zDegLe F isY D) ≤ Nat.choose ((ZVars isY).card + D) (ZVars isY).card := by
  classical
  calc Module.finrank F (zDegLe F isY D)
      ≤ ((monosLE (ZVars isY) D).image fun β => MvPolynomial.monomial β (1 : F)).card :=
        finrank_span_finset_le_card _
    _ ≤ (monosLE (ZVars isY) D).card := Finset.card_image_le
    _ = Nat.choose ((ZVars isY).card + D) (ZVars isY).card := by
        rw [card_monosLE, Nat.choose_symm_add]

/-- Generating set of the **shifted skewed partial-derivative space** `SSP_{ℓ, Y, k}(f)`:
`z^β · σ_Y(∂_{y^w} f)` for `w` a `k`-tuple of `Y`-variables (`isY v`) and `β ∈ monosLE (ZVars isY) ℓ`. -/
def sspGens {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (k ℓ : ℕ)
    (f : MvPolynomial (Fin N) F) : Set (MvPolynomial (Fin N) F) :=
  { g | ∃ w : Fin k → {v : Fin N // isY v}, ∃ β ∈ monosLE (ZVars isY) ℓ,
      g = MvPolynomial.monomial β (1 : F) *
        sigmaY F isY (ldv F (List.ofFn fun i => (w i).1) f) }

/-- The **shifted skewed partial-derivative space** `SSP_{ℓ, Y, k}(f)` (`KST '16/'18`). -/
noncomputable def sspSpace {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (k ℓ : ℕ)
    (f : MvPolynomial (Fin N) F) : Submodule F (MvPolynomial (Fin N) F) :=
  Submodule.span F (sspGens F isY k ℓ f)

/-- The **shifted skewed partial-derivative dimension** `SSP_{ℓ, Y, k}(f)`. -/
noncomputable def sspDim {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (k ℓ : ℕ)
    (f : MvPolynomial (Fin N) F) : ℕ :=
  Module.finrank F (sspSpace F isY k ℓ f)

/-- Every generator lies in `sspSpace`. -/
theorem monomial_mul_sigmaY_ldv_mem_sspSpace {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    {k ℓ : ℕ} (w : Fin k → {v : Fin N // isY v}) {β : Fin N →₀ ℕ}
    (hβ : β ∈ monosLE (ZVars isY) ℓ) (f : MvPolynomial (Fin N) F) :
    MvPolynomial.monomial β (1 : F) * sigmaY F isY (ldv F (List.ofFn fun i => (w i).1) f) ∈
      sspSpace F isY k ℓ f :=
  Submodule.subset_span ⟨w, β, hβ, rfl⟩

/-- `sspSpace` is finite-dimensional. -/
instance sspSpace_finite {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (k ℓ : ℕ)
    (f : MvPolynomial (Fin N) F) : Module.Finite F (sspSpace F isY k ℓ f) := by
  refine Module.Finite.span_of_finite F ?_
  refine (Set.finite_range fun p : (Fin k → {v : Fin N // isY v}) × monosLE (ZVars isY) ℓ =>
    MvPolynomial.monomial p.2.1 (1 : F) *
      sigmaY F isY (ldv F (List.ofFn fun i => (p.1 i).1) f)).subset ?_
  rintro g ⟨w, β, hβ, rfl⟩
  exact ⟨(w, ⟨β, hβ⟩), rfl⟩

/-- `SSP_{ℓ, Y, k}(f + g) ≤ SSP_{ℓ, Y, k}(f) ⊔ SSP_{ℓ, Y, k}(g)`. -/
theorem sspSpace_add_le {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (k ℓ : ℕ)
    (f g : MvPolynomial (Fin N) F) :
    sspSpace F isY k ℓ (f + g) ≤ sspSpace F isY k ℓ f ⊔ sspSpace F isY k ℓ g := by
  rw [sspSpace, Submodule.span_le]
  rintro x ⟨w, β, hβ, rfl⟩
  rw [ldv_add, map_add, mul_add]
  exact Submodule.add_mem_sup (monomial_mul_sigmaY_ldv_mem_sspSpace F isY w hβ f)
    (monomial_mul_sigmaY_ldv_mem_sspSpace F isY w hβ g)

/-- Subadditivity of `sspDim`. -/
theorem sspDim_add_le {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (k ℓ : ℕ)
    (f g : MvPolynomial (Fin N) F) :
    sspDim F isY k ℓ (f + g) ≤ sspDim F isY k ℓ f + sspDim F isY k ℓ g :=
  (Submodule.finrank_mono (sspSpace_add_le F isY k ℓ f g)).trans (finrank_sup_le_add _ _)

/-- `SSP` of `0` is `0`. -/
@[simp] theorem sspDim_zero {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (k ℓ : ℕ) :
    sspDim F isY k ℓ (0 : MvPolynomial (Fin N) F) = 0 := by
  have h : sspSpace F isY k ℓ (0 : MvPolynomial (Fin N) F) = ⊥ := by
    rw [eq_bot_iff, sspSpace, Submodule.span_le]
    rintro x ⟨w, β, _, rfl⟩
    simp
  rw [sspDim, h, finrank_bot]

/-- List-sum subadditivity of `sspDim`. -/
theorem sspDim_list_sum_le_mul {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    (k ℓ B : ℕ) (ps : List (MvPolynomial (Fin N) F)) (h : ∀ p ∈ ps, sspDim F isY k ℓ p ≤ B) :
    sspDim F isY k ℓ ps.sum ≤ ps.length * B := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
      simp only [List.sum_cons, List.length_cons]
      have h1 := h p List.mem_cons_self
      have h2 := ih fun q hq => h q (List.mem_cons_of_mem p hq)
      calc sspDim F isY k ℓ (p + tl.sum)
          ≤ sspDim F isY k ℓ p + sspDim F isY k ℓ tl.sum := sspDim_add_le F isY k ℓ p tl.sum
        _ ≤ B + tl.length * B := Nat.add_le_add h1 h2
        _ = (tl.length + 1) * B := by ring

/-- A polynomial in `suppLe F τ` with every `degreeOf v ≤ r` has `totalDegree ≤ r * τ`. -/
theorem totalDegree_le_of_mem_suppLe_degreeOf_le {N τ r : ℕ} {Q : MvPolynomial (Fin N) F}
    (hsupp : Q ∈ suppLe F τ) (hdeg : ∀ v, Q.degreeOf v ≤ r) :
    Q.totalDegree ≤ r * τ := by
  unfold MvPolynomial.totalDegree
  rw [Finset.sup_le_iff]
  intro μ hμ
  calc μ.sum (fun _ e => e)
      = ∑ v ∈ μ.support, μ v := rfl
    _ ≤ ∑ _v ∈ μ.support, r := Finset.sum_le_sum fun v _ => by
        have hv := hdeg v
        rw [MvPolynomial.degreeOf_eq_sup] at hv
        exact (Finset.le_sup (f := fun m : Fin N →₀ ℕ => m v) hμ).trans hv
    _ = μ.support.card * r := by rw [Finset.sum_const, smul_eq_mul]
    _ = r * μ.support.card := Nat.mul_comm _ _
    _ ≤ r * τ := Nat.mul_le_mul_left r (hsupp μ hμ)

/-- Partial derivatives cannot increase `totalDegree`. -/
theorem pderiv_totalDegree_le {N : ℕ} (i : Fin N) (p : MvPolynomial (Fin N) F) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hμ
  have hne : p.coeff (μ + Finsupp.single i 1) ≠ 0 := fun hz => by simp [hz] at hμ
  have hle : (μ + Finsupp.single i 1).degree ≤ p.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  rw [map_add, Finsupp.degree_single] at hle
  change μ.degree ≤ p.totalDegree
  omega

/-- Iterated derivatives `ldv F l p` cannot increase `totalDegree`. -/
theorem ldv_totalDegree_le {N : ℕ} (l : List (Fin N)) (p : MvPolynomial (Fin N) F) :
    (ldv F l p).totalDegree ≤ p.totalDegree := by
  induction l with
  | nil => simp [ldv]
  | cons i l ih =>
      rw [ldv_cons]
      exact (pderiv_totalDegree_le F i _).trans ih

/-- Partial derivatives cannot increase individual `degreeOf`. -/
theorem pderiv_degreeOf_le {N : ℕ} (i v : Fin N) (p : MvPolynomial (Fin N) F) :
    (MvPolynomial.pderiv i p).degreeOf v ≤ p.degreeOf v := by
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun μ hμ => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hμ
  have hne : p.coeff (μ + Finsupp.single i 1) ≠ 0 := fun hz => by simp [hz] at hμ
  have hle : (μ + Finsupp.single i 1 : Fin N →₀ ℕ) v ≤ p.degreeOf v := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun m : Fin N →₀ ℕ => m v) (MvPolynomial.mem_support_iff.mpr hne)
  rw [Finsupp.add_apply] at hle
  omega

/-- Iterated derivatives preserve `p.degreeOf v = 0`. -/
theorem ldv_degreeOf_eq_zero {N : ℕ} (l : List (Fin N)) (v : Fin N)
    {p : MvPolynomial (Fin N) F} (hp : p.degreeOf v = 0) : (ldv F l p).degreeOf v = 0 := by
  induction l with
  | nil => simpa [ldv] using hp
  | cons i l ih =>
      rw [ldv_cons]
      exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le F i v _).trans ih.le)

/-- Pure-`Y` polynomial derivatives collapse to constants under `σ_Y`. -/
theorem sigmaY_ldv_pureY_eq_C {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    (l : List (Fin N)) {p : MvPolynomial (Fin N) F} (hp : ∀ z ∈ ZVars isY, p.degreeOf z = 0) :
    ∃ c : F, sigmaY F isY (ldv F l p) = MvPolynomial.C c :=
  zeroOutVar_eq_C_of_forall_not F _ _ fun z hz =>
    ldv_degreeOf_eq_zero F l z (hp z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))

/-- Degree-bounded derivative invariant span for `∏ j : Fin a, Q j`:
combinations of `(∏ j ∉ A, Q j) · R` with `#A ≤ r` and `R.totalDegree ≤ D`. -/
noncomputable def prodDegRemSpan {N a : ℕ} (Q : Fin a → MvPolynomial (Fin N) F) (r D : ℕ) :
    Submodule F (MvPolynomial (Fin N) F) :=
  Submodule.span F { g | ∃ A : Finset (Fin a), ∃ R : MvPolynomial (Fin N) F,
    A.card ≤ r ∧ R.totalDegree ≤ D ∧ g = (∏ j ∈ Finset.univ \ A, Q j) * R }

/-- Partial derivatives preserve `prodDegRemSpan` while incrementing `(r, D)` by `(1, d₀)`. -/
theorem pderiv_mem_prodDegRemSpan {N a d₀ r D : ℕ} {Q : Fin a → MvPolynomial (Fin N) F}
    (hQ : ∀ j, (Q j).totalDegree ≤ d₀) (i : Fin N) {g : MvPolynomial (Fin N) F}
    (hg : g ∈ prodDegRemSpan F Q r D) :
    MvPolynomial.pderiv i g ∈ prodDegRemSpan F Q (r + 1) (D + d₀) := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨A, R, hA, hR, rfl⟩ := hx
      rw [Derivation.leibniz, pderiv_finset_prod, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
      · refine Submodule.subset_span ⟨A, MvPolynomial.pderiv i R, by omega,
          (pderiv_totalDegree_le F i R).trans (by omega), rfl⟩
      · refine Submodule.subset_span ⟨insert j A, MvPolynomial.pderiv i (Q j) * R, ?_, ?_, ?_⟩
        · exact (Finset.card_insert_le j A).trans (by omega)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            ((Nat.add_le_add ((pderiv_totalDegree_le F i _).trans (hQ j)) hR).trans (Nat.add_comm d₀ D).le)
        · rw [Finset.sdiff_insert]
          ring
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c hx

/-- `ldv F l (∏ j, Q j) ∈ prodDegRemSpan F Q l.length (l.length * d₀)`. -/
theorem ldv_prod_mem_prodDegRemSpan {N a d₀ : ℕ} {Q : Fin a → MvPolynomial (Fin N) F}
    (hQ : ∀ j, (Q j).totalDegree ≤ d₀) :
    ∀ l : List (Fin N), ldv F l (∏ j, Q j) ∈ prodDegRemSpan F Q l.length (l.length * d₀)
  | [] => by
      rw [ldv_nil]
      exact Submodule.subset_span ⟨∅, 1, le_refl _, by simp,
        by rw [Finset.sdiff_empty, mul_one]⟩
  | i :: l => by
      have h := pderiv_mem_prodDegRemSpan F hQ i (ldv_prod_mem_prodDegRemSpan hQ l)
      rw [ldv_cons, List.length_cons, Nat.succ_mul]
      exact h

/-- Leibniz rule for `ldv` on `p * q`: `ldv F w (p * q)` is a sum of products
`ldv F w₁ p * ldv F w₂ q` with `w₂.length ≤ w.length`. -/
private theorem ldv_mul_mem_span {N : ℕ} (isY : Fin N → Prop) (p q : MvPolynomial (Fin N) F) :
    ∀ w : List (Fin N),
      ldv F w (p * q) ∈ Submodule.span F { g | ∃ w₁ w₂ : List (Fin N),
        w₁.length + w₂.length = w.length ∧ g = ldv F w₁ p * ldv F w₂ q }
  | [] => by
      rw [ldv_nil]
      exact Submodule.subset_span ⟨[], [], rfl, by simp⟩
  | i :: w => by
      rw [ldv_cons]
      have ih := ldv_mul_mem_span isY p q w
      set lhs := ldv F w (p * q)
      clear_value lhs
      induction ih using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨w₁, w₂, hlen, rfl⟩ := hx
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          refine Submodule.add_mem _ (Submodule.subset_span ⟨w₁, i :: w₂, ?_, ?_⟩)
            (Submodule.subset_span ⟨i :: w₁, w₂, ?_, ?_⟩)
          · simp only [List.length_cons]; omega
          · rw [ldv_cons]
          · simp only [List.length_cons]; omega
          · rw [ldv_cons]; ring
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c hx

/-- Factor-count bound for `Z`-touching factors of a multi-`r`-ic gate: at most `r · #Z` factors
touch at least one variable in `ZVars isY`. -/
private theorem length_filter_Z_le {N r : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    (fs : List (MvPolynomial (Fin N) F)) (hfs : ∀ v : Fin N, (fs.map (MvPolynomial.degreeOf v)).sum ≤ r) :
    (fs.filter fun Q => ∃ z ∈ ZVars isY, 0 < Q.degreeOf z).length ≤ r * (ZVars isY).card := by
  classical
  set az := fs.filter fun Q => ∃ z ∈ ZVars isY, 0 < Q.degreeOf z
  have h1 : az.length ≤ (az.map fun Q => ∑ z ∈ ZVars isY, Q.degreeOf z).sum := by
    have hmem : ∀ Q ∈ az, 1 ≤ ∑ z ∈ ZVars isY, Q.degreeOf z := by
      intro Q hQ
      obtain ⟨z, hz, hpos⟩ := (by simpa [az] using hQ : Q ∈ fs ∧ ∃ z ∈ ZVars isY, 0 < Q.degreeOf z).2
      exact hpos.trans_le (Finset.single_le_sum (f := fun z => Q.degreeOf z)
        (fun _ _ => Nat.zero_le _) hz)
    have hlen_list : ∀ l : List (MvPolynomial (Fin N) F),
        (∀ Q ∈ l, 1 ≤ ∑ z ∈ ZVars isY, Q.degreeOf z) →
        l.length ≤ (l.map fun Q => ∑ z ∈ ZVars isY, Q.degreeOf z).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons Q Qs ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have hQ := hl Q List.mem_cons_self
          have hQs := ih fun Q' hQ' => hl Q' (List.mem_cons_of_mem Q hQ')
          omega
    exact hlen_list az hmem
  have hswap : (az.map fun Q => ∑ z ∈ ZVars isY, Q.degreeOf z).sum =
      ∑ z ∈ ZVars isY, (az.map (MvPolynomial.degreeOf z)).sum := by
    clear h1 hfs
    induction az with
    | nil => simp
    | cons Q Qs ih =>
        simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  have hsub_sum : ∀ z : Fin N, (az.map (MvPolynomial.degreeOf z)).sum ≤
      (fs.map (MvPolynomial.degreeOf z)).sum := by
    intro z
    have hgen : ∀ l : List (MvPolynomial (Fin N) F),
        ((l.filter fun Q => ∃ z' ∈ ZVars isY, 0 < Q.degreeOf z').map
          (MvPolynomial.degreeOf z)).sum ≤ (l.map (MvPolynomial.degreeOf z)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons Q Qs ih =>
          by_cases hc : ∃ z' ∈ ZVars isY, 0 < Q.degreeOf z'
          · rw [List.filter_cons_of_pos (by simpa using hc), List.map_cons, List.sum_cons,
              List.map_cons, List.sum_cons]
            exact Nat.add_le_add_left ih _
          · rw [List.filter_cons_of_neg (by simpa using hc), List.map_cons, List.sum_cons]
            exact ih.trans (Nat.le_add_left _ _)
    exact hgen fs
  calc az.length ≤ ∑ z ∈ ZVars isY, (az.map (MvPolynomial.degreeOf z)).sum := h1.trans_eq hswap
    _ ≤ ∑ _z ∈ ZVars isY, r := Finset.sum_le_sum fun z _ => (hsub_sum z).trans (hfs z)
    _ = (ZVars isY).card * r := by rw [Finset.sum_const, smul_eq_mul]
    _ = r * (ZVars isY).card := Nat.mul_comm _ _

/-- **Multi-`r`-ic bounded-support gate `SSP` upper bound (`KST '16/'18`):**
if `G : HGate F (Fin N)` is multi-`r`-ic (`G.HasIndegBound r`) and every factor lies in `suppLe F τ`,
then `sspDim F isY k ℓ G.eval ≤ nSmall (r * #Z) k * C(#Z + ℓ + k * r * τ, #Z)` — **independently**
of the number of pure-`Y` factors in `G` and with NO homogeneity hypothesis! -/
theorem sspDim_gate_le_of_hasIndegBound_suppLe {N r τ : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    (G : HGate F (Fin N)) (hG : HGate.HasIndegBound r G)
    (hsupp : ∀ Q ∈ G.factors, Q ∈ suppLe F τ) (k ℓ : ℕ) :
    sspDim F isY k ℓ G.eval ≤
      nSmall (r * (ZVars isY).card) k *
        Nat.choose ((ZVars isY).card + (ℓ + k * (r * τ))) (ZVars isY).card := by
  classical
  set P_Y := G.factors.filter fun Q => ∀ z ∈ ZVars isY, Q.degreeOf z = 0
  set A_Z := G.factors.filter fun Q => ∃ z ∈ ZVars isY, 0 < Q.degreeOf z
  have hprod_split : G.factors.prod = P_Y.prod * A_Z.prod := by
    have hsplit : ∀ l : List (MvPolynomial (Fin N) F),
        l.prod = (l.filter fun Q => ∀ z ∈ ZVars isY, Q.degreeOf z = 0).prod *
          (l.filter fun Q => ∃ z ∈ ZVars isY, 0 < Q.degreeOf z).prod := by
      intro l
      induction l with
      | nil => simp
      | cons Q l ih =>
          by_cases hpy : ∀ z ∈ ZVars isY, Q.degreeOf z = 0
          · have hneg : ¬ ∃ z ∈ ZVars isY, 0 < Q.degreeOf z := by
              rintro ⟨z, hz, hp⟩; have := hpy z hz; omega
            rw [List.filter_cons_of_pos (by simpa using hpy),
              List.filter_cons_of_neg (by simpa using hneg),
              List.prod_cons, List.prod_cons, ih]
            ring
          · have haz : ∃ z ∈ ZVars isY, 0 < Q.degreeOf z := by
              push Not at hpy
              obtain ⟨z, hz, hnz⟩ := hpy
              exact ⟨z, hz, Nat.pos_of_ne_zero hnz⟩
            rw [List.filter_cons_of_neg (by simpa using hpy),
              List.filter_cons_of_pos (by simpa using haz),
              List.prod_cons, List.prod_cons, ih]
            ring
    exact hsplit G.factors
  set a := A_Z.length
  set Qfn : Fin a → MvPolynomial (Fin N) F := fun j => A_Z.get j
  have hAZ_prod : A_Z.prod = ∏ j : Fin a, Qfn j :=
    list_prod_eq_prod_get A_Z
  have hQfn_deg : ∀ j : Fin a, (Qfn j).totalDegree ≤ r * τ := by
    intro j
    have hmem : Qfn j ∈ G.factors := (List.mem_filter.mp (List.get_mem A_Z j)).1
    exact totalDegree_le_of_mem_suppLe_degreeOf_le F (hsupp _ hmem)
      (HGate.factor_degreeOf_le hG hmem)
  have hPY_deg0 : ∀ z ∈ ZVars isY, P_Y.prod.degreeOf z = 0 := by
    intro z hz
    have hmem : ∀ Q ∈ P_Y, Q.degreeOf z = 0 := fun Q hQ =>
      (by simpa [P_Y] using hQ : Q ∈ G.factors ∧ ∀ z' ∈ ZVars isY, Q.degreeOf z' = 0).2 z hz
    have hlist : ∀ l : List (MvPolynomial (Fin N) F),
        (∀ Q ∈ l, Q.degreeOf z = 0) → l.prod.degreeOf z = 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons Q Qs ih =>
          rw [List.prod_cons]
          exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le z _ _).trans (by
            rw [hl Q List.mem_cons_self,
              ih fun Q' hQ' => hl Q' (List.mem_cons_of_mem Q hQ')]))
    exact hlist P_Y hmem
  set Jset : Finset (Finset (Fin a)) := Finset.univ.filter fun J => J.card ≤ k
  let baseSpace := zDegLe F isY (ℓ + k * (r * τ))
  let target : Submodule F (MvPolynomial (Fin N) F) :=
    ⨆ J ∈ Jset, baseSpace.map (LinearMap.mulLeft F (∏ j ∈ Finset.univ \ J, sigmaY F isY (Qfn j)))
  have hssp_le : sspSpace F isY k ℓ G.eval ≤ target := by
    rw [sspSpace, Submodule.span_le]
    rintro x ⟨w, β, hβ, rfl⟩
    rw [HGate.eval, hprod_split, ← smul_eq_C_mul, ldv_smul, map_smul, mul_smul_comm]
    refine Submodule.smul_mem _ G.coeff ?_
    have hml := ldv_mul_mem_span F isY P_Y.prod A_Z.prod (List.ofFn fun i => (w i).1)
    have hmap : sigmaY F isY (ldv F (List.ofFn fun i => (w i).1) (P_Y.prod * A_Z.prod)) ∈
        Submodule.span F { g | ∃ w₁ w₂ : List (Fin N), w₂.length ≤ k ∧
          g = sigmaY F isY (ldv F w₁ P_Y.prod) * sigmaY F isY (ldv F w₂ A_Z.prod) } := by
      let L : MvPolynomial (Fin N) F →ₐ[F] MvPolynomial (Fin N) F := sigmaY F isY
      have hm := Submodule.mem_map_of_mem (f := L.toLinearMap) hml
      rw [Submodule.map_span] at hm
      refine Submodule.span_mono ?_ hm
      rintro _ ⟨_, ⟨w₁, w₂, hlen, rfl⟩, rfl⟩
      rw [List.length_ofFn] at hlen
      exact ⟨w₁, w₂, by omega, map_mul L _ _⟩
    let Mshift : MvPolynomial (Fin N) F →ₗ[F] MvPolynomial (Fin N) F :=
      LinearMap.mulLeft F (MvPolynomial.monomial β (1 : F))
    have hsh := Submodule.mem_map_of_mem (f := Mshift) hmap
    rw [Submodule.map_span] at hsh
    refine (Submodule.span_le.mpr ?_) hsh
    rintro _ ⟨_, ⟨w₁, w₂, hw₂, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := sigmaY_ldv_pureY_eq_C F isY w₁ hPY_deg0
    change MvPolynomial.monomial β (1 : F) *
        (sigmaY F isY (ldv F w₁ P_Y.prod) * sigmaY F isY (ldv F w₂ A_Z.prod)) ∈ target
    rw [hc, ← smul_eq_C_mul, mul_smul_comm]
    refine Submodule.smul_mem _ c ?_
    have hrem := ldv_prod_mem_prodDegRemSpan F hQfn_deg w₂
    rw [← hAZ_prod] at hrem
    have hprod_le : MvPolynomial.monomial β (1 : F) * sigmaY F isY (ldv F w₂ A_Z.prod) ∈
        (prodDegRemSpan F Qfn w₂.length (w₂.length * (r * τ))).map
          (Mshift.comp (sigmaY F isY).toLinearMap) :=
      Submodule.mem_map_of_mem hrem
    dsimp only [prodDegRemSpan] at hprod_le
    rw [Submodule.map_span] at hprod_le
    refine (Submodule.span_le.mpr ?_) hprod_le
    rintro _ ⟨_, ⟨J, R, hJ, hR, rfl⟩, rfl⟩
    have hJmem : J ∈ Jset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ.trans hw₂⟩
    refine Submodule.mem_iSup_of_mem J (Submodule.mem_iSup_of_mem hJmem ?_)
    have hRle : R.totalDegree ≤ k * (r * τ) := hR.trans (Nat.mul_le_mul_right _ hw₂)
    refine ⟨MvPolynomial.monomial β (1 : F) * sigmaY F isY R,
      monomial_mul_sigmaY_mem_zDegLe F isY hβ hRle, ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      map_mul, map_prod, Mshift]
    ring
  have hfin_target : Module.finrank F target ≤
      Jset.card * Nat.choose ((ZVars isY).card + (ℓ + k * (r * τ))) (ZVars isY).card := by
    have hsub : ∀ J ∈ Jset,
        Module.finrank F (baseSpace.map
          (LinearMap.mulLeft F (∏ j ∈ Finset.univ \ J, sigmaY F isY (Qfn j)))) ≤
        Nat.choose ((ZVars isY).card + (ℓ + k * (r * τ))) (ZVars isY).card := fun J _ =>
      (Submodule.finrank_map_le _ _).trans (finrank_zDegLe_le F isY (ℓ + k * (r * τ)))
    let T : Finset (Fin a) → Submodule F (MvPolynomial (Fin N) F) := fun J =>
      baseSpace.map (LinearMap.mulLeft F (∏ j ∈ Finset.univ \ J, sigmaY F isY (Qfn j)))
    have hfin_sup : ∀ (S : Finset (Finset (Fin a))),
        Module.Finite F ↥(S.sup T) ∧
        Module.finrank F ↥(S.sup T) ≤ ∑ J ∈ S, Module.finrank F ↥(T J) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp; infer_instance
      | @insert J s hJ ih =>
          have : Module.Finite F ↥(s.sup T) := ih.1
          have : Module.Finite F ↥(T J) := Module.Finite.map _ _
          rw [Finset.sup_insert, Finset.sum_insert hJ]
          refine ⟨inferInstance, ?_⟩
          have hadd := Submodule.finrank_sup_add_finrank_inf_eq (T J) (s.sup T)
          have hle := ih.2
          omega
    have htarget_eq : target = Jset.sup T := by rw [Finset.sup_eq_iSup]
    calc Module.finrank F target
        = Module.finrank F ↥(Jset.sup T) := by rw [htarget_eq]
      _ ≤ ∑ J ∈ Jset, Module.finrank F ↥(T J) := (hfin_sup Jset).2
      _ ≤ ∑ _J ∈ Jset, Nat.choose ((ZVars isY).card + (ℓ + k * (r * τ))) (ZVars isY).card :=
          Finset.sum_le_sum hsub
      _ = Jset.card * Nat.choose ((ZVars isY).card + (ℓ + k * (r * τ))) (ZVars isY).card := by
          rw [Finset.sum_const, smul_eq_mul]
  have hJcard : Jset.card ≤ nSmall (r * (ZVars isY).card) k := by
    have hcard_eq : Jset.card = nSmall a k := by
      have hfil : Jset = (Finset.univ : Finset (Finset (Fin a))).filter
          (fun J => J.card ∈ Finset.range (k + 1)) := by
        ext J; simp [Jset]
      rw [hfil, card_filter_card_mem, Fintype.card_fin]
      rfl
    have ha_le : a ≤ r * (ZVars isY).card := length_filter_Z_le F isY G.factors hG
    rw [hcard_eq, nSmall, nSmall]
    exact Finset.sum_le_sum fun j _ => Nat.choose_le_choose j ha_le
  exact (Submodule.finrank_mono hssp_le).trans
    (hfin_target.trans (Nat.mul_le_mul_right _ hJcard))

/-- **Circuit-level multi-`r`-ic bounded-support `SSP` upper bound:**
any multi-`r`-ic `D4Circuit` whose bottom factors all lie in `suppLe F τ` satisfies
`sspDim F isY k ℓ Φ.eval ≤ Φ.numGates · nSmall (r · #Z) k · C(#Z + ℓ + k · r · τ, #Z)`. -/
theorem D4Circuit.sspDim_le_of_hasIndegBound_suppLe {N r τ : ℕ} (isY : Fin N → Prop)
    [DecidablePred isY] (Φ : D4Circuit F (Fin N)) (hΦ : D4Circuit.HasIndegBound r Φ)
    (hsupp : ∀ G ∈ Φ.gates, ∀ Q ∈ G.factors, Q ∈ suppLe F τ) (k ℓ : ℕ) :
    sspDim F isY k ℓ Φ.eval ≤
      Φ.numGates * (nSmall (r * (ZVars isY).card) k *
        Nat.choose ((ZVars isY).card + (ℓ + k * (r * τ))) (ZVars isY).card) := by
  rw [D4Circuit.eval, D4Circuit.numGates, ← List.length_map (f := HGate.eval)]
  refine sspDim_list_sum_le_mul F isY k ℓ _ _ fun p hp => ?_
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hp
  exact sspDim_gate_le_of_hasIndegBound_suppLe F isY G (hΦ G hG) (hsupp G hG) k ℓ

/-- **`sspDim` leading-monomial lower bound:** `sspDim F isY k ℓ f` is at least the number of
distinct lexicographic leading monomials among any finite family of elements in `sspSpace F isY k ℓ f`. -/
theorem sspDim_ge_card_lexLeadingMonomials {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    (k ℓ : ℕ) (f : MvPolynomial (Fin N) F) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → MvPolynomial (Fin N) F) (hmem : ∀ i ∈ s, g i ∈ sspSpace F isY k ℓ f)
    (lm : ι → (Fin N →₀ ℕ)) (hlead : ∀ i ∈ s, IsLexLeading (g i) (lm i)) :
    (s.image lm).card ≤ sspDim F isY k ℓ f :=
  card_image_le_finrank_of_orderLeading (sspSpace F isY k ℓ f) lexLt lexLt_irrefl lexLt_trans
    s g hmem lm hlead

/-- Shifted-cone cardinality over an arbitrary `Z`-variable subset `S : Finset (Fin N)`. -/
theorem card_zShiftedCone {N : ℕ} (S : Finset (Fin N)) (L : Finset (Fin N)) (ℓ : ℕ) :
    ((monosLE S ℓ).image (fun μ => μ + subsetMono L)).card = Nat.choose (S.card + ℓ) S.card := by
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h), card_monosLE,
    Nat.choose_symm_add]

/-- Shifted-cone intersection bound over an arbitrary nonempty `Z`-variable subset `S : Finset (Fin N)`:
`|(A L₁) ∩ (A L₂)| ≤ C(#S + ℓ, #S) · (ℓ / (#S + ℓ)) ^ |L₂ \ L₁|` in `ℚ`. -/
theorem card_zShiftedCone_inter_le_rat {N : ℕ} {S : Finset (Fin N)} (hS : 1 ≤ S.card)
    (L₁ L₂ : Finset (Fin N)) (ℓ : ℕ) :
    ((((monosLE S ℓ).image (fun μ => μ + subsetMono L₁)) ∩
      ((monosLE S ℓ).image (fun μ => μ + subsetMono L₂))).card : ℚ) ≤
      (Nat.choose (S.card + ℓ) S.card : ℚ) * ((ℓ : ℚ) / (S.card + ℓ : ℚ)) ^ (L₂ \ L₁).card := by
  classical
  set d := (L₂ \ L₁).card
  set A₁ := (monosLE S ℓ).image (fun μ => μ + subsetMono L₁)
  set A₂ := (monosLE S ℓ).image (fun μ => μ + subsetMono L₂)
  by_cases hd : d ≤ ℓ
  · have hsubS : A₁ ∩ A₂ ⊆
        (monosLE S (ℓ - d)).image (fun μ₀ => μ₀ + subsetMono (L₂ \ L₁) + subsetMono L₁) := by
      intro ν hν
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hν
      obtain ⟨⟨μ₁, hμ₁, rfl⟩, ⟨μ₂, hμ₂, heq⟩⟩ := hν
      have hle : subsetMono (L₂ \ L₁) ≤ μ₁ := fun x => by
        rw [subsetMono_apply]; split_ifs with hx
        · rw [Finset.mem_sdiff] at hx
          have hfx := DFunLike.congr_fun heq x
          simp only [Finsupp.add_apply, subsetMono_apply, hx.1, hx.2, ↓reduceIte] at hfx; omega
        · exact Nat.zero_le _
      have hdeg_sdiff : (subsetMono (L₂ \ L₁)).degree = d := by
        rw [Finsupp.degree_eq_sum]
        simp only [subsetMono_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          smul_eq_mul, mul_one, d]
      have hsplit : μ₁ = (μ₁ - subsetMono (L₂ \ L₁)) + subsetMono (L₂ \ L₁) :=
        (tsub_add_cancel_of_le hle).symm
      have hdeg1 : μ₁.degree ≤ ℓ := (mem_monosLE.mp hμ₁).2
      have hdeg0 : (μ₁ - subsetMono (L₂ \ L₁)).degree ≤ ℓ - d := by
        have hadd : μ₁.degree = (μ₁ - subsetMono (L₂ \ L₁)).degree + (subsetMono (L₂ \ L₁)).degree := by
          conv_lhs => rw [hsplit, map_add]
        omega
      have hsupp0 : (μ₁ - subsetMono (L₂ \ L₁)).support ⊆ S := fun x hx => by
        rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hx
        exact (mem_monosLE.mp hμ₁).1 (Finsupp.mem_support_iff.mpr (by omega))
      rw [Finset.mem_image]
      exact ⟨μ₁ - subsetMono (L₂ \ L₁), mem_monosLE.mpr ⟨hsupp0, hdeg0⟩, by rw [← hsplit]⟩
    have hcard : (A₁ ∩ A₂).card ≤ Nat.choose (S.card + ℓ - d) S.card := by
      calc (A₁ ∩ A₂).card
          ≤ ((monosLE S (ℓ - d)).image
              (fun μ₀ => μ₀ + subsetMono (L₂ \ L₁) + subsetMono L₁)).card := Finset.card_le_card hsubS
        _ ≤ (monosLE S (ℓ - d)).card := Finset.card_image_le
        _ = Nat.choose (S.card + (ℓ - d)) S.card := by rw [card_monosLE, Nat.choose_symm_add]
        _ = Nat.choose (S.card + ℓ - d) S.card := by rw [Nat.add_sub_assoc hd]
    have hnat := choose_sub_mul_pow_le S.card ℓ d hd
    have hpos : (0 : ℚ) < (S.card + ℓ : ℚ) ^ d := by
      have : (0 : ℚ) < S.card + ℓ := by exact_mod_cast (by omega : 0 < S.card + ℓ)
      positivity
    have hrat : (Nat.choose (S.card + ℓ - d) S.card : ℚ) * (S.card + ℓ : ℚ) ^ d ≤
        (Nat.choose (S.card + ℓ) S.card : ℚ) * (ℓ : ℚ) ^ d := by
      exact_mod_cast hnat
    have hle1 : ((A₁ ∩ A₂).card : ℚ) ≤ (Nat.choose (S.card + ℓ - d) S.card : ℚ) := by
      exact_mod_cast hcard
    rw [div_pow, mul_div_assoc', le_div_iff₀ hpos]
    calc ((A₁ ∩ A₂).card : ℚ) * (S.card + ℓ : ℚ) ^ d
        ≤ (Nat.choose (S.card + ℓ - d) S.card : ℚ) * (S.card + ℓ : ℚ) ^ d :=
          mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ ≤ (Nat.choose (S.card + ℓ) S.card : ℚ) * (ℓ : ℚ) ^ d := hrat
      _ = ((Nat.choose (S.card + ℓ) S.card : ℚ) * (ℓ : ℚ) ^ d) := rfl
  · have hempty : A₁ ∩ A₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ν hν
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hν
      obtain ⟨⟨μ₁, hμ₁, rfl⟩, ⟨μ₂, hμ₂, heq⟩⟩ := hν
      have hle : subsetMono (L₂ \ L₁) ≤ μ₁ := by
        intro x; rw [subsetMono_apply]; split_ifs with hx
        · rw [Finset.mem_sdiff] at hx
          have hfx := DFunLike.congr_fun heq x
          simp only [Finsupp.add_apply, subsetMono_apply, hx.1, hx.2, ↓reduceIte] at hfx; omega
        · exact Nat.zero_le _
      have hdeg_sdiff : (subsetMono (L₂ \ L₁)).degree = d := by
        rw [Finsupp.degree_eq_sum]
        simp only [subsetMono_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          smul_eq_mul, mul_one, d]
      have hdeg_le : (subsetMono (L₂ \ L₁)).degree ≤ μ₁.degree := Finsupp.degree_mono hle
      have hdeg1 : μ₁.degree ≤ ℓ := (mem_monosLE.mp hμ₁).2
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

end SSP

/-! ## Section 3: Cluster Parameters and Second-Moment Survival -/

section ClusterSecondMoment

/-- Valid parameter tuple for the `KST '16/'18` multi-`r`-ic lower bound on `IMM_{n,d}`.
Sets `k = 8 m` blocks, support threshold `τ = m`, cluster path length `h1 = 8 r τ = 8 r m`,
block length `L = 2 h1 + 1`, zeroing alphabet `b = ⌊(n / (128 k))^{1/4}⌋`, cluster width
`B = 64 k b`, `n₀ = n / B`, and `n₀' = n₀ / 2`. -/
structure KSTParams (r m n d : ℕ) : Type where
  -- Multi-`r`-icity (`1 ≤ r`).
  hr : 1 ≤ r
  -- Block count factor (`1 ≤ m`, so `k = 8 m ≥ 8`).
  hm : 1 ≤ m
  -- Depth sufficiency `8 m (2 (8 r m) + 1) ≤ d`.
  hd : 8 * m * (2 * (8 * r * m) + 1) ≤ d
  -- Zeroing scale `1024 r² (8 m) ≤ b` where `b = ⌊(n / (128 (8 m)))^{1/4}⌋`.
  hb_bound : 1024 * r ^ 2 * (8 * m) ≤ Nat.sqrt (Nat.sqrt (n / (128 * (8 * m))))

namespace KSTParams

variable {r m n d : ℕ} (P : KSTParams r m n d)

/-- Number of blocks / `Y`-derivatives `k = 8 m`. -/
def k (_P : KSTParams r m n d) : ℕ := 8 * m

/-- Support-truncation threshold `τ = m`. -/
def tau (_P : KSTParams r m n d) : ℕ := m

/-- Cluster path length `h1 = h + 1 = 8 r τ = 8 r m`. -/
def h1 (P : KSTParams r m n d) : ℕ := 8 * r * P.tau

/-- Inner cluster layer count `h = h1 - 1`. -/
def h (P : KSTParams r m n d) : ℕ := P.h1 - 1

/-- Block length `L = 2 h + 3 = 2 h1 + 1`. -/
def L (P : KSTParams r m n d) : ℕ := 2 * P.h1 + 1

/-- Random-zeroing alphabet size `b = ⌊(n / (128 k))^{1/4}⌋`. -/
def b (P : KSTParams r m n d) : ℕ := Nat.sqrt (Nat.sqrt (n / (128 * P.k)))

/-- Cluster width `B = 64 k b`. -/
def B (P : KSTParams r m n d) : ℕ := 64 * P.k * P.b

/-- Total number of disjoint clusters `n₀ = n / B`. -/
def n0 (P : KSTParams r m n d) : ℕ := n / P.B

/-- Surviving-cluster target per block side `n₀' = n₀ / 2`. -/
def n0p (P : KSTParams r m n d) : ℕ := P.n0 / 2

/-- Target surviving `(u, v)` bridge pairs per block: `M = (n₀')² / (2 b)`. -/
def M_bridge (P : KSTParams r m n d) : ℕ := P.n0p ^ 2 / (2 * P.b)

/-- Total `Z`-variables after canonical path selection: `nZ = 2 k h1 n₀'`. -/
def nZ (P : KSTParams r m n d) : ℕ := 2 * P.k * P.h1 * P.n0p

/-- `8 ≤ P.k`. -/
theorem hk8 : 8 ≤ P.k := by have := P.hm; unfold k; omega
/-- `1 ≤ P.k`. -/
theorem hk1 : 1 ≤ P.k := by have := P.hk8; omega
/-- `1 ≤ P.tau`. -/
theorem htau1 : 1 ≤ P.tau := P.hm
/-- `P.k = 8 * P.tau`. -/
theorem hk_eq_8tau : P.k = 8 * P.tau := rfl
/-- `1 ≤ P.h1`. -/
theorem hh1_pos : 1 ≤ P.h1 := by have := P.hr; have := P.htau1; unfold h1; nlinarith
/-- Product identity `P.k * r * P.tau = m * P.h1`. -/
theorem hh1_mul_tau : P.k * r * P.tau = m * P.h1 := by
  show (8 * m) * r * m = m * (8 * r * m); ring
/-- `P.L = 2 * P.h + 3`. -/
theorem hL_eq : P.L = 2 * P.h + 3 := by have := P.hh1_pos; unfold L h; omega
/-- `P.k * P.L ≤ d`. -/
theorem hkL_le_d : P.k * P.L ≤ d := P.hd
/-- `1024 * r ^ 2 * P.k ≤ P.b`. -/
theorem hr2k_le_b : 1024 * r ^ 2 * P.k ≤ P.b := P.hb_bound
/-- `8192 ≤ P.b`. -/
theorem hb_ge_8192 : 8192 ≤ P.b := by
  have h1 := P.hr2k_le_b; have hk8 := P.hk8; have hr1 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r P.hr
  nlinarith
/-- `16 ≤ P.b`. -/
theorem hb_ge16 : 16 ≤ P.b := by have := P.hb_ge_8192; omega
/-- `1 ≤ P.b`. -/
theorem hb_pos : 1 ≤ P.b := by have := P.hb_ge_8192; omega
/-- `16 * P.h1 ≤ P.b`. -/
theorem hb_h1_le : 16 * P.h1 ≤ P.b := by
  have h1 : 16 * P.h1 = 16 * (8 * r * m) := rfl
  have h2 : 1024 * r ^ 2 * P.k = 1024 * r ^ 2 * (8 * m) := rfl
  have hr_le : r ≤ r ^ 2 := by rw [sq]; exact Nat.le_mul_self r
  have h12 : 16 * (8 * r * m) ≤ 1024 * r ^ 2 * (8 * m) := by nlinarith [P.hm]
  exact h12.trans P.hr2k_le_b
/-- `P.B = 64 * P.k * P.b`. -/
theorem hB_eq : P.B = 64 * P.k * P.b := rfl
/-- `1 ≤ P.B`. -/
theorem hB_pos : 1 ≤ P.B := by have := P.hk1; have := P.hb_pos; unfold B; nlinarith

/-- Key `Nat.sqrt (Nat.sqrt ...)` inequality: `128 k b⁴ ≤ n`. -/
theorem mul_b_pow_four_le_n : 128 * P.k * P.b ^ 4 ≤ n := by
  have h1 : P.b * P.b ≤ Nat.sqrt (n / (128 * P.k)) := Nat.sqrt_le _
  have h2 : Nat.sqrt (n / (128 * P.k)) * Nat.sqrt (n / (128 * P.k)) ≤ n / (128 * P.k) :=
    Nat.sqrt_le _
  have h4 : P.b ^ 4 ≤ n / (128 * P.k) := by
    calc P.b ^ 4 = (P.b * P.b) * (P.b * P.b) := by ring
      _ ≤ Nat.sqrt (n / (128 * P.k)) * Nat.sqrt (n / (128 * P.k)) := Nat.mul_le_mul h1 h1
      _ ≤ n / (128 * P.k) := h2
  have hk0 : 0 < 128 * P.k := by have := P.hk1; omega
  have h4' := (Nat.le_div_iff_mul_le hk0).mp h4
  simpa [mul_comm] using h4'

/-- Upper `Nat.sqrt (Nat.sqrt ...)` inequality: `n / (128 k) < (b + 1)⁴ ≤ 16 b⁴`. -/
theorem n_div_lt_sixteen_b_pow_four : n / (128 * P.k) < 16 * P.b ^ 4 := by
  have hs : Nat.sqrt (n / (128 * P.k)) < (P.b + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt _
  have h1 : n / (128 * P.k) < (Nat.sqrt (n / (128 * P.k)) + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt _
  have h2 : Nat.sqrt (n / (128 * P.k)) + 1 ≤ (P.b + 1) ^ 2 := hs
  have h3 : (Nat.sqrt (n / (128 * P.k)) + 1) ^ 2 ≤ ((P.b + 1) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h2 2
  have h4 : ((P.b + 1) ^ 2) ^ 2 ≤ 16 * P.b ^ 4 := by
    have hb1 : P.b + 1 ≤ 2 * P.b := by have := P.hb_pos; omega
    calc ((P.b + 1) ^ 2) ^ 2 = (P.b + 1) ^ 4 := by ring
      _ ≤ (2 * P.b) ^ 4 := Nat.pow_le_pow_left hb1 4
      _ = 16 * P.b ^ 4 := by ring
  omega

/-- `n₀' = n / (128 k b)`. -/
theorem n0p_eq_div : P.n0p = n / (128 * P.k * P.b) := by
  unfold n0p n0 B
  rw [Nat.div_div_eq_div_mul]
  congr 1
  ring

/-- `b³ ≤ n₀'`. -/
theorem b_pow_three_le_n0p : P.b ^ 3 ≤ P.n0p := by
  rw [P.n0p_eq_div]
  refine (Nat.le_div_iff_mul_le (by have := P.hk1; have := P.hb_pos; nlinarith)).mpr ?_
  calc P.b ^ 3 * (128 * P.k * P.b) = 128 * P.k * P.b ^ 4 := by ring
    _ ≤ n := P.mul_b_pow_four_le_n

/-- `n₀' ≤ 16 b³`. -/
theorem n0p_le_sixteen_b_pow_three : P.n0p ≤ 16 * P.b ^ 3 := by
  rw [P.n0p_eq_div]
  have hdiv : n / (128 * P.k * P.b) = (n / (128 * P.k)) / P.b :=
    (Nat.div_div_eq_div_mul n (128 * P.k) P.b).symm
  rw [hdiv]
  refine Nat.div_le_of_le_mul ?_
  have hlt := P.n_div_lt_sixteen_b_pow_four
  have hmul : 16 * P.b ^ 4 = P.b * (16 * P.b ^ 3) := by ring
  omega

/-- `4096 ≤ n₀'`. -/
theorem n0p_ge_4096 : 4096 ≤ P.n0p := by
  have hb : 16 ≤ P.b := P.hb_ge16
  have h1 : 4096 ≤ P.b ^ 3 := by
    calc 4096 = 16 ^ 3 := by norm_num
      _ ≤ P.b ^ 3 := Nat.pow_le_pow_left hb 3
  exact h1.trans P.b_pow_three_le_n0p

/-- `n₀' * 2 ≤ n₀` and `P.n0 * P.B ≤ n` and `1 ≤ n`. -/
theorem hn_pos (P : KSTParams r m n d) : 1 ≤ n := by
  have h4 := P.mul_b_pow_four_le_n
  have hk := P.hk1
  have hb := P.hb_pos
  have hkb : 1 ≤ P.k * P.b ^ 4 := Nat.mul_pos hk (Nat.pow_pos hb)
  nlinarith only [h4, hkb]

/-- Total cluster vertices do not exceed `n`: `P.n0 * P.B ≤ n`. -/
theorem hn0_mul_B_le : P.n0 * P.B ≤ n := Nat.div_mul_le_self n P.B
/-- Surviving side clusters are at most half of `P.n0`: `P.n0p * 2 ≤ P.n0`. -/
theorem hn0p_mul_two_le_n0 : P.n0p * 2 ≤ P.n0 := Nat.div_mul_le_self P.n0 2
/-- Total surviving `Z`-variables are positive: `1 ≤ P.nZ`. -/
theorem hnZ_pos : 1 ≤ P.nZ := by
  have hk := P.hk1; have hh1 := P.hh1_pos; have hn0p := P.n0p_ge_4096
  have hkh : 1 ≤ P.k * P.h1 := Nat.mul_pos hk hh1
  unfold nZ; nlinarith only [hkh, hn0p]

/-- `M_bridge` is positive and `n0p^2 ≤ 4 * b * M_bridge`. -/
theorem n0p_sq_le_four_b_M_bridge : P.n0p ^ 2 ≤ 4 * P.b * P.M_bridge := by
  have hb := P.hb_ge_8192
  have hn0p := P.b_pow_three_le_n0p
  have hmb : 1 ≤ P.M_bridge := by
    rw [M_bridge]
    refine Nat.div_pos ?_ (by omega)
    have : 2 * P.b ≤ P.b ^ 6 := by
      have h3 : 2 ≤ P.b ^ 5 := by
        calc 2 ≤ 16 := by omega
          _ ≤ P.b := P.hb_ge16
          _ ≤ P.b ^ 5 := Nat.le_self_pow (by omega) _
      calc 2 * P.b ≤ P.b ^ 5 * P.b := Nat.mul_le_mul_right _ h3
        _ = P.b ^ 6 := by ring
    have hsq : P.b ^ 6 ≤ P.n0p ^ 2 := by
      calc P.b ^ 6 = (P.b ^ 3) ^ 2 := by ring
        _ ≤ P.n0p ^ 2 := Nat.pow_le_pow_left hn0p 2
    exact this.trans hsq
  have hlt : P.n0p ^ 2 < 2 * P.b * (P.M_bridge + 1) := by
    rw [M_bridge, Nat.mul_add_one, mul_comm (2 * P.b)]
    exact Nat.lt_div_mul_add (by omega : 0 < 2 * P.b)
  have h1 : P.M_bridge + 1 ≤ 2 * P.M_bridge := by omega
  have h2 : 2 * P.b * (P.M_bridge + 1) ≤ 2 * P.b * (2 * P.M_bridge) := Nat.mul_le_mul_left _ h1
  nlinarith only [hlt, h2]

/-- Number of surviving bridge pairs per block is positive: `1 ≤ P.M_bridge`. -/
theorem M_bridge_pos : 1 ≤ P.M_bridge := by
  have h := P.n0p_sq_le_four_b_M_bridge
  have hp : 1 ≤ P.n0p ^ 2 := Nat.one_le_pow 2 _ (by have := P.n0p_ge_4096; omega)
  rcases Nat.eq_zero_or_pos P.M_bridge with hz | hp'
  · rw [hz, mul_zero] at h; omega
  · exact hp'

/-- Contradiction headroom:
`768 · (b^{τ + 1})^8 · (256 r² k)^{8 k} · (4 b)^{7 k} < (n₀')^{6 k}` holds unconditionally
for every `P : KSTParams r m n d`. -/
theorem n0p_pow_headroom :
    768 * (P.b ^ (P.tau + 1)) ^ 8 * (256 * r ^ 2 * P.k) ^ (8 * P.k) * (4 * P.b) ^ (7 * P.k) <
      P.n0p ^ (6 * P.k) := by
  have hb := P.hb_ge_8192
  have hb1 : 1 ≤ P.b := P.hb_pos
  have h1 : 4 ^ (7 * P.k) ≤ 4 ^ (8 * P.k) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (256 * r ^ 2 * P.k) ^ (8 * P.k) * (4 * P.b) ^ (7 * P.k) ≤
      P.b ^ (8 * P.k) * P.b ^ (7 * P.k) := by
    have hmul : (256 * r ^ 2 * P.k) ^ (8 * P.k) * 4 ^ (7 * P.k) ≤ P.b ^ (8 * P.k) := by
      calc (256 * r ^ 2 * P.k) ^ (8 * P.k) * 4 ^ (7 * P.k)
          ≤ (256 * r ^ 2 * P.k) ^ (8 * P.k) * 4 ^ (8 * P.k) := Nat.mul_le_mul_left _ h1
        _ = (1024 * r ^ 2 * P.k) ^ (8 * P.k) := by rw [← mul_pow]; ring_nf
        _ ≤ P.b ^ (8 * P.k) := Nat.pow_le_pow_left P.hr2k_le_b _
    calc (256 * r ^ 2 * P.k) ^ (8 * P.k) * (4 * P.b) ^ (7 * P.k)
        = ((256 * r ^ 2 * P.k) ^ (8 * P.k) * 4 ^ (7 * P.k)) * P.b ^ (7 * P.k) := by
          rw [mul_pow]; ring
      _ ≤ P.b ^ (8 * P.k) * P.b ^ (7 * P.k) := Nat.mul_le_mul_right _ hmul
  have h768 : 768 < P.b ^ 8 := by
    have : 768 < P.b := by omega
    exact this.trans_le (Nat.le_self_pow (by omega) P.b)
  have hexp : 8 * (P.tau + 1) + 15 * P.k + 8 ≤ 18 * P.k := by
    rw [P.hk_eq_8tau]
    have hm1 : 1 ≤ P.tau := P.htau1
    omega
  have hrhs : 768 * (P.b ^ (P.tau + 1)) ^ 8 * (256 * r ^ 2 * P.k) ^ (8 * P.k) *
      (4 * P.b) ^ (7 * P.k) < P.b ^ (18 * P.k) := by
    calc 768 * (P.b ^ (P.tau + 1)) ^ 8 * (256 * r ^ 2 * P.k) ^ (8 * P.k) * (4 * P.b) ^ (7 * P.k)
        = 768 * ((P.b ^ (P.tau + 1)) ^ 8 *
            ((256 * r ^ 2 * P.k) ^ (8 * P.k) * (4 * P.b) ^ (7 * P.k))) := by ring
      _ ≤ 768 * ((P.b ^ (P.tau + 1)) ^ 8 * (P.b ^ (8 * P.k) * P.b ^ (7 * P.k))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ = 768 * P.b ^ (8 * (P.tau + 1) + 15 * P.k) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 2; ring
      _ < P.b ^ 8 * P.b ^ (8 * (P.tau + 1) + 15 * P.k) :=
          Nat.mul_lt_mul_of_pos_right h768 (Nat.pow_pos hb1)
      _ = P.b ^ (8 * (P.tau + 1) + 15 * P.k + 8) := by rw [← pow_add]; ring_nf
      _ ≤ P.b ^ (18 * P.k) := Nat.pow_le_pow_right hb1 hexp
  have hlhs : P.b ^ (18 * P.k) ≤ P.n0p ^ (6 * P.k) := by
    calc P.b ^ (18 * P.k) = (P.b ^ 3) ^ (6 * P.k) := by rw [← pow_mul]; congr 1; ring
      _ ≤ P.n0p ^ (6 * P.k) := Nat.pow_le_pow_left P.b_pow_three_le_n0p _
  exact hrhs.trans_le hlhs

end KSTParams

/-! ### KST Cluster Geometry and Fubini + Bridge Survival -/

/-- Index of vertex `x : Fin P.B` inside disjoint cluster `c : Fin P.n0`. -/
def clustV {r m n d : ℕ} (P : KSTParams r m n d) (c : Fin P.n0) (x : Fin P.B) : Fin n :=
  ⟨c.1 * P.B + x.1, by
    have hc : c.1 + 1 ≤ P.n0 := c.isLt
    have hx : x.1 < P.B := x.isLt
    have h1 : (c.1 + 1) * P.B ≤ P.n0 * P.B := Nat.mul_le_mul_right _ hc
    have h2 : P.n0 * P.B ≤ n := P.hn0_mul_B_le
    nlinarith only [hx, h1, h2]⟩

/-- Cluster-vertex embedding `clustV P` is injective in both `(cluster, offset)`. -/
theorem clustV_inj {r m n d : ℕ} (P : KSTParams r m n d) {c c' : Fin P.n0} {x x' : Fin P.B} :
    clustV P c x = clustV P c' x' → c = c' ∧ x = x' := by
  intro h
  have hv : c.1 * P.B + x.1 = c'.1 * P.B + x'.1 := congrArg Fin.val h
  have hx := x.isLt
  have hx' := x'.isLt
  have hB : 0 < P.B := P.hB_pos
  have hc1 : c.1 = (c.1 * P.B + x.1) / P.B := by
    rw [add_comm (c.1 * P.B), Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hx, zero_add]
  have hc2 : c'.1 = (c'.1 * P.B + x'.1) / P.B := by
    rw [add_comm (c'.1 * P.B), Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hx', zero_add]
  have hcc : c = c' := Fin.ext (by rw [hc1, hc2, hv])
  subst hcc
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Predicate picking out the `k` middle bridge layers `β · L + h + 1`. -/
def isBridgeVar {r m n d : ℕ} (P : KSTParams r m n d) (v : Fin (d * (n * n))) : Prop :=
  ∃ β : Fin P.k, ∃ i j : Fin n,
    v = immVar ⟨β.1 * P.L + P.h + 1, by
      have hβ : β.1 + 1 ≤ P.k := β.isLt
      have hL : P.h + 1 < P.L := by rw [P.hL_eq]; omega
      have hkL := P.hkL_le_d
      nlinarith only [hβ, hL, hkL]⟩ i j

noncomputable instance instDecidablePredIsBridgeVar {r m n d : ℕ} (P : KSTParams r m n d) :
    DecidablePred (isBridgeVar P) := by
  classical
  infer_instance

/-- Layer index `β · L + t` for left cluster step `t < h1`. -/
private def leftLayer {r m n d : ℕ} (P : KSTParams r m n d) (β : Fin P.k) (t : Fin P.h1) :
    Fin d :=
  ⟨β.1 * P.L + t.1, by
    have hβ : β.1 + 1 ≤ P.k := β.isLt
    have ht : t.1 < P.h1 := t.isLt
    have hL : P.h1 ≤ P.L := by rw [KSTParams.L]; omega
    have hkL := P.hkL_le_d
    nlinarith only [hβ, ht, hL, hkL]⟩

/-- Layer index `β · L + 2 h + 2 - t` for reversed right cluster step `t < h1`. -/
private def rightLayer {r m n d : ℕ} (P : KSTParams r m n d) (β : Fin P.k) (t : Fin P.h1) :
    Fin d :=
  ⟨β.1 * P.L + 2 * P.h + 2 - t.1, by
    have hβ : β.1 + 1 ≤ P.k := β.isLt
    have ht : t.1 ≤ P.h := by have := t.isLt; rw [KSTParams.h]; omega
    have hL := P.hL_eq
    have hkL := P.hkL_le_d
    have hsub : β.1 * P.L + 2 * P.h + 2 - t.1 ≤ β.1 * P.L + (2 * P.h + 2) := by omega
    nlinarith only [hsub, hβ, hL, hkL]⟩

/-- Middle bridge layer `β · L + h + 1` of block `β`. -/
def bridgeLayer {r m n d : ℕ} (P : KSTParams r m n d) (β : Fin P.k) : Fin d :=
  ⟨β.1 * P.L + P.h + 1, by
    have hβ : β.1 + 1 ≤ P.k := β.isLt
    have hL : P.h + 1 < P.L := by rw [P.hL_eq]; omega
    have hkL := P.hkL_le_d
    nlinarith only [hβ, hL, hkL]⟩

private theorem blk_inj_L {L β₁ β₂ off₁ off₂ : ℕ} (h1 : off₁ < L) (h2 : off₂ < L)
    (heq : β₁ * L + off₁ = β₂ * L + off₂) : β₁ = β₂ ∧ off₁ = off₂ := by
  have hL : 0 < L := by omega
  have ha : β₁ = (β₁ * L + off₁) / L := by
    rw [add_comm (β₁ * L), Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt h1, zero_add]
  have hb : β₂ = (β₂ * L + off₂) / L := by
    rw [add_comm (β₂ * L), Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt h2, zero_add]
  have hβ : β₁ = β₂ := by rw [ha, hb, heq]
  exact ⟨hβ, by rw [hβ] at heq; omega⟩

private theorem leftLayer_ne_bridge {r m n d : ℕ} (P : KSTParams r m n d) (β β' : Fin P.k)
    (t : Fin P.h1) : leftLayer P β t ≠ bridgeLayer P β' := fun heq => by
  have hv : β.1 * P.L + t.1 = β'.1 * P.L + (P.h + 1) := by
    have := congrArg Fin.val heq; simp only [leftLayer, bridgeLayer] at this; omega
  have ht : t.1 < P.h + 1 := by have := t.isLt; have := P.hh1_pos; rw [KSTParams.h]; omega
  have hL := P.hL_eq
  exact absurd (blk_inj_L (by omega) (by omega) hv).2 (by omega)

private theorem rightLayer_ne_bridge {r m n d : ℕ} (P : KSTParams r m n d) (β β' : Fin P.k)
    (t : Fin P.h1) : rightLayer P β t ≠ bridgeLayer P β' := fun heq => by
  have ht : t.1 ≤ P.h := by have := t.isLt; rw [KSTParams.h]; omega
  have hL := P.hL_eq
  have hv : β.1 * P.L + (2 * P.h + 2 - t.1) = β'.1 * P.L + (P.h + 1) := by
    have := congrArg Fin.val heq; simp only [rightLayer, bridgeLayer] at this; omega
  exact absurd (blk_inj_L (by omega) (by omega) hv).2 (by omega)

private theorem leftLayer_inj {r m n d : ℕ} (P : KSTParams r m n d) {β β' : Fin P.k}
    {t t' : Fin P.h1} : leftLayer P β t = leftLayer P β' t' → β = β' ∧ t = t' := fun heq => by
  have hL : P.h1 ≤ P.L := by rw [KSTParams.L]; omega
  obtain ⟨h1, h2⟩ := blk_inj_L (t.isLt.trans_le hL) (t'.isLt.trans_le hL) (congrArg Fin.val heq)
  exact ⟨Fin.ext h1, Fin.ext h2⟩

private theorem rightLayer_inj {r m n d : ℕ} (P : KSTParams r m n d) {β β' : Fin P.k}
    {t t' : Fin P.h1} : rightLayer P β t = rightLayer P β' t' → β = β' ∧ t = t' := fun heq => by
  have hL := P.hL_eq
  have ht : t.1 ≤ P.h := by have := t.isLt; rw [KSTParams.h]; omega
  have ht' : t'.1 ≤ P.h := by have := t'.isLt; rw [KSTParams.h]; omega
  have hv : β.1 * P.L + (2 * P.h + 2 - t.1) = β'.1 * P.L + (2 * P.h + 2 - t'.1) := by
    have := congrArg Fin.val heq; simp only [rightLayer] at this; omega
  obtain ⟨h1, h2⟩ := blk_inj_L (by omega) (by omega) hv
  exact ⟨Fin.ext h1, Fin.ext (by omega)⟩

/-- Left cluster Markov walk on `Fin (d * (n * n))` for block `β` and left cluster `c`. -/
def leftClusterWalk {r m n d : ℕ} (P : KSTParams r m n d) (β : Fin P.k) (c : Fin P.n0) :
    MarkovWalk (d * (n * n)) P.h1 P.B where
  e0 x := immVar (leftLayer P β ⟨0, P.hh1_pos⟩) ⟨0, P.hn_pos⟩ (clustV P c x)
  step t x y := immVar (leftLayer P β ⟨t.1 + 1, by have := t.isLt; omega⟩)
    (clustV P c x) (clustV P c y)
  e0_inj x x' h := (clustV_inj P (immVar_inj.mp h).2.2).2
  step_inj t p p' h := by
    have ⟨_, h1, h2⟩ := immVar_inj.mp h
    exact Prod.ext (clustV_inj P h1).2 (clustV_inj P h2).2
  disj_zero t x y z h := by
    have hlayer := (immVar_inj.mp h).1
    have ht := (leftLayer_inj P hlayer).2
    have ht' := congrArg Fin.val ht
    dsimp only at ht'
    omega
  disj_step {t₁ t₂} hne x₁ y₁ x₂ y₂ h := by
    have hlayer := (immVar_inj.mp h).1
    have ht := (leftLayer_inj P hlayer).2
    have h1 := congrArg Fin.val ht
    dsimp only at h1
    exact hne (Fin.ext (by omega))

/-- Reversed right cluster Markov walk on `Fin (d * (n * n))` for block `β` and cluster `c`. -/
def rightClusterWalk {r m n d : ℕ} (P : KSTParams r m n d) (β : Fin P.k) (c : Fin P.n0) :
    MarkovWalk (d * (n * n)) P.h1 P.B where
  e0 x := immVar (rightLayer P β ⟨0, P.hh1_pos⟩) (clustV P c x) ⟨0, P.hn_pos⟩
  step t x y := immVar (rightLayer P β ⟨t.1 + 1, by have := t.isLt; omega⟩)
    (clustV P c y) (clustV P c x)
  e0_inj x x' h := (clustV_inj P (immVar_inj.mp h).2.1).2
  step_inj t p p' h := by
    have ⟨_, h1, h2⟩ := immVar_inj.mp h
    exact Prod.ext (clustV_inj P h2).2 (clustV_inj P h1).2
  disj_zero t x y z h := by
    have hlayer := (immVar_inj.mp h).1
    have ht := (rightLayer_inj P hlayer).2
    have ht' := congrArg Fin.val ht
    dsimp only at ht'
    omega
  disj_step {t₁ t₂} hne x₁ y₁ x₂ y₂ h := by
    have hlayer := (immVar_inj.mp h).1
    have ht := (rightLayer_inj P hlayer).2
    have h1 := congrArg Fin.val ht
    dsimp only at h1
    exact hne (Fin.ext (by omega))

private theorem leftClusterWalk_nonBridge {r m n d : ℕ} (P : KSTParams r m n d) (β : Fin P.k)
    (c : Fin P.n0) :
    (∀ x, ¬ isBridgeVar P ((leftClusterWalk P β c).e0 x)) ∧
      (∀ t x y, ¬ isBridgeVar P ((leftClusterWalk P β c).step t x y)) := by
  constructor
  · rintro x ⟨β', i, j, heq⟩
    exact leftLayer_ne_bridge P β β' ⟨0, P.hh1_pos⟩ (immVar_inj.mp heq).1
  · rintro t x y ⟨β', i, j, heq⟩
    exact leftLayer_ne_bridge P β β' _ (immVar_inj.mp heq).1

private theorem rightClusterWalk_nonBridge {r m n d : ℕ} (P : KSTParams r m n d) (β : Fin P.k)
    (c : Fin P.n0) :
    (∀ x, ¬ isBridgeVar P ((rightClusterWalk P β c).e0 x)) ∧
      (∀ t x y, ¬ isBridgeVar P ((rightClusterWalk P β c).step t x y)) := by
  constructor
  · rintro x ⟨β', i, j, heq⟩
    exact rightLayer_ne_bridge P β β' ⟨0, P.hh1_pos⟩ (immVar_inj.mp heq).1
  · rintro t x y ⟨β', i, j, heq⟩
    exact rightLayer_ne_bridge P β β' _ (immVar_inj.mp heq).1

private def liftWalkToSubtype {N Nc T B : ℕ} {Q : Fin N → Prop}
    (e : {v : Fin N // ¬ Q v} ≃ Fin Nc)
    (W : MarkovWalk N T B) (he0 : ∀ x, ¬ Q (W.e0 x)) (hst : ∀ t x y, ¬ Q (W.step t x y)) :
    MarkovWalk Nc T B where
  e0 x := e ⟨W.e0 x, he0 x⟩
  step t x y := e ⟨W.step t x y, hst t x y⟩
  e0_inj _ _ h := W.e0_inj (congrArg Subtype.val (e.injective h))
  step_inj t _ _ h := W.step_inj t (congrArg Subtype.val (e.injective h))
  disj_zero t x y z h := W.disj_zero t x y z (congrArg Subtype.val (e.injective h))
  disj_step hne _ _ _ _ h := W.disj_step hne _ _ _ _ (congrArg Subtype.val (e.injective h))

private theorem liftWalk_prefixVars_eq {N Nc T B b : ℕ} {Q : Fin N → Prop}
    (e : {v : Fin N // ¬ Q v} ≃ Fin Nc) (W : MarkovWalk N T B)
    (he0 : ∀ x, ¬ Q (W.e0 x)) (hst : ∀ t x y, ¬ Q (W.step t x y))
    (hb : 1 ≤ b) (ω_NB : Fin Nc → Fin b) (ω : Fin N → Fin b)
    (hcompat : ∀ v (hv : ¬ Q v), ω v = ω_NB (e ⟨v, hv⟩)) :
    ∀ (t : ℕ) (ht : t ≤ T) (a : Fin t → Fin B),
      (∀ v ∈ (liftWalkToSubtype e W he0 hst).prefixVars t ht a, zeroKeep hb ω_NB v) ↔
        (∀ v ∈ W.prefixVars t ht a, zeroKeep hb ω v)
  | 0, _, _ => by simp [MarkovWalk.prefixVars]
  | 1, _, a => by
      simp only [MarkovWalk.prefixVars, liftWalkToSubtype, Finset.mem_singleton, forall_eq,
        zeroKeep]
      rw [hcompat _ (he0 _)]
  | t + 2, ht, a => by
      have ih := liftWalk_prefixVars_eq e W he0 hst hb ω_NB ω hcompat (t + 1) (by omega)
        (fun i => a i.castSucc)
      simp only [MarkovWalk.prefixVars, Finset.mem_insert, forall_eq_or_imp]
      rw [ih]
      simp only [liftWalkToSubtype, zeroKeep]
      rw [hcompat _ (hst _ _ _)]

private theorem liftWalk_survCount_eq {N Nc T B b : ℕ} {Q : Fin N → Prop}
    (e : {v : Fin N // ¬ Q v} ≃ Fin Nc) (W : MarkovWalk N T B)
    (he0 : ∀ x, ¬ Q (W.e0 x)) (hst : ∀ t x y, ¬ Q (W.step t x y))
    (hb : 1 ≤ b) (t : ℕ) (ht : t ≤ T) (ω_NB : Fin Nc → Fin b) (ω : Fin N → Fin b)
    (hcompat : ∀ v (hv : ¬ Q v), ω v = ω_NB (e ⟨v, hv⟩)) :
    (liftWalkToSubtype e W he0 hst).survCount hb t ht ω_NB = W.survCount hb t ht ω := by
  classical
  unfold MarkovWalk.survCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact liftWalk_prefixVars_eq e W he0 hst hb ω_NB ω hcompat t ht a

/-- Combine non-bridge and bridge variable assignments into a full assignment `Fin N → Fin b`. -/
private def combineOmega {N Nb Nc b : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (eB : {v : Fin N // P v} ≃ Fin Nb) (eC : {v : Fin N // ¬ P v} ≃ Fin Nc)
    (p : (Fin Nc → Fin b) × (Fin Nb → Fin b)) : Fin N → Fin b :=
  fun v => if h : P v then p.2 (eB ⟨v, h⟩) else p.1 (eC ⟨v, h⟩)

private def splitOmegaEquiv {N Nb Nc b : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (eB : {v : Fin N // P v} ≃ Fin Nb) (eC : {v : Fin N // ¬ P v} ≃ Fin Nc) :
    ((Fin Nc → Fin b) × (Fin Nb → Fin b)) ≃ (Fin N → Fin b) where
  toFun := combineOmega P eB eC
  invFun ω := (fun j => ω (eC.symm j).1, fun j => ω (eB.symm j).1)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext j
      have hj := (eC.symm j).2
      simp only [combineOmega, dite_eq_right (fun h => absurd h hj), Subtype.coe_eta,
        Equiv.apply_symm_apply]
    · ext j
      have hj := (eB.symm j).2
      simp only [combineOmega, dite_eq_left hj, Subtype.coe_eta, Equiv.apply_symm_apply]
  right_inv ω := by
    ext v
    by_cases h : P v <;> simp [combineOmega, h]

private theorem two_h1_le_card_nonBridge {r m n d : ℕ} (P : KSTParams r m n d) :
    2 * P.h1 ≤ Fintype.card {v : Fin (d * (n * n)) // ¬ isBridgeVar P v} := by
  classical
  have h1 : P.h1 + P.h1 = 2 * P.h1 := by ring
  let β0 : Fin P.k := ⟨0, P.hk1⟩
  let f : Fin P.h1 ⊕ Fin P.h1 → {v : Fin (d * (n * n)) // ¬ isBridgeVar P v} := fun s =>
    match s with
    | Sum.inl t => ⟨immVar (leftLayer P β0 t) ⟨0, P.hn_pos⟩ ⟨0, P.hn_pos⟩,
        fun ⟨β', _, _, h⟩ => leftLayer_ne_bridge P β0 β' t (immVar_inj.mp h).1⟩
    | Sum.inr t => ⟨immVar (rightLayer P β0 t) ⟨0, P.hn_pos⟩ ⟨0, P.hn_pos⟩,
        fun ⟨β', _, _, h⟩ => rightLayer_ne_bridge P β0 β' t (immVar_inj.mp h).1⟩
  have hinj : Function.Injective f := by
    rintro (t₁ | t₁) (t₂ | t₂) heq
    · have hl := (immVar_inj.mp (congrArg Subtype.val heq)).1
      exact congrArg Sum.inl (leftLayer_inj P hl).2
    · exfalso
      have hl : (leftLayer P β0 t₁).1 = (rightLayer P β0 t₂).1 :=
        congrArg Fin.val (immVar_inj.mp (congrArg Subtype.val heq)).1
      simp only [leftLayer, rightLayer] at hl
      have ht1 := t₁.isLt
      have ht2 : t₂.1 ≤ P.h := by have := t₂.isLt; rw [KSTParams.h]; omega
      have hLh : P.h1 = P.h + 1 := by rw [KSTParams.h]; omega
      omega
    · exfalso
      have hl : (rightLayer P β0 t₁).1 = (leftLayer P β0 t₂).1 :=
        congrArg Fin.val (immVar_inj.mp (congrArg Subtype.val heq)).1
      simp only [leftLayer, rightLayer] at hl
      have ht2 := t₂.isLt
      have ht1 : t₁.1 ≤ P.h := by have := t₁.isLt; rw [KSTParams.h]; omega
      have hLh : P.h1 = P.h + 1 := by rw [KSTParams.h]; omega
      omega
    · have hl := (immVar_inj.mp (congrArg Subtype.val heq)).1
      exact congrArg Sum.inr (rightLayer_inj P hl).2
  have hle := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_sum, Fintype.card_fin, two_mul] using hle

open Classical in
/-- **Bridge-pair second-moment Chebyshev bound** over `ω_B : Fin Nb → Fin b` for fixed
endpoints `uEnd : Fin P.n0p → Fin n` and `vStart : Fin P.n0p → Fin n` in block `β`. -/
private theorem bridge_surv_chebyshev {r m n d Nb : ℕ} (P : KSTParams r m n d)
    (eB : {v : Fin (d * (n * n)) // isBridgeVar P v} ≃ Fin Nb)
    (β : Fin P.k) (uEnd vStart : Fin P.n0p → Fin n)
    (hu_inj : Function.Injective uEnd) (hv_inj : Function.Injective vStart) :
    let var : Fin P.n0p × Fin P.n0p → Fin Nb := fun p =>
      eB ⟨immVar (bridgeLayer P β) (uEnd p.1) (vStart p.2), ⟨β, uEnd p.1, vStart p.2, rfl⟩⟩
    let S := fun ω_B : Fin Nb → Fin P.b =>
      ((Finset.univ : Finset (Fin P.n0p × Fin P.n0p)).filter fun p =>
        zeroKeep P.hb_pos ω_B (var p)).card
    P.n0p ^ 2 * (Finset.univ.filter fun ω_B : Fin Nb → Fin P.b => S ω_B < P.M_bridge).card ≤
      4 * P.b * P.b ^ Nb := by
  classical
  intro var S
  have hvar_inj : Function.Injective var := fun p₁ p₂ h =>
    have h1 := immVar_inj.mp (congrArg Subtype.val (eB.injective h))
    Prod.ext (hu_inj h1.2.1) (hv_inj h1.2.2)
  have hNb1 : 1 ≤ Nb :=
    Fin.pos (var (⟨0, by have := P.n0p_ge_4096; omega⟩, ⟨0, by have := P.n0p_ge_4096; omega⟩))
  have h1st_pair : ∀ p, (∑ ω_B : Fin Nb → Fin P.b,
      if zeroKeep P.hb_pos ω_B (var p) then (1 : ℕ) else 0) = P.b ^ (Nb - 1) := fun p => by
    have heq := card_zeroKeepSurvivors P.hb_pos ({var p} : Finset (Fin Nb))
    rw [Finset.card_singleton, zeroKeepSurvivors, Finset.card_filter, Fintype.card_fin] at heq
    rw [← heq]
    exact Finset.sum_congr rfl fun ω_B _ => by
      by_cases h0 : ω_B (var p) = ⟨0, P.hb_pos⟩ <;> simp [zeroKeep, h0]
  have h1st : ∑ ω_B : Fin Nb → Fin P.b, S ω_B = P.n0p ^ 2 * P.b ^ (Nb - 1) := by
    simp_rw [S, Finset.card_filter]; rw [Finset.sum_comm]
    simp_rw [h1st_pair, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, sq]
  have hNb2 : 2 ≤ Nb := by
    have := Fintype.card_le_of_injective var hvar_inj; have hn0p := P.n0p_ge_4096
    simp only [Fintype.card_prod, Fintype.card_fin] at this; nlinarith only [this, hn0p]
  have h2nd_pair : ∀ p₁ p₂ : Fin P.n0p × Fin P.n0p,
      (∑ ω_B : Fin Nb → Fin P.b,
        if zeroKeep P.hb_pos ω_B (var p₁) ∧ zeroKeep P.hb_pos ω_B (var p₂) then (1 : ℕ) else 0) =
      if p₁ = p₂ then P.b ^ (Nb - 1) else P.b ^ (Nb - 2) := fun p₁ p₂ => by
    by_cases hp : p₁ = p₂
    · subst hp; rw [ite_eq_left rfl]; simpa using h1st_pair p₁
    · rw [ite_eq_right hp]
      have heq := card_zeroKeepSurvivors P.hb_pos ({var p₁, var p₂} : Finset (Fin Nb))
      rw [Finset.card_pair (fun h => hp (hvar_inj h)), zeroKeepSurvivors, Finset.card_filter,
        Fintype.card_fin] at heq
      rw [← heq]
      refine Finset.sum_congr rfl fun ω_B _ => ?_
      by_cases h1 : zeroKeep P.hb_pos ω_B (var p₁) <;>
        by_cases h2 : zeroKeep P.hb_pos ω_B (var p₂) <;>
        simp only [zeroKeep] at h1 h2 ⊢ <;> simp [h1, h2]
  have h2nd : ∑ ω_B : Fin Nb → Fin P.b, (S ω_B) ^ 2 =
      P.n0p ^ 2 * P.b ^ (Nb - 1) + (P.n0p ^ 2 * (P.n0p ^ 2 - 1)) * P.b ^ (Nb - 2) := by
    have hsq : ∀ ω_B, (S ω_B) ^ 2 = ∑ p₁, ∑ p₂,
        if zeroKeep P.hb_pos ω_B (var p₁) ∧ zeroKeep P.hb_pos ω_B (var p₂) then 1 else 0 := fun ω_B => by
      dsimp only [S]; rw [sq, Finset.card_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
      by_cases h1 : zeroKeep P.hb_pos ω_B (var p₁) <;>
        by_cases h2 : zeroKeep P.hb_pos ω_B (var p₂) <;> simp [h1, h2]
    simp_rw [hsq]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin Nb → Fin P.b))), h2nd_pair]
    have hdiag : ∀ p₁ : Fin P.n0p × Fin P.n0p,
        (∑ p₂ : Fin P.n0p × Fin P.n0p, if p₁ = p₂ then P.b ^ (Nb - 1) else P.b ^ (Nb - 2)) =
        P.b ^ (Nb - 1) + (P.n0p ^ 2 - 1) * P.b ^ (Nb - 2) := fun p₁ => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₁), ite_eq_left rfl]; congr 1
      have hrest : ∑ p₂ ∈ Finset.univ.erase p₁,
          (if p₁ = p₂ then P.b ^ (Nb - 1) else P.b ^ (Nb - 2)) =
          ∑ _p₂ ∈ Finset.univ.erase p₁, P.b ^ (Nb - 2) :=
        Finset.sum_congr rfl fun p₂ hp₂ => ite_eq_right (Finset.ne_of_mem_erase hp₂).symm
      rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ p₁),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, sq]; ring
  have h1st' : P.b * ∑ ω_B : Fin Nb → Fin P.b, S ω_B = P.n0p ^ 2 * P.b ^ Nb := by
    rw [h1st, mul_comm P.b, mul_assoc, ← pow_succ, Nat.sub_add_cancel hNb1]
  have h2nd' : P.b ^ 2 * ∑ ω_B : Fin Nb → Fin P.b, (S ω_B) ^ 2 ≤
      P.n0p ^ 2 * P.b * P.b ^ Nb + (P.n0p ^ 2) ^ 2 * P.b ^ Nb := by
    rw [h2nd, mul_add]
    have h1 : P.b ^ 2 * (P.n0p ^ 2 * P.b ^ (Nb - 1)) = P.n0p ^ 2 * P.b * P.b ^ Nb := by
      calc P.b ^ 2 * (P.n0p ^ 2 * P.b ^ (Nb - 1)) = P.n0p ^ 2 * P.b * (P.b * P.b ^ (Nb - 1)) := by ring
        _ = P.n0p ^ 2 * P.b * P.b ^ Nb := by rw [mul_comm P.b, ← pow_succ, Nat.sub_add_cancel hNb1]
    have h2 : P.b ^ 2 * (P.n0p ^ 2 * (P.n0p ^ 2 - 1) * P.b ^ (Nb - 2)) ≤ (P.n0p ^ 2) ^ 2 * P.b ^ Nb := by
      calc P.b ^ 2 * (P.n0p ^ 2 * (P.n0p ^ 2 - 1) * P.b ^ (Nb - 2))
          = (P.n0p ^ 2 * (P.n0p ^ 2 - 1)) * (P.b ^ (Nb - 2) * P.b ^ 2) := by ring
        _ ≤ (P.n0p ^ 2) ^ 2 * P.b ^ Nb := by
          rw [← pow_add, Nat.sub_add_cancel hNb2, sq (P.n0p ^ 2)]
          exact Nat.mul_le_mul_right (P.b ^ Nb) (Nat.mul_le_mul_left (P.n0p ^ 2) (Nat.sub_le _ _))
    omega
  set BadB := Finset.univ.filter fun ω_B : Fin Nb → Fin P.b => S ω_B < P.M_bridge
  have hvarZ : ∑ ω_B : Fin Nb → Fin P.b, ((P.b : ℤ) * S ω_B - P.n0p ^ 2) ^ 2 ≤
      (P.n0p : ℤ) ^ 2 * P.b * P.b ^ Nb := by
    have hsumZ : ∑ ω_B : Fin Nb → Fin P.b, ((P.b : ℤ) * S ω_B - P.n0p ^ 2) ^ 2 =
        (P.b : ℤ) ^ 2 * ∑ ω_B : Fin Nb → Fin P.b, ((S ω_B : ℤ) ^ 2) -
          2 * (P.n0p : ℤ) ^ 2 * ((P.b : ℤ) * ∑ ω_B : Fin Nb → Fin P.b, (S ω_B : ℤ)) +
          (P.b : ℤ) ^ Nb * (P.n0p : ℤ) ^ 4 := by
      have hexp : ∀ ω_B : Fin Nb → Fin P.b, ((P.b : ℤ) * S ω_B - P.n0p ^ 2) ^ 2 =
          (P.b : ℤ) ^ 2 * (S ω_B : ℤ) ^ 2 -
            (2 * (P.n0p : ℤ) ^ 2 * P.b) * (S ω_B : ℤ) + (P.n0p : ℤ) ^ 4 := fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (Fin Nb → Fin P.b) : ℤ) = (P.b : ℤ) ^ Nb := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
      rw [hcard]; ring
    have h1Z : (P.b : ℤ) * ∑ ω_B : Fin Nb → Fin P.b, (S ω_B : ℤ) =
        (P.n0p : ℤ) ^ 2 * (P.b : ℤ) ^ Nb := by exact_mod_cast h1st'
    have h2Z : (P.b : ℤ) ^ 2 * ∑ ω_B : Fin Nb → Fin P.b, ((S ω_B : ℤ) ^ 2) ≤
        (P.n0p : ℤ) ^ 2 * P.b * P.b ^ Nb + (P.n0p : ℤ) ^ 4 * P.b ^ Nb := by
      have := (by exact_mod_cast h2nd' :
        (P.b : ℤ) ^ 2 * ∑ ω_B : Fin Nb → Fin P.b, ((S ω_B : ℤ) ^ 2) ≤
          (P.n0p : ℤ) ^ 2 * P.b * P.b ^ Nb + ((P.n0p : ℤ) ^ 2) ^ 2 * P.b ^ Nb)
      linarith [show ((P.n0p : ℤ) ^ 2) ^ 2 = (P.n0p : ℤ) ^ 4 by ring]
    rw [hsumZ, h1Z]; linarith
  have htermZ : ∀ ω_B ∈ BadB, (P.n0p : ℤ) ^ 4 ≤ 4 * ((P.b : ℤ) * S ω_B - P.n0p ^ 2) ^ 2 := fun ω_B hω => by
    have hlt : S ω_B < P.M_bridge := (Finset.mem_filter.mp hω).2
    have hleM : 2 * P.b * P.M_bridge ≤ P.n0p ^ 2 := by
      rw [KSTParams.M_bridge, mul_comm (2 * P.b)]; exact Nat.div_mul_le_self _ _
    have h2bMZ : 2 * (P.b : ℤ) * S ω_B ≤ (P.n0p : ℤ) ^ 2 := by
      exact_mod_cast (Nat.mul_le_mul_left (2 * P.b) hlt.le).trans hleM
    have hdiff : (P.n0p : ℤ) ^ 2 ≤ 2 * ((P.n0p : ℤ) ^ 2 - P.b * S ω_B) := by linarith
    have hnn : (0 : ℤ) ≤ (P.b : ℤ) * S ω_B := by positivity
    calc (P.n0p : ℤ) ^ 4 = ((P.n0p : ℤ) ^ 2) ^ 2 := by ring
      _ ≤ (2 * ((P.n0p : ℤ) ^ 2 - P.b * S ω_B)) ^ 2 := sq_le_sq' (by linarith) hdiff
      _ = 4 * ((P.b : ℤ) * S ω_B - P.n0p ^ 2) ^ 2 := by ring
  have hfinZ : (BadB.card : ℤ) * (P.n0p : ℤ) ^ 4 ≤ 4 * (P.n0p : ℤ) ^ 2 * P.b * P.b ^ Nb :=
    calc (BadB.card : ℤ) * (P.n0p : ℤ) ^ 4 = ∑ _ω ∈ BadB, (P.n0p : ℤ) ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ BadB, 4 * ((P.b : ℤ) * S ω - P.n0p ^ 2) ^ 2 := Finset.sum_le_sum htermZ
      _ ≤ ∑ ω : Fin Nb → Fin P.b, 4 * ((P.b : ℤ) * S ω - P.n0p ^ 2) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = 4 * ∑ ω : Fin Nb → Fin P.b, ((P.b : ℤ) * S ω - P.n0p ^ 2) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 4 * ((P.n0p : ℤ) ^ 2 * P.b * P.b ^ Nb) := mul_le_mul_of_nonneg_left hvarZ (by norm_num)
      _ = 4 * (P.n0p : ℤ) ^ 2 * P.b * P.b ^ Nb := by ring
  have hn2_pos : (0 : ℤ) < (P.n0p : ℤ) ^ 2 := by
    have : 1 ≤ P.n0p := by have := P.n0p_ge_4096; omega
    exact_mod_cast Nat.pow_pos this
  have hcancel : (BadB.card : ℤ) * (P.n0p : ℤ) ^ 2 * (P.n0p : ℤ) ^ 2 ≤
      (4 * (P.b : ℤ) * P.b ^ Nb) * (P.n0p : ℤ) ^ 2 := by
    linarith [show (P.n0p : ℤ) ^ 4 = (P.n0p : ℤ) ^ 2 * (P.n0p : ℤ) ^ 2 by ring]
  exact_mod_cast (by linarith [Int.le_of_mul_le_mul_right hcancel hn2_pos] :
    (P.n0p ^ 2 * BadB.card : ℤ) ≤ 4 * P.b * P.b ^ Nb)

private theorem side_surv_bad_card_le {r m n d Nc : ℕ} (P : KSTParams r m n d)
    (h2h1Nc : 2 * P.h1 ≤ Nc) (wfn : Fin P.n0 → MarkovWalk Nc P.h1 P.B) :
    8 * P.k * (Finset.univ.filter fun ω_C : Fin Nc → Fin P.b =>
      (Finset.univ.filter fun c => 1 ≤ (wfn c).survCount P.hb_pos P.h1 (le_refl _) ω_C).card < P.n0p).card ≤
      P.b ^ Nc := by
  classical
  let surv := fun ω_C : Fin Nc → Fin P.b =>
    Finset.univ.filter fun c => 1 ≤ (wfn c).survCount P.hb_pos P.h1 (le_refl _) ω_C
  set BadS := Finset.univ.filter fun ω_C : Fin Nc → Fin P.b => (surv ω_C).card < P.n0p
  have hn0_pos : 0 < P.n0 := by have := P.hn0p_mul_two_le_n0; have := P.n0p_ge_4096; omega
  have hdead_ge : ∀ ω_C ∈ BadS, P.n0 ≤ 2 * (Finset.univ.filter fun c : Fin P.n0 =>
      (wfn c).survCount P.hb_pos P.h1 (le_refl _) ω_C = 0).card := fun ω_C hω => by
    have hlt : (surv ω_C).card < P.n0p := (Finset.mem_filter.mp hω).2
    set D := Finset.univ.filter fun c : Fin P.n0 =>
      (wfn c).survCount P.hb_pos P.h1 (le_refl _) ω_C = 0
    have hdisj : Disjoint (surv ω_C) D := by rw [Finset.disjoint_filter]; intro c _ h1 h2; omega
    have hu : surv ω_C ∪ D = Finset.univ := by
      ext c; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases Nat.eq_zero_or_pos ((wfn c).survCount P.hb_pos P.h1 (le_refl _) ω_C) with hc | hc
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have hunion : (surv ω_C).card + D.card = P.n0 := by
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
    have hn0ge := P.hn0p_mul_two_le_n0
    have hn0le : P.n0 ≤ 2 * P.n0p + 1 := by rw [KSTParams.n0p]; omega
    omega
  have hsum_dead : 16 * P.k * ∑ ω_C : Fin Nc → Fin P.b,
      (Finset.univ.filter fun c : Fin P.n0 =>
        (wfn c).survCount P.hb_pos P.h1 (le_refl _) ω_C = 0).card ≤ P.n0 * P.b ^ Nc := by
    have hswap : (∑ ω_C : Fin Nc → Fin P.b, (Finset.univ.filter fun c : Fin P.n0 =>
        (wfn c).survCount P.hb_pos P.h1 (le_refl _) ω_C = 0).card) =
        ∑ c : Fin P.n0, (Finset.univ.filter fun ω_C : Fin Nc → Fin P.b =>
          (wfn c).survCount P.hb_pos P.h1 (le_refl _) ω_C = 0).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ c : Fin P.n0, 16 * P.k * (Finset.univ.filter fun ω_C : Fin Nc → Fin P.b =>
          (wfn c).survCount P.hb_pos P.h1 (le_refl _) ω_C = 0).card
        ≤ ∑ _c : Fin P.n0, P.b ^ Nc := Finset.sum_le_sum fun c _ =>
          (wfn c).card_dead_mul_le P.hb_pos P.hk1 P.hh1_pos (le_refl _) h2h1Nc P.hB_eq P.hb_h1_le
      _ = P.n0 * P.b ^ Nc := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmul : (8 * P.k * BadS.card) * P.n0 ≤ P.b ^ Nc * P.n0 :=
    calc (8 * P.k * BadS.card) * P.n0 = 8 * P.k * ∑ _ω_C ∈ BadS, P.n0 := by
          rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ 8 * P.k * ∑ ω_C ∈ BadS, 2 * (Finset.univ.filter fun c : Fin P.n0 =>
            (wfn c).survCount P.hb_pos P.h1 (le_refl _) ω_C = 0).card :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum hdead_ge)
      _ = 16 * P.k * ∑ ω_C ∈ BadS, (Finset.univ.filter fun c : Fin P.n0 =>
            (wfn c).survCount P.hb_pos P.h1 (le_refl _) ω_C = 0).card := by rw [← Finset.mul_sum]; ring
      _ ≤ 16 * P.k * ∑ ω_C : Fin Nc → Fin P.b, (Finset.univ.filter fun c : Fin P.n0 =>
            (wfn c).survCount P.hb_pos P.h1 (le_refl _) ω_C = 0).card :=
          Nat.mul_le_mul_left _ (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      _ ≤ P.n0 * P.b ^ Nc := hsum_dead
      _ = P.b ^ Nc * P.n0 := by ring
  exact Nat.le_of_mul_le_mul_right hmul hn0_pos

private theorem kst_eight_k_b_le_n0p_sq {r m n d : ℕ} (P : KSTParams r m n d) :
    8 * P.k * P.b ≤ P.n0p ^ 2 := by
  have hb := P.b_pow_three_le_n0p; have hb_pos := P.hb_pos
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r P.hr
  have hk_le_b : 8 * P.k ≤ P.b :=
    (Nat.mul_le_mul_right P.k (by nlinarith only [hr2] : 8 ≤ 1024 * r ^ 2)).trans P.hr2k_le_b
  have hb2_le : P.b ^ 2 ≤ P.b ^ 6 := by
    calc P.b ^ 2 = P.b ^ 2 * 1 := by ring
      _ ≤ P.b ^ 2 * P.b ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow 4 _ hb_pos)
      _ = P.b ^ 6 := by ring
  have hb6_le : P.b ^ 6 ≤ P.n0p ^ 2 := by
    calc P.b ^ 6 = (P.b ^ 3) ^ 2 := by ring
      _ ≤ P.n0p ^ 2 := Nat.pow_le_pow_left hb 2
  exact (Nat.mul_le_mul_right P.b hk_le_b).trans (by rw [← sq]; exact hb2_le.trans hb6_le)

private theorem kst_exists_good_C {r m n d Nc Nb : ℕ} (P : KSTParams r m n d)
    (eC : {v : Fin (d * (n * n)) // ¬ isBridgeVar P v} ≃ Fin Nc)
    (eB : {v : Fin (d * (n * n)) // isBridgeVar P v} ≃ Fin Nb)
    (BadSet : Finset (Fin (d * (n * n)) → Fin P.b))
    (hN : Nc + Nb = d * (n * n)) (h2h1 : 2 * P.h1 ≤ Nc)
    (hBad : 4 * BadSet.card < P.b ^ (d * (n * n))) :
    let eAll := splitOmegaEquiv (b := P.b) (isBridgeVar P) eB eC
    let lw := fun β c => liftWalkToSubtype eC (leftClusterWalk P β c)
      (leftClusterWalk_nonBridge P β c).1 (leftClusterWalk_nonBridge P β c).2
    let rwWalk := fun β c => liftWalkToSubtype eC (rightClusterWalk P β c)
      (rightClusterWalk_nonBridge P β c).1 (rightClusterWalk_nonBridge P β c).2
    ∃ ω_C : Fin Nc → Fin P.b,
      2 * (Finset.univ.filter fun ω_B : Fin Nb → Fin P.b => eAll (ω_C, ω_B) ∈ BadSet).card < P.b ^ Nb ∧
      (∀ β : Fin P.k,
        P.n0p ≤ (Finset.univ.filter fun c => 1 ≤ (lw β c).survCount P.hb_pos P.h1 (le_refl _) ω_C).card ∧
        P.n0p ≤ (Finset.univ.filter fun c => 1 ≤ (rwWalk β c).survCount P.hb_pos P.h1 (le_refl _) ω_C).card) := by
  classical
  intro eAll lw rwWalk
  let badSlice : (Fin Nc → Fin P.b) → ℕ := fun ω_C =>
    (Finset.univ.filter fun ω_B : Fin Nb → Fin P.b => eAll (ω_C, ω_B) ∈ BadSet).card
  have hBN : P.b ^ (d * (n * n)) = P.b ^ Nc * P.b ^ Nb := by rw [← pow_add, hN]
  have hsum_badSlice : ∑ ω_C : Fin Nc → Fin P.b, badSlice ω_C = BadSet.card := by
    have hcard : BadSet.card =
        (Finset.univ.filter fun p : (Fin Nc → Fin P.b) × (Fin Nb → Fin P.b) => eAll p ∈ BadSet).card := by
      rw [← Fintype.card_coe BadSet, ← Fintype.card_coe (Finset.univ.filter _)]
      refine Fintype.card_congr
        ⟨fun x => ⟨eAll.symm x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x.2]⟩⟩,
         fun y => ⟨eAll y.1, (Finset.mem_filter.mp y.2).2⟩,
         fun x => Subtype.ext (by simp), fun y => Subtype.ext (by simp)⟩
    rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ω_C _ => by dsimp only [badSlice]; rw [Finset.card_filter]
  let FailC_bad : Finset (Fin Nc → Fin P.b) :=
    Finset.univ.filter fun ω_C => P.b ^ Nb ≤ 2 * badSlice ω_C
  have hFailC_bad : 2 * FailC_bad.card < P.b ^ Nc := by
    have hmul : FailC_bad.card * P.b ^ Nb ≤ 2 * BadSet.card :=
      calc FailC_bad.card * P.b ^ Nb = ∑ _ω_C ∈ FailC_bad, P.b ^ Nb := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ ω_C ∈ FailC_bad, 2 * badSlice ω_C := Finset.sum_le_sum fun ω_C h => (Finset.mem_filter.mp h).2
        _ ≤ ∑ ω_C : Fin Nc → Fin P.b, 2 * badSlice ω_C :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = 2 * BadSet.card := by rw [← Finset.mul_sum, hsum_badSlice]
    have h1 : (2 * FailC_bad.card) * P.b ^ Nb < P.b ^ Nc * P.b ^ Nb :=
      calc (2 * FailC_bad.card) * P.b ^ Nb = 2 * (FailC_bad.card * P.b ^ Nb) := by ring
        _ ≤ 2 * (2 * BadSet.card) := Nat.mul_le_mul_left 2 hmul
        _ = 4 * BadSet.card := by ring
        _ < P.b ^ (d * (n * n)) := hBad
        _ = P.b ^ Nc * P.b ^ Nb := hBN
    exact Nat.lt_of_mul_lt_mul_right h1
  let surv : (Fin P.k → Fin P.n0 → MarkovWalk Nc P.h1 P.B) →
      Fin P.k → (Fin Nc → Fin P.b) → Finset (Fin P.n0) := fun wfn β ω_C =>
    Finset.univ.filter fun c => 1 ≤ (wfn β c).survCount P.hb_pos P.h1 (le_refl _) ω_C
  let FailC_clust : Finset (Fin Nc → Fin P.b) :=
    Finset.univ.filter fun ω_C => ∃ β : Fin P.k, (surv lw β ω_C).card < P.n0p ∨ (surv rwWalk β ω_C).card < P.n0p
  have hFailC_clust : 4 * FailC_clust.card ≤ P.b ^ Nc := by
    let badFin : (Fin P.k → Fin P.n0 → MarkovWalk Nc P.h1 P.B) → Finset (Fin Nc → Fin P.b) := fun wfn =>
      (Finset.univ : Finset (Fin P.k)).biUnion fun β =>
        Finset.univ.filter fun ω_C : Fin Nc → Fin P.b => (surv wfn β ω_C).card < P.n0p
    have hsub : FailC_clust ⊆ badFin lw ∪ badFin rwWalk := fun ω_C h => by
      obtain ⟨β, hL | hR⟩ := (Finset.mem_filter.mp h).2
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩⟩)
    have hU_bound : ∀ wfn, 8 * P.k * (badFin wfn).card ≤ P.k * P.b ^ Nc := fun wfn =>
      calc 8 * P.k * (badFin wfn).card ≤ 8 * P.k * ∑ β : Fin P.k, (Finset.univ.filter
              fun ω_C : Fin Nc → Fin P.b => (surv wfn β ω_C).card < P.n0p).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ β : Fin P.k, 8 * P.k * (Finset.univ.filter
              fun ω_C : Fin Nc → Fin P.b => (surv wfn β ω_C).card < P.n0p).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _β : Fin P.k, P.b ^ Nc := Finset.sum_le_sum fun β _ => side_surv_bad_card_le P h2h1 (wfn β)
        _ = P.k * P.b ^ Nc := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hk_pos : 0 < P.k := P.hk1
    have htot : (4 * FailC_clust.card) * (2 * P.k) ≤ P.b ^ Nc * (2 * P.k) :=
      calc (4 * FailC_clust.card) * (2 * P.k) = 8 * P.k * FailC_clust.card := by ring
        _ ≤ 8 * P.k * (badFin lw ∪ badFin rwWalk).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
        _ ≤ 8 * P.k * ((badFin lw).card + (badFin rwWalk).card) := Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
        _ = 8 * P.k * (badFin lw).card + 8 * P.k * (badFin rwWalk).card := by ring
        _ ≤ P.k * P.b ^ Nc + P.k * P.b ^ Nc := Nat.add_le_add (hU_bound lw) (hU_bound rwWalk)
        _ = P.b ^ Nc * (2 * P.k) := by ring
    exact Nat.le_of_mul_le_mul_right htot (by omega)
  have hC_exists : ∃ ω_C : Fin Nc → Fin P.b, ω_C ∉ FailC_bad ∧ ω_C ∉ FailC_clust := by
    by_contra hnone; push Not at hnone
    have hcard := Finset.card_le_card (fun ω_C _ =>
      Finset.mem_union.mpr (by by_cases h : ω_C ∈ FailC_bad; exact Or.inl h; exact Or.inr (hnone ω_C h)) :
      (Finset.univ : Finset (Fin Nc → Fin P.b)) ⊆ FailC_bad ∪ FailC_clust)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
    have hu := hcard.trans (Finset.card_union_le _ _)
    have hlt4 : 4 * (FailC_bad.card + FailC_clust.card) < 4 * P.b ^ Nc := by linarith only [hFailC_bad, hFailC_clust]
    linarith only [hu, hlt4]
  obtain ⟨ω_C, hC_bad, hC_clust⟩ := hC_exists
  simp only [FailC_bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hC_bad
  simp only [FailC_clust, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_or, not_lt] at hC_clust
  exact ⟨ω_C, hC_bad, hC_clust⟩

open Classical in
private theorem kst_exists_good_B {r m n d Nc Nb : ℕ} (P : KSTParams r m n d)
    (eC : {v : Fin (d * (n * n)) // ¬ isBridgeVar P v} ≃ Fin Nc)
    (eB : {v : Fin (d * (n * n)) // isBridgeVar P v} ≃ Fin Nb)
    (BadSet : Finset (Fin (d * (n * n)) → Fin P.b))
    (ω_C : Fin Nc → Fin P.b)
    (hC_bad : 2 * (Finset.univ.filter fun ω_B : Fin Nb → Fin P.b =>
      splitOmegaEquiv (b := P.b) (isBridgeVar P) eB eC (ω_C, ω_B) ∈ BadSet).card < P.b ^ Nb)
    (uEnd vStart : Fin P.k → Fin P.n0p → Fin n)
    (huEnd_inj : ∀ β, Function.Injective (uEnd β)) (hvStart_inj : ∀ β, Function.Injective (vStart β)) :
    ∃ ω_B : Fin Nb → Fin P.b,
      splitOmegaEquiv (b := P.b) (isBridgeVar P) eB eC (ω_C, ω_B) ∉ BadSet ∧
      ∀ β : Fin P.k, P.M_bridge ≤ ((Finset.univ : Finset (Fin P.n0p × Fin P.n0p)).filter
        fun p : Fin P.n0p × Fin P.n0p => zeroKeep P.hb_pos ω_B
          (eB ⟨immVar (bridgeLayer P β) (uEnd β p.1) (vStart β p.2), ⟨β, uEnd β p.1, vStart β p.2, rfl⟩⟩)).card := by
  classical
  let eAll := splitOmegaEquiv (b := P.b) (isBridgeVar P) eB eC
  let brS : Fin P.k → (Fin Nb → Fin P.b) → ℕ := fun β ω_B =>
    ((Finset.univ : Finset (Fin P.n0p × Fin P.n0p)).filter fun p : Fin P.n0p × Fin P.n0p =>
      zeroKeep P.hb_pos ω_B (eB ⟨immVar (bridgeLayer P β) (uEnd β p.1) (vStart β p.2),
        ⟨β, uEnd β p.1, vStart β p.2, rfl⟩⟩)).card
  let FailB_br : Finset (Fin Nb → Fin P.b) := Finset.univ.filter fun ω_B => ∃ β : Fin P.k, brS β ω_B < P.M_bridge
  have hFailB_br : 2 * FailB_br.card ≤ P.b ^ Nb := by
    have hsub : FailB_br ⊆ (Finset.univ : Finset (Fin P.k)).biUnion fun β =>
        Finset.univ.filter fun ω_B : Fin Nb → Fin P.b => brS β ω_B < P.M_bridge := fun ω_B h => by
      obtain ⟨β, hβ⟩ := (Finset.mem_filter.mp h).2
      exact Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩
    have hsum_br : P.n0p ^ 2 * FailB_br.card ≤ 4 * P.k * P.b * P.b ^ Nb :=
      calc P.n0p ^ 2 * FailB_br.card ≤ P.n0p ^ 2 * ((Finset.univ : Finset (Fin P.k)).biUnion fun β =>
            Finset.univ.filter fun ω_B : Fin Nb → Fin P.b => brS β ω_B < P.M_bridge).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
        _ ≤ P.n0p ^ 2 * ∑ β : Fin P.k, (Finset.univ.filter fun ω_B : Fin Nb → Fin P.b =>
              brS β ω_B < P.M_bridge).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ β : Fin P.k, P.n0p ^ 2 * (Finset.univ.filter fun ω_B : Fin Nb → Fin P.b =>
              brS β ω_B < P.M_bridge).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _β : Fin P.k, 4 * P.b * P.b ^ Nb := Finset.sum_le_sum fun β _ =>
            bridge_surv_chebyshev P eB β (uEnd β) (vStart β) (huEnd_inj β) (hvStart_inj β)
        _ = 4 * P.k * P.b * P.b ^ Nb := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hn0p2_pos : 0 < P.n0p ^ 2 := Nat.pow_pos (by have := P.n0p_ge_4096; omega)
    have hmul : (2 * FailB_br.card) * P.n0p ^ 2 ≤ P.b ^ Nb * P.n0p ^ 2 :=
      calc (2 * FailB_br.card) * P.n0p ^ 2 = 2 * (P.n0p ^ 2 * FailB_br.card) := by ring
        _ ≤ 2 * (4 * P.k * P.b * P.b ^ Nb) := Nat.mul_le_mul_left 2 hsum_br
        _ = (8 * P.k * P.b) * P.b ^ Nb := by ring
        _ ≤ P.n0p ^ 2 * P.b ^ Nb := Nat.mul_le_mul_right _ (kst_eight_k_b_le_n0p_sq P)
        _ = P.b ^ Nb * P.n0p ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul hn0p2_pos
  let BadB_bad : Finset (Fin Nb → Fin P.b) := Finset.univ.filter fun ω_B => eAll (ω_C, ω_B) ∈ BadSet
  have hB_exists : ∃ ω_B : Fin Nb → Fin P.b, ω_B ∉ BadB_bad ∧ ω_B ∉ FailB_br := by
    by_contra hnone; push Not at hnone
    have hcard := Finset.card_le_card (fun ω_B _ =>
      Finset.mem_union.mpr (by by_cases h : ω_B ∈ BadB_bad; exact Or.inl h; exact Or.inr (hnone ω_B h)) :
      (Finset.univ : Finset (Fin Nb → Fin P.b)) ⊆ BadB_bad ∪ FailB_br)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
    have hu := hcard.trans (Finset.card_union_le _ _)
    have hlt2 : 2 * (BadB_bad.card + FailB_br.card) < 2 * P.b ^ Nb := by linarith only [hC_bad, hFailB_br]
    linarith only [hu, hlt2]
  obtain ⟨ω_B, hB_bad, hB_br⟩ := hB_exists
  refine ⟨ω_B, fun hm => hB_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩), fun β => ?_⟩
  by_contra hlt; push Not at hlt
  exact hB_br (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨β, hlt⟩⟩)

/-- **Full probabilistic existence theorem (`KST '16/'18`):** given `bad` monomials of support
`≥ τ + 1` with `4 · #bad < b^{τ + 1}`, there exists `ω : Fin (d n²) → Fin b` simultaneously:
1. killing every monomial in `bad` (`∃ v ∈ μ.supp, ω v ≠ 0`),
2. giving `n₀'` injective surviving left clusters `goodL β` with all-zero walks `walkL β`,
3. giving `n₀'` injective surviving right clusters `goodR β` with all-zero walks `walkR β`, and
4. leaving at least `P.M_bridge` surviving bridge pairs `(u, v) ∈ Fin n₀' × Fin n₀'` per block. -/
theorem exists_good_kst_zeroKeep {r m n d : ℕ} (P : KSTParams r m n d)
    (bad : Finset (Fin (d * (n * n)) →₀ ℕ))
    (hbad_supp : ∀ μ ∈ bad, P.tau + 1 ≤ μ.support.card)
    (hbad_card : 4 * bad.card < P.b ^ (P.tau + 1)) :
    ∃ (ω : Fin (d * (n * n)) → Fin P.b)
      (goodL goodR : Fin P.k → Fin P.n0p ↪ Fin P.n0)
      (walkL walkR : Fin P.k → Fin P.n0p → (Fin P.h1 → Fin P.B))
      (bridgePairs : Fin P.k → Finset (Fin P.n0p × Fin P.n0p)),
      (∀ μ ∈ bad, ∃ v ∈ μ.support, ¬ zeroKeep P.hb_pos ω v) ∧
      (∀ β u v, v ∈ (leftClusterWalk P β (goodL β u)).prefixVars P.h1 (le_refl _) (walkL β u) →
        zeroKeep P.hb_pos ω v) ∧
      (∀ β u v, v ∈ (rightClusterWalk P β (goodR β u)).prefixVars P.h1 (le_refl _) (walkR β u) →
        zeroKeep P.hb_pos ω v) ∧
      (∀ β, (bridgePairs β).card = P.M_bridge) ∧
      (∀ β p, p ∈ bridgePairs β →
        zeroKeep P.hb_pos ω (immVar (bridgeLayer P β)
          (clustV P (goodL β p.1) (walkL β p.1 ⟨P.h, by have := P.hh1_pos; rw [KSTParams.h]; omega⟩))
          (clustV P (goodR β p.2) (walkR β p.2 ⟨P.h, by have := P.hh1_pos; rw [KSTParams.h]; omega⟩)))) := by
  classical
  let N := d * (n * n)
  let Nc := Fintype.card {v : Fin N // ¬ isBridgeVar P v}
  let Nb := Fintype.card {v : Fin N // isBridgeVar P v}
  let eC : {v : Fin N // ¬ isBridgeVar P v} ≃ Fin Nc := Fintype.equivFin _
  let eB : {v : Fin N // isBridgeVar P v} ≃ Fin Nb := Fintype.equivFin _
  let eAll := splitOmegaEquiv (b := P.b) (isBridgeVar P) eB eC
  have hN_add : Nc + Nb = N := by
    have hsum : Fintype.card ({v : Fin N // isBridgeVar P v} ⊕ {v : Fin N // ¬ isBridgeVar P v}) =
        Nb + Nc := Fintype.card_sum
    have hbi := Fintype.card_congr (Equiv.sumCompl (isBridgeVar P))
    rw [Fintype.card_fin] at hbi
    exact (add_comm Nb Nc).symm.trans (hsum.symm.trans hbi)
  have hτ_le_N : P.tau + 1 ≤ N := by
    have hd := P.hkL_le_d; have hk := P.hk_eq_8tau
    have hL : 1 ≤ P.L := by rw [P.hL_eq]; omega
    have hn1 : 1 ≤ n * n := by have := P.hn_pos; nlinarith
    calc P.tau + 1 ≤ P.k := by have := P.htau1; rw [hk]; omega
      _ ≤ P.k * P.L := Nat.le_mul_of_pos_right _ hL
      _ ≤ d := hd
      _ ≤ N := Nat.le_mul_of_pos_right d hn1
  let BadSet : Finset (Fin N → Fin P.b) :=
    Finset.univ.filter fun ω => ¬ ∀ μ ∈ bad, ∃ v ∈ μ.support, ¬ zeroKeep P.hb_pos ω v
  have hBadSet : 4 * BadSet.card < P.b ^ N := by
    have hsub : BadSet ⊆ bad.biUnion fun μ => zeroKeepSurvivors P.b P.hb_pos μ.support := fun ω hω => by
      simp only [BadSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_exists] at hω
      obtain ⟨μ, hμ, hkill⟩ := hω
      refine Finset.mem_biUnion.mpr ⟨μ, hμ, ?_⟩
      simp only [zeroKeepSurvivors, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v hv; by_contra hnk; exact hkill v ⟨hv, by simpa [zeroKeep] using hnk⟩
    have hterm : ∀ μ ∈ bad, (zeroKeepSurvivors P.b P.hb_pos μ.support).card ≤ P.b ^ (N - (P.tau + 1)) :=
      fun μ hμ => by
        rw [card_zeroKeepSurvivors P.hb_pos, Fintype.card_fin]
        exact Nat.pow_le_pow_right P.hb_pos (Nat.sub_le_sub_left (hbad_supp μ hμ) N)
    calc 4 * BadSet.card ≤ 4 * (bad.biUnion fun μ => zeroKeepSurvivors P.b P.hb_pos μ.support).card :=
          Nat.mul_le_mul_left 4 (Finset.card_le_card hsub)
      _ ≤ 4 * ∑ μ ∈ bad, (zeroKeepSurvivors P.b P.hb_pos μ.support).card := Nat.mul_le_mul_left 4 Finset.card_biUnion_le
      _ ≤ 4 * (bad.card * P.b ^ (N - (P.tau + 1))) := Nat.mul_le_mul_left 4
          ((Finset.sum_le_sum hterm).trans (by rw [Finset.sum_const, smul_eq_mul]))
      _ = (4 * bad.card) * P.b ^ (N - (P.tau + 1)) := by ring
      _ < P.b ^ (P.tau + 1) * P.b ^ (N - (P.tau + 1)) := Nat.mul_lt_mul_of_pos_right hbad_card (Nat.pow_pos P.hb_pos)
      _ = P.b ^ N := by rw [← pow_add, Nat.add_sub_cancel' hτ_le_N]
  obtain ⟨ω_C, hC_bad, hC_clust⟩ := kst_exists_good_C P eC eB BadSet hN_add (two_h1_le_card_nonBridge P) hBadSet
  let lw := fun β c => liftWalkToSubtype eC (leftClusterWalk P β c)
    (leftClusterWalk_nonBridge P β c).1 (leftClusterWalk_nonBridge P β c).2
  let rwWalk := fun β c => liftWalkToSubtype eC (rightClusterWalk P β c)
    (rightClusterWalk_nonBridge P β c).1 (rightClusterWalk_nonBridge P β c).2
  have hexL : ∀ β : Fin P.k, ∃ f : Fin P.n0p ↪ Fin P.n0,
      ∀ u, 1 ≤ (lw β (f u)).survCount P.hb_pos P.h1 (le_refl _) ω_C := fun β => by
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hC_clust β).1
    exact ⟨(S.orderEmbOfFin hScard).toEmbedding, fun u =>
      (Finset.mem_filter.mp (hSsub (Finset.orderEmbOfFin_mem S hScard u))).2⟩
  have hexR : ∀ β : Fin P.k, ∃ f : Fin P.n0p ↪ Fin P.n0,
      ∀ u, 1 ≤ (rwWalk β (f u)).survCount P.hb_pos P.h1 (le_refl _) ω_C := fun β => by
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hC_clust β).2
    exact ⟨(S.orderEmbOfFin hScard).toEmbedding, fun u =>
      (Finset.mem_filter.mp (hSsub (Finset.orderEmbOfFin_mem S hScard u))).2⟩
  choose goodL hgoodL using hexL
  choose goodR hgoodR using hexR
  have hwalkL_ex : ∀ (β : Fin P.k) (u : Fin P.n0p), ∃ a : Fin P.h1 → Fin P.B,
      ∀ v ∈ (lw β (goodL β u)).prefixVars P.h1 (le_refl _) a, zeroKeep P.hb_pos ω_C v := fun β u => by
    have hpos : 0 < (lw β (goodL β u)).survCount P.hb_pos P.h1 (le_refl _) ω_C := by have := hgoodL β u; omega
    rw [MarkovWalk.survCount, Finset.card_pos] at hpos; obtain ⟨a, ha⟩ := hpos; exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  have hwalkR_ex : ∀ (β : Fin P.k) (u : Fin P.n0p), ∃ a : Fin P.h1 → Fin P.B,
      ∀ v ∈ (rwWalk β (goodR β u)).prefixVars P.h1 (le_refl _) a, zeroKeep P.hb_pos ω_C v := fun β u => by
    have hpos : 0 < (rwWalk β (goodR β u)).survCount P.hb_pos P.h1 (le_refl _) ω_C := by have := hgoodR β u; omega
    rw [MarkovWalk.survCount, Finset.card_pos] at hpos; obtain ⟨a, ha⟩ := hpos; exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  choose walkL hwalkL using hwalkL_ex
  choose walkR hwalkR using hwalkR_ex
  let uEnd : Fin P.k → Fin P.n0p → Fin n := fun β u =>
    clustV P (goodL β u) (walkL β u ⟨P.h, by have := P.hh1_pos; rw [KSTParams.h]; omega⟩)
  let vStart : Fin P.k → Fin P.n0p → Fin n := fun β v =>
    clustV P (goodR β v) (walkR β v ⟨P.h, by have := P.hh1_pos; rw [KSTParams.h]; omega⟩)
  obtain ⟨ω_B, hB_bad, hbr_ge⟩ := kst_exists_good_B P eC eB BadSet ω_C hC_bad uEnd vStart
    (fun β _ _ h => (goodL β).injective (clustV_inj P h).1)
    (fun β _ _ h => (goodR β).injective (clustV_inj P h).1)
  let ω := eAll (ω_C, ω_B)
  have hkill : ∀ μ ∈ bad, ∃ v ∈ μ.support, ¬ zeroKeep P.hb_pos ω v := by
    by_contra hnot; exact hB_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  have hex_br : ∀ β : Fin P.k, ∃ S : Finset (Fin P.n0p × Fin P.n0p),
      S.card = P.M_bridge ∧ ∀ p ∈ S, zeroKeep P.hb_pos ω
        (immVar (bridgeLayer P β) (uEnd β p.1) (vStart β p.2)) := fun β => by
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hbr_ge β)
    refine ⟨S, hScard, fun p hp => ?_⟩
    have hz := (Finset.mem_filter.mp (hSsub hp)).2
    have hbr : isBridgeVar P (immVar (bridgeLayer P β) (uEnd β p.1) (vStart β p.2)) :=
      ⟨β, uEnd β p.1, vStart β p.2, rfl⟩
    have hval : ω (immVar (bridgeLayer P β) (uEnd β p.1) (vStart β p.2)) =
        ω_B (eB ⟨immVar (bridgeLayer P β) (uEnd β p.1) (vStart β p.2), hbr⟩) := by
      change combineOmega (isBridgeVar P) eB eC (ω_C, ω_B) _ = _
      dsimp only [combineOmega]; rw [dite_eq_left hbr]
    change ω (immVar (bridgeLayer P β) (uEnd β p.1) (vStart β p.2)) = ⟨0, P.hb_pos⟩
    rw [hval]; exact hz
  choose bridgePairs hbr_card hbr_keep using hex_br
  have hcomp : ∀ v (hv : ¬ isBridgeVar P v), ω v = ω_C (eC ⟨v, hv⟩) := fun v hv => by
    change combineOmega (isBridgeVar P) eB eC (ω_C, ω_B) v = _
    dsimp only [combineOmega]; rw [dite_eq_right hv]
  refine ⟨ω, goodL, goodR, walkL, walkR, bridgePairs, hkill, ?_, ?_, hbr_card, hbr_keep⟩
  · intro β u
    exact (liftWalk_prefixVars_eq eC (leftClusterWalk P β (goodL β u))
      (leftClusterWalk_nonBridge P β (goodL β u)).1
      (leftClusterWalk_nonBridge P β (goodL β u)).2 P.hb_pos ω_C ω hcomp P.h1 (le_refl _)
      (walkL β u)).mp (hwalkL β u)
  · intro β u
    exact (liftWalk_prefixVars_eq eC (rightClusterWalk P β (goodR β u))
      (rightClusterWalk_nonBridge P β (goodR β u)).1
      (rightClusterWalk_nonBridge P β (goodR β u)).2 P.hb_pos ω_C ω hcomp P.h1 (le_refl _)
      (walkR β u)).mp (hwalkR β u)

end ClusterSecondMoment

/-! ## Section 4: Surviving-Bridge Block Polynomial `gPolyKST` and `SSP` Lower Bound -/

section KSTBlockPoly

variable {r m n d : ℕ}

/-- Total number of `Y`-variables (`k · M_bridge`). -/
def KSTParams.nY (P : KSTParams r m n d) : ℕ := P.k * P.M_bridge
/-- Total surviving active variables (`nY + nZ`). -/
def KSTParams.nTot (P : KSTParams r m n d) : ℕ := P.nY + P.nZ

/-- Total surviving variable count is positive: `0 < P.nTot`. -/
theorem KSTParams.hnTot_pos (P : KSTParams r m n d) : 0 < P.nTot := by
  have := P.hnZ_pos; unfold nTot; omega

/-- Active index type `(k × M_bridge) ⊕ (k × n₀' × h₁) ⊕ (k × n₀' × h₁)`. -/
abbrev KSTActiveIdx (P : KSTParams r m n d) : Type :=
  (Fin P.k × Fin P.M_bridge) ⊕
    ((Fin P.k × Fin P.n0p × Fin P.h1) ⊕ (Fin P.k × Fin P.n0p × Fin P.h1))

private def activeEquivZSide (P : KSTParams r m n d) :
    (Fin P.k × Fin P.n0p × Fin P.h1) ≃ Fin (P.k * P.h1 * P.n0p) :=
  ((Equiv.refl (Fin P.k)).prodCongr (Equiv.prodComm (Fin P.n0p) (Fin P.h1))).trans
    ((Equiv.prodAssoc (Fin P.k) (Fin P.h1) (Fin P.n0p)).symm.trans
      ((finProdFinEquiv.prodCongr (Equiv.refl (Fin P.n0p))).trans finProdFinEquiv))

private def finEquivCast {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

/-- Equivalence between `KSTActiveIdx P` and `Fin P.nTot`. -/
def activeEquiv (P : KSTParams r m n d) : KSTActiveIdx P ≃ Fin P.nTot :=
  let eY : (Fin P.k × Fin P.M_bridge) ≃ Fin (P.k * P.M_bridge) := finProdFinEquiv
  let eZ : ((Fin P.k × Fin P.n0p × Fin P.h1) ⊕ (Fin P.k × Fin P.n0p × Fin P.h1)) ≃
      Fin (P.k * P.h1 * P.n0p + P.k * P.h1 * P.n0p) :=
    ((activeEquivZSide P).sumCongr (activeEquivZSide P)).trans finSumFinEquiv
  ((eY.sumCongr eZ).trans finSumFinEquiv).trans
    (finEquivCast (by unfold KSTParams.nTot KSTParams.nY KSTParams.nZ; ring))

/-- Partition predicate picking out the `nY` bridge `Y`-variables in `Fin P.nTot`. -/
def isYKST (P : KSTParams r m n d) (v : Fin P.nTot) : Prop := v.1 < P.nY

instance instDecidablePredIsYKST (P : KSTParams r m n d) : DecidablePred (isYKST P) :=
  fun v => inferInstanceAs (Decidable (v.1 < P.nY))

/-- Compactified index of bridge variable `(β, j)`. -/
def yIdx (P : KSTParams r m n d) (β : Fin P.k) (j : Fin P.M_bridge) : Fin P.nTot :=
  activeEquiv P (Sum.inl (β, j))

/-- Compactified index of left cluster variable `(β, u, t)`. -/
def zLIdx (P : KSTParams r m n d) (β : Fin P.k) (u : Fin P.n0p) (t : Fin P.h1) : Fin P.nTot :=
  activeEquiv P (Sum.inr (Sum.inl (β, u, t)))

/-- Compactified index of right cluster variable `(β, v, t)`. -/
def zRIdx (P : KSTParams r m n d) (β : Fin P.k) (v : Fin P.n0p) (t : Fin P.h1) : Fin P.nTot :=
  activeEquiv P (Sum.inr (Sum.inr (β, v, t)))

/-- Every bridge index `yIdx P β j` lies in the `Y`-partition `isYKST P`. -/
theorem isYKST_yIdx (P : KSTParams r m n d) (β : Fin P.k) (j : Fin P.M_bridge) :
    isYKST P (yIdx P β j) := by
  change (finSumFinEquiv (Sum.inl (finProdFinEquiv (β, j)))).1 < P.nY
  rw [finSumFinEquiv_apply_left, Fin.val_castAdd, KSTParams.nY]; exact Fin.isLt _

/-- Every left cluster index `zLIdx P β u t` lies outside `isYKST P`. -/
theorem not_isYKST_zLIdx (P : KSTParams r m n d) (β : Fin P.k) (u : Fin P.n0p) (t : Fin P.h1) :
    ¬ isYKST P (zLIdx P β u t) := by
  change ¬ (finSumFinEquiv (Sum.inr (((activeEquivZSide P).sumCongr (activeEquivZSide P) |>.trans
    finSumFinEquiv) (Sum.inl (β, u, t))))).1 < P.nY
  rw [finSumFinEquiv_apply_right, Fin.val_natAdd, KSTParams.nY]; omega

/-- Every right cluster index `zRIdx P β v t` lies outside `isYKST P`. -/
theorem not_isYKST_zRIdx (P : KSTParams r m n d) (β : Fin P.k) (v : Fin P.n0p) (t : Fin P.h1) :
    ¬ isYKST P (zRIdx P β v t) := by
  change ¬ (finSumFinEquiv (Sum.inr (((activeEquivZSide P).sumCongr (activeEquivZSide P) |>.trans
    finSumFinEquiv) (Sum.inr (β, v, t))))).1 < P.nY
  rw [finSumFinEquiv_apply_right, Fin.val_natAdd, KSTParams.nY]; omega

/-- Exact count of surviving `Z`-variables under `isYKST P`: `#(ZVars (isYKST P)) = P.nZ`. -/
theorem card_ZVars_isYKST (P : KSTParams r m n d) : (ZVars (isYKST P)).card = P.nZ := by
  have hcoe : (ZVars (isYKST P)).card = Fintype.card {v : Fin P.nTot // ¬ isYKST P v} := by
    rw [ZVars]; exact (Fintype.card_subtype (fun v : Fin P.nTot => ¬ isYKST P v)).symm
  rw [hcoe]
  let e : {v : Fin P.nTot // ¬ isYKST P v} ≃ Fin P.nZ :=
    { toFun := fun x => ⟨x.1.1 - P.nY, by
        have hx : ¬ x.1.1 < P.nY := x.2
        have hlt := x.1.isLt; unfold KSTParams.nTot at hlt; omega⟩
      invFun := fun y => ⟨⟨P.nY + y.1, by unfold KSTParams.nTot; omega⟩, by simp [isYKST]⟩
      left_inv := fun x => by have hx : ¬ x.1.1 < P.nY := x.2; ext; dsimp only; omega
      right_inv := fun y => by ext; dsimp only; omega }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- Witness data from `exists_good_kst_zeroKeep`: surviving left/right cluster walks and
`M_bridge` surviving bridge pairs per block. -/
structure KSTWitness {r m n d : ℕ} (P : KSTParams r m n d) where
  ω : Fin (d * (n * n)) → Fin P.b
  goodL : Fin P.k → Fin P.n0p ↪ Fin P.n0
  goodR : Fin P.k → Fin P.n0p ↪ Fin P.n0
  walkL : Fin P.k → Fin P.n0p → (Fin P.h1 → Fin P.B)
  walkR : Fin P.k → Fin P.n0p → (Fin P.h1 → Fin P.B)
  bridgePairs : Fin P.k → Finset (Fin P.n0p × Fin P.n0p)
  hL_keep : ∀ β u v,
    v ∈ (leftClusterWalk P β (goodL β u)).prefixVars P.h1 (le_refl _) (walkL β u) →
      zeroKeep P.hb_pos ω v
  hR_keep : ∀ β u v,
    v ∈ (rightClusterWalk P β (goodR β u)).prefixVars P.h1 (le_refl _) (walkR β u) →
      zeroKeep P.hb_pos ω v
  hbr_card : ∀ β, (bridgePairs β).card = P.M_bridge
  hbr_keep : ∀ β p, p ∈ bridgePairs β →
    zeroKeep P.hb_pos ω (immVar (bridgeLayer P β)
      (clustV P (goodL β p.1) (walkL β p.1 ⟨P.h, by have := P.hh1_pos; dsimp only [KSTParams.h]; omega⟩))
      (clustV P (goodR β p.2) (walkR β p.2 ⟨P.h, by have := P.hh1_pos; dsimp only [KSTParams.h]; omega⟩)))

/-- Canonical enumeration of the `M_bridge` surviving pairs of block `β`. -/
noncomputable def KSTWitness.bridgePair (P : KSTParams r m n d) (W : KSTWitness P)
    (β : Fin P.k) (j : Fin P.M_bridge) :
    Fin P.n0p × Fin P.n0p :=
  ((W.bridgePairs β).equivFin.symm (Fin.cast (W.hbr_card β).symm j)).1

/-- Every indexed pair `W.bridgePair P β j` lies in `W.bridgePairs β`. -/
theorem KSTWitness.bridgePair_mem (P : KSTParams r m n d) (W : KSTWitness P)
    (β : Fin P.k) (j : Fin P.M_bridge) :
    W.bridgePair P β j ∈ W.bridgePairs β :=
  ((W.bridgePairs β).equivFin.symm _).2

/-- Canonical bridge-pair enumeration `W.bridgePair P β` is injective. -/
theorem KSTWitness.bridgePair_inj (P : KSTParams r m n d) (W : KSTWitness P) (β : Fin P.k) :
    Function.Injective (W.bridgePair P β) := by
  intro j₁ j₂ h
  have hsub : ((W.bridgePairs β).equivFin.symm (Fin.cast (W.hbr_card β).symm j₁)) =
      ((W.bridgePairs β).equivFin.symm (Fin.cast (W.hbr_card β).symm j₂)) := Subtype.ext h
  have hcast := ((W.bridgePairs β).equivFin.symm).injective hsub
  exact Fin.ext (by simpa using congrArg Fin.val hcast)

/-- Variable of `IMM` along surviving left cluster `u`, step `t`. -/
def leftEdge (P : KSTParams r m n d) (W : KSTWitness P)
    (β : Fin P.k) (u : Fin P.n0p) (t : Fin P.h1) :
    Fin (d * (n * n)) :=
  if ht : t.1 = 0 then
    (leftClusterWalk P β (W.goodL β u)).e0 (W.walkL β u ⟨0, P.hh1_pos⟩)
  else
    (leftClusterWalk P β (W.goodL β u)).step ⟨t.1 - 1, by have := t.isLt; omega⟩
      (W.walkL β u ⟨t.1 - 1, by omega⟩) (W.walkL β u t)

/-- Variable of `IMM` along reversed surviving right cluster `v`, step `t`. -/
def rightEdge (P : KSTParams r m n d) (W : KSTWitness P)
    (β : Fin P.k) (v : Fin P.n0p) (t : Fin P.h1) :
    Fin (d * (n * n)) :=
  if ht : t.1 = 0 then
    (rightClusterWalk P β (W.goodR β v)).e0 (W.walkR β v ⟨0, P.hh1_pos⟩)
  else
    (rightClusterWalk P β (W.goodR β v)).step ⟨t.1 - 1, by have := t.isLt; omega⟩
      (W.walkR β v ⟨t.1 - 1, by omega⟩) (W.walkR β v t)

/-- Bridge `Y`-variable connecting `W.goodL β p.1` and `W.goodR β p.2`. -/
def yVar (P : KSTParams r m n d) (W : KSTWitness P)
    (β : Fin P.k) (p : Fin P.n0p × Fin P.n0p) :
    Fin (d * (n * n)) :=
  immVar (bridgeLayer P β)
    (clustV P (W.goodL β p.1) (W.walkL β p.1 ⟨P.h, by have := P.hh1_pos; dsimp only [KSTParams.h]; omega⟩))
    (clustV P (W.goodR β p.2) (W.walkR β p.2 ⟨P.h, by have := P.hh1_pos; dsimp only [KSTParams.h]; omega⟩))

private theorem leftEdge_layer (P : KSTParams r m n d) (W : KSTWitness P)
    (β : Fin P.k) (u : Fin P.n0p) (t : Fin P.h1) :
    ∃ i j, leftEdge P W β u t = immVar (leftLayer P β t) i j := by
  dsimp only [leftEdge]
  split_ifs with ht
  · have ht0 : t = ⟨0, P.hh1_pos⟩ := Fin.ext ht; subst ht0
    exact ⟨⟨0, P.hn_pos⟩, clustV P (W.goodL β u) (W.walkL β u ⟨0, P.hh1_pos⟩), rfl⟩
  · refine ⟨clustV P (W.goodL β u) (W.walkL β u ⟨t.1 - 1, by omega⟩),
      clustV P (W.goodL β u) (W.walkL β u t), ?_⟩
    simp only [leftClusterWalk]; congr 1
    exact congrArg (leftLayer P β) (Fin.ext (by change t.1 - 1 + 1 = t.1; omega))

private theorem rightEdge_layer (P : KSTParams r m n d) (W : KSTWitness P)
    (β : Fin P.k) (v : Fin P.n0p) (t : Fin P.h1) :
    ∃ i j, rightEdge P W β v t = immVar (rightLayer P β t) i j := by
  dsimp only [rightEdge]
  split_ifs with ht
  · have ht0 : t = ⟨0, P.hh1_pos⟩ := Fin.ext ht; subst ht0
    exact ⟨clustV P (W.goodR β v) (W.walkR β v ⟨0, P.hh1_pos⟩), ⟨0, P.hn_pos⟩, rfl⟩
  · refine ⟨clustV P (W.goodR β v) (W.walkR β v t),
      clustV P (W.goodR β v) (W.walkR β v ⟨t.1 - 1, by omega⟩), ?_⟩
    simp only [rightClusterWalk]; congr 1
    exact congrArg (rightLayer P β) (Fin.ext (by change t.1 - 1 + 1 = t.1; omega))

private theorem leftLayer_ne_rightLayer (P : KSTParams r m n d) (β₁ β₂ : Fin P.k)
    (t₁ t₂ : Fin P.h1) : leftLayer P β₁ t₁ ≠ rightLayer P β₂ t₂ := fun heq => by
  have hL := P.hL_eq
  have hh : P.h + 1 = P.h1 := by have := P.hh1_pos; dsimp only [KSTParams.h]; omega
  have ht1 : t₁.1 < P.h + 1 := by have := t₁.isLt; omega
  have ht2 : t₂.1 ≤ P.h := by have := t₂.isLt; omega
  have hv1 : β₁.1 * P.L + t₁.1 = β₂.1 * P.L + (2 * P.h + 2 - t₂.1) := by
    have := congrArg Fin.val heq; simp only [leftLayer, rightLayer] at this; omega
  exact absurd (blk_inj_L (by omega) (by omega) hv1).2 (by omega)

/-- Map from `KSTActiveIdx P` to `Fin (d * (n * n))` variables. -/
noncomputable def activeToVar (P : KSTParams r m n d) (W : KSTWitness P) :
    KSTActiveIdx P → Fin (d * (n * n))
  | Sum.inl (β, j) => yVar P W β (W.bridgePair P β j)
  | Sum.inr (Sum.inl (β, u, t)) => leftEdge P W β u t
  | Sum.inr (Sum.inr (β, v, t)) => rightEdge P W β v t

/-- Mapping from active indices to original `IMM` matrix variables is injective. -/
theorem activeToVar_inj (P : KSTParams r m n d) (W : KSTWitness P) :
    Function.Injective (activeToVar P W) := by
  rintro ((⟨β₁, j₁⟩) | (⟨β₁, u₁, t₁⟩ | ⟨β₁, v₁, t₁⟩))
         ((⟨β₂, j₂⟩) | (⟨β₂, u₂, t₂⟩ | ⟨β₂, v₂, t₂⟩)) heq
  · have h1 := immVar_inj.mp heq; have hL := P.hL_eq
    have hv : β₁.1 * P.L + (P.h + 1) = β₂.1 * P.L + (P.h + 1) := by
      have := congrArg Fin.val h1.1; simp only [bridgeLayer] at this; omega
    have hβ : β₁ = β₂ := Fin.ext (blk_inj_L (by omega) (by omega) hv).1
    subst hβ; have h2 := immVar_inj.mp heq
    exact congrArg (fun p => Sum.inl (β₁, p)) (W.bridgePair_inj P β₁ (Prod.ext
      ((W.goodL β₁).injective (clustV_inj P h2.2.1).1)
      ((W.goodR β₁).injective (clustV_inj P h2.2.2).1)))
  · obtain ⟨_, _, hl⟩ := leftEdge_layer P W β₂ u₂ t₂
    exact absurd (immVar_inj.mp (heq.trans hl)).1.symm (leftLayer_ne_bridge P β₂ β₁ t₂)
  · obtain ⟨_, _, hr⟩ := rightEdge_layer P W β₂ v₂ t₂
    exact absurd (immVar_inj.mp (heq.trans hr)).1.symm (rightLayer_ne_bridge P β₂ β₁ t₂)
  · obtain ⟨_, _, hl⟩ := leftEdge_layer P W β₁ u₁ t₁
    exact absurd (immVar_inj.mp (hl.symm.trans heq)).1 (leftLayer_ne_bridge P β₁ β₂ t₁)
  · obtain ⟨_, _, hl1⟩ := leftEdge_layer P W β₁ u₁ t₁; obtain ⟨_, _, hl2⟩ := leftEdge_layer P W β₂ u₂ t₂
    obtain ⟨hβ, ht⟩ := leftLayer_inj P (immVar_inj.mp (hl1.symm.trans (heq.trans hl2))).1
    subst hβ; subst ht; dsimp only [activeToVar, leftEdge] at heq
    split_ifs at heq with hz
    · rw [(W.goodL β₁).injective (clustV_inj P (immVar_inj.mp heq).2.2).1]
    · rw [(W.goodL β₁).injective (clustV_inj P (immVar_inj.mp heq).2.1).1]
  · obtain ⟨_, _, hl⟩ := leftEdge_layer P W β₁ u₁ t₁; obtain ⟨_, _, hr⟩ := rightEdge_layer P W β₂ v₂ t₂
    exact absurd (immVar_inj.mp (hl.symm.trans (heq.trans hr))).1 (leftLayer_ne_rightLayer P β₁ β₂ t₁ t₂)
  · obtain ⟨_, _, hr⟩ := rightEdge_layer P W β₁ v₁ t₁
    exact absurd (immVar_inj.mp (hr.symm.trans heq)).1 (rightLayer_ne_bridge P β₁ β₂ t₁)
  · obtain ⟨_, _, hr⟩ := rightEdge_layer P W β₁ v₁ t₁; obtain ⟨_, _, hl⟩ := leftEdge_layer P W β₂ u₂ t₂
    exact absurd (immVar_inj.mp (hr.symm.trans (heq.trans hl))).1.symm (leftLayer_ne_rightLayer P β₂ β₁ t₂ t₁)
  · obtain ⟨_, _, hr1⟩ := rightEdge_layer P W β₁ v₁ t₁; obtain ⟨_, _, hr2⟩ := rightEdge_layer P W β₂ v₂ t₂
    obtain ⟨hβ, ht⟩ := rightLayer_inj P (immVar_inj.mp (hr1.symm.trans (heq.trans hr2))).1
    subst hβ; subst ht; dsimp only [activeToVar, rightEdge] at heq
    split_ifs at heq with hz
    · rw [(W.goodR β₁).injective (clustV_inj P (immVar_inj.mp heq).2.1).1]
    · rw [(W.goodR β₁).injective (clustV_inj P (immVar_inj.mp heq).2.2).1]

/-- Injectivity of `g` on `keep` guarantees `D4Circuit.HasIndegBound r` preservation under `keepRename`. -/
theorem D4Circuit.mapAlg_keepRename_hasIndegBound {F : Type} [Field F] {ι₁ ι₂ : Type}
    [DecidableEq ι₁] [DecidableEq ι₂] {r : ℕ} {Φ : D4Circuit F ι₁}
    (hΦ : D4Circuit.HasIndegBound r Φ)
    (keep : ι₁ → Prop) [DecidablePred keep] (g : ι₁ → ι₂)
    (hginj : ∀ v₁ v₂, keep v₁ → keep v₂ → g v₁ = g v₂ → v₁ = v₂) :
    D4Circuit.HasIndegBound r (Φ.mapAlg (keepRename F keep g)) := by
  intro G hG w
  obtain ⟨G₀, hG₀, rfl⟩ := D4Circuit.mem_mapAlg_gates hG
  rw [List.map_map]
  by_cases hex : ∃ v, keep v ∧ g v = w
  · obtain ⟨v, hv, rfl⟩ := hex
    refine le_trans ?_ (hΦ G₀ hG₀ v)
    clear hG₀
    induction G₀.factors with
    | nil => simp
    | cons Q Qs ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        exact Nat.add_le_add (keepRename_degreeOf_le_of_eq F keep g hginj Q v hv) ih
  · push Not at hex
    have h0 : (G₀.factors.map (fun Q => (keepRename F keep g Q).degreeOf w)).sum = 0 := by
      refine List.sum_eq_zero ?_
      intro x hx
      obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hx
      exact keepRename_degreeOf_eq_zero F keep g Q w hex
    change (G₀.factors.map (fun Q => (keepRename F keep g Q).degreeOf w)).sum ≤ r
    rw [h0]
    exact Nat.zero_le _

/-- Tail layers `p ≥ k · L`: set diagonal `(0, 0)` entries to `1`, keep all block layers `< k · L`. -/
def tailSetOne (P : KSTParams r m n d) (v : Fin (d * (n * n))) : Prop :=
  ∃ p : Fin d, P.k * P.L ≤ p.1 ∧ v = immVar p ⟨0, P.hn_pos⟩ ⟨0, P.hn_pos⟩

/-- Block-layer predicate `p < k · L` kept by `tailRestrict`. -/
def tailKeep (P : KSTParams r m n d) (v : Fin (d * (n * n))) : Prop :=
  ∃ p : Fin d, p.1 < P.k * P.L ∧ ∃ i j : Fin n, v = immVar p i j

noncomputable instance (P : KSTParams r m n d) : DecidablePred (tailSetOne P) := by
  classical
  infer_instance
noncomputable instance (P : KSTParams r m n d) : DecidablePred (tailKeep P) := by
  classical
  infer_instance

/-- Tail restriction algebra homomorphism setting `p ≥ k · L` diagonal `(0,0)` variables to `1`. -/
noncomputable def tailRestrict (F : Type) [CommSemiring F] {r m n d : ℕ}
    (P : KSTParams r m n d) :
    MvPolynomial (Fin (d * (n * n))) F →ₐ[F] MvPolynomial (Fin (d * (n * n))) F :=
  substZeroOne F (tailSetOne P) (tailKeep P)

/-- Active-variable predicate matching `range (activeToVar P W)`. -/
noncomputable def keepKST (P : KSTParams r m n d) (W : KSTWitness P) (v : Fin (d * (n * n))) : Prop :=
  ∃ idx : KSTActiveIdx P, activeToVar P W idx = v

noncomputable instance (P : KSTParams r m n d) (W : KSTWitness P) :
    DecidablePred (keepKST P W) := by
  classical
  infer_instance

/-- Renaming map `gKST P W` sending surviving `IMM` variables into compactified `Fin P.nTot`. -/
noncomputable def gKST (P : KSTParams r m n d) (W : KSTWitness P)
    (v : Fin (d * (n * n))) : Fin P.nTot :=
  if h : ∃ idx : KSTActiveIdx P, activeToVar P W idx = v then activeEquiv P (Classical.choose h)
  else ⟨0, P.hnTot_pos⟩

/-- `gKST P W` maps `activeToVar P W idx` cleanly to `activeEquiv P idx`. -/
theorem gKST_activeToVar (P : KSTParams r m n d) (W : KSTWitness P) (idx : KSTActiveIdx P) :
    gKST P W (activeToVar P W idx) = activeEquiv P idx := by
  have h : ∃ idx', activeToVar P W idx' = activeToVar P W idx := ⟨idx, rfl⟩
  simp only [gKST, dite_eq_left h]
  congr 1
  exact activeToVar_inj P W (Classical.choose_spec h)

/-- `gKST P W` is injective on all surviving variables `keepKST P W`. -/
theorem gKST_inj_on_keep (P : KSTParams r m n d) (W : KSTWitness P) :
    ∀ v₁ v₂, keepKST P W v₁ → keepKST P W v₂ → gKST P W v₁ = gKST P W v₂ → v₁ = v₂ := by
  rintro _ _ ⟨idx₁, rfl⟩ ⟨idx₂, rfl⟩ heq
  rw [gKST_activeToVar, gKST_activeToVar] at heq
  rw [activeEquiv P |>.injective heq]

/-- Compactifying KST restriction `substKST : F[x^{(p)}_{i,j}] → F[Y ∪ Z]`. -/
noncomputable def substKST (F : Type) [CommSemiring F] {r m n d : ℕ}
    (P : KSTParams r m n d) (W : KSTWitness P) :
    MvPolynomial (Fin (d * (n * n))) F →ₐ[F] MvPolynomial (Fin P.nTot) F :=
  keepRename F (keepKST P W) (gKST P W)

/-- If `v ∈ range(activeToVar)`, then `zeroKeep W.ω v` holds. -/
theorem keepKST_implies_zeroKeep (P : KSTParams r m n d) (W : KSTWitness P)
    {v : Fin (d * (n * n))} (hv : keepKST P W v) : zeroKeep P.hb_pos W.ω v := by
  obtain ⟨((⟨β, j⟩) | (⟨β, u, t⟩ | ⟨β, u, t⟩)), rfl⟩ := hv
  · exact W.hbr_keep β _ (W.bridgePair_mem P β j)
  · refine W.hL_keep β u _ ?_
    dsimp only [activeToVar, leftEdge]
    split_ifs with ht
    · have ht0 : t = ⟨0, P.hh1_pos⟩ := Fin.ext ht
      subst ht0; exact markovWalk_e0_mem_prefixVars _ P.hh1_pos (W.walkL β u)
    · have ht1 : (t.1 - 1) + 2 ≤ P.h1 := by have := t.isLt; omega
      have hstp : (leftClusterWalk P β (W.goodL β u)).step ⟨t.1 - 1, by omega⟩
          (W.walkL β u ⟨t.1 - 1, by omega⟩) (W.walkL β u t) =
          (leftClusterWalk P β (W.goodL β u)).step ⟨t.1 - 1, by omega⟩
            (W.walkL β u ⟨t.1 - 1, by omega⟩) (W.walkL β u ⟨(t.1 - 1) + 1, by omega⟩) := by
        congr 2; exact Fin.ext (by change t.1 = (t.1 - 1) + 1; omega)
      rw [hstp]
      exact markovWalk_step_mem_prefixVars _ (t.1 - 1) ht1 (W.walkL β u)
  · refine W.hR_keep β u _ ?_
    dsimp only [activeToVar, rightEdge]
    split_ifs with ht
    · have ht0 : t = ⟨0, P.hh1_pos⟩ := Fin.ext ht
      subst ht0; exact markovWalk_e0_mem_prefixVars _ P.hh1_pos (W.walkR β u)
    · have ht1 : (t.1 - 1) + 2 ≤ P.h1 := by have := t.isLt; omega
      have hstp : (rightClusterWalk P β (W.goodR β u)).step ⟨t.1 - 1, by omega⟩
          (W.walkR β u ⟨t.1 - 1, by omega⟩) (W.walkR β u t) =
          (rightClusterWalk P β (W.goodR β u)).step ⟨t.1 - 1, by omega⟩
            (W.walkR β u ⟨t.1 - 1, by omega⟩) (W.walkR β u ⟨(t.1 - 1) + 1, by omega⟩) := by
        congr 2; exact Fin.ext (by change t.1 = (t.1 - 1) + 1; omega)
      rw [hstp]
      exact markovWalk_step_mem_prefixVars _ (t.1 - 1) ht1 (W.walkR β u)

/-- `substKST` absorbs `zeroOutVar (zeroKeep W.ω)` because every kept variable is `zeroKeep`. -/
theorem substKST_zeroOutVar (F : Type) [CommSemiring F] {r m n d : ℕ}
    (P : KSTParams r m n d) (W : KSTWitness P)
    (f : MvPolynomial (Fin (d * (n * n))) F) :
    substKST F P W (zeroOutVar F (zeroKeep P.hb_pos W.ω) f) = substKST F P W f := by
  have hcomp : (substKST F P W).comp (zeroOutVar F (zeroKeep P.hb_pos W.ω)) = substKST F P W := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, zeroOutVar, substKST, keepRename, MvPolynomial.aeval_X]
    by_cases hz : zeroKeep P.hb_pos W.ω v
    · simp [hz]
    · have hnk : ¬ keepKST P W v := fun hk => hz (keepKST_implies_zeroKeep P W hk)
      simp [hz, hnk]
  exact congrFun (congrArg DFunLike.coe hcomp) f

/-- Canonical `IMM` path corresponding to choice `σ : Fin P.k → Fin P.M_bridge`. -/
noncomputable def kstPath (P : KSTParams r m n d) (W : KSTWitness P)
    (σ : Fin P.k → Fin P.M_bridge) (q : Fin (d + 1)) : Fin n :=
  if hq : q.1 < P.k * P.L then
    let β : Fin P.k := ⟨q.1 / P.L, (Nat.div_lt_iff_lt_mul (by rw [KSTParams.L]; omega)).mpr hq⟩
    let off := q.1 % P.L
    let pair := W.bridgePair P β (σ β)
    if h0 : off = 0 then ⟨0, P.hn_pos⟩
    else if h1 : off ≤ P.h + 1 then
      clustV P (W.goodL β pair.1)
        (W.walkL β pair.1 ⟨off - 1, by have := P.hh1_pos; dsimp only [KSTParams.h] at h1; omega⟩)
    else
      clustV P (W.goodR β pair.2)
        (W.walkR β pair.2 ⟨2 * P.h + 2 - off, by
          have hoff : off < P.L := Nat.mod_lt _ (by rw [KSTParams.L]; omega)
          have hL := P.hL_eq
          have hh : P.h + 1 = P.h1 := by have := P.hh1_pos; dsimp only [KSTParams.h]; omega
          omega⟩)
  else ⟨0, P.hn_pos⟩

/-- Target `Z`-lead variable set for `σ : Fin P.k → Fin P.M_bridge`. -/
noncomputable def kstLeadSet (P : KSTParams r m n d) (W : KSTWitness P)
    (σ : Fin P.k → Fin P.M_bridge) :
    Finset (Fin P.nTot) :=
  (Finset.univ : Finset (Fin P.k)).biUnion fun β =>
    (Finset.univ : Finset (Fin P.h1)).image (fun t => zLIdx P β (W.bridgePair P β (σ β)).1 t) ∪
    (Finset.univ : Finset (Fin P.h1)).image (fun t => zRIdx P β (W.bridgePair P β (σ β)).2 t)

/-- Monomial `(∏_β y_{β, σ β}) · z^{kstLeadSet σ}` of `kstPath P W σ`. -/
noncomputable def kstMono (P : KSTParams r m n d) (W : KSTWitness P)
    (σ : Fin P.k → Fin P.M_bridge) :
    Fin P.nTot →₀ ℕ :=
  (∑ β : Fin P.k, Finsupp.single (yIdx P β (σ β)) 1) + subsetMono (kstLeadSet P W σ)

/-- The KST-restricted block polynomial `gPolyKST F W`. -/
noncomputable def gPolyKST (F : Type) [CommSemiring F] {r m n d : ℕ}
    (P : KSTParams r m n d) (W : KSTWitness P) :
    MvPolynomial (Fin P.nTot) F :=
  letI : NeZero n := ⟨by have := P.hn_pos; omega⟩
  substKST F P W (tailRestrict F P (immPoly F n d))

private theorem kstPath_zero_at_mult (P : KSTParams r m n d) (W : KSTWitness P)
    (σ : Fin P.k → Fin P.M_bridge)
    {q : Fin (d + 1)} (hq : q.1 % P.L = 0 ∨ P.k * P.L ≤ q.1) :
    kstPath P W σ q = ⟨0, P.hn_pos⟩ := by
  dsimp only [kstPath]
  split_ifs with hlt h0
  · rfl
  · exfalso; rcases hq with h | h; exact h0 h; omega
  · exfalso; rcases hq with h | h; exact h0 h; omega
  · rfl

private theorem kstPath_block_apply (P : KSTParams r m n d) (W : KSTWitness P)
    (σ : Fin P.k → Fin P.M_bridge)
    (β : Fin P.k) {off : ℕ} (hoff : off < P.L) :
    let q : Fin (d + 1) := ⟨β.1 * P.L + off, by
      have hβ : β.1 + 1 ≤ P.k := β.isLt
      have hkL := P.hkL_le_d
      nlinarith only [hβ, hoff, hkL]⟩
    kstPath P W σ q =
      if h0 : off = 0 then ⟨0, P.hn_pos⟩
      else if h1 : off ≤ P.h + 1 then
        clustV P (W.goodL β (W.bridgePair P β (σ β)).1)
          (W.walkL β (W.bridgePair P β (σ β)).1
            ⟨off - 1, by have := P.hh1_pos; dsimp only [KSTParams.h] at h1; omega⟩)
      else
        clustV P (W.goodR β (W.bridgePair P β (σ β)).2)
          (W.walkR β (W.bridgePair P β (σ β)).2 ⟨2 * P.h + 2 - off, by
            have hL := P.hL_eq
            have hh : P.h + 1 = P.h1 := by have := P.hh1_pos; dsimp only [KSTParams.h]; omega
            omega⟩) := by
  intro q
  have hlt : q.1 < P.k * P.L := by
    have hβ : β.1 + 1 ≤ P.k := β.isLt
    dsimp only [q]
    nlinarith only [hβ, hoff]
  have hL0 : 0 < P.L := by rw [KSTParams.L]; omega
  have hdiv : q.1 / P.L = β.1 := by
    dsimp only [q]
    rw [add_comm (β.1 * P.L), Nat.add_mul_div_right _ _ hL0, Nat.div_eq_of_lt hoff, zero_add]
  have hmod : q.1 % P.L = off := by
    dsimp only [q]
    rw [add_comm (β.1 * P.L), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
  have hβeq : (⟨q.1 / P.L, (Nat.div_lt_iff_lt_mul hL0).mpr hlt⟩ : Fin P.k) = β := Fin.ext hdiv
  dsimp only [kstPath]
  rw [dite_eq_left hlt]
  simp only [hβeq, hmod]

private theorem kstPath_isIMMPath (P : KSTParams r m n d) (W : KSTWitness P)
    (σ : Fin P.k → Fin P.M_bridge) :
    letI : NeZero n := ⟨by have := P.hn_pos; omega⟩
    IsIMMPath (kstPath P W σ) := by
  have : NeZero n := ⟨by have := P.hn_pos; omega⟩
  constructor
  · exact kstPath_zero_at_mult P W σ (Or.inl (by simp))
  · exact kstPath_zero_at_mult P W σ (Or.inr P.hkL_le_d)

private theorem immVar_eq_of {n d : ℕ} {p₁ p₂ : Fin d} {u₁ u₂ v₁ v₂ : Fin n}
    (hp : p₁ = p₂) (hu : u₁ = u₂) (hv : v₁ = v₂) : immVar p₁ u₁ v₁ = immVar p₂ u₂ v₂ := by
  subst hp; subst hu; subst hv; rfl

private theorem kstPath_edge_eq (P : KSTParams r m n d) (W : KSTWitness P)
    (σ : Fin P.k → Fin P.M_bridge) (p : Fin d) :
    letI : NeZero n := ⟨by have := P.hn_pos; omega⟩
    (P.k * P.L ≤ p.1 → pathVar (kstPath P W σ) p = immVar p ⟨0, P.hn_pos⟩ ⟨0, P.hn_pos⟩) ∧
    (∀ (β : Fin P.k) (t : Fin P.h1), p = leftLayer P β t →
      pathVar (kstPath P W σ) p = leftEdge P W β (W.bridgePair P β (σ β)).1 t) ∧
    (∀ β : Fin P.k, p = bridgeLayer P β →
      pathVar (kstPath P W σ) p = yVar P W β (W.bridgePair P β (σ β))) ∧
    (∀ (β : Fin P.k) (t : Fin P.h1), p = rightLayer P β t →
      pathVar (kstPath P W σ) p = rightEdge P W β (W.bridgePair P β (σ β)).2 t) := by
  have : NeZero n := ⟨by have := P.hn_pos; omega⟩
  refine ⟨fun hp => ?_, fun β t hp => ?_, fun β hp => ?_, fun β t hp => ?_⟩
  · rw [pathVar, kstPath_zero_at_mult P W σ (Or.inr hp),
      kstPath_zero_at_mult P W σ (Or.inr (by dsimp only [Fin.succ]; omega))]
  · subst hp
    have hL := P.hL_eq
    have hh : P.h + 1 = P.h1 := by have := P.hh1_pos; dsimp only [KSTParams.h]; omega
    have ht : t.1 < P.h + 1 := by have := t.isLt; omega
    have hvl : (leftLayer P β t).1 = β.1 * P.L + t.1 := rfl
    have h1 := kstPath_block_apply P W σ β (off := t.1) (by omega)
    have h2 := kstPath_block_apply P W σ β (off := t.1 + 1) (by omega)
    have hq1 : (leftLayer P β t).castSucc = ⟨β.1 * P.L + t.1, by have := (leftLayer P β t).isLt; omega⟩ :=
      Fin.ext hvl
    have hq2 : (leftLayer P β t).succ = ⟨β.1 * P.L + (t.1 + 1), by have := (leftLayer P β t).isLt; omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; rw [hvl, add_assoc])
    rw [pathVar, hq1, hq2, h1, h2]
    by_cases ht0 : t.1 = 0
    · have ht' : t = ⟨0, P.hh1_pos⟩ := Fin.ext ht0; subst ht'
      simp only [leftEdge, leftClusterWalk, ↓reduceDIte, show ¬ (0 : ℕ) + 1 = 0 by omega,
        show (0 : ℕ) + 1 ≤ P.h + 1 by omega]
    · simp only [ht0, ↓reduceDIte, leftEdge, leftClusterWalk, show t.1 ≤ P.h + 1 by omega,
        show t.1 + 1 ≠ 0 by omega, show t.1 + 1 ≤ P.h + 1 by omega]
      exact immVar_eq_of (congrArg (leftLayer P β) (Fin.ext (by change t.1 = t.1 - 1 + 1; omega))) rfl
        (congrArg (clustV P _) (congrArg (W.walkL β _) (Fin.ext (by change t.1 + 1 - 1 = t.1; omega))))
  · subst hp
    have hL := P.hL_eq
    have hvb : (bridgeLayer P β).1 = β.1 * P.L + P.h + 1 := rfl
    have h1 := kstPath_block_apply P W σ β (off := P.h + 1) (by omega)
    have h2 := kstPath_block_apply P W σ β (off := P.h + 2) (by omega)
    have hq1 : (bridgeLayer P β).castSucc = ⟨β.1 * P.L + (P.h + 1), by
        have := (bridgeLayer P β).isLt; omega⟩ := Fin.ext (by simp [Fin.val_castSucc, hvb]; ring)
    have hq2 : (bridgeLayer P β).succ = ⟨β.1 * P.L + (P.h + 2), by
        have := (bridgeLayer P β).isLt; omega⟩ := Fin.ext (by simp [Fin.val_succ, hvb]; ring)
    rw [pathVar, hq1, hq2, h1, h2]
    simp only [show P.h + 1 ≠ 0 by omega, show P.h + 2 ≠ 0 by omega, ↓reduceDIte, le_refl,
      show ¬ P.h + 2 ≤ P.h + 1 by omega, yVar]
    exact immVar_eq_of rfl
      (congrArg (clustV P _) (congrArg (W.walkL β _) (Fin.ext (by change P.h + 1 - 1 = P.h; omega))))
      (congrArg (clustV P _) (congrArg (W.walkR β _) (Fin.ext (by change 2 * P.h + 2 - (P.h + 2) = P.h; omega))))
  · subst hp
    have hL := P.hL_eq
    have hh : P.h + 1 = P.h1 := by have := P.hh1_pos; dsimp only [KSTParams.h]; omega
    have ht : t.1 ≤ P.h := by have := t.isLt; omega
    have hvr : (rightLayer P β t).1 = β.1 * P.L + 2 * P.h + 2 - t.1 := rfl
    have h1 := kstPath_block_apply P W σ β (off := 2 * P.h + 2 - t.1) (by omega)
    have hq1 : (rightLayer P β t).castSucc = ⟨β.1 * P.L + (2 * P.h + 2 - t.1), by
        have := (rightLayer P β t).isLt; omega⟩ := Fin.ext (by simp [Fin.val_castSucc, hvr]; omega)
    rw [pathVar, hq1, h1]
    by_cases ht0 : t.1 = 0
    · have ht' : t = ⟨0, P.hh1_pos⟩ := Fin.ext ht0; subst ht'
      have hsucc : (rightLayer P β ⟨0, P.hh1_pos⟩).succ.1 % P.L = 0 ∨
          P.k * P.L ≤ (rightLayer P β ⟨0, P.hh1_pos⟩).succ.1 := by
        have hvr0 : (rightLayer P β ⟨0, P.hh1_pos⟩).1 = β.1 * P.L + 2 * P.h + 2 := rfl
        have hs : (rightLayer P β ⟨0, P.hh1_pos⟩).succ.1 = (β.1 + 1) * P.L := by
          rw [Fin.val_succ, hvr0, hL]; ring
        rw [hs, Nat.mul_mod_left]; exact Or.inl rfl
      rw [kstPath_zero_at_mult P W σ hsucc]
      simp only [↓reduceDIte, rightEdge, rightClusterWalk,
        show ¬ (2 * P.h + 2 - (0 : ℕ) = 0) by omega,
        show ¬ (2 * P.h + 2 - (0 : ℕ) ≤ P.h + 1) by omega]
      exact immVar_eq_of rfl
        (congrArg (clustV P _) (congrArg (W.walkR β _)
          (Fin.ext (by change 2 * P.h + 2 - (2 * P.h + 2 - 0) = 0; omega)))) rfl
    · have h2 := kstPath_block_apply P W σ β (off := 2 * P.h + 3 - t.1) (by omega)
      have hq2 : (rightLayer P β t).succ = ⟨β.1 * P.L + (2 * P.h + 3 - t.1), by
          have := (rightLayer P β t).isLt; omega⟩ := Fin.ext (by simp [Fin.val_succ, hvr]; omega)
      rw [hq2, h2]
      simp only [rightEdge, rightClusterWalk, ht0, ↓reduceDIte,
        show 2 * P.h + 2 - t.1 ≠ 0 by omega, show ¬ 2 * P.h + 2 - t.1 ≤ P.h + 1 by omega,
        show 2 * P.h + 3 - t.1 ≠ 0 by omega, show ¬ 2 * P.h + 3 - t.1 ≤ P.h + 1 by omega]
      exact immVar_eq_of (congrArg (rightLayer P β) (Fin.ext (by change t.1 = t.1 - 1 + 1; omega)))
        (congrArg (clustV P _) (congrArg (W.walkR β _)
          (Fin.ext (by change 2 * P.h + 2 - (2 * P.h + 2 - t.1) = t.1; omega))))
        (congrArg (clustV P _) (congrArg (W.walkR β _)
          (Fin.ext (by change 2 * P.h + 2 - (2 * P.h + 3 - t.1) = t.1 - 1; omega))))

private theorem pathVar_mem_active {P : KSTParams r m n d} (W : KSTWitness P)
    (σ : Fin P.k → Fin P.M_bridge) {p : Fin d} (hpkl : p.1 < P.k * P.L) :
    letI : NeZero n := ⟨by have := P.hn_pos; omega⟩
    ∃ β : Fin P.k, pathVar (kstPath P W σ) p = activeToVar P W (Sum.inl (β, σ β)) ∨
      (∃ t : Fin P.h1, pathVar (kstPath P W σ) p =
        activeToVar P W (Sum.inr (Sum.inl (β, (W.bridgePair P β (σ β)).1, t)))) ∨
      (∃ t : Fin P.h1, pathVar (kstPath P W σ) p =
        activeToVar P W (Sum.inr (Sum.inr (β, (W.bridgePair P β (σ β)).2, t)))) := by
  have : NeZero n := ⟨by have := P.hn_pos; omega⟩
  have hL := P.hL_eq
  have hh : P.h + 1 = P.h1 := by have := P.hh1_pos; dsimp only [KSTParams.h]; omega
  let β : Fin P.k := ⟨p.1 / P.L, (Nat.div_lt_iff_lt_mul (by omega)).mpr hpkl⟩
  let off := p.1 % P.L
  have hoff : off < P.L := Nat.mod_lt _ (by omega)
  have hpeq : p.1 = β.1 * P.L + off := by dsimp only [β, off]; rw [mul_comm, Nat.div_add_mod]
  by_cases hleft : off ≤ P.h
  · let t : Fin P.h1 := ⟨off, by have := hh; omega⟩
    exact ⟨β, Or.inr (Or.inl ⟨t, (kstPath_edge_eq P W σ p).2.1 β t (Fin.ext hpeq)⟩)⟩
  · by_cases hbr : off = P.h + 1
    · exact ⟨β, Or.inl ((kstPath_edge_eq P W σ p).2.2.1 β (Fin.ext (by simp [bridgeLayer, hpeq, hbr]; ring)))⟩
    · let t : Fin P.h1 := ⟨2 * P.h + 2 - off, by have := hh; omega⟩
      have ht_val : t.1 = 2 * P.h + 2 - off := rfl
      exact ⟨β, Or.inr (Or.inr ⟨t, (kstPath_edge_eq P W σ p).2.2.2 β t
        (Fin.ext (by rw [hpeq]; simp only [rightLayer, ht_val]; omega))⟩)⟩

private theorem kstPath_subst_eval (F : Type) [Field F] (P : KSTParams r m n d)
    (W : KSTWitness P) (σ : Fin P.k → Fin P.M_bridge) :
    substKST F P W (tailRestrict F P (MvPolynomial.monomial (pathExp (kstPath P W σ)) (1 : F))) =
      MvPolynomial.monomial (kstMono P W σ) (1 : F) := by
  classical
  have h1 : ∀ v ∈ (pathExp (kstPath P W σ)).support, tailSetOne P v ∨ tailKeep P v := fun v hv => by
    obtain ⟨p, rfl⟩ := (mem_support_pathExp (kstPath P W σ) v).mp hv
    by_cases hpkl : p.1 < P.k * P.L
    · exact Or.inr ⟨p, hpkl, _, _, rfl⟩
    · exact Or.inl ⟨p, by omega, (kstPath_edge_eq P W σ p).1 (by omega)⟩
  rw [tailRestrict, substZeroOne_monomial_eq F (tailSetOne P) (tailKeep P) h1]
  set μ0 := (pathExp (kstPath P W σ)).filter fun v => ¬ tailSetOne P v
  have hh : P.h + 1 = P.h1 := by have := P.hh1_pos; dsimp only [KSTParams.h]; omega
  have hno : ∀ v ∈ μ0.support, keepKST P W v := fun v hv => by
    have hv' := Finsupp.mem_support_iff.mp hv; rw [Finsupp.filter_apply] at hv'
    by_cases hnt : tailSetOne P v
    · simp [hnt] at hv'
    · rw [ite_eq_left hnt] at hv'
      obtain ⟨p, rfl⟩ := (mem_support_pathExp (kstPath P W σ) v).mp (Finsupp.mem_support_iff.mpr hv')
      have hpkl : p.1 < P.k * P.L := by
        by_contra hge; exact hnt ⟨p, by omega, (kstPath_edge_eq P W σ p).1 (by omega)⟩
      obtain ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩ := pathVar_mem_active W σ hpkl <;> exact ⟨_, h.symm⟩
  rw [substKST, keepRename_monomial_eq F (keepKST P W) (gKST P W) hno]
  refine congrArg (fun m => MvPolynomial.monomial m (1 : F)) ?_; ext w
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  change (∑ v ∈ μ0.support, (Finsupp.single (gKST P W v) (μ0 v)) w) = kstMono P W σ w
  have hmem_μ0 : ∀ (p : Fin d), p.1 < P.k * P.L → pathVar (kstPath P W σ) p ∈ μ0.support := fun p hp => by
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply]
    have hnot : ¬ tailSetOne P (pathVar (kstPath P W σ) p) := by
      rintro ⟨p', hp', heq⟩; have := congrArg Fin.val (immVar_inj.mp heq).1; omega
    rw [ite_eq_left hnot, pathExp_pathVar]; exact one_ne_zero
  have hex_active : ∀ idx : KSTActiveIdx P,
      (∃ (β : Fin P.k), idx = Sum.inl (β, σ β) ∨
        (∃ t, idx = Sum.inr (Sum.inl (β, (W.bridgePair P β (σ β)).1, t))) ∨
        (∃ t, idx = Sum.inr (Sum.inr (β, (W.bridgePair P β (σ β)).2, t)))) ↔
      activeToVar P W idx ∈ μ0.support := fun idx => by
    constructor
    · rintro ⟨β, rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩⟩
      · have hpe := (kstPath_edge_eq P W σ (bridgeLayer P β)).2.2.1 β rfl
        have hlt : (bridgeLayer P β).1 < P.k * P.L := by
          have := β.isLt; have := P.hL_eq; simp only [bridgeLayer]; nlinarith
        change yVar P W β (W.bridgePair P β (σ β)) ∈ μ0.support
        rw [← hpe]; exact hmem_μ0 _ hlt
      · have hpe := (kstPath_edge_eq P W σ (leftLayer P β t)).2.1 β t rfl
        have hlt : (leftLayer P β t).1 < P.k * P.L := by
          have := β.isLt; have := t.isLt; have := P.hL_eq; have := hh; simp only [leftLayer]; nlinarith
        change leftEdge P W β (W.bridgePair P β (σ β)).1 t ∈ μ0.support
        rw [← hpe]; exact hmem_μ0 _ hlt
      · have hpe := (kstPath_edge_eq P W σ (rightLayer P β t)).2.2.2 β t rfl
        have hlt : (rightLayer P β t).1 < P.k * P.L := by
          have hβ := β.isLt; have ht : t.1 ≤ P.h := by have := t.isLt; omega
          have hsub : (rightLayer P β t).1 ≤ β.1 * P.L + (2 * P.h + 2) := by dsimp only [rightLayer]; omega
          have := P.hL_eq; nlinarith
        change rightEdge P W β (W.bridgePair P β (σ β)).2 t ∈ μ0.support
        rw [← hpe]; exact hmem_μ0 _ hlt
    · intro hmem
      have hm' := Finsupp.mem_support_iff.mp hmem; rw [Finsupp.filter_apply] at hm'
      by_cases hnt : tailSetOne P (activeToVar P W idx)
      · simp [hnt] at hm'
      · rw [ite_eq_left hnt] at hm'
        obtain ⟨p, hp⟩ := (mem_support_pathExp (kstPath P W σ) _).mp (Finsupp.mem_support_iff.mpr hm')
        have hpkl : p.1 < P.k * P.L := by
          by_contra hge; exact hnt ⟨p, by omega, hp.trans ((kstPath_edge_eq P W σ p).1 (by omega))⟩
        obtain ⟨β, h | ⟨t, h⟩ | ⟨t, h⟩⟩ := pathVar_mem_active W σ hpkl
        · exact ⟨β, Or.inl (activeToVar_inj P W (hp.trans h))⟩
        · exact ⟨β, Or.inr (Or.inl ⟨t, activeToVar_inj P W (hp.trans h)⟩)⟩
        · exact ⟨β, Or.inr (Or.inr ⟨t, activeToVar_inj P W (hp.trans h)⟩)⟩
  have h1s : ∀ v ∈ μ0.support, μ0 v = 1 := fun v hv => by
    have hv1 : pathExp (kstPath P W σ) v ≤ 1 := pathExp_le_one _ v
    have hv' := Finsupp.mem_support_iff.mp hv
    dsimp only [μ0] at hv' ⊢; rw [Finsupp.filter_apply] at hv' ⊢
    split_ifs at hv' ⊢ <;> omega
  have hsum : (∑ v ∈ μ0.support, (Finsupp.single (gKST P W v) (μ0 v)) w) =
      if ∃ v ∈ μ0.support, gKST P W v = w then 1 else 0 := by
    by_cases hw : ∃ v ∈ μ0.support, gKST P W v = w
    · obtain ⟨v, hv, rfl⟩ := hw; rw [ite_eq_left ⟨v, hv, rfl⟩, Finset.sum_eq_single v]
      · simp [h1s v hv]
      · intro v' hv' hne
        simp [show gKST P W v' ≠ gKST P W v from fun h => hne (gKST_inj_on_keep P W v' v (hno v' hv') (hno v hv) h)]
      · intro h; exact absurd hv h
    · rw [ite_eq_right hw]
      exact Finset.sum_eq_zero fun v hv => by simp [show gKST P W v ≠ w from fun h => hw ⟨v, hv, h⟩]
  rw [hsum]
  obtain ⟨idx, rfl⟩ := (activeEquiv P).surjective w
  have heqv_mem : (∃ v ∈ μ0.support, gKST P W v = activeEquiv P idx) ↔ activeToVar P W idx ∈ μ0.support := by
    refine ⟨fun ⟨v, hv, hgv⟩ => ?_, fun h => ⟨activeToVar P W idx, h, gKST_activeToVar P W idx⟩⟩
    obtain ⟨idx', rfl⟩ := hno v hv
    rw [gKST_activeToVar] at hgv
    rw [(activeEquiv P).injective hgv] at hv
    exact hv
  have hite_eq : (if ∃ v ∈ μ0.support, gKST P W v = activeEquiv P idx then (1 : ℕ) else 0) =
      if ∃ β : Fin P.k, idx = Sum.inl (β, σ β) ∨
        (∃ t, idx = Sum.inr (Sum.inl (β, (W.bridgePair P β (σ β)).1, t))) ∨
        (∃ t, idx = Sum.inr (Sum.inr (β, (W.bridgePair P β (σ β)).2, t))) then 1 else 0 := by
    by_cases hm : activeToVar P W idx ∈ μ0.support
    · rw [ite_eq_left (heqv_mem.mpr hm), ite_eq_left ((hex_active idx).mpr hm)]
    · have hL1 : ¬ ∃ v ∈ μ0.support, gKST P W v = activeEquiv P idx := fun h => hm (heqv_mem.mp h)
      have hL2 : ¬ ∃ β : Fin P.k, idx = Sum.inl (β, σ β) ∨
          (∃ t, idx = Sum.inr (Sum.inl (β, (W.bridgePair P β (σ β)).1, t))) ∨
          (∃ t, idx = Sum.inr (Sum.inr (β, (W.bridgePair P β (σ β)).2, t))) :=
        fun h => hm ((hex_active idx).mp h)
      rw [ite_eq_right hL1, ite_eq_right hL2]
  rw [hite_eq]
  have hy0_inr : ∀ z, (∑ β' : Fin P.k, Finsupp.single (yIdx P β' (σ β')) (1 : ℕ))
      (activeEquiv P (Sum.inr z)) = 0 := fun z => by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun β' _ => by simp [yIdx, (activeEquiv P).injective.eq_iff]
  rcases idx with (⟨β, j⟩) | (⟨β, u, t⟩ | ⟨β, v, t⟩)
  · have hnoL : activeEquiv P (Sum.inl (β, j)) ∉ kstLeadSet P W σ := by
      simp only [kstLeadSet, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, not_exists, not_and]
      rintro β' _ (⟨t, _, h⟩ | ⟨t, _, h⟩) <;> exact absurd ((activeEquiv P).injective h) (by simp)
    have hy : (∑ β' : Fin P.k, Finsupp.single (yIdx P β' (σ β')) (1 : ℕ)) (activeEquiv P (Sum.inl (β, j))) =
        if j = σ β then 1 else 0 := by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single β]
      · simp only [Finsupp.single_apply, yIdx, (activeEquiv P).injective.eq_iff, Sum.inl.injEq,
          Prod.mk.injEq, true_and]
        by_cases hj : j = σ β
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      · intro β' _ hne; simp [yIdx, (activeEquiv P).injective.eq_iff, hne]
      · intro h; exact absurd (Finset.mem_univ β) h
    simp only [kstMono, Finsupp.add_apply, hy, subsetMono_apply, hnoL, ↓reduceIte, add_zero]
    by_cases hj : j = σ β
    · subst hj; simp only [↓reduceIte]; rw [ite_eq_left ⟨β, Or.inl rfl⟩]
    · simp only [hj, ↓reduceIte]
      rw [ite_eq_right (by
        rintro ⟨β', (h | ⟨_, h⟩ | ⟨_, h⟩)⟩ <;> simp at h; rcases h with ⟨rfl, rfl⟩; exact hj rfl)]
  · simp only [kstMono, Finsupp.add_apply, hy0_inr _, zero_add, subsetMono_apply]
    have hmemL : activeEquiv P (Sum.inr (Sum.inl (β, u, t))) ∈ kstLeadSet P W σ ↔
        u = (W.bridgePair P β (σ β)).1 := by
      simp only [kstLeadSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      refine ⟨fun ⟨β', h⟩ => ?_, fun hu => by subst hu; exact ⟨β, Or.inl ⟨t, rfl⟩⟩⟩
      rcases h with ⟨t', h⟩ | ⟨t', h⟩
      · rcases (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj ((activeEquiv P).injective h)))) with ⟨rfl, rfl, _⟩; rfl
      · exact absurd ((activeEquiv P).injective h) (by simp)
    simp only [hmemL]
    by_cases hu : u = (W.bridgePair P β (σ β)).1
    · subst hu; simp only [↓reduceIte]; rw [ite_eq_left ⟨β, Or.inr (Or.inl ⟨t, rfl⟩)⟩]
    · simp only [hu, ↓reduceIte]; rw [ite_eq_right (by
        rintro ⟨β', (h | ⟨t', h⟩ | ⟨t', h⟩)⟩ <;> simp at h; rcases h with ⟨rfl, hu', _⟩; exact hu hu')]
  · simp only [kstMono, Finsupp.add_apply, hy0_inr _, zero_add, subsetMono_apply]
    have hmemR : activeEquiv P (Sum.inr (Sum.inr (β, v, t))) ∈ kstLeadSet P W σ ↔
        v = (W.bridgePair P β (σ β)).2 := by
      simp only [kstLeadSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      refine ⟨fun ⟨β', h⟩ => ?_, fun hv => by subst hv; exact ⟨β, Or.inr ⟨t, rfl⟩⟩⟩
      rcases h with ⟨t', h⟩ | ⟨t', h⟩
      · exact absurd ((activeEquiv P).injective h) (by simp)
      · rcases (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj ((activeEquiv P).injective h)))) with ⟨rfl, rfl, _⟩; rfl
    simp only [hmemR]
    by_cases hv : v = (W.bridgePair P β (σ β)).2
    · subst hv; simp only [↓reduceIte]; rw [ite_eq_left ⟨β, Or.inr (Or.inr ⟨t, rfl⟩)⟩]
    · simp only [hv, ↓reduceIte]; rw [ite_eq_right (by
        rintro ⟨β', (h | ⟨t', h⟩ | ⟨t', h⟩)⟩ <;> simp at h; rcases h with ⟨rfl, hv', _⟩; exact hv hv')]

private theorem kstPath_inj (P : KSTParams r m n d) (W : KSTWitness P) :
    Function.Injective (kstPath P W) := by
  intro σ₁ σ₂ heq
  ext1 β
  have h1 := (kstPath_edge_eq P W σ₁ (bridgeLayer P β)).2.2.1 β rfl
  have h2 := (kstPath_edge_eq P W σ₂ (bridgeLayer P β)).2.2.1 β rfl
  rw [heq] at h1
  have hyd := activeToVar_inj P W (a₁ := Sum.inl (β, σ₁ β)) (a₂ := Sum.inl (β, σ₂ β))
    (h1.symm.trans h2)
  exact (Prod.mk.inj (Sum.inl.inj hyd)).2

private theorem imm_survive_eq_kstPath (P : KSTParams r m n d) (W : KSTWitness P)
    {π : Fin (d + 1) → Fin n}
    (himm : letI : NeZero n := ⟨by have := P.hn_pos; omega⟩; IsIMMPath π)
    (htail : letI : NeZero n := ⟨by have := P.hn_pos; omega⟩
      ∀ p : Fin d, P.k * P.L ≤ p.1 → π p.castSucc = 0 ∧ π p.succ = 0)
    (hact : ∀ p : Fin d, p.1 < P.k * P.L → keepKST P W (pathVar π p)) :
    ∃ σ : Fin P.k → Fin P.M_bridge, π = kstPath P W σ := by
  have : NeZero n := ⟨by have := P.hn_pos; omega⟩
  have hh : P.h + 1 = P.h1 := by have := P.hh1_pos; dsimp only [KSTParams.h]; omega
  have hbr_ex : ∀ β : Fin P.k, ∃ j : Fin P.M_bridge,
      pathVar π (bridgeLayer P β) = yVar P W β (W.bridgePair P β j) := fun β => by
    have hlt : (bridgeLayer P β).1 < P.k * P.L := by
      have := β.isLt; have := P.hL_eq; simp only [bridgeLayer]; nlinarith
    obtain ⟨idx, hidx⟩ := hact (bridgeLayer P β) hlt
    rcases idx with (⟨β', j⟩) | (⟨β', u, t⟩ | ⟨β', v, t⟩)
    · have hl := (immVar_inj.mp hidx).1
      have hv : β'.1 * P.L + (P.h + 1) = β.1 * P.L + (P.h + 1) := by
        have := congrArg Fin.val hl; simp only [bridgeLayer] at this; omega
      have hL := P.hL_eq; have hβ : β' = β := Fin.ext (blk_inj_L (by omega) (by omega) hv).1
      subst hβ; exact ⟨j, hidx.symm⟩
    · obtain ⟨_, _, hl⟩ := leftEdge_layer P W β' u t
      exact absurd (immVar_inj.mp (hidx.symm.trans hl)).1.symm (leftLayer_ne_bridge P β' β t)
    · obtain ⟨_, _, hr⟩ := rightEdge_layer P W β' v t
      exact absurd (immVar_inj.mp (hidx.symm.trans hr)).1.symm (rightLayer_ne_bridge P β' β t)
  choose σ hσ using hbr_ex
  refine ⟨σ, funext fun q => ?_⟩
  by_cases hq : q.1 < P.k * P.L
  · have hL0 : 0 < P.L := by rw [KSTParams.L]; omega
    let β : Fin P.k := ⟨q.1 / P.L, (Nat.div_lt_iff_lt_mul hL0).mpr hq⟩
    let off := q.1 % P.L
    have hoff : off < P.L := Nat.mod_lt _ hL0
    have hqeq : q.1 = β.1 * P.L + off := by dsimp only [β, off]; rw [mul_comm, Nat.div_add_mod]
    have hq_cast : q = ⟨β.1 * P.L + off, by have := q.isLt; omega⟩ := Fin.ext hqeq
    rw [hq_cast, kstPath_block_apply P W σ β hoff]
    have hL := P.hL_eq
    have hleft_match : ∀ t : Fin P.h1, ∃ u : Fin P.n0p,
        pathVar π (leftLayer P β t) = leftEdge P W β u t := fun t => by
      have hlt : (leftLayer P β t).1 < P.k * P.L := by
        have hβ := β.isLt; have ht : t.1 < P.h + 1 := by have := t.isLt; omega
        dsimp only [leftLayer]; nlinarith only [hL, hβ, ht]
      obtain ⟨idx, hidx⟩ := hact (leftLayer P β t) hlt
      rcases idx with (⟨β', j⟩) | (⟨β', u, t'⟩ | ⟨β', v, t'⟩)
      · exact absurd (immVar_inj.mp hidx).1.symm (leftLayer_ne_bridge P β β' t)
      · obtain ⟨_, _, hl⟩ := leftEdge_layer P W β' u t'
        obtain ⟨hβ, ht⟩ := leftLayer_inj P (immVar_inj.mp (hidx.symm.trans hl)).1.symm
        subst hβ; subst ht; exact ⟨u, hidx.symm⟩
      · obtain ⟨_, _, hr⟩ := rightEdge_layer P W β' v t'
        exact absurd (immVar_inj.mp (hidx.symm.trans hr)).1 (leftLayer_ne_rightLayer P β β' t t')
    have hright_match : ∀ t : Fin P.h1, ∃ v : Fin P.n0p,
        pathVar π (rightLayer P β t) = rightEdge P W β v t := fun t => by
      have hlt : (rightLayer P β t).1 < P.k * P.L := by
        have hβ : β.1 + 1 ≤ P.k := β.isLt; have ht : t.1 ≤ P.h := by have := t.isLt; omega
        have hsub : (rightLayer P β t).1 ≤ β.1 * P.L + (2 * P.h + 2) := by dsimp only [rightLayer]; omega
        nlinarith only [hL, hβ, hsub]
      obtain ⟨idx, hidx⟩ := hact (rightLayer P β t) hlt
      rcases idx with (⟨β', j⟩) | (⟨β', u, t'⟩ | ⟨β', v, t'⟩)
      · exact absurd (immVar_inj.mp hidx).1.symm (rightLayer_ne_bridge P β β' t)
      · obtain ⟨_, _, hl⟩ := leftEdge_layer P W β' u t'
        exact absurd (immVar_inj.mp (hidx.symm.trans hl)).1.symm (leftLayer_ne_rightLayer P β' β t' t)
      · obtain ⟨_, _, hr⟩ := rightEdge_layer P W β' v t'
        obtain ⟨hβ, ht⟩ := rightLayer_inj P (immVar_inj.mp (hidx.symm.trans hr)).1.symm
        subst hβ; subst ht; exact ⟨v, hidx.symm⟩
    by_cases h0 : off = 0
    · rw [dite_eq_left h0]
      obtain ⟨u, hu⟩ := hleft_match ⟨0, P.hh1_pos⟩
      simp only [pathVar, leftEdge, leftClusterWalk, ↓reduceDIte] at hu
      have hq0 : q = (leftLayer P β ⟨0, P.hh1_pos⟩).castSucc := Fin.ext (by simp [leftLayer, hqeq, h0])
      rw [← hq_cast, hq0, (immVar_inj.mp hu).2.1]
    · by_cases h1 : off ≤ P.h + 1
      · rw [dite_eq_right h0, dite_eq_left h1]
        have hL_ind : ∀ δ m (hm1 : 1 ≤ m) (hm2 : m ≤ P.h + 1), P.h + 1 - m = δ →
            ∀ qm : Fin (d + 1), qm.1 = β.1 * P.L + m →
              π qm = clustV P (W.goodL β (W.bridgePair P β (σ β)).1)
                (W.walkL β (W.bridgePair P β (σ β)).1 ⟨m - 1, by omega⟩) := by
          intro δ; induction δ with
          | zero =>
              intro m hm1 hm2 hdm qm hqmv
              have hm : m = P.h + 1 := by omega
              subst hm; have hbr := hσ β; simp only [pathVar, yVar] at hbr
              have hqm : qm = (bridgeLayer P β).castSucc := Fin.ext (by simp [bridgeLayer, hqmv]; ring)
              rw [hqm, (immVar_inj.mp hbr).2.1]
              congr 2
          | succ δ' ih =>
              intro m hm1 hm2 hdm qm hqmv
              have hm_lt : m < P.h + 1 := by omega
              let t2 : Fin P.h1 := ⟨m, by omega⟩
              obtain ⟨u2, hu2⟩ := hleft_match t2
              have ht2_ne : t2.1 ≠ 0 := by dsimp only [t2]; omega
              simp only [pathVar, leftEdge, leftClusterWalk, ht2_ne, ↓reduceDIte] at hu2
              have hqm_c : qm = (leftLayer P β t2).castSucc := Fin.ext (by simp [leftLayer, t2, hqmv])
              have hih := ih (m + 1) (by omega) (by omega) (by omega) (leftLayer P β t2).succ
                (by simp [leftLayer, t2]; ring)
              rw [(immVar_inj.mp hu2).2.2] at hih
              have hu_eq := (W.goodL β).injective (clustV_inj P hih).1; subst hu_eq
              rw [hqm_c, (immVar_inj.mp hu2).2.1]
        exact hL_ind (P.h + 1 - off) off (by omega) h1 rfl ⟨β.1 * P.L + off, by have := q.isLt; omega⟩ rfl
      · rw [dite_eq_right h0, dite_eq_right h1]
        have hR_ind : ∀ δ m (hm1 : P.h + 2 ≤ m) (hm2 : m ≤ 2 * P.h + 2), m - (P.h + 2) = δ →
            ∀ qm : Fin (d + 1), qm.1 = β.1 * P.L + m →
              π qm = clustV P (W.goodR β (W.bridgePair P β (σ β)).2)
                (W.walkR β (W.bridgePair P β (σ β)).2 ⟨2 * P.h + 2 - m, by omega⟩) := by
          intro δ; induction δ with
          | zero =>
              intro m hm1 hm2 hdm qm hqmv
              have hm : m = P.h + 2 := by omega
              subst hm; have hbr := hσ β; simp only [pathVar, yVar] at hbr
              have hqm : qm = (bridgeLayer P β).succ := Fin.ext (by simp [bridgeLayer, hqmv]; ring)
              rw [hqm, (immVar_inj.mp hbr).2.2]
              congr 2; exact Fin.ext (by dsimp only; omega)
          | succ δ' ih =>
              intro m hm1 hm2 hdm qm hqmv
              have hm_gt : P.h + 2 < m := by omega
              let t1 : Fin P.h1 := ⟨2 * P.h + 2 - m + 1, by omega⟩
              obtain ⟨v1, hv1⟩ := hright_match t1
              have ht1_ne : t1.1 ≠ 0 := by dsimp only [t1]; omega
              simp only [pathVar, rightEdge, rightClusterWalk, ht1_ne, ↓reduceDIte] at hv1
              have hqm_s : qm = (rightLayer P β t1).succ := by
                ext; simp only [Fin.val_succ, rightLayer, t1, hqmv]; omega
              have hih := ih (m - 1) (by omega) (by omega) (by omega) (rightLayer P β t1).castSucc
                (by simp only [Fin.val_castSucc, rightLayer, t1]; omega)
              rw [(immVar_inj.mp hv1).2.1] at hih
              have hv_eq := (W.goodR β).injective (clustV_inj P hih).1; subst hv_eq
              rw [hqm_s, (immVar_inj.mp hv1).2.2]
              congr 2
        exact hR_ind (off - (P.h + 2)) off (by omega) (by omega) rfl ⟨β.1 * P.L + off, by have := q.isLt; omega⟩ rfl
  · by_cases hql : q = Fin.last d
    · subst hql
      have hk0 : kstPath P W σ (Fin.last d) = 0 :=
        (kstPath_zero_at_mult P W σ (Or.inr P.hkL_le_d)).trans (Fin.ext (by simp))
      rw [himm.2, hk0]
    · have hqd : q.1 < d := by have := q.isLt; have : q.1 ≠ d := fun h => hql (Fin.ext h); omega
      let p : Fin d := ⟨q.1, hqd⟩
      have hp : q = p.castSucc := rfl
      have hpk : P.k * P.L ≤ p.1 := by dsimp only [p]; omega
      have hk0 : kstPath P W σ p.castSucc = 0 :=
        (kstPath_zero_at_mult P W σ (Or.inr hpk)).trans (Fin.ext (by simp))
      rw [hp, (htail p hpk).1, hk0]

/-- Exact surviving sum expansion `gPolyKST F P W = ∑ σ, x^{kstMono σ}`. -/
theorem gPolyKST_eq_sum (F : Type) [Field F] (P : KSTParams r m n d) (W : KSTWitness P) :
    gPolyKST F P W = ∑ σ : Fin P.k → Fin P.M_bridge, MvPolynomial.monomial (kstMono P W σ) (1 : F) := by
  classical
  have : NeZero n := ⟨by have := P.hn_pos; omega⟩
  rw [gPolyKST, immPoly_eq_sum_paths F n d, map_sum, map_sum]
  have hterm : ∀ π : Fin (d + 1) → Fin n,
      substKST F P W (tailRestrict F P (if IsIMMPath π then MvPolynomial.monomial (pathExp π) (1 : F) else 0)) =
      if ∃ σ, π = kstPath P W σ then substKST F P W (tailRestrict F P (MvPolynomial.monomial (pathExp π) (1 : F)))
      else 0 := fun π => by
    by_cases himm : IsIMMPath π
    · rw [ite_eq_left himm]
      by_cases hex : ∃ σ, π = kstPath P W σ
      · rw [ite_eq_left hex]
      · rw [ite_eq_right hex]
        by_cases h1 : ∀ v ∈ (pathExp π).support, tailSetOne P v ∨ tailKeep P v
        · rw [tailRestrict, substZeroOne_monomial_eq F (tailSetOne P) (tailKeep P) h1]
          set μ0 := (pathExp π).filter fun v => ¬ tailSetOne P v
          by_cases h2 : ∀ v ∈ μ0.support, keepKST P W v
          · exfalso
            have htail : ∀ p : Fin d, P.k * P.L ≤ p.1 → π p.castSucc = 0 ∧ π p.succ = 0 := fun p hp => by
              have hm : pathVar π p ∈ (pathExp π).support := by
                rw [Finsupp.mem_support_iff, pathExp_pathVar]; exact one_ne_zero
              rcases h1 _ hm with ⟨p', hp', heq⟩ | ⟨p', hp', _, _, heq⟩
              · have := immVar_inj.mp heq; exact ⟨this.2.1, this.2.2⟩
              · have := (immVar_inj.mp heq).1; omega
            have hact : ∀ p : Fin d, p.1 < P.k * P.L → keepKST P W (pathVar π p) := fun p hp => h2 _ (by
              rw [Finsupp.mem_support_iff, Finsupp.filter_apply, ite_eq_left
                (fun ⟨p', hp', heq⟩ => by have := (immVar_inj.mp heq).1; omega), pathExp_pathVar]
              exact one_ne_zero)
            exact hex (imm_survive_eq_kstPath P W himm htail hact)
          · push Not at h2; exact keepRename_monomial_of_killed F (keepKST P W) (gKST P W) h2 1
        · push Not at h1; rw [tailRestrict, substZeroOne_monomial_of_killed F (tailSetOne P) (tailKeep P) h1, map_zero]
    · rw [ite_eq_right himm, map_zero, map_zero, ite_eq_right]
      rintro ⟨σ, rfl⟩; exact himm (kstPath_isIMMPath P W σ)
  simp_rw [hterm]; rw [← Finset.sum_filter]
  have heq_set : Finset.univ.filter (fun π : Fin (d + 1) → Fin n => ∃ σ, π = kstPath P W σ) =
      (Finset.univ : Finset (Fin P.k → Fin P.M_bridge)).image (kstPath P W) := by
    ext π; simp [Finset.mem_image, eq_comm]
  rw [heq_set, Finset.sum_image (fun _ _ _ _ h => kstPath_inj P W h)]
  exact Finset.sum_congr rfl fun σ _ => kstPath_subst_eval F P W σ

private theorem kstMono_eq_setExp (P : KSTParams r m n d) (W : KSTWitness P)
    (σ : Fin P.k → Fin P.M_bridge) :
    kstMono P W σ = setExp ((Finset.univ.image fun β : Fin P.k => yIdx P β (σ β)) ∪
      kstLeadSet P W σ) := by
  ext w; rw [kstMono, Finsupp.add_apply, setExp_apply, subsetMono_apply, Finsupp.finsetSum_apply]
  have hy : (∑ β : Fin P.k, Finsupp.single (yIdx P β (σ β)) 1 w) =
      if w ∈ Finset.univ.image (fun β : Fin P.k => yIdx P β (σ β)) then 1 else 0 := by
    by_cases hw : ∃ β : Fin P.k, yIdx P β (σ β) = w
    · obtain ⟨β, rfl⟩ := hw
      rw [ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ β)), Finset.sum_eq_single β]
      · simp
      · intro β' _ hne; simp [yIdx, (activeEquiv P).injective.eq_iff, hne]
      · intro h; exact absurd (Finset.mem_univ β) h
    · rw [ite_eq_right (by simp [Finset.mem_image]; exact fun β h => hw ⟨β, h⟩)]
      exact Finset.sum_eq_zero fun β _ => by simp [show yIdx P β (σ β) ≠ w from fun h => hw ⟨β, h⟩]
  rw [hy]
  by_cases h1 : w ∈ Finset.univ.image (fun β : Fin P.k => yIdx P β (σ β)) <;>
    by_cases h2 : w ∈ kstLeadSet P W σ
  · exfalso; obtain ⟨β₁, _, rfl⟩ := Finset.mem_image.mp h1
    simp only [kstLeadSet, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at h2
    rcases h2 with ⟨β₂, _, ⟨t, _, h⟩ | ⟨t, _, h⟩⟩ <;> exact absurd ((activeEquiv P).injective h) (by simp)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Projecting `Y`-derivatives along `σ` isolates the `Z`-lead monomial `z^{kstLeadSet σ}`. -/
theorem sigmaY_ldv_gPolyKST (F : Type) [Field F] (P : KSTParams r m n d) (W : KSTWitness P)
    (σ : Fin P.k → Fin P.M_bridge) :
    sigmaY F (isYKST P) (ldv F (List.ofFn fun β : Fin P.k => yIdx P β (σ β)) (gPolyKST F P W)) =
      MvPolynomial.monomial (subsetMono (kstLeadSet P W σ)) (1 : F) := by
  classical
  rw [gPolyKST_eq_sum]
  have hsum : ldv F (List.ofFn fun β : Fin P.k => yIdx P β (σ β))
      (∑ σ' : Fin P.k → Fin P.M_bridge, MvPolynomial.monomial (kstMono P W σ') (1 : F)) =
      ∑ σ' : Fin P.k → Fin P.M_bridge, ldv F (List.ofFn fun β : Fin P.k => yIdx P β (σ β))
        (MvPolynomial.monomial (kstMono P W σ') (1 : F)) := by
    have haux : ∀ s : Finset (Fin P.k → Fin P.M_bridge),
        ldv F (List.ofFn fun β : Fin P.k => yIdx P β (σ β))
          (∑ σ' ∈ s, MvPolynomial.monomial (kstMono P W σ') (1 : F)) =
        ∑ σ' ∈ s, ldv F (List.ofFn fun β : Fin P.k => yIdx P β (σ β))
          (MvPolynomial.monomial (kstMono P W σ') (1 : F)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, ldv_add, ih, Finset.sum_insert ha]
    exact haux _
  have hnodup : (List.ofFn fun β : Fin P.k => yIdx P β (σ β)).Nodup := by
    rw [List.nodup_ofFn]; exact fun β₁ β₂ h => (Prod.mk.inj (Sum.inl.inj ((activeEquiv P).injective h))).1
  have htoFinset : (List.ofFn fun β : Fin P.k => yIdx P β (σ β)).toFinset =
      Finset.univ.image (fun β : Fin P.k => yIdx P β (σ β)) := by ext x; simp [List.mem_toFinset, List.mem_ofFn]
  have hterm : ∀ σ' : Fin P.k → Fin P.M_bridge,
      ldv F (List.ofFn fun β : Fin P.k => yIdx P β (σ β))
        (MvPolynomial.monomial (kstMono P W σ') (1 : F)) =
      if σ' = σ then MvPolynomial.monomial (subsetMono (kstLeadSet P W σ)) (1 : F) else 0 := fun σ' => by
    rw [kstMono_eq_setExp P W σ']
    change ldv F (List.ofFn fun β : Fin P.k => yIdx P β (σ β))
      (mlMono F ((Finset.univ.image fun β => yIdx P β (σ' β)) ∪ kstLeadSet P W σ')) = _
    rw [ldv_mlMono]
    by_cases hσ : σ' = σ
    · subst hσ
      have hsub : ∀ i ∈ List.ofFn fun β : Fin P.k => yIdx P β (σ' β),
          i ∈ (Finset.univ.image fun β : Fin P.k => yIdx P β (σ' β)) ∪ kstLeadSet P W σ' := fun i hi => by
        rw [List.mem_ofFn] at hi; obtain ⟨β, rfl⟩ := hi
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))
      rw [ite_eq_left ⟨hnodup, hsub⟩, ite_eq_left rfl, htoFinset]
      have hsdiff : ((Finset.univ.image fun β : Fin P.k => yIdx P β (σ' β)) ∪ kstLeadSet P W σ') \
          (Finset.univ.image fun β : Fin P.k => yIdx P β (σ' β)) = kstLeadSet P W σ' := by
        refine Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun x hx1 hx2 => ?_)
        obtain ⟨β₁, _, rfl⟩ := Finset.mem_image.mp hx1
        simp only [kstLeadSet, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at hx2
        rcases hx2 with ⟨β₂, _, ⟨t, _, h⟩ | ⟨t, _, h⟩⟩ <;> exact absurd ((activeEquiv P).injective h) (by simp)
      rw [hsdiff, mlMono]; congr 1
    · have hne : ¬ ((List.ofFn fun β : Fin P.k => yIdx P β (σ β)).Nodup ∧
          ∀ i ∈ List.ofFn fun β : Fin P.k => yIdx P β (σ β),
          i ∈ (Finset.univ.image fun β : Fin P.k => yIdx P β (σ' β)) ∪ kstLeadSet P W σ') := by
        rintro ⟨_, hall⟩; apply hσ; ext1 β
        rcases Finset.mem_union.mp (hall (yIdx P β (σ β)) (List.mem_ofFn.mpr ⟨β, rfl⟩)) with hy | hz
        · obtain ⟨β', _, h⟩ := Finset.mem_image.mp hy
          rcases Prod.mk.inj (Sum.inl.inj ((activeEquiv P).injective h)) with ⟨rfl, he⟩
          exact he
        · exfalso; simp only [kstLeadSet, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at hz
          rcases hz with ⟨β', _, ⟨t, _, h⟩ | ⟨t, _, h⟩⟩ <;> exact absurd ((activeEquiv P).injective h) (by simp)
      rw [ite_eq_right hne, ite_eq_right hσ]
  rw [hsum]; simp_rw [hterm]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ σ), sigmaY, zeroOutVar_monomial_of_forall]
  intro v hv
  have hmem : v ∈ kstLeadSet P W σ := by
    by_contra hnv; rw [Finsupp.mem_support_iff, subsetMono_apply, ite_eq_right hnv] at hv; exact hv rfl
  simp only [kstLeadSet, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at hmem
  rcases hmem with ⟨β, _, ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩⟩
  · exact not_isYKST_zLIdx P β _ t
  · exact not_isYKST_zRIdx P β _ t

/-- Blockwise disagreement `diffCount σ' σ` contributes at least `P.h1` new lead `Z`-variables. -/
theorem kstLeadSet_sdiff_card_ge (P : KSTParams r m n d) (W : KSTWitness P)
    (σ' σ : Fin P.k → Fin P.M_bridge) :
    P.h1 * diffCount σ' σ ≤ (kstLeadSet P W σ \ kstLeadSet P W σ').card := by
  classical
  let D := Finset.univ.filter fun β : Fin P.k => σ' β ≠ σ β
  let f : Fin P.k × Fin P.h1 → Fin P.nTot := fun x =>
    if (W.bridgePair P x.1 (σ x.1)).1 ≠ (W.bridgePair P x.1 (σ' x.1)).1 then
      zLIdx P x.1 (W.bridgePair P x.1 (σ x.1)).1 x.2
    else
      zRIdx P x.1 (W.bridgePair P x.1 (σ x.1)).2 x.2
  have hinj : Set.InjOn f ↑(D ×ˢ (Finset.univ : Finset (Fin P.h1))) := by
    rintro ⟨β₁, t₁⟩ _ ⟨β₂, t₂⟩ _ h; dsimp only [f] at h
    split_ifs at h with h1 h2
    · have := (activeEquiv P).injective h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at this; exact Prod.ext this.1 this.2.2
    · exact absurd ((activeEquiv P).injective h) (by simp)
    · exact absurd ((activeEquiv P).injective h) (by simp)
    · have := (activeEquiv P).injective h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at this; exact Prod.ext this.1 this.2.2
  have hsub : (D ×ˢ (Finset.univ : Finset (Fin P.h1))).image f ⊆ kstLeadSet P W σ \ kstLeadSet P W σ' := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hv
    obtain ⟨⟨β, t⟩, hβ, rfl⟩ := hv
    have hne : σ' β ≠ σ β := (Finset.mem_filter.mp hβ).2
    have hpair_ne : W.bridgePair P β (σ β) ≠ W.bridgePair P β (σ' β) := fun h => hne (W.bridgePair_inj P β h).symm
    rw [Finset.mem_sdiff]; dsimp only [f]; split_ifs with hu
    · refine ⟨Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _, Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩, ?_⟩
      simp only [kstLeadSet, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, not_exists, not_and]
      rintro β' _ (⟨t', _, he⟩ | ⟨t', _, he⟩)
      · have := (activeEquiv P).injective he; simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at this
        rcases this with ⟨rfl, hu', _⟩; exact hu hu'.symm
      · exact absurd ((activeEquiv P).injective he) (by simp)
    · have hv_ne : (W.bridgePair P β (σ β)).2 ≠ (W.bridgePair P β (σ' β)).2 :=
        fun hv' => hpair_ne (Prod.ext (not_not.mp hu) hv')
      refine ⟨Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩, ?_⟩
      simp only [kstLeadSet, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, not_exists, not_and]
      rintro β' _ (⟨t', _, he⟩ | ⟨t', _, he⟩)
      · exact absurd ((activeEquiv P).injective he) (by simp)
      · have := (activeEquiv P).injective he; simp only [Sum.inr.injEq, Prod.mk.injEq] at this
        rcases this with ⟨rfl, hv', _⟩; exact hv_ne hv'.symm
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
  rw [mul_comm]; exact hcard

/-- **SSP lower bound for `gPolyKST F P W`:** for every shift `ℓ`,
`M_bridge^k · C(nZ + ℓ, nZ) ≤ sspDim F (isYKST P) P.k ℓ (gPolyKST F P W) · (1 + M_bridge · (ℓ / (nZ + ℓ))^{h1})^k`. -/
theorem sspDim_gPolyKST_lb (F : Type) [Field F] (P : KSTParams r m n d) (W : KSTWitness P) (ℓ : ℕ) :
    ((P.M_bridge : ℚ) ^ P.k) * (Nat.choose (P.nZ + ℓ) P.nZ : ℚ) ≤
      (sspDim F (isYKST P) P.k ℓ (gPolyKST F P W) : ℚ) *
        (1 + (P.M_bridge : ℚ) * ((ℓ : ℚ) / ((P.nZ : ℚ) + ℓ)) ^ P.h1) ^ P.k := by
  classical
  have hZpos : 1 ≤ (ZVars (isYKST P)).card := by rw [card_ZVars_isYKST]; exact P.hnZ_pos
  set q : ℚ := (ℓ : ℚ) / ((P.nZ : ℚ) + ℓ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    have hnz : (0 : ℚ) ≤ P.nZ := Nat.cast_nonneg _
    rw [div_le_one (by have := P.hnZ_pos; positivity)]
    linarith
  let A : (Fin P.k → Fin P.M_bridge) → Finset (Fin P.nTot →₀ ℕ) := fun σ =>
    (monosLE (ZVars (isYKST P)) ℓ).image (fun μ => μ + subsetMono (kstLeadSet P W σ))
  set U := Finset.univ.biUnion A
  have hU_le : U.card ≤ sspDim F (isYKST P) P.k ℓ (gPolyKST F P W) := by
    let idx := (Finset.univ : Finset (Fin P.k → Fin P.M_bridge)) ×ˢ monosLE (ZVars (isYKST P)) ℓ
    let gen : (Fin P.k → Fin P.M_bridge) × (Fin P.nTot →₀ ℕ) → MvPolynomial (Fin P.nTot) F :=
      fun p => MvPolynomial.monomial p.2 (1 : F) * sigmaY F (isYKST P)
        (ldv F (List.ofFn fun β : Fin P.k => yIdx P β (p.1 β)) (gPolyKST F P W))
    let lm : (Fin P.k → Fin P.M_bridge) × (Fin P.nTot →₀ ℕ) → (Fin P.nTot →₀ ℕ) :=
      fun p => p.2 + subsetMono (kstLeadSet P W p.1)
    have hU_eq : U = idx.image lm := by
      ext ν; simp only [U, A, idx, lm, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_product]
      exact ⟨fun ⟨σ, μ, hμ, h⟩ => ⟨(σ, μ), hμ, h⟩, fun ⟨⟨σ, μ⟩, hμ, h⟩ => ⟨σ, μ, hμ, h⟩⟩
    rw [hU_eq]
    refine sspDim_ge_card_lexLeadingMonomials F (isYKST P) P.k ℓ (gPolyKST F P W) idx gen ?_ lm ?_
    · rintro ⟨σ, μ⟩ hp
      exact monomial_mul_sigmaY_ldv_mem_sspSpace F (isYKST P)
        (fun β => ⟨yIdx P β (σ β), isYKST_yIdx P β (σ β)⟩) (Finset.mem_product.mp hp).2 (gPolyKST F P W)
    · rintro ⟨σ, μ⟩ _
      show PNP.KayalShiftedPDDetPermLB.IsLexLeading (gen (σ, μ)) (μ + subsetMono (kstLeadSet P W σ))
      dsimp only [gen]; rw [sigmaY_ldv_gPolyKST, MvPolynomial.monomial_mul_monomial, one_mul]
      exact isOrderLeading_monomial _ _
  have hcs := PNP.KayalShiftedPDDetPermLB.finset_biUnion_card_cauchy_schwarz A
  set Cb : ℚ := (Nat.choose (P.nZ + ℓ) P.nZ : ℚ) with hCb
  have hCb_pos : 0 < Cb := by rw [hCb]; exact_mod_cast Nat.choose_pos (by omega)
  have hcardA : ∀ σ, ((A σ).card : ℚ) = Cb := fun σ => by
    rw [card_zShiftedCone (ZVars (isYKST P)) (kstLeadSet P W σ) ℓ, card_ZVars_isYKST]
  have hcard_pi : (Finset.univ : Finset (Fin P.k → Fin P.M_bridge)).card = P.M_bridge ^ P.k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hsumA : (∑ σ : Fin P.k → Fin P.M_bridge, ((A σ).card : ℚ)) = (P.M_bridge : ℚ) ^ P.k * Cb := by
    simp_rw [hcardA]; rw [Finset.sum_const, hcard_pi, nsmul_eq_mul, Nat.cast_pow]
  have hrow : ∀ σ : Fin P.k → Fin P.M_bridge,
      (∑ σ' : Fin P.k → Fin P.M_bridge, ((A σ ∩ A σ').card : ℚ)) ≤
        Cb * (1 + (P.M_bridge : ℚ) * q ^ P.h1) ^ P.k := fun σ =>
    calc (∑ σ', ((A σ ∩ A σ').card : ℚ)) ≤ ∑ σ', Cb * q ^ (kstLeadSet P W σ' \ kstLeadSet P W σ).card :=
          Finset.sum_le_sum fun σ' _ => by
            have h := card_zShiftedCone_inter_le_rat hZpos (kstLeadSet P W σ) (kstLeadSet P W σ') ℓ
            rwa [card_ZVars_isYKST] at h
      _ ≤ ∑ σ', Cb * (q ^ P.h1) ^ diffCount σ σ' := Finset.sum_le_sum fun σ' _ => by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (kstLeadSet_sdiff_card_ge P W σ σ')) hCb_pos.le
      _ = Cb * ∑ σ', (q ^ P.h1) ^ diffCount σ σ' := by rw [Finset.mul_sum]
      _ ≤ Cb * (1 + (P.M_bridge : ℚ) * q ^ P.h1) ^ P.k :=
          mul_le_mul_of_nonneg_left (sum_pow_diffCount_le _ (by positivity) σ) hCb_pos.le
  have hsumInter : (∑ σ, ∑ σ', ((A σ ∩ A σ').card : ℚ)) ≤
      (P.M_bridge : ℚ) ^ P.k * Cb * (1 + (P.M_bridge : ℚ) * q ^ P.h1) ^ P.k :=
    calc (∑ σ, ∑ σ', ((A σ ∩ A σ').card : ℚ))
        ≤ ∑ _σ : Fin P.k → Fin P.M_bridge, Cb * (1 + (P.M_bridge : ℚ) * q ^ P.h1) ^ P.k :=
          Finset.sum_le_sum fun σ _ => hrow σ
      _ = _ := by rw [Finset.sum_const, hcard_pi, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
  rw [hsumA] at hcs
  have hcomb := hcs.trans (mul_le_mul (by exact_mod_cast hU_le) hsumInter
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hfac_pos : (0 : ℚ) < (P.M_bridge : ℚ) ^ P.k * Cb := by have : 1 ≤ P.M_bridge := P.M_bridge_pos; positivity
  have hres := le_of_mul_le_mul_right (by linarith [sq ((P.M_bridge : ℚ) ^ P.k * Cb)] :
      ((P.M_bridge : ℚ) ^ P.k * Cb) * ((P.M_bridge : ℚ) ^ P.k * Cb) ≤
      ((sspDim F (isYKST P) P.k ℓ (gPolyKST F P W) : ℚ) *
        (1 + (P.M_bridge : ℚ) * q ^ P.h1) ^ P.k) * ((P.M_bridge : ℚ) ^ P.k * Cb)) hfac_pos
  simpa only [q] using hres

end KSTBlockPoly

/-! ## Section 5: Unconditional Non-Homogeneous Multi-`r`-ic Depth-4 Lower Bound -/

section MainTheorem

/-- Clean binomial-sum upper bound (`1 ≤ k ≤ A`): `nSmall A k ≤ (6 · A / k)^k` in `ℚ`. -/
private theorem nSmall_le_six_mul_div_pow {A k : ℕ} (hk : 1 ≤ k) (hkA : k ≤ A) :
    (nSmall A k : ℚ) ≤ (6 * (A : ℚ) / (k : ℚ)) ^ k := by
  have hk_pos : (0 : ℚ) < k := by exact_mod_cast hk
  have hA_pos : (0 : ℚ) < A := by exact_mod_cast (by omega : 0 < A)
  have hka : (k : ℚ) / A ≤ 1 := (div_le_one hA_pos).mpr (by exact_mod_cast hkA)
  have h01 : 0 ≤ (k : ℚ) / A := by positivity
  have hsum : (nSmall A k : ℚ) * ((k : ℚ) / A) ^ k ≤ (1 + (k : ℚ) / A) ^ A := by
    rw [nSmall]; push_cast; rw [Finset.sum_mul]
    calc ∑ j ∈ Finset.range (k + 1), (A.choose j : ℚ) * ((k : ℚ) / A) ^ k
        ≤ ∑ j ∈ Finset.range (k + 1), (A.choose j : ℚ) * ((k : ℚ) / A) ^ j := Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h01 hka (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
            (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (A + 1), (A.choose j : ℚ) * ((k : ℚ) / A) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
      _ = (1 + (k : ℚ) / A) ^ A := by
          rw [add_comm 1 ((k : ℚ) / A), add_pow]
          exact Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
  set q := A / k
  have hq1 : 1 ≤ q := Nat.div_pos hkA hk
  have hA_lt : A ≤ k * (q + 1) := by have := Nat.lt_mul_div_succ A hk; dsimp only [q] at this ⊢; omega
  have hkq_le : k * q ≤ A := by rw [mul_comm]; exact Nat.div_mul_le_self A k
  have hbase_le : 1 + (k : ℚ) / A ≤ ((q : ℚ) + 1) / q := by
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq1
    have hkA_q : (k : ℚ) / A ≤ 1 / (q : ℚ) := by rw [div_le_div_iff₀ hA_pos hq_pos, one_mul]; exact_mod_cast hkq_le
    have : ((q : ℚ) + 1) / q = 1 + 1 / (q : ℚ) := by field_simp
    linarith
  have hq_pow : (((q : ℚ) + 1) / q) ^ (q + 1) ≤ 6 := by
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq1
    have h1 := succ_div_pow_le_three q
    have h2 : ((q : ℚ) + 1) / q ≤ 2 := by rw [div_le_iff₀ hq_pos]; exact_mod_cast (by omega : q + 1 ≤ 2 * q)
    rw [pow_succ]; nlinarith [show (0 : ℚ) ≤ (((q : ℚ) + 1) / q) ^ q from by positivity]
  have hpow_le : (1 + (k : ℚ) / A) ^ A ≤ 6 ^ k := by
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq1
    have h1 : (1 : ℚ) ≤ ((q : ℚ) + 1) / q := by rw [le_div_iff₀ hq_pos]; linarith
    calc (1 + (k : ℚ) / A) ^ A ≤ (((q : ℚ) + 1) / q) ^ A := pow_le_pow_left₀ (by positivity) hbase_le A
      _ ≤ (((q : ℚ) + 1) / q) ^ (k * (q + 1)) := pow_le_pow_right₀ h1 hA_lt
      _ = ((((q : ℚ) + 1) / q) ^ (q + 1)) ^ k := by rw [mul_comm, pow_mul]
      _ ≤ 6 ^ k := pow_le_pow_left₀ (by positivity) hq_pow k
  have hka_pos : (0 : ℚ) < ((k : ℚ) / A) ^ k := by positivity
  calc (nSmall A k : ℚ) = ((nSmall A k : ℚ) * ((k : ℚ) / A) ^ k) * ((A : ℚ) / k) ^ k := by
        rw [mul_assoc, ← mul_pow, show ((k : ℚ) / A) * ((A : ℚ) / k) = 1 from by field_simp, one_pow, mul_one]
    _ ≤ 6 ^ k * ((A : ℚ) / k) ^ k := mul_le_mul_of_nonneg_right (hsum.trans hpow_le) (by positivity)
    _ = (6 * (A : ℚ) / (k : ℚ)) ^ k := by rw [← mul_pow]; congr 1; ring

private theorem exists_good_shift_kst (N M h : ℕ) (hM4 : 4 ≤ M) (hh : 1 ≤ h)
    (hNh : (M : ℚ) ≤ (((N : ℚ) + h) / h) ^ h) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (M : ℚ) ≤ (((N : ℚ) + ℓ) / ℓ) ^ h ∧ (((N : ℚ) + ℓ) / ℓ) ^ h ≤ 3 * M := by
  classical
  let R : ℕ → ℚ := fun ℓ => (((N : ℚ) + ℓ) / ℓ) ^ h
  have hex : ∃ j : ℕ, R (j + 1) < M := by
    refine ⟨N * h - 1, ?_⟩
    have hN0 : 1 ≤ N := by
      by_contra h0; push Not at h0; have hNzero : N = 0 := by omega
      subst hNzero
      have hhh : ((h : ℚ) / h) = 1 := div_self (by exact_mod_cast (by omega : h ≠ 0))
      simp only [CharP.cast_eq_zero, zero_add, hhh, one_pow] at hNh
      linarith [show (4 : ℚ) ≤ M from by exact_mod_cast hM4]
    have hj : ((N * h - 1 + 1 : ℕ) : ℚ) = (N : ℚ) * h := by
      rw [Nat.sub_add_cancel (Nat.mul_pos hN0 hh)]; push_cast; ring
    have hNq : (0 : ℚ) < N := by exact_mod_cast hN0
    have hhq : (0 : ℚ) < h := by exact_mod_cast hh
    have hval : ((N : ℚ) + (N : ℚ) * h) / ((N : ℚ) * h) = ((h : ℚ) + 1) / h := by field_simp; ring
    show (((N : ℚ) + ((N * h - 1 + 1 : ℕ) : ℚ)) / ((N * h - 1 + 1 : ℕ) : ℚ)) ^ h < M
    rw [hj, hval]
    have h3 := succ_div_pow_le_three h
    have hn4 : (4 : ℚ) ≤ M := by exact_mod_cast hM4
    linarith
  set j₀ := Nat.find hex
  have hspec : R (j₀ + 1) < M := Nat.find_spec hex
  have hmin : ∀ j < j₀, ¬ R (j + 1) < M := fun j hj => Nat.find_min hex hj
  have hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ h → (M : ℚ) ≤ R j := fun j hj1 hjh => by
    have hjq : (0 : ℚ) < j := by exact_mod_cast hj1
    have hhq : (0 : ℚ) < h := by exact_mod_cast hh
    have hbase : ((N : ℚ) + h) / h ≤ ((N : ℚ) + j) / j := by
      rw [add_div, div_self hhq.ne', add_div, div_self hjq.ne', add_le_add_iff_right]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) hjq (by exact_mod_cast hjh : (j : ℚ) ≤ h)
    exact hNh.trans (pow_le_pow_left₀ (by positivity) hbase h)
  have hhj₀ : h ≤ j₀ := by
    by_contra hlt; push Not at hlt; exact absurd hspec (not_lt.mpr (hsmall (j₀ + 1) (by omega) (by omega)))
  refine ⟨j₀, by omega, ?_, ?_⟩
  · have := hmin (j₀ - 1) (by omega); rw [not_lt, show j₀ - 1 + 1 = j₀ by omega] at this; exact this
  · have hj₀q : (0 : ℚ) < j₀ := by exact_mod_cast (by omega : 0 < j₀)
    have hbase : ((N : ℚ) + j₀) / j₀ ≤
        (((j₀ : ℚ) + 1) / j₀) * (((N : ℚ) + (j₀ + 1 : ℕ)) / (j₀ + 1 : ℕ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hj₀q (by positivity)]
      push_cast; have : (0 : ℚ) ≤ N := Nat.cast_nonneg N; nlinarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase h
    rw [mul_pow] at hpow
    have h3 : ((((j₀ : ℚ) + 1) / j₀) ^ h) ≤ (((j₀ : ℚ) + 1) / j₀) ^ j₀ :=
      pow_le_pow_right₀ (by rw [le_div_iff₀ hj₀q]; linarith : (1 : ℚ) ≤ ((j₀ : ℚ) + 1) / j₀) hhj₀
    calc R j₀ ≤ 3 * R (j₀ + 1) := hpow.trans (mul_le_mul_of_nonneg_right (h3.trans (succ_div_pow_le_three j₀))
          (by positivity))
      _ ≤ 3 * M := by linarith

/-- Core contradiction for `KST '16/'18`: no multi-`r`-ic depth-4 circuit `Φ` of size
`< b^{τ + 1} / 4` can compute `IMM_{n, d}`. -/
theorem kst_contradiction_of_size_lt (F : Type) [Field F] {r m n d : ℕ} (P : KSTParams r m n d)
    (Φ : D4Circuit F (Fin (d * (n * n)))) (hΦ : D4Circuit.HasIndegBound r Φ)
    (heval : letI : NeZero n := ⟨by have := P.hn_pos; omega⟩; Φ.eval = immPoly F n d)
    (hsize : 4 * Φ.size < P.b ^ (P.tau + 1)) : False := by
  classical
  have : NeZero n := ⟨by have := P.hn_pos; omega⟩
  set Φ1 := Φ.mapAlg (tailRestrict F P)
  have hΦ1_indeg : D4Circuit.HasIndegBound r Φ1 := D4Circuit.mapAlg_substZeroOne_hasIndegBound hΦ _ _
  have hbm1 : Φ1.bottomMonos.card ≤ Φ.bottomMonos.card := by
    refine le_trans (Finset.card_le_card
        (t := Φ.bottomMonos.image fun μ => μ.filter fun v => ¬ tailSetOne P v) ?_) Finset.card_image_le
    intro ν hν
    obtain ⟨G, hG, Q, hQ, hνQ⟩ := (D4Circuit.mem_bottomMonos Φ1 ν).mp hν
    obtain ⟨G₀, hG₀, rfl⟩ := D4Circuit.mem_mapAlg_gates hG
    obtain ⟨Q₀, hQ₀, rfl⟩ := List.mem_map.mp hQ
    rw [MvPolynomial.as_sum Q₀, map_sum] at hνQ
    obtain ⟨μ, hμ, hμν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hνQ)
    by_cases hno : ∀ v ∈ μ.support, tailSetOne P v ∨ tailKeep P v
    · rw [tailRestrict, substZeroOne_monomial_eq F (tailSetOne P) (tailKeep P) hno] at hμν
      obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμν)
      exact Finset.mem_image_of_mem _ ((D4Circuit.mem_bottomMonos Φ μ).2 ⟨G₀, hG₀, Q₀, hQ₀, hμ⟩)
    · push Not at hno
      rw [tailRestrict, substZeroOne_monomial_of_killed F (tailSetOne P) (tailKeep P) hno] at hμν
      simp at hμν
  have hbad_card : 4 * (Φ1.bottomMonos.filter fun μ => P.tau + 1 ≤ μ.support.card).card < P.b ^ (P.tau + 1) :=
    calc 4 * (Φ1.bottomMonos.filter fun μ => P.tau + 1 ≤ μ.support.card).card
        ≤ 4 * Φ1.bottomMonos.card := Nat.mul_le_mul_left 4 (Finset.card_filter_le _ _)
      _ ≤ 4 * Φ.bottomMonos.card := Nat.mul_le_mul_left 4 hbm1
      _ ≤ 4 * Φ.size := Nat.mul_le_mul_left 4 (Nat.le_add_left _ _)
      _ < P.b ^ (P.tau + 1) := hsize
  obtain ⟨ω, goodL, goodR, walkL, walkR, bridgePairs, hkill, hLk, hRk, hbrc, hbrk⟩ :=
    exists_good_kst_zeroKeep P (Φ1.bottomMonos.filter fun μ => P.tau + 1 ≤ μ.support.card)
      (fun μ hμ => (Finset.mem_filter.mp hμ).2) hbad_card
  let W : KSTWitness P := ⟨ω, goodL, goodR, walkL, walkR, bridgePairs, hLk, hRk, hbrc, hbrk⟩
  set Φ2 := Φ1.mapAlg (zeroOutVar F (zeroKeep P.hb_pos W.ω))
  have hΦ2_indeg : D4Circuit.HasIndegBound r Φ2 := D4Circuit.zeroOutCircuit_hasIndegBound hΦ1_indeg _
  have hΦ2_supp : ∀ G ∈ Φ2.gates, ∀ Q ∈ G.factors, Q ∈ suppLe F P.tau := fun G hG Q hQ => by
    obtain ⟨G₀, hG₀, rfl⟩ := D4Circuit.mem_mapAlg_gates hG
    obtain ⟨Q₀, hQ₀, rfl⟩ := List.mem_map.mp hQ
    refine zeroOutVar_mem_suppLe (zeroKeep P.hb_pos W.ω) Q₀ fun μ hμ => ?_
    by_cases hμτ : μ.support.card ≤ P.tau
    · exact Or.inl hμτ
    · exact Or.inr (hkill μ (Finset.mem_filter.mpr ⟨(Φ1.mem_bottomMonos μ).2 ⟨G₀, hG₀, Q₀, hQ₀, hμ⟩, by omega⟩))
  set Φ3 := Φ2.mapAlg (substKST F P W)
  have hΦ3_indeg : D4Circuit.HasIndegBound r Φ3 :=
    D4Circuit.mapAlg_keepRename_hasIndegBound hΦ2_indeg (keepKST P W) (gKST P W) (gKST_inj_on_keep P W)
  have hΦ3_supp : ∀ G ∈ Φ3.gates, ∀ Q ∈ G.factors, Q ∈ suppLe F P.tau := fun G hG Q hQ => by
    obtain ⟨G₀, hG₀, rfl⟩ := D4Circuit.mem_mapAlg_gates hG; obtain ⟨Q₀, hQ₀, rfl⟩ := List.mem_map.mp hQ
    exact keepRename_mem_suppLe F _ _ (hΦ2_supp G₀ hG₀ Q₀ hQ₀)
  have hΦ3_eval : Φ3.eval = gPolyKST F P W := by
    rw [D4Circuit.mapAlg_eval, D4Circuit.mapAlg_eval, D4Circuit.mapAlg_eval, heval, substKST_zeroOutVar]; rfl
  have hM4 : 4 ≤ P.M_bridge := by
    have h4 := P.n0p_sq_le_four_b_M_bridge; have hb := P.hb_ge_8192
    have h6 : P.b ^ 6 ≤ P.n0p ^ 2 :=
      calc P.b ^ 6 = (P.b ^ 3) ^ 2 := by ring
        _ ≤ P.n0p ^ 2 := Nat.pow_le_pow_left P.b_pow_three_le_n0p 2
    have h16_5 : 16 ≤ P.b ^ 5 := (by norm_num : 16 ≤ 8192).trans (hb.trans (Nat.le_self_pow (by omega) P.b))
    have h16 : 16 * P.b ≤ P.b ^ 6 := calc 16 * P.b ≤ P.b ^ 5 * P.b := Nat.mul_le_mul_right _ h16_5
                                       _ = P.b ^ 6 := by ring
    nlinarith only [h4, h16.trans h6, hb]
  have hM_le_shift : (P.M_bridge : ℚ) ≤ (((P.nZ : ℚ) + P.h1) / P.h1) ^ P.h1 := by
    have hMn : P.M_bridge ≤ P.n0p ^ 2 := by rw [KSTParams.M_bridge]; exact Nat.div_le_self _ _
    have hn0Z : P.n0p ≤ P.nZ / P.h1 := by
      have : P.nZ / P.h1 = 2 * P.k * P.n0p := by
        rw [KSTParams.nZ, show 2 * P.k * P.h1 * P.n0p = P.h1 * (2 * P.k * P.n0p) by ring,
          Nat.mul_div_right _ P.hh1_pos]
      rw [this]; exact Nat.le_mul_of_pos_left _ (by have := P.hk1; omega)
    have hh8 : 8 ≤ P.h1 := by have := P.hr; have := P.htau1; unfold KSTParams.h1; nlinarith
    have hNat : P.M_bridge ≤ (P.nZ / P.h1 + 1) ^ P.h1 :=
      hMn.trans ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ P.h1)))
    have hrat1 : ((P.nZ / P.h1 + 1 : ℕ) : ℚ) ≤ ((P.nZ : ℚ) + P.h1) / P.h1 := by
      have hhpos : (0 : ℚ) < P.h1 := by exact_mod_cast P.hh1_pos
      rw [le_div_iff₀ hhpos]
      have hdivq : ((P.nZ / P.h1 : ℕ) : ℚ) * P.h1 ≤ P.nZ := by exact_mod_cast Nat.div_mul_le_self P.nZ P.h1
      push_cast; linarith
    exact (by exact_mod_cast hNat : (P.M_bridge : ℚ) ≤ _).trans (pow_le_pow_left₀ (by positivity) hrat1 P.h1)
  obtain ⟨ℓ, hℓ1, hlo, hhi⟩ := exists_good_shift_kst P.nZ P.M_bridge P.h1 hM4 P.hh1_pos hM_le_shift
  have hLB := sspDim_gPolyKST_lb F P W ℓ
  have hUB := D4Circuit.sspDim_le_of_hasIndegBound_suppLe F (isYKST P) Φ3 hΦ3_indeg hΦ3_supp P.k ℓ
  rw [hΦ3_eval, card_ZVars_isYKST, ← mul_assoc P.k, P.hh1_mul_tau] at hUB
  have hgates : Φ3.numGates ≤ Φ.size := by
    rw [D4Circuit.mapAlg_numGates, D4Circuit.mapAlg_numGates, D4Circuit.mapAlg_numGates]; exact Nat.le_add_right _ _
  have hns_le : (nSmall (r * P.nZ) P.k : ℚ) ≤ (192 * (r : ℚ) ^ 2 * P.k * P.n0p / 2) ^ P.k := by
    have hkA : P.k ≤ r * P.nZ := by
      rw [KSTParams.nZ]
      have hkh : 1 ≤ 2 * P.h1 * P.n0p := by
        have h2 := P.hh1_pos; have h3 := P.n0p_ge_4096; nlinarith only [h2, h3]
      calc P.k = 1 * (P.k * 1) := by ring
        _ ≤ r * (P.k * (2 * P.h1 * P.n0p)) :=
            Nat.mul_le_mul P.hr (Nat.mul_le_mul_left P.k hkh)
        _ = r * (2 * P.k * P.h1 * P.n0p) := by ring
    refine (nSmall_le_six_mul_div_pow P.hk1 hkA).trans (pow_le_pow_left₀ (by positivity) ?_ P.k)
    have hZ_eq : (P.nZ : ℚ) = 2 * P.k * P.h1 * P.n0p := by unfold KSTParams.nZ; push_cast; ring
    have hh1_eq : (P.h1 : ℚ) = 8 * r * P.tau := by unfold KSTParams.h1; push_cast; ring
    have htau_le : (P.tau : ℚ) ≤ P.k := by rw [P.hk_eq_8tau]; push_cast; linarith
    have hk_pos : (0 : ℚ) < P.k := by exact_mod_cast P.hk1
    calc (6 * ((r * P.nZ : ℕ) : ℚ) / P.k)
        = 96 * (r : ℚ) ^ 2 * P.tau * P.n0p := by push_cast; rw [hZ_eq, hh1_eq]; field_simp; ring
      _ ≤ 96 * (r : ℚ) ^ 2 * P.k * P.n0p := by gcongr
      _ = 192 * (r : ℚ) ^ 2 * P.k * P.n0p / 2 := by ring
  set Q : ℚ := ((P.nZ : ℚ) + ℓ) / ℓ
  have hℓq : (0 : ℚ) < ℓ := by exact_mod_cast hℓ1
  have hQpos : 0 < Q := by have : (0 : ℚ) ≤ P.nZ := Nat.cast_nonneg _; positivity
  have hCb_pos : (0 : ℚ) < Nat.choose (P.nZ + ℓ) P.nZ := by exact_mod_cast Nat.choose_pos (by omega)
  have hq : (ℓ : ℚ) / ((P.nZ : ℚ) + ℓ) = Q⁻¹ := by rw [inv_div]
  have hfac2 : (1 + (P.M_bridge : ℚ) * ((ℓ : ℚ) / ((P.nZ : ℚ) + ℓ)) ^ P.h1) ^ P.k ≤ 2 ^ P.k := by
    refine pow_le_pow_left₀ (by positivity) ?_ P.k
    rw [hq, inv_pow, ← div_eq_mul_inv]
    linarith [(div_le_one (by positivity)).mpr hlo]
  have hch := choose_shift_le_rat P.nZ ℓ hℓ1 (m * P.h1)
  have hUB_q : (sspDim F (isYKST P) P.k ℓ (gPolyKST F P W) : ℚ) ≤
      (Φ.size : ℚ) * (192 * (r : ℚ) ^ 2 * P.k * P.n0p / 2) ^ P.k *
        (Q ^ (m * P.h1) * (Nat.choose (P.nZ + ℓ) P.nZ : ℚ)) := by
    have h1 : (sspDim F (isYKST P) P.k ℓ (gPolyKST F P W) : ℚ) ≤
        (Φ.size : ℚ) * ((nSmall (r * P.nZ) P.k : ℚ) * (Nat.choose (P.nZ + ℓ + m * P.h1) P.nZ : ℚ)) := by
      rw [← add_assoc P.nZ ℓ] at hUB
      exact_mod_cast (hUB.trans (Nat.mul_le_mul_right _ hgates))
    refine h1.trans (calc (Φ.size : ℚ) * ((nSmall (r * P.nZ) P.k : ℚ) * (Nat.choose (P.nZ + ℓ + m * P.h1) P.nZ : ℚ))
        ≤ (Φ.size : ℚ) * ((192 * (r : ℚ) ^ 2 * P.k * P.n0p / 2) ^ P.k *
            (Q ^ (m * P.h1) * (Nat.choose (P.nZ + ℓ) P.nZ : ℚ))) := by gcongr
      _ = _ := by ring)
  have hmain : (P.M_bridge : ℚ) ^ P.k ≤
      (Φ.size : ℚ) * (192 * (r : ℚ) ^ 2 * P.k * P.n0p) ^ P.k * Q ^ (m * P.h1) := by
    have hmul : (P.M_bridge : ℚ) ^ P.k * (Nat.choose (P.nZ + ℓ) P.nZ : ℚ) ≤
        ((Φ.size : ℚ) * (192 * (r : ℚ) ^ 2 * P.k * P.n0p / 2) ^ P.k * Q ^ (m * P.h1) * 2 ^ P.k) *
          (Nat.choose (P.nZ + ℓ) P.nZ : ℚ) :=
      hLB.trans (calc (sspDim F (isYKST P) P.k ℓ (gPolyKST F P W) : ℚ) *
            (1 + (P.M_bridge : ℚ) * ((ℓ : ℚ) / ((P.nZ : ℚ) + ℓ)) ^ P.h1) ^ P.k
          ≤ ((Φ.size : ℚ) * (192 * (r : ℚ) ^ 2 * P.k * P.n0p / 2) ^ P.k *
              (Q ^ (m * P.h1) * (Nat.choose (P.nZ + ℓ) P.nZ : ℚ))) * 2 ^ P.k :=
            mul_le_mul hUB_q hfac2 (by positivity) (by positivity)
        _ = _ := by ring)
    calc (P.M_bridge : ℚ) ^ P.k ≤ (Φ.size : ℚ) * (192 * (r : ℚ) ^ 2 * P.k * P.n0p / 2) ^ P.k *
          Q ^ (m * P.h1) * 2 ^ P.k := le_of_mul_le_mul_right hmul hCb_pos
      _ = (Φ.size : ℚ) * ((192 * (r : ℚ) ^ 2 * P.k * P.n0p / 2) * 2) ^ P.k * Q ^ (m * P.h1) := by rw [mul_pow]; ring
      _ = _ := by ring
  have h8th : (P.M_bridge : ℚ) ^ (8 * P.k) ≤
      (Φ.size : ℚ) ^ 8 * (192 * (r : ℚ) ^ 2 * P.k * P.n0p) ^ (8 * P.k) * (3 * P.M_bridge) ^ P.k := by
    have hpow8 := pow_le_pow_left₀ (by positivity) hmain 8
    have hQm : (Q ^ (m * P.h1)) ^ 8 ≤ (3 * (P.M_bridge : ℚ)) ^ P.k := by
      rw [← pow_mul, show m * P.h1 * 8 = P.h1 * (8 * m) by ring, show (8 * m) = P.k from rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hhi P.k
    calc (P.M_bridge : ℚ) ^ (8 * P.k) = ((P.M_bridge : ℚ) ^ P.k) ^ 8 := by rw [← pow_mul]; ring_nf
      _ ≤ ((Φ.size : ℚ) * (192 * (r : ℚ) ^ 2 * P.k * P.n0p) ^ P.k * Q ^ (m * P.h1)) ^ 8 := hpow8
      _ = (Φ.size : ℚ) ^ 8 * (192 * (r : ℚ) ^ 2 * P.k * P.n0p) ^ (8 * P.k) * (Q ^ (m * P.h1)) ^ 8 := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm P.k 8]
      _ ≤ _ := mul_le_mul_of_nonneg_left hQm (by positivity)
  have hcancelM : (P.M_bridge : ℚ) ^ (7 * P.k) ≤
      (Φ.size : ℚ) ^ 8 * (192 * (r : ℚ) ^ 2 * P.k * P.n0p) ^ (8 * P.k) * 3 ^ P.k := by
    have hMp : (0 : ℚ) < (P.M_bridge : ℚ) ^ P.k := by have : 1 ≤ P.M_bridge := P.M_bridge_pos; positivity
    have h1 : (P.M_bridge : ℚ) ^ (7 * P.k) * (P.M_bridge : ℚ) ^ P.k ≤
        ((Φ.size : ℚ) ^ 8 * (192 * (r : ℚ) ^ 2 * P.k * P.n0p) ^ (8 * P.k) * 3 ^ P.k) *
          (P.M_bridge : ℚ) ^ P.k :=
      calc (P.M_bridge : ℚ) ^ (7 * P.k) * (P.M_bridge : ℚ) ^ P.k
          = (P.M_bridge : ℚ) ^ (8 * P.k) := by rw [← pow_add]; ring_nf
        _ ≤ _ := h8th
        _ = _ := by rw [mul_pow]; ring
    exact le_of_mul_le_mul_right h1 hMp
  have hnatM : P.M_bridge ^ (7 * P.k) ≤ Φ.size ^ 8 * (192 * r ^ 2 * P.k * P.n0p) ^ (8 * P.k) * 3 ^ P.k := by
    exact_mod_cast hcancelM
  have hcontr : P.n0p ^ (14 * P.k) ≤
      3 ^ P.k * Φ.size ^ 8 * (192 * r ^ 2 * P.k) ^ (8 * P.k) * (4 * P.b) ^ (7 * P.k) * P.n0p ^ (8 * P.k) :=
    calc P.n0p ^ (14 * P.k) = (P.n0p ^ 2) ^ (7 * P.k) := by rw [← pow_mul]; ring_nf
      _ ≤ (4 * P.b * P.M_bridge) ^ (7 * P.k) := Nat.pow_le_pow_left P.n0p_sq_le_four_b_M_bridge _
      _ = P.M_bridge ^ (7 * P.k) * (4 * P.b) ^ (7 * P.k) := by rw [mul_pow]; ring
      _ ≤ (Φ.size ^ 8 * (192 * r ^ 2 * P.k * P.n0p) ^ (8 * P.k) * 3 ^ P.k) * (4 * P.b) ^ (7 * P.k) :=
          Nat.mul_le_mul_right _ hnatM
      _ = _ := by rw [mul_pow]; ring
  have hn0p_pos : 0 < P.n0p ^ (8 * P.k) := Nat.pow_pos (by have := P.n0p_ge_4096; omega)
  have h6k : P.n0p ^ (6 * P.k) ≤
      3 ^ P.k * Φ.size ^ 8 * (192 * r ^ 2 * P.k) ^ (8 * P.k) * (4 * P.b) ^ (7 * P.k) := by
    refine Nat.le_of_mul_le_mul_right ?_ hn0p_pos
    calc P.n0p ^ (6 * P.k) * P.n0p ^ (8 * P.k) = P.n0p ^ (14 * P.k) := by
          rw [← pow_add]; ring_nf
      _ ≤ _ := hcontr
  have h3_192 : 3 ^ P.k * (192 * r ^ 2 * P.k) ^ (8 * P.k) ≤ (256 * r ^ 2 * P.k) ^ (8 * P.k) := by
    have hnum : 3 * 192 ^ 8 ≤ 256 ^ 8 := by norm_num
    calc 3 ^ P.k * (192 * r ^ 2 * P.k) ^ (8 * P.k) = (3 * 192 ^ 8) ^ P.k * (r ^ 2 * P.k) ^ (8 * P.k) := by
          rw [mul_assoc 192, mul_pow, pow_mul 192 8 P.k, ← mul_assoc (3 ^ P.k), ← mul_pow]
      _ ≤ (256 ^ 8) ^ P.k * (r ^ 2 * P.k) ^ (8 * P.k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hnum P.k)
      _ = (256 ^ (8 * P.k)) * (r ^ 2 * P.k) ^ (8 * P.k) := by rw [← pow_mul 256 8 P.k]
      _ = (256 * (r ^ 2 * P.k)) ^ (8 * P.k) := by rw [← mul_pow]
      _ = (256 * r ^ 2 * P.k) ^ (8 * P.k) := by ring
  have hΦ_lt : Φ.size ^ 8 ≤ (P.b ^ (P.tau + 1)) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have hfinal : P.n0p ^ (6 * P.k) ≤
      768 * (P.b ^ (P.tau + 1)) ^ 8 * (256 * r ^ 2 * P.k) ^ (8 * P.k) * (4 * P.b) ^ (7 * P.k) :=
    calc P.n0p ^ (6 * P.k) ≤ Φ.size ^ 8 * (3 ^ P.k * (192 * r ^ 2 * P.k) ^ (8 * P.k)) * (4 * P.b) ^ (7 * P.k) := by
          linarith [show 3 ^ P.k * Φ.size ^ 8 * (192 * r ^ 2 * P.k) ^ (8 * P.k) * (4 * P.b) ^ (7 * P.k) =
            Φ.size ^ 8 * (3 ^ P.k * (192 * r ^ 2 * P.k) ^ (8 * P.k)) * (4 * P.b) ^ (7 * P.k) by ring]
      _ ≤ (P.b ^ (P.tau + 1)) ^ 8 * (256 * r ^ 2 * P.k) ^ (8 * P.k) * (4 * P.b) ^ (7 * P.k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hΦ_lt h3_192)
      _ ≤ 768 * ((P.b ^ (P.tau + 1)) ^ 8 * (256 * r ^ 2 * P.k) ^ (8 * P.k) * (4 * P.b) ^ (7 * P.k)) :=
          Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by ring
  exact absurd hfinal (not_le_of_gt P.n0p_pow_headroom)

/-- **Unconditional non-homogeneous multi-`r`-ic depth-4 lower bound (`KST '16/'18`) on `D4Circuit`:**
every `D4Circuit` with syntactic individual degree bound `HasIndegBound r` (with NO homogeneity,
bottom-degree, or pure-`Y` fan-in bound) computing `IMM_{n,d}` has size at least `b^{τ+1}/4`. -/
theorem kst_imm_multiric_b_pow_lb (F : Type) [Field F] {r m n d : ℕ} (P : KSTParams r m n d)
    (Φ : D4Circuit F (Fin (d * (n * n)))) (hΦ : D4Circuit.HasIndegBound r Φ)
    (heval : letI : NeZero n := ⟨by have := P.hn_pos; omega⟩; Φ.eval = immPoly F n d) :
    P.b ^ (P.tau + 1) ≤ 4 * Φ.size := by
  by_contra hlt; push Not at hlt
  exact kst_contradiction_of_size_lt F P Φ hΦ heval hlt

/-- **`SigmaPiSigmaPi` form of the `KST '16/'18` multi-`r`-ic depth-4 lower bound.** -/
theorem kst_imm_multiric_depth4_lb (F : Type) [Field F] {r m n d : ℕ} (P : KSTParams r m n d)
    (C : SigmaPiSigmaPi F (d * (n * n))) (hC : SigmaPiSigmaPi.HasIndegBound r C)
    (heval : letI : NeZero n := ⟨by have := P.hn_pos; omega⟩; C.eval = immPoly F n d) :
    P.b ^ (P.tau + 1) ≤ 4 * (D4Circuit.ofSigmaPiSigmaPi C).size := by
  have : NeZero n := ⟨by have := P.hn_pos; omega⟩
  refine kst_imm_multiric_b_pow_lb F P _ (D4Circuit.ofSigmaPiSigmaPi_hasIndegBound C hC) ?_
  rwa [D4Circuit.ofSigmaPiSigmaPi_eval]

/-- Constructive `KSTParams` constructor from explicit `(r, m, n, d)` threshold inequalities. -/
def mkKSTParams {r m n d : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hd : 8 * m * (2 * (8 * r * m) + 1) ≤ d)
    (hn : 128 * (8 * m) * (1024 * r ^ 2 * (8 * m)) ^ 4 ≤ n) : KSTParams r m n d where
  hr := hr
  hm := hm
  hd := hd
  hb_bound := by
    have hdiv : (1024 * r ^ 2 * (8 * m)) ^ 4 ≤ n / (128 * (8 * m)) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith only [hn])
    have h1 : (1024 * r ^ 2 * (8 * m)) ^ 2 ≤ Nat.sqrt (n / (128 * (8 * m))) :=
      Nat.le_sqrt.mpr (by calc ((1024 * r ^ 2 * (8 * m)) ^ 2) * ((1024 * r ^ 2 * (8 * m)) ^ 2)
        = (1024 * r ^ 2 * (8 * m)) ^ 4 := by ring
        _ ≤ n / (128 * (8 * m)) := hdiv)
    exact Nat.le_sqrt.mpr (by calc (1024 * r ^ 2 * (8 * m)) * (1024 * r ^ 2 * (8 * m))
      = (1024 * r ^ 2 * (8 * m)) ^ 2 := by ring
      _ ≤ Nat.sqrt (n / (128 * (8 * m))) := h1)

/-- **Closed-form unconditional `KST '16/'18` lower bound (`n^{Ω(√(d/r))}`):**
over every field `F`, for all `r ≥ 1`, `m ≥ 1`, `d ≥ 8 m (16 r m + 1)`, and
`n ≥ 128 · (8 m) · (1024 r² (8 m))⁴`, every non-homogeneous multi-`r`-ic `SigmaPiSigmaPi` circuit
computing `IMM_{n, d}` satisfies `(n / (16384 m)) ^ (m + 1) ≤ (4 · size)⁴`. -/
theorem kst_multiric_depth4_closed_form_lb (F : Type) [Field F] {r m n d : ℕ}
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hd : 8 * m * (2 * (8 * r * m) + 1) ≤ d)
    (hn : 128 * (8 * m) * (1024 * r ^ 2 * (8 * m)) ^ 4 ≤ n)
    (C : SigmaPiSigmaPi F (d * (n * n))) (hC : SigmaPiSigmaPi.HasIndegBound r C)
    (heval : letI : NeZero n := ⟨by have := (mkKSTParams hr hm hd hn).hn_pos; omega⟩; C.eval = immPoly F n d) :
    (n / (16384 * m)) ^ (m + 1) ≤ (4 * (D4Circuit.ofSigmaPiSigmaPi C).size) ^ 4 := by
  let P := mkKSTParams hr hm hd hn
  have hlb := kst_imm_multiric_depth4_lb F P C hC heval
  have hn_lt : n / (128 * P.k) < 16 * P.b ^ 4 := P.n_div_lt_sixteen_b_pow_four
  have h1 : n < 128 * P.k * (16 * P.b ^ 4) := by
    have hk0 : 0 < 128 * P.k := by have := P.hk1; omega
    have := Nat.lt_mul_div_succ n hk0
    nlinarith only [this, hn_lt]
  have h2 : n / (16384 * m) ≤ P.b ^ 4 := by
    refine Nat.div_le_of_le_mul ?_
    have hk : P.k = 8 * m := rfl
    rw [hk] at h1; linarith
  have htau : P.tau = m := rfl
  calc (n / (16384 * m)) ^ (m + 1)
      ≤ (P.b ^ 4) ^ (m + 1) := Nat.pow_le_pow_left h2 _
    _ = (P.b ^ (P.tau + 1)) ^ 4 := by rw [htau, ← pow_mul, ← pow_mul, mul_comm 4 (m + 1)]
    _ ≤ (4 * (D4Circuit.ofSigmaPiSigmaPi C).size) ^ 4 := Nat.pow_le_pow_left hlb 4

end MainTheorem

end PNP.KSTMultiRicDepth4IMMLowerBound

