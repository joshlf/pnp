/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KSTMultiRicDepth4IMMLowerBound
import PNP.SWPartialDerivativeLinearRankCore
import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Real.Basic

/-!
# Shifted Partial Derivatives, Block Grouping, and Affine Pruning (`KST '16` Core)

This module develops the field-independent algebraic core of Neeraj Kayal, Chandan Saha, and
Sébastien Tavenas (*An Almost Cubic Lower Bound for Depth Three Arithmetic Circuits*, *ICALP* 2016,
LIPIcs **55**:33:1–15, `doi:10.4230/LIPIcs.ICALP.2016.33`; full version ECCC TR16-006):

1. **Shifted Partial-Derivative Invariance (`Lemma 21`, Section 1):**
   - Bridges directly to the live shifted skewed partial-derivative dimension `sspDim F isY k ℓ`
     from `PNP.KSTMultiRicDepth4IMMLowerBound`.
   - Proves exact invariance `sspDim F isY k ℓ (h * g) = sspDim F isY k ℓ g` for every **nonzero**
     `Y`-free polynomial `h ≠ 0` (`sspDim_mul_xPoly_eq`), together with an explicit counterexample
     `lemma21_zero_factor_counterexample` (`0 ≠ 3` on `g = y_0 x_0`) demonstrating that the
     nonzero side condition `h ≠ 0` is strictly necessary over every field `F`.
   - Proves that `Y`-free polynomials and zero-factor depth-3 product gates have `sspDim = 0` for
     every `k ≥ 1`.
2. **Exact-Remainder Derivative Span and Block-Grouping Upper Bounds (`Obs. 9`, `Lemma 8`,
   `Lemma 22`, Section 2):**
   - Establishes the exact-remainder Leibniz invariant `prodDegRemSpanExact` where removing `|A| ≤ k`
     blocks of total degree `≤ t` produces a remainder polynomial of total degree `≤ |A| * t`.
   - Pads any `|A| ≤ k` to exact size `k` when `k ≤ r`, or absorbs all remaining `r` blocks into
     the remainder when `r < k`, yielding the repaired universal block-grouping bound
     `Nat.choose (max r k) k * Nat.choose (#Z + ℓ + k * t) #Z` for every `r, k, t, ℓ` (`t ≥ 1`).
   - Instantiates both the unrestricted pruned-circuit bound (`sigmaPiSigma_sspDim_grouped_le`,
     tracking nonzero-fan-in gates) and the homogeneous depth-3 bound
     (`homogSigmaPiSigma_sspDim_grouped_le`), plus explicit small-block counterexamples
     `obs9_lemma22_small_blocks_counterexample` (`3 > 0`) proving that the unguarded `C(r, k)`
     formula fails whenever `r < k`.
3. **Three-Block `(u, y, x)` Coordinates and Affine-Subspace Heavy-Gate Pruning (`Lemma 6`,
   `Corollary 7`, `Obs. 10–11`, Section 3):**
   - Defines canonical disjoint `(u, y, x)` coordinates on `Fin (30 * m₀)` (`|u| = |y| = |x| =
     10 * m₀`) and reduced `(y, x_{S̄})` coordinates on `Fin (19 * m₀)` (`|y| = 10 * m₀`,
     `|x_{S̄}| = 9 * m₀ = n`) via order-preserving enumeration of `S̄`.
   - Proves over every field `[Field F]` that any `SigmaPiSigma F (30 * m₀)` circuit having at most
     `m₀` gates of `x`-degree `≥ D_thr` admits a subset `S ⊆ Fin (10 * m₀)` of exact size `m₀` and
     an affine `x`-substitution `L_S = {x_i - h_i}_{i ∈ S}` (`h_i ∈ F[u, y, x_{S̄}]`) such that
     applying `L_S` followed by `u_S = 0, u_{S̄} = 1` produces a depth-3 circuit `D` on
     `Fin (19 * m₀)` whose top fan-in and positive-fan-in gate count do not increase and whose
     every product gate has `x_{S̄}`-degree strictly below `D_thr` (when `1 ≤ D_thr`).
-/

namespace PNP.KST16ShiftedPartialsAndPruningCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.ShpilkaWigdersonDepth3CircuitCore
open PNP.SWPartialDerivativeLinearRankCore
open PNP.ShiftedPartialDerivativesCore
open PNP.ProjectedShiftedPartialDerivsCore
open PNP.KLSSSupportTruncationCore
open PNP.KSTMultiRicDepth4IMMLowerBound
open PNP.PartialDerivMatrixRankBounds (subsetMono subsetMono_apply)

/-! ## Section 1: Shifted Partial-Derivative Invariance (`Lemma 21`) and Zero Counterexample -/

section Lemma21AndBasics

variable (F : Type) [Field F]

/-- If `h` does not depend on variable `v` (`h.degreeOf v = 0`), then `pderiv v h = 0`. -/
theorem pderiv_eq_zero_of_degreeOf_eq_zero {N : ℕ} (v : Fin N) {h : MvPolynomial (Fin N) F}
    (hh : h.degreeOf v = 0) : MvPolynomial.pderiv v h = 0 := by
  ext μ
  have hzero : h.coeff (μ + Finsupp.single v 1) = 0 := by
    by_contra hne
    have hmem : μ + Finsupp.single v 1 ∈ h.support := MvPolynomial.mem_support_iff.mpr hne
    have hle : (μ + Finsupp.single v 1 : Fin N →₀ ℕ) v ≤ h.degreeOf v := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m : Fin N →₀ ℕ => m v) hmem
    rw [Finsupp.add_apply, Finsupp.single_eq_same, hh] at hle
    omega
  simp [MvPolynomial.coeff_pderiv, hzero]

/-- If `h.degreeOf v = 0`, then `pderiv v` pulls `h` outside multiplication. -/
theorem pderiv_mul_of_degreeOf_eq_zero {N : ℕ} (v : Fin N) {h : MvPolynomial (Fin N) F}
    (hh : h.degreeOf v = 0) (g : MvPolynomial (Fin N) F) :
    MvPolynomial.pderiv v (h * g) = h * MvPolynomial.pderiv v g := by
  rw [Derivation.leibniz, pderiv_eq_zero_of_degreeOf_eq_zero F v hh, smul_eq_mul, smul_eq_mul,
    mul_zero, add_zero]

/-- Iterated partial derivatives `ldv F l` pull `h` outside multiplication whenever `h` is free of
all variables occurring in `l`. -/
theorem ldv_mul_of_forall_degreeOf_eq_zero {N : ℕ} (l : List (Fin N)) {h : MvPolynomial (Fin N) F}
    (hh : ∀ v ∈ l, h.degreeOf v = 0) (g : MvPolynomial (Fin N) F) :
    ldv F l (h * g) = h * ldv F l g := by
  induction l with
  | nil => simp [ldv]
  | cons v vs ih =>
      rw [ldv_cons, ldv_cons, ih (fun u hu => hh u (List.mem_cons_of_mem v hu)),
        pderiv_mul_of_degreeOf_eq_zero F v (hh v List.mem_cons_self)]

/-- A `Y`-free polynomial (`∀ v, isY v → h.degreeOf v = 0`) is fixed by `sigmaY F isY`. -/
theorem sigmaY_eq_self_of_forall_isY {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    {h : MvPolynomial (Fin N) F} (hh : ∀ v, isY v → h.degreeOf v = 0) :
    sigmaY F isY h = h := by
  rw [MvPolynomial.as_sum h, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [sigmaY]
  refine zeroOutVar_monomial_of_forall F (fun v => ¬ isY v) (fun v hv => ?_) (h.coeff μ)
  intro hvy
  have hle : μ v ≤ h.degreeOf v := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun m : Fin N →₀ ℕ => m v) hμ
  rw [hh v hvy] at hle
  exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)

/-- Multiplying `g` by a `Y`-free polynomial `h` maps `sspSpace F isY k ℓ g` onto
`sspSpace F isY k ℓ (h * g)` via left multiplication by `h`. -/
theorem sspSpace_mul_xPoly_eq {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (k ℓ : ℕ)
    {h : MvPolynomial (Fin N) F} (hh : ∀ v, isY v → h.degreeOf v = 0)
    (g : MvPolynomial (Fin N) F) :
    sspSpace F isY k ℓ (h * g) = (sspSpace F isY k ℓ g).map (LinearMap.mulLeft F h) := by
  rw [sspSpace, sspSpace, Submodule.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, sspGens, Set.mem_ofPred_eq, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨w, β, hβ, rfl⟩
    refine ⟨MvPolynomial.monomial β (1 : F) *
        sigmaY F isY (ldv F (List.ofFn fun i => (w i).1) g), ⟨w, β, hβ, rfl⟩, ?_⟩
    have hfree : ∀ v ∈ List.ofFn (fun i => (w i).1), h.degreeOf v = 0 := by
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact hh (w i).1 (w i).2
    rw [ldv_mul_of_forall_degreeOf_eq_zero F _ hfree g, map_mul,
      sigmaY_eq_self_of_forall_isY F isY hh]
    ring
  · rintro ⟨_, ⟨w, β, hβ, rfl⟩, rfl⟩
    refine ⟨w, β, hβ, ?_⟩
    have hfree : ∀ v ∈ List.ofFn (fun i => (w i).1), h.degreeOf v = 0 := by
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact hh (w i).1 (w i).2
    rw [ldv_mul_of_forall_degreeOf_eq_zero F _ hfree g, map_mul,
      sigmaY_eq_self_of_forall_isY F isY hh]
    ring

/-- **KST '16 Lemma 21 (Repaired with `h ≠ 0`):** Over any field `F`, multiplying a polynomial `g`
by any **nonzero** `Y`-free polynomial `h ∈ F[x]` leaves `sspDim F isY k ℓ` strictly invariant. -/
theorem sspDim_mul_xPoly_eq {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (k ℓ : ℕ)
    {h : MvPolynomial (Fin N) F} (hne : h ≠ 0) (hh : ∀ v, isY v → h.degreeOf v = 0)
    (g : MvPolynomial (Fin N) F) :
    sspDim F isY k ℓ (h * g) = sspDim F isY k ℓ g := by
  rw [sspDim, sspDim, sspSpace_mul_xPoly_eq F isY k ℓ hh g]
  have hinj : Function.Injective ((LinearMap.mulLeft F h).domRestrict (sspSpace F isY k ℓ g)) :=
    fun a b hab => Subtype.ext (mul_left_cancel₀ hne hab)
  have hrange : LinearMap.range ((LinearMap.mulLeft F h).domRestrict (sspSpace F isY k ℓ g)) =
      (sspSpace F isY k ℓ g).map (LinearMap.mulLeft F h) :=
    LinearMap.range_domRestrict _ _
  rw [← hrange]
  exact (LinearEquiv.ofInjective _ hinj).finrank_eq.symm

/-- Scalar multiplication cannot increase `sspDim`. -/
theorem sspDim_C_mul_le {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] (k ℓ : ℕ) (c : F)
    (g : MvPolynomial (Fin N) F) :
    sspDim F isY k ℓ (MvPolynomial.C c * g) ≤ sspDim F isY k ℓ g := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hne : (MvPolynomial.C c : MvPolynomial (Fin N) F) ≠ 0 := by
      simpa using hc
    have hh : ∀ v, isY v → (MvPolynomial.C c : MvPolynomial (Fin N) F).degreeOf v = 0 := by
      intro v _; simp
    rw [sspDim_mul_xPoly_eq F isY k ℓ hne hh g]

/-- Any `Y`-free polynomial has `sspDim F isY k ℓ g = 0` for all `k ≥ 1`. -/
theorem sspDim_zero_of_all_yFree {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) {g : MvPolynomial (Fin N) F}
    (hg : ∀ v, isY v → g.degreeOf v = 0) :
    sspDim F isY k ℓ g = 0 := by
  have hbot : sspSpace F isY k ℓ g = ⊥ := by
    rw [eq_bot_iff, sspSpace, Submodule.span_le]
    rintro p ⟨w, β, _, rfl⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hldv : ldv F (List.ofFn fun i : Fin (k' + 1) => (w i).1) g = 0 := by
      rw [List.ofFn_succ, ldv_cons]
      have hsub : ∀ v, isY v → (ldv F (List.ofFn fun i : Fin k' => (w i.succ).1) g).degreeOf v = 0 :=
        fun v hv => ldv_degreeOf_eq_zero F _ v (hg v hv)
      exact pderiv_eq_zero_of_degreeOf_eq_zero F (w 0).1 (hsub (w 0).1 (w 0).2)
    rw [hldv, map_zero, mul_zero]
    exact Submodule.zero_mem _
  rw [sspDim, hbot, finrank_bot]

/-- A `Depth3ProdGate` with no factors computes a constant, hence has `sspDim = 0` for `k ≥ 1`. -/
theorem sspDim_depth3ProdGate_zero_of_nil {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) (G : Depth3ProdGate F N) (hG : G.factors = []) :
    sspDim F isY k ℓ G.toMvPoly = 0 := by
  apply sspDim_zero_of_all_yFree F isY hk ℓ
  intro v _
  simp [Depth3ProdGate.toMvPoly, hG]

/-- Helper computing `finrank` of the span of a finite set of distinct monomials. -/
theorem finrank_span_monomials_eq_card {N : ℕ} (M : Finset (Fin N →₀ ℕ)) :
    Module.finrank F (Submodule.span F
      ((fun μ => MvPolynomial.monomial μ (1 : F)) '' (M : Set (Fin N →₀ ℕ)))) = M.card := by
  have hli : LinearIndependent F (fun μ : M => MvPolynomial.monomial μ.1 (1 : F)) := by
    have hbasis := (MvPolynomial.basisMonomials (Fin N) F).linearIndependent
    exact hbasis.comp (fun μ : M => μ.1) Subtype.val_injective
  have hrange : Set.range (fun μ : M => MvPolynomial.monomial μ.1 (1 : F)) =
      ((fun μ => MvPolynomial.monomial μ (1 : F)) '' (M : Set (Fin N →₀ ℕ))) := by
    ext p
    simp
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- Helper proving `M.card ≤ sspDim F isY k ℓ f` whenever every monomial in `M` lies in
`sspSpace F isY k ℓ f`. -/
theorem card_le_sspDim_of_monomials_mem {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    (k ℓ : ℕ) (f : MvPolynomial (Fin N) F) (M : Finset (Fin N →₀ ℕ))
    (hM : ∀ μ ∈ M, MvPolynomial.monomial μ (1 : F) ∈ sspSpace F isY k ℓ f) :
    M.card ≤ sspDim F isY k ℓ f := by
  rw [← finrank_span_monomials_eq_card F M]
  refine Submodule.finrank_mono ?_
  rw [Submodule.span_le]
  rintro p ⟨μ, hμ, rfl⟩
  exact hM μ hμ

/-- **Counterexample to unguarded Lemma 21 (`h = 0`):** On `N = 3` variables (`y_0`, `x_0`, `x_1`),
`g = y_0 * x_0` satisfies `sspDim F isY 1 1 g = 3`, whereas `h = 0` gives
`sspDim F isY 1 1 (h * g) = 0 ≠ 3` over every field `F`. -/
theorem lemma21_zero_factor_counterexample :
    let isY : Fin 3 → Prop := fun v => v.val = 0
    let g : MvPolynomial (Fin 3) F := MvPolynomial.X 0 * MvPolynomial.X 1
    let h : MvPolynomial (Fin 3) F := 0
    (∀ v, isY v → h.degreeOf v = 0) ∧
    sspDim F isY 1 1 (h * g) = 0 ∧
    sspDim F isY 1 1 g = 3 := by
  classical
  intro isY g h
  have hh : ∀ v, isY v → h.degreeOf v = 0 := fun v _ => by simp [h]
  have h0 : sspDim F isY 1 1 (h * g) = 0 := by simp [h]
  have hderiv : MvPolynomial.pderiv (0 : Fin 3) g = MvPolynomial.X 1 := by
    simp [g, Derivation.leibniz]
  have hZcard : (ZVars isY).card = 2 := by decide
  have hZ1 : (1 : Fin 3) ∈ ZVars isY := by decide
  have hZ2 : (2 : Fin 3) ∈ ZVars isY := by decide
  have hle : sspDim F isY 1 1 g ≤ 3 := by
    have hsub : sspSpace F isY 1 1 g ≤
        (zDegLe F isY 1).map (LinearMap.mulLeft F (MvPolynomial.X 1)) := by
      rw [sspSpace, Submodule.span_le]
      rintro p ⟨w, β, hβ, rfl⟩
      have hw0 : (w 0).1 = (0 : Fin 3) := Fin.ext (w 0).2
      have hlist : List.ofFn (fun i : Fin 1 => (w i).1) = [(0 : Fin 3)] := by
        simp [List.ofFn_succ, hw0]
      rw [hlist, ldv_cons, ldv_nil, hderiv]
      have hsig : sigmaY F isY (MvPolynomial.X (1 : Fin 3)) = MvPolynomial.X 1 :=
        sigmaY_eq_self_of_forall_isY F isY fun v hv => by
          have hvne : v ≠ 1 := fun heq => by subst heq; simp [isY] at hv
          simp [MvPolynomial.degreeOf_X, hvne]
      rw [hsig]
      refine ⟨MvPolynomial.monomial β (1 : F), ?_, by simp [mul_comm]⟩
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hβ))
    calc sspDim F isY 1 1 g
        ≤ Module.finrank F ↥((zDegLe F isY 1).map (LinearMap.mulLeft F (MvPolynomial.X 1))) :=
          Submodule.finrank_mono hsub
      _ ≤ Module.finrank F (zDegLe F isY 1) := Submodule.finrank_map_le _ _
      _ ≤ Nat.choose ((ZVars isY).card + 1) (ZVars isY).card := finrank_zDegLe_le F isY 1
      _ = 3 := by rw [hZcard]; decide
  have hge : 3 ≤ sspDim F isY 1 1 g := by
    let μ0 : Fin 3 →₀ ℕ := Finsupp.single 1 1
    let μ1 : Fin 3 →₀ ℕ := Finsupp.single 1 2
    let μ2 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
    let M : Finset (Fin 3 →₀ ℕ) := {μ0, μ1, μ2}
    have h01 : μ0 ≠ μ1 := fun heq => by
      have := DFunLike.congr_fun heq 1; simp [μ0, μ1] at this
    have h02 : μ0 ≠ μ2 := fun heq => by
      have := DFunLike.congr_fun heq 2; simp [μ0, μ2] at this
    have h12 : μ1 ≠ μ2 := fun heq => by
      have := DFunLike.congr_fun heq 2; simp [μ1, μ2] at this
    have hMcard : M.card = 3 := by
      simp [M, h01, h02, h12]
    refine le_trans (le_of_eq hMcard.symm)
      (card_le_sspDim_of_monomials_mem F isY 1 1 g M fun μ hμ => ?_)
    let w0 : Fin 1 → {v : Fin 3 // isY v} := fun _ => ⟨0, rfl⟩
    have hsig_ldv : sigmaY F isY (ldv F (List.ofFn fun i => (w0 i).1) g) =
        MvPolynomial.monomial (Finsupp.single (1 : Fin 3) 1) (1 : F) := by
      have hlist : List.ofFn (fun i : Fin 1 => (w0 i).1) = [(0 : Fin 3)] := rfl
      rw [hlist, ldv_cons, ldv_nil, hderiv]
      have hsig : sigmaY F isY (MvPolynomial.X (1 : Fin 3)) = MvPolynomial.X 1 :=
        sigmaY_eq_self_of_forall_isY F isY fun v hv => by
          have hvne : v ≠ 1 := fun heq => by subst heq; simp [isY] at hv
          simp [MvPolynomial.degreeOf_X, hvne]
      rw [hsig, MvPolynomial.X]
    have hmem_of : ∀ β ∈ monosLE (ZVars isY) 1,
        MvPolynomial.monomial (β + Finsupp.single 1 1) (1 : F) ∈ sspSpace F isY 1 1 g := by
      intro β hβ
      have hm := monomial_mul_sigmaY_ldv_mem_sspSpace F isY w0 hβ g
      rw [hsig_ldv, MvPolynomial.monomial_mul_monomial, mul_one] at hm
      exact hm
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl | rfl
    · have h0m : (0 : Fin 3 →₀ ℕ) ∈ monosLE (ZVars isY) 1 := mem_monosLE.mpr ⟨by simp, by simp⟩
      simpa [μ0] using hmem_of 0 h0m
    · have h1m : Finsupp.single (1 : Fin 3) 1 ∈ monosLE (ZVars isY) 1 :=
        mem_monosLE.mpr ⟨by intro v hv; simp at hv; rw [hv]; exact hZ1,
          by simp [Finsupp.degree_single]⟩
      have heq : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 1 1 = μ1 := by
        ext v; simp [μ1, Finsupp.single_apply]; split_ifs <;> omega
      rw [← heq]; exact hmem_of _ h1m
    · have h2m : Finsupp.single (2 : Fin 3) 1 ∈ monosLE (ZVars isY) 1 :=
        mem_monosLE.mpr ⟨by intro v hv; simp at hv; rw [hv]; exact hZ2,
          by simp [Finsupp.degree_single]⟩
      have heq : Finsupp.single (2 : Fin 3) 1 + Finsupp.single 1 1 = μ2 := by
        ext v; simp [μ2, Finsupp.single_apply]; split_ifs <;> omega
      rw [← heq]; exact hmem_of _ h2m
  exact ⟨hh, h0, le_antisymm hle hge⟩

end Lemma21AndBasics

/-! ## Section 2: Exact-Remainder Derivative Span & Block-Grouping (`Obs. 9`, `Lems. 8 & 22`) -/

section BlockGrouping

variable (F : Type) [Field F]

/-- Exact-remainder derivative span for `∏ j : Fin r, Q j`: linear combinations of
`(∏ j ∈ Finset.univ \ A, Q j) * R` with `A.card ≤ m` and `R.totalDegree ≤ A.card * t`. -/
noncomputable def prodDegRemSpanExact {N r : ℕ} (Q : Fin r → MvPolynomial (Fin N) F) (m t : ℕ) :
    Submodule F (MvPolynomial (Fin N) F) :=
  Submodule.span F { g | ∃ A : Finset (Fin r), ∃ R : MvPolynomial (Fin N) F,
    A.card ≤ m ∧ R.totalDegree ≤ A.card * t ∧ g = (∏ j ∈ Finset.univ \ A, Q j) * R }

/-- Partial derivatives preserve `prodDegRemSpanExact` while incrementing `m` by `1` and keeping
the exact remainder degree bound `R.totalDegree ≤ A.card * t`. -/
theorem pderiv_mem_prodDegRemSpanExact {N r t m : ℕ} {Q : Fin r → MvPolynomial (Fin N) F}
    (hQ : ∀ j, (Q j).totalDegree ≤ t) (i : Fin N) {g : MvPolynomial (Fin N) F}
    (hg : g ∈ prodDegRemSpanExact F Q m t) :
    MvPolynomial.pderiv i g ∈ prodDegRemSpanExact F Q (m + 1) t := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨A, R, hA, hR, rfl⟩ := hx
      rw [Derivation.leibniz, pderiv_finset_prod, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j hj => ?_)
      · refine Submodule.subset_span ⟨A, MvPolynomial.pderiv i R, by omega,
          (pderiv_totalDegree_le F i R).trans hR, rfl⟩
      · have hjA : j ∉ A := (Finset.mem_sdiff.mp hj).2
        refine Submodule.subset_span ⟨insert j A, MvPolynomial.pderiv i (Q j) * R, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hjA]; omega
        · rw [Finset.card_insert_of_notMem hjA, Nat.succ_mul]
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 := (pderiv_totalDegree_le F i (Q j)).trans (hQ j)
          omega
        · rw [Finset.sdiff_insert]
          ring
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c hx

/-- Iterated partial derivative `ldv F l (∏ j, Q j)` lies in `prodDegRemSpanExact F Q l.length t`
whenever every block `Q j` has `totalDegree ≤ t`. -/
theorem ldv_prod_mem_prodDegRemSpanExact {N r t : ℕ} {Q : Fin r → MvPolynomial (Fin N) F}
    (hQ : ∀ j, (Q j).totalDegree ≤ t) :
    ∀ l : List (Fin N), ldv F l (∏ j : Fin r, Q j) ∈ prodDegRemSpanExact F Q l.length t
  | [] => by
      rw [ldv_nil]
      exact Submodule.subset_span ⟨∅, 1, le_refl _, by simp,
        by rw [Finset.sdiff_empty, mul_one]⟩
  | i :: l => by
      rw [ldv_cons, List.length_cons]
      exact pderiv_mem_prodDegRemSpanExact F hQ i (ldv_prod_mem_prodDegRemSpanExact hQ l)

/-- Total degree of a finite product of polynomials bounded by `t`. -/
private theorem totalDegree_finset_prod_le {N : ℕ} {ι : Type*} (s : Finset ι)
    (Q : ι → MvPolynomial (Fin N) F) (t : ℕ) (hQ : ∀ j ∈ s, (Q j).totalDegree ≤ t) :
    (∏ j ∈ s, Q j).totalDegree ≤ s.card * t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul]
      have h1 := hQ a (Finset.mem_insert_self a s)
      have h2 := ih fun j hj => hQ j (Finset.mem_insert_of_mem hj)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

/-- Product-rule Leibniz expansion for `ldv`: `ldv F w (p * q)` lies in the span of
`ldv F w₁ p * ldv F w₂ q` with `w₁.length + w₂.length = w.length`. -/
private theorem ldv_mul_mem_span_aux {N : ℕ} (p q : MvPolynomial (Fin N) F) :
    ∀ w : List (Fin N),
      ldv F w (p * q) ∈ Submodule.span F { g | ∃ w₁ w₂ : List (Fin N),
        w₁.length + w₂.length = w.length ∧ g = ldv F w₁ p * ldv F w₂ q }
  | [] => by
      rw [ldv_nil]
      exact Submodule.subset_span ⟨[], [], rfl, by simp⟩
  | i :: w => by
      rw [ldv_cons]
      have ih := ldv_mul_mem_span_aux p q w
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

/-- Finite supremum `finrank` bound for a finite family of finite-dimensional submodules. -/
private theorem finrank_finset_sup_le {N : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (T : ι → Submodule F (MvPolynomial (Fin N) F))
    (hfin : ∀ i ∈ S, Module.Finite F (T i)) :
    Module.Finite F ↥(S.sup T) ∧
      Module.finrank F ↥(S.sup T) ≤ ∑ i ∈ S, Module.finrank F ↥(T i) := by
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨by rw [Finset.sup_empty]; infer_instance,
        by rw [Finset.sup_empty, finrank_bot, Finset.sum_empty]⟩
  | @insert a s ha ih =>
      have hih := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
      have : Module.Finite F ↥(s.sup T) := hih.1
      have : Module.Finite F ↥(T a) := hfin a (Finset.mem_insert_self a s)
      rw [Finset.sup_insert, Finset.sum_insert ha]
      refine ⟨inferInstance, ?_⟩
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (T a) (s.sup T)
      have hle := hih.2
      omega

/-- **Core Block-Grouped Shifted-Partials Upper Bound (Repaired `Obs. 9`):**
If `R_y` is `Z`-free (`∀ z ∈ ZVars isY, R_y.degreeOf z = 0`) and `Q : Fin r → MvPolynomial (Fin N) F`
satisfies `∀ j, (Q j).totalDegree ≤ t`, then for EVERY `r, k, t, ℓ : ℕ`,
`sspDim F isY k ℓ (C c * (R_y * ∏ j : Fin r, Q j)) ≤
  Nat.choose (max r k) k * Nat.choose ((ZVars isY).card + ℓ + k * t) (ZVars isY).card`. -/
theorem sspDim_pureY_mul_prod_blocks_le {N r k t ℓ : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    (c : F) {R_y : MvPolynomial (Fin N) F} (hRy : ∀ z ∈ ZVars isY, R_y.degreeOf z = 0)
    (Q : Fin r → MvPolynomial (Fin N) F) (hQ : ∀ j, (Q j).totalDegree ≤ t) :
    sspDim F isY k ℓ (MvPolynomial.C c * (R_y * ∏ j : Fin r, Q j)) ≤
      Nat.choose (max r k) k * Nat.choose ((ZVars isY).card + (ℓ + k * t)) (ZVars isY).card := by
  classical
  let baseSpace := zDegLe F isY (ℓ + k * t)
  let Jset : Finset (Finset (Fin r)) :=
    if k ≤ r then Finset.univ.powersetCard k else {Finset.univ}
  let T : Finset (Fin r) → Submodule F (MvPolynomial (Fin N) F) := fun J =>
    baseSpace.map (LinearMap.mulLeft F (∏ j ∈ Finset.univ \ J, sigmaY F isY (Q j)))
  let target : Submodule F (MvPolynomial (Fin N) F) := Jset.sup T
  have hssp_le : sspSpace F isY k ℓ (MvPolynomial.C c * (R_y * ∏ j : Fin r, Q j)) ≤ target := by
    rw [sspSpace, Submodule.span_le]
    rintro x ⟨w, β, hβ, rfl⟩
    rw [← MvPolynomial.smul_eq_C_mul, ldv_smul, map_smul, mul_smul_comm]
    refine Submodule.smul_mem _ c ?_
    have hml := ldv_mul_mem_span_aux F R_y (∏ j : Fin r, Q j) (List.ofFn fun i => (w i).1)
    have hmap : sigmaY F isY (ldv F (List.ofFn fun i => (w i).1) (R_y * ∏ j : Fin r, Q j)) ∈
        Submodule.span F { g | ∃ w₁ w₂ : List (Fin N), w₂.length ≤ k ∧
          g = sigmaY F isY (ldv F w₁ R_y) * sigmaY F isY (ldv F w₂ (∏ j : Fin r, Q j)) } := by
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
    obtain ⟨c₁, hc₁⟩ := sigmaY_ldv_pureY_eq_C F isY w₁ hRy
    change MvPolynomial.monomial β (1 : F) *
        (sigmaY F isY (ldv F w₁ R_y) * sigmaY F isY (ldv F w₂ (∏ j : Fin r, Q j))) ∈ target
    rw [hc₁, ← MvPolynomial.smul_eq_C_mul, mul_smul_comm]
    refine Submodule.smul_mem _ c₁ ?_
    have hrem := ldv_prod_mem_prodDegRemSpanExact F hQ w₂
    have hprod_le : MvPolynomial.monomial β (1 : F) * sigmaY F isY (ldv F w₂ (∏ j : Fin r, Q j)) ∈
        (prodDegRemSpanExact F Q w₂.length t).map (Mshift.comp (sigmaY F isY).toLinearMap) :=
      Submodule.mem_map_of_mem hrem
    dsimp only [prodDegRemSpanExact] at hprod_le
    rw [Submodule.map_span] at hprod_le
    refine (Submodule.span_le.mpr ?_) hprod_le
    rintro _ ⟨_, ⟨A, R, hA, hR, rfl⟩, rfl⟩
    have hAk : A.card ≤ k := hA.trans hw₂
    have hexJ : ∃ J ∈ Jset, A ⊆ J ∧ (J \ A).card + A.card ≤ k := by
      by_cases hkr : k ≤ r
      · have hcomp : k - A.card ≤ (Finset.univ \ A : Finset (Fin r)).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcomp
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun j hjA hjB =>
          (Finset.mem_sdiff.mp (hBsub hjB)).2 hjA
        refine ⟨A ∪ B, ?_, Finset.subset_union_left, ?_⟩
        · simp only [Jset, hkr, ↓reduceIte, Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_union_of_disjoint hdisj, hBcard]
          omega
        · rw [Finset.union_sdiff_cancel_left hdisj, hBcard]
          omega
      · refine ⟨Finset.univ, ?_, Finset.subset_univ A, ?_⟩
        · simp [Jset, hkr]
        · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have hA_le_r : A.card ≤ r := by
            simpa using Finset.card_le_univ A
          omega
    obtain ⟨J, hJmem, hAJ, hJcard⟩ := hexJ
    have hmem_sup : T J ≤ target := Finset.le_sup hJmem
    apply hmem_sup
    let R' : MvPolynomial (Fin N) F := (∏ j ∈ J \ A, Q j) * R
    have hR'_deg : R'.totalDegree ≤ k * t := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := totalDegree_finset_prod_le F (J \ A) Q t fun j _ => hQ j
      calc (∏ j ∈ J \ A, Q j).totalDegree + R.totalDegree
          ≤ (J \ A).card * t + A.card * t := Nat.add_le_add h1 hR
        _ = ((J \ A).card + A.card) * t := by ring
        _ ≤ k * t := Nat.mul_le_mul_right t hJcard
    have hsplit_sdiff : (Finset.univ \ A : Finset (Fin r)) = (Finset.univ \ J) ∪ (J \ A) := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hj : j ∈ J
      · simp [hj]
      · exact ⟨fun _ => Or.inl hj, fun _ hA' => hj (hAJ hA')⟩
    have hdisj_sdiff : Disjoint (Finset.univ \ J : Finset (Fin r)) (J \ A) :=
      Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    refine ⟨MvPolynomial.monomial β (1 : F) * sigmaY F isY R',
      monomial_mul_sigmaY_mem_zDegLe F isY hβ hR'_deg, ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, Mshift,
      R', map_mul, map_prod]
    rw [hsplit_sdiff, Finset.prod_union hdisj_sdiff]
    ring
  have hfin_target := finrank_finset_sup_le F Jset T fun J _ => Module.Finite.map _ _
  have hJcard : Jset.card = Nat.choose (max r k) k := by
    by_cases hkr : k ≤ r
    · simp only [Jset, hkr, ↓reduceIte, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [max_eq_left hkr]
    · simp only [Jset, hkr, ↓reduceIte, Finset.card_singleton]
      rw [max_eq_right (by omega), Nat.choose_self]
  calc sspDim F isY k ℓ (MvPolynomial.C c * (R_y * ∏ j : Fin r, Q j))
      ≤ Module.finrank F target := Submodule.finrank_mono hssp_le
    _ ≤ ∑ J ∈ Jset, Module.finrank F ↥(T J) := hfin_target.2
    _ ≤ ∑ _J ∈ Jset, Nat.choose ((ZVars isY).card + (ℓ + k * t)) (ZVars isY).card :=
        Finset.sum_le_sum fun J _ =>
          (Submodule.finrank_map_le _ _).trans (finrank_zDegLe_le F isY (ℓ + k * t))
    _ = Jset.card * Nat.choose ((ZVars isY).card + (ℓ + k * t)) (ZVars isY).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.choose (max r k) k *
          Nat.choose ((ZVars isY).card + (ℓ + k * t)) (ZVars isY).card := by
        rw [hJcard]

/-- Ceiling division `(w + t - 1) / t` giving the block count when grouping `w` factors into
blocks of size at most `t` (with `t ≥ 1`). -/
def ceilDiv (w t : ℕ) : ℕ :=
  (w + t - 1) / t

/-- When `t ≥ 1`, `w ≤ ceilDiv w t * t`. -/
theorem le_ceilDiv_mul {w t : ℕ} (ht : 1 ≤ t) : w ≤ ceilDiv w t * t := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (w + t - 1) t
  have hlt : (w + t - 1) % t < t := Nat.mod_lt _ (by omega)
  have hmul : t * ((w + t - 1) / t) = (w + t - 1) / t * t := Nat.mul_comm _ _
  omega

/-- Monotonicity of `ceilDiv` in the numerator `w`. -/
theorem ceilDiv_mono {w₁ w₂ t : ℕ} (hw : w₁ ≤ w₂) : ceilDiv w₁ t ≤ ceilDiv w₂ t :=
  Nat.div_le_div_right (by omega)

-- Product of the `j`-th block of size `t` extracted from list `fs`.
private noncomputable def blockProd {N : ℕ} (fs : List (MvPolynomial (Fin N) F)) (t j : ℕ) :
    MvPolynomial (Fin N) F :=
  ((fs.drop (j * t)).take t).prod

/-- Product of `r` consecutive blocks of size `t` equals `(fs.take (r * t)).prod`. -/
private theorem prod_blockProd_eq_take {N : ℕ} (fs : List (MvPolynomial (Fin N) F)) (t : ℕ) :
    ∀ r : ℕ, (∏ j : Fin r, blockProd F fs t j.val) = (fs.take (r * t)).prod
  | 0 => by simp
  | r + 1 => by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [prod_blockProd_eq_take fs t r]
      simp only [blockProd]
      rw [← List.prod_append]
      congr 1
      have hsplit : fs.take ((r + 1) * t) = fs.take (r * t) ++ (fs.drop (r * t)).take t := by
        rw [Nat.add_mul, Nat.one_mul, List.take_add]
      exact hsplit.symm

/-- Each block `blockProd F fs t j` has `totalDegree ≤ t` whenever every element of `fs` has
`totalDegree ≤ 1`. -/
private theorem blockProd_totalDegree_le {N : ℕ} (fs : List (MvPolynomial (Fin N) F))
    (hfs : ∀ p ∈ fs, p.totalDegree ≤ 1) (t j : ℕ) :
    (blockProd F fs t j).totalDegree ≤ t := by
  have haux : ∀ ls : List (MvPolynomial (Fin N) F),
      (∀ p ∈ ls, p.totalDegree ≤ 1) → ls.prod.totalDegree ≤ ls.length := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons p ps ih =>
        rw [List.prod_cons, List.length_cons]
        have h1 := hls p List.mem_cons_self
        have h2 := ih fun q hq => hls q (List.mem_cons_of_mem p hq)
        have h3 := MvPolynomial.totalDegree_mul p ps.prod
        omega
  have hsub : ∀ p ∈ (fs.drop (j * t)).take t, p.totalDegree ≤ 1 := fun p hp =>
    hfs p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
  exact (haux _ hsub).trans (List.length_take_le t _)

/-- Every affine `LinearForm` has `totalDegree ≤ 1`. -/
theorem linearForm_totalDegree_le_one {N : ℕ} (L : LinearForm F N) :
    L.toMvPoly.totalDegree ≤ 1 := by
  unfold LinearForm.toMvPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_X (R := F) i).le

/-- Number of factors of a `Depth3ProdGate` that depend on at least one `Z`-variable. -/
def depth3ProdGateZDeg {N : ℕ} (isY : Fin N → Prop) [DecidablePred isY] [DecidableEq F]
    (G : Depth3ProdGate F N) : ℕ :=
  (G.factors.filter fun L => ∃ z ∈ ZVars isY, L.coeffs z ≠ 0).length

/-- If `L.coeffs z = 0` for all `z ∈ ZVars isY`, then `L.toMvPoly.degreeOf z = 0` for all
`z ∈ ZVars isY`. -/
theorem linearForm_degreeOf_zero_of_coeffs_zero {N : ℕ} (L : LinearForm F N) (z : Fin N)
    (hz : L.coeffs z = 0) : L.toMvPoly.degreeOf z = 0 := by
  unfold LinearForm.toMvPoly
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun μ hμ => ?_)
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hC | hS
  · have hμ0 : μ = 0 := by
      by_contra hne
      have hnz := MvPolynomial.mem_support_iff.mp hC
      rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)] at hnz
      exact hnz rfl
    simp [hμ0]
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hS)
    by_cases hiz : i = z
    · subst hiz; simp [hz] at hi
    · rw [MvPolynomial.C_mul_X_eq_monomial] at hi
      have hμeq : μ = Finsupp.single i 1 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hi)
      rw [hμeq, Finsupp.single_eq_of_ne (Ne.symm hiz)]

/-- **Repaired Observation 9 (`Depth3ProdGate` Block-Grouping Bound):**
For any `G : Depth3ProdGate F N` with `depth3ProdGateZDeg F isY G ≤ w` and any block size `t ≥ 1`,
`sspDim F isY k ℓ G.toMvPoly ≤
  Nat.choose (max (ceilDiv w t) k) k * Nat.choose ((ZVars isY).card + ℓ + k * t) (ZVars isY).card`. -/
theorem depth3ProdGate_sspDim_grouped_le {N w k t ℓ : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    [DecidableEq F] (ht : 1 ≤ t) (G : Depth3ProdGate F N)
    (hw : depth3ProdGateZDeg F isY G ≤ w) :
    sspDim F isY k ℓ G.toMvPoly ≤
      Nat.choose (max (ceilDiv w t) k) k *
        Nat.choose ((ZVars isY).card + (ℓ + k * t)) (ZVars isY).card := by
  classical
  let pZ : LinearForm F N → Bool := fun L => decide (∃ z ∈ ZVars isY, L.coeffs z ≠ 0)
  let fsY := G.factors.filter fun L => !pZ L
  let fsZ := G.factors.filter pZ
  have hsplit : (G.factors.map LinearForm.toMvPoly).prod =
      (fsY.map LinearForm.toMvPoly).prod * (fsZ.map LinearForm.toMvPoly).prod := by
    have haux : ∀ ls : List (LinearForm F N),
        (ls.map LinearForm.toMvPoly).prod =
          ((ls.filter fun L => !pZ L).map LinearForm.toMvPoly).prod *
            ((ls.filter pZ).map LinearForm.toMvPoly).prod := by
      intro ls
      induction ls with
      | nil => simp
      | cons L tl ih =>
          cases hp : pZ L <;> simp [hp, ih] <;> ring
    exact haux G.factors
  have hRy : ∀ z ∈ ZVars isY, (fsY.map LinearForm.toMvPoly).prod.degreeOf z = 0 := by
    intro z hz
    have haux : ∀ ls : List (LinearForm F N),
        (∀ L ∈ ls, L.coeffs z = 0) → (ls.map LinearForm.toMvPoly).prod.degreeOf z = 0 := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons L tl ih =>
          rw [List.map_cons, List.prod_cons]
          refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le z _ _).trans ?_)
          rw [linearForm_degreeOf_zero_of_coeffs_zero F L z (hls L List.mem_cons_self),
            ih fun L' hL' => hls L' (List.mem_cons_of_mem L hL')]
    refine haux fsY fun L hL => ?_
    have hnot : pZ L = false := by simpa [fsY] using (List.mem_filter.mp hL).2
    have hne : ¬ ∃ z' ∈ ZVars isY, L.coeffs z' ≠ 0 := by
      simpa [pZ] using hnot
    push Not at hne
    exact hne z hz
  set r := ceilDiv w t
  let polysZ := fsZ.map LinearForm.toMvPoly
  have hlenZ : polysZ.length ≤ r * t := by
    have hfz : fsZ.length = depth3ProdGateZDeg F isY G := by
      simp [fsZ, depth3ProdGateZDeg, pZ]
    have hle_w : polysZ.length ≤ w := by simpa [polysZ, hfz] using hw
    exact hle_w.trans (le_ceilDiv_mul ht)
  let Q : Fin r → MvPolynomial (Fin N) F := fun j => blockProd F polysZ t j.val
  have hQprod : (∏ j : Fin r, Q j) = polysZ.prod := by
    dsimp only [Q]
    rw [prod_blockProd_eq_take F polysZ t r, List.take_of_length_le hlenZ]
  have hQdeg : ∀ j : Fin r, (Q j).totalDegree ≤ t := fun j =>
    blockProd_totalDegree_le F polysZ (fun p hp => by
      obtain ⟨L, _, rfl⟩ := List.mem_map.mp hp
      exact linearForm_totalDegree_le_one F L) t j.val
  have hGeq : G.toMvPoly = MvPolynomial.C G.coeff *
      ((fsY.map LinearForm.toMvPoly).prod * ∏ j : Fin r, Q j) := by
    rw [Depth3ProdGate.toMvPoly, hsplit, hQprod]
  rw [hGeq]
  exact sspDim_pureY_mul_prod_blocks_le F isY G.coeff hRy Q hQdeg

/-- **Repaired Lemma 8 (`SigmaPiSigma` Block-Grouping Bound, tracking positive-fan-in gates):**
If every gate in `C : SigmaPiSigma F N` has `depth3ProdGateZDeg F isY G ≤ w`, and `1 ≤ k`, `1 ≤ t`,
then `sspDim F isY k ℓ C.toMvPoly` is bounded by `s_nz * C(max (ceilDiv w t) k, k) *
C(#Z + ℓ + k * t, #Z)` where `s_nz` counts gates with `1 ≤ G.factors.length` (hence `s_nz ≤ C.size`
and `s_nz ≤ sigmaPiSigmaBottomProdWires C`). -/
theorem sigmaPiSigma_sspDim_grouped_le_nz {N w k t ℓ : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    [DecidableEq F] (hk : 1 ≤ k) (ht : 1 ≤ t) (C : SigmaPiSigma F N)
    (hw : ∀ G ∈ C.gates, depth3ProdGateZDeg F isY G ≤ w) :
    sspDim F isY k ℓ C.toMvPoly ≤
      (C.gates.filter fun G => 1 ≤ G.factors.length).length *
        (Nat.choose (max (ceilDiv w t) k) k *
          Nat.choose ((ZVars isY).card + (ℓ + k * t)) (ZVars isY).card) := by
  let B := Nat.choose (max (ceilDiv w t) k) k *
    Nat.choose ((ZVars isY).card + (ℓ + k * t)) (ZVars isY).card
  have haux : ∀ gs : List (Depth3ProdGate F N),
      (∀ G ∈ gs, depth3ProdGateZDeg F isY G ≤ w) →
      sspDim F isY k ℓ (gs.map Depth3ProdGate.toMvPoly).sum ≤
        (gs.filter fun G => 1 ≤ G.factors.length).length * B := by
    intro gs
    induction gs with
    | nil => intro _; simp
    | cons G tl ih =>
        intro hgs
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        have htl := ih fun G' hG' => hgs G' (List.mem_cons_of_mem G hG')
        by_cases hlen : 1 ≤ G.factors.length
        · simp only [decide_eq_true hlen, ↓reduceIte, List.length_cons]
          have hG := depth3ProdGate_sspDim_grouped_le (k := k) (ℓ := ℓ) F isY ht G
            (hgs G List.mem_cons_self)
          calc sspDim F isY k ℓ (G.toMvPoly + (tl.map Depth3ProdGate.toMvPoly).sum)
              ≤ sspDim F isY k ℓ G.toMvPoly +
                  sspDim F isY k ℓ (tl.map Depth3ProdGate.toMvPoly).sum :=
                sspDim_add_le F isY k ℓ _ _
            _ ≤ B + (tl.filter fun G => 1 ≤ G.factors.length).length * B :=
                Nat.add_le_add hG htl
            _ = ((tl.filter fun G => 1 ≤ G.factors.length).length + 1) * B := by ring
        · have hnil : G.factors = [] := List.eq_nil_of_length_eq_zero (by omega)
          have h0 : sspDim F isY k ℓ G.toMvPoly = 0 :=
            sspDim_depth3ProdGate_zero_of_nil F isY hk ℓ G hnil
          simp only [decide_eq_false hlen, Bool.false_eq_true, ↓reduceIte]
          calc sspDim F isY k ℓ (G.toMvPoly + (tl.map Depth3ProdGate.toMvPoly).sum)
              ≤ sspDim F isY k ℓ G.toMvPoly +
                  sspDim F isY k ℓ (tl.map Depth3ProdGate.toMvPoly).sum :=
                sspDim_add_le F isY k ℓ _ _
            _ ≤ 0 + (tl.filter fun G => 1 ≤ G.factors.length).length * B :=
                Nat.add_le_add (le_of_eq h0) htl
            _ = (tl.filter fun G => 1 ≤ G.factors.length).length * B := Nat.zero_add _
  exact haux C.gates hw

omit [Field F] in
/-- Number of positive-fan-in gates is bounded both by `C.size` and by
`sigmaPiSigmaBottomProdWires C`. -/
theorem nzGates_length_le_size_and_wires {N : ℕ} (C : SigmaPiSigma F N) :
    (C.gates.filter fun G => 1 ≤ G.factors.length).length ≤ C.size ∧
      (C.gates.filter fun G => 1 ≤ G.factors.length).length ≤ sigmaPiSigmaBottomProdWires C := by
  refine ⟨List.length_filter_le _ _, ?_⟩
  unfold sigmaPiSigmaBottomProdWires
  induction C.gates with
  | nil => simp
  | cons G tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hlen : 1 ≤ G.factors.length
      · simp only [decide_eq_true hlen, ↓reduceIte, List.length_cons]
        omega
      · simp only [decide_eq_false hlen, Bool.false_eq_true, ↓reduceIte]
        omega

/-- **Repaired Lemma 8 (`SigmaPiSigma` Block-Grouping Bound, all `k ≥ 0`):**
`sspDim F isY k ℓ C.toMvPoly ≤
  C.size * (Nat.choose (max (ceilDiv w t) k) k * Nat.choose (#Z + ℓ + k * t) #Z)`. -/
theorem sigmaPiSigma_sspDim_grouped_le {N w k t ℓ : ℕ} (isY : Fin N → Prop) [DecidablePred isY]
    [DecidableEq F] (ht : 1 ≤ t) (C : SigmaPiSigma F N)
    (hw : ∀ G ∈ C.gates, depth3ProdGateZDeg F isY G ≤ w) :
    sspDim F isY k ℓ C.toMvPoly ≤
      C.size * (Nat.choose (max (ceilDiv w t) k) k *
        Nat.choose ((ZVars isY).card + (ℓ + k * t)) (ZVars isY).card) := by
  rw [Depth3SPS.toMvPoly, Depth3SPS.size, ← List.length_map (f := Depth3ProdGate.toMvPoly)]
  refine sspDim_list_sum_le_mul F isY k ℓ _ _ fun p hp => ?_
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hp
  exact depth3ProdGate_sspDim_grouped_le F isY ht G (hw G hG)

/-- **Repaired Lemma 22 (`HomogSigmaPiSigma` Block-Grouping Bound):**
For every homogeneous depth-3 circuit `C : HomogSigmaPiSigma F N d` and any `t ≥ 1`,
`sspDim F isY k ℓ C.eval ≤
  C.size * (Nat.choose (max (ceilDiv d t) k) k * Nat.choose (#Z + ℓ + k * t) #Z)`. -/
theorem homogSigmaPiSigma_sspDim_grouped_le {N d k t ℓ : ℕ} (isY : Fin N → Prop)
    [DecidablePred isY] [DecidableEq F] (ht : 1 ≤ t) (C : HomogSigmaPiSigma F N d) :
    sspDim F isY k ℓ C.eval ≤
      C.size * (Nat.choose (max (ceilDiv d t) k) k *
        Nat.choose ((ZVars isY).card + (ℓ + k * t)) (ZVars isY).card) := by
  rw [← C.toSigmaPiSigma_toMvPoly, ← C.toSigmaPiSigma_size]
  refine sigmaPiSigma_sspDim_grouped_le F isY ht C.toSigmaPiSigma fun G hG => ?_
  have hlen : G.factors.length ≤ d := C.toSigmaPiSigma_hasProdDegreeBound G hG
  exact (List.length_filter_le _ _).trans hlen

/-- **Counterexamples to unguarded Observation 9 / Lemma 22 when `⌈w/t⌉ < k`:**
On `N = 4` (`y_0, y_1, x_0, x_1`, `isY v := v.val < 2`, `k = 2, ℓ = 1`):
1. `P = y_0 y_1 x_0` (`w = 1, t = 1, r = 1 < 2 = k`) has `sspDim = 3 > 0 = C(1, 2) * C(5, 2)`,
   while the repaired bound gives `C(max 1 2, 2) * C(5, 2) = 10 ≥ 3`.
2. `C = y_0 y_1` (`d = 2, t = 2, r = 1 < 2 = k`) has `sspDim = 3 > 0 = C(1, 2) * C(7, 2)`,
   while the repaired bound gives `C(max 1 2, 2) * C(7, 2) = 21 ≥ 3`. -/
theorem obs9_lemma22_small_blocks_counterexample :
    let isY : Fin 4 → Prop := fun v => v.val < 2
    let P : MvPolynomial (Fin 4) F := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
    let Cpoly : MvPolynomial (Fin 4) F := MvPolynomial.X 0 * MvPolynomial.X 1
    sspDim F isY 2 1 P = 3 ∧
    Nat.choose (ceilDiv 1 1) 2 * Nat.choose (2 + 1 + 2 * 1) 2 = 0 ∧
    3 ≤ Nat.choose (max (ceilDiv 1 1) 2) 2 * Nat.choose (2 + 1 + 2 * 1) 2 ∧
    sspDim F isY 2 1 Cpoly = 3 ∧
    Nat.choose (ceilDiv 2 2) 2 * Nat.choose (2 + 1 + 2 * 2) 2 = 0 ∧
    3 ≤ Nat.choose (max (ceilDiv 2 2) 2) 2 * Nat.choose (2 + 1 + 2 * 2) 2 := by
  classical
  intro isY P Cpoly
  have hZcard : (ZVars isY).card = 2 := by decide
  have hZ2 : (2 : Fin 4) ∈ ZVars isY := by decide
  have hZ3 : (3 : Fin 4) ∈ ZVars isY := by decide
  have hCpoly_dim : sspDim F isY 2 1 Cpoly = 3 := by
    have hderiv : ∀ a b : Fin 2,
        ldv F [⟨a.val, by omega⟩, ⟨b.val, by omega⟩] Cpoly =
          if a ≠ b then (1 : MvPolynomial (Fin 4) F) else 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [Cpoly, ldv_cons, ldv_nil, Derivation.leibniz]
    have hle : sspDim F isY 2 1 Cpoly ≤ 3 := by
      have hsub : sspSpace F isY 2 1 Cpoly ≤ zDegLe F isY 1 := by
        rw [sspSpace, Submodule.span_le]
        rintro p ⟨w, β, hβ, rfl⟩
        have hlist : List.ofFn (fun i : Fin 2 => (w i).1) = [(w 0).1, (w 1).1] := by
          simp [List.ofFn_succ]
        rw [hlist]
        have hd := hderiv ⟨(w 0).1.val, (w 0).2⟩ ⟨(w 1).1.val, (w 1).2⟩
        simp only [Fin.eta] at hd
        rw [hd]
        split_ifs
        · rw [map_one (sigmaY F isY), mul_one]
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hβ))
        · rw [map_zero (sigmaY F isY), mul_zero]; exact Submodule.zero_mem _
      calc sspDim F isY 2 1 Cpoly
          ≤ Module.finrank F (zDegLe F isY 1) := Submodule.finrank_mono hsub
        _ ≤ Nat.choose ((ZVars isY).card + 1) (ZVars isY).card := finrank_zDegLe_le F isY 1
        _ = 3 := by rw [hZcard]; decide
    have hge : 3 ≤ sspDim F isY 2 1 Cpoly := by
      let w01 : Fin 2 → {v : Fin 4 // isY v} := fun i =>
        if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
      have hsig_one : sigmaY F isY (ldv F (List.ofFn fun i => (w01 i).1) Cpoly) = 1 := by
        have hlist : List.ofFn (fun i : Fin 2 => (w01 i).1) = [(0 : Fin 4), (1 : Fin 4)] := by
          simp [List.ofFn_succ, w01]
        rw [hlist]
        have hd := hderiv 0 1
        simp only [ne_eq, zero_ne_one, not_false_eq_true, ↓reduceIte] at hd
        change sigmaY F isY (ldv F [⟨(0 : Fin 2).val, _⟩, ⟨(1 : Fin 2).val, _⟩] Cpoly) = 1
        rw [hd, map_one (sigmaY F isY)]
      have hM : (monosLE (ZVars isY) 1).card ≤ sspDim F isY 2 1 Cpoly := by
        refine card_le_sspDim_of_monomials_mem F isY 2 1 Cpoly _ fun β hβ => ?_
        have hm := monomial_mul_sigmaY_ldv_mem_sspSpace F isY w01 hβ Cpoly
        rw [hsig_one, mul_one] at hm
        exact hm
      rw [card_monosLE, hZcard] at hM
      simpa using hM
    exact le_antisymm hle hge
  have hP_dim : sspDim F isY 2 1 P = 3 := by
    have hPeq : P = MvPolynomial.X 2 * Cpoly := by simp [P, Cpoly]; ring
    rw [hPeq, sspDim_mul_xPoly_eq F isY 2 1 (MvPolynomial.X_ne_zero (2 : Fin 4)) _ Cpoly]
    · exact hCpoly_dim
    · intro v hv
      have hvne : v ≠ 2 := fun heq => by subst heq; simp [isY] at hv
      simp [MvPolynomial.degreeOf_X, hvne]
  refine ⟨hP_dim, by decide, by decide, hCpoly_dim, by decide, by decide⟩

end BlockGrouping

/-! ## Section 3: `(u, y, x)` Coordinates and Affine-Subspace Heavy-Gate Pruning (`Lemma 6`) -/

section AffinePruning

variable {F : Type}

/-- Index of the `i`-th `u`-variable (`0 ≤ i < 10 * m₀`) inside `Fin (30 * m₀)`. -/
def uIdx (m₀ : ℕ) (i : Fin (10 * m₀)) : Fin (30 * m₀) :=
  ⟨i.val, by omega⟩

/-- Index of the `i`-th `y`-variable (`0 ≤ i < 10 * m₀`) inside `Fin (30 * m₀)`. -/
def yIdx (m₀ : ℕ) (i : Fin (10 * m₀)) : Fin (30 * m₀) :=
  ⟨10 * m₀ + i.val, by omega⟩

/-- Index of the `i`-th `x`-variable (`0 ≤ i < 10 * m₀`) inside `Fin (30 * m₀)`. -/
def xIdx (m₀ : ℕ) (i : Fin (10 * m₀)) : Fin (30 * m₀) :=
  ⟨20 * m₀ + i.val, by omega⟩

/-- Reduced index of the `i`-th `y`-variable inside `Fin (19 * m₀)` (`|y| = 10 * m₀`). -/
def redYIdx (m₀ : ℕ) (i : Fin (10 * m₀)) : Fin (19 * m₀) :=
  ⟨i.val, by omega⟩

/-- Reduced index of the `j`-th surviving `x_{S̄}`-variable inside `Fin (19 * m₀)`
(`|x_{S̄}| = 9 * m₀ = n`). -/
def redXIdx (m₀ : ℕ) (j : Fin (9 * m₀)) : Fin (19 * m₀) :=
  ⟨10 * m₀ + j.val, by omega⟩

/-- `Y`-variable predicate on the reduced variable space `Fin (19 * m₀)`. -/
def isRedY (m₀ : ℕ) (v : Fin (19 * m₀)) : Prop :=
  v.val < 10 * m₀

/-- Decidability of `isRedY`. -/
instance isRedY_decidable (m₀ : ℕ) : DecidablePred (isRedY m₀) :=
  fun v => inferInstanceAs (Decidable (v.val < 10 * m₀))

/-- Exact count of `Z`-variables (`x_{S̄}`-variables) in the reduced space `Fin (19 * m₀)`:
`(ZVars (isRedY m₀)).card = 9 * m₀`. -/
theorem card_ZVars_isRedY (m₀ : ℕ) : (ZVars (isRedY m₀)).card = 9 * m₀ := by
  have heq : ZVars (isRedY m₀) = Finset.univ.image (redXIdx m₀) := by
    ext v
    simp only [ZVars, Finset.mem_filter, Finset.mem_univ, true_and, isRedY, not_lt,
      Finset.mem_image]
    constructor
    · intro hv
      refine ⟨⟨v.val - 10 * m₀, by omega⟩, ?_⟩
      ext; simp only [redXIdx]; omega
    · rintro ⟨j, rfl⟩
      simp [redXIdx]
  rw [heq, Finset.card_image_of_injective _ (fun a b h => by
    have hv := congrArg Fin.val h; simp only [redXIdx] at hv; exact Fin.ext (by omega)),
    Finset.card_univ, Fintype.card_fin]

/-- `uIdx`, `yIdx`, and `xIdx` are pairwise disjoint and individually injective. -/
theorem uIdx_inj {m₀ : ℕ} {i j : Fin (10 * m₀)} (h : uIdx m₀ i = uIdx m₀ j) : i = j :=
  Fin.ext (by simpa [uIdx] using congrArg Fin.val h)

/-- `yIdx` is injective. -/
theorem yIdx_inj {m₀ : ℕ} {i j : Fin (10 * m₀)} (h : yIdx m₀ i = yIdx m₀ j) : i = j := by
  have hv := congrArg Fin.val h; simp only [yIdx] at hv; exact Fin.ext (by omega)

/-- `xIdx` is injective. -/
theorem xIdx_inj {m₀ : ℕ} {i j : Fin (10 * m₀)} (h : xIdx m₀ i = xIdx m₀ j) : i = j := by
  have hv := congrArg Fin.val h; simp only [xIdx] at hv; exact Fin.ext (by omega)

/-- `uIdx m₀ i ≠ xIdx m₀ j`. -/
theorem uIdx_ne_xIdx {m₀ : ℕ} (i j : Fin (10 * m₀)) : uIdx m₀ i ≠ xIdx m₀ j := by
  intro h; have hv := congrArg Fin.val h; simp only [uIdx, xIdx] at hv; omega

/-- `yIdx m₀ i ≠ xIdx m₀ j`. -/
theorem yIdx_ne_xIdx {m₀ : ℕ} (i j : Fin (10 * m₀)) : yIdx m₀ i ≠ xIdx m₀ j := by
  intro h; have hv := congrArg Fin.val h; simp only [yIdx, xIdx] at hv; omega

/-- `uIdx m₀ i ≠ yIdx m₀ j`. -/
theorem uIdx_ne_yIdx {m₀ : ℕ} (i j : Fin (10 * m₀)) : uIdx m₀ i ≠ yIdx m₀ j := by
  intro h; have hv := congrArg Fin.val h; simp only [uIdx, yIdx] at hv; omega

/-- `redYIdx` is injective. -/
theorem redYIdx_inj {m₀ : ℕ} {i j : Fin (10 * m₀)} (h : redYIdx m₀ i = redYIdx m₀ j) : i = j :=
  Fin.ext (by simpa [redYIdx] using congrArg Fin.val h)

/-- `redXIdx` is injective. -/
theorem redXIdx_inj {m₀ : ℕ} {i j : Fin (9 * m₀)} (h : redXIdx m₀ i = redXIdx m₀ j) : i = j := by
  have hv := congrArg Fin.val h; simp only [redXIdx] at hv; exact Fin.ext (by omega)

/-- `redYIdx m₀ i ≠ redXIdx m₀ j`. -/
theorem redYIdx_ne_redXIdx {m₀ : ℕ} (i : Fin (10 * m₀)) (j : Fin (9 * m₀)) :
    redYIdx m₀ i ≠ redXIdx m₀ j := by
  intro h; have hv := congrArg Fin.val h; simp only [redYIdx, redXIdx] at hv; omega

/-- Predicate asserting that an affine `LinearForm F (30 * m₀)` has no nonzero `x`-coefficients. -/
def linearFormIsXFree [Zero F] (m₀ : ℕ) (L : LinearForm F (30 * m₀)) : Prop :=
  ∀ i : Fin (10 * m₀), L.coeffs (xIdx m₀ i) = 0

/-- Decidability of `linearFormIsXFree`. -/
instance linearFormIsXFree_decidable [Zero F] [DecidableEq F] (m₀ : ℕ)
    (L : LinearForm F (30 * m₀)) : Decidable (linearFormIsXFree m₀ L) :=
  inferInstanceAs (Decidable (∀ i : Fin (10 * m₀), L.coeffs (xIdx m₀ i) = 0))

/-- The `x`-degree of a `Depth3ProdGate F (30 * m₀)`: number of factors touching at least one
`x`-variable. -/
def gateXDeg [Zero F] [DecidableEq F] (m₀ : ℕ) (G : Depth3ProdGate F (30 * m₀)) : ℕ :=
  (G.factors.filter fun L => ¬ linearFormIsXFree m₀ L).length

/-- Order-preserving enumeration `Fin (9 * m₀) ↪ Fin (10 * m₀)` of the complement `S̄ = univ \ S`
whenever `S : Finset (Fin (10 * m₀))` has cardinality `m₀`. -/
def sbarOrderEmb {m₀ : ℕ} (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) :
    Fin (9 * m₀) ↪o Fin (10 * m₀) :=
  (Finset.univ \ S).orderEmbOfFin (by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]; omega)

/-- Every element in the image of `sbarOrderEmb S hS` lies outside `S`. -/
theorem sbarOrderEmb_not_mem {m₀ : ℕ} (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀)
    (j : Fin (9 * m₀)) : sbarOrderEmb S hS j ∉ S := by
  have hm := Finset.orderEmbOfFin_mem (Finset.univ \ S) (by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]; omega) j
  exact (Finset.mem_sdiff.mp hm).2

/-- Every index `i ∉ S` is hit by a unique `j : Fin (9 * m₀)` under `sbarOrderEmb S hS`. -/
theorem exists_unique_sbarOrderEmb {m₀ : ℕ} (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀)
    {i : Fin (10 * m₀)} (hi : i ∉ S) : ∃! j : Fin (9 * m₀), sbarOrderEmb S hS j = i := by
  have hmem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
  have hiR : i ∈ Set.range (sbarOrderEmb S hS) := by
    rw [sbarOrderEmb, Finset.range_orderEmbOfFin]
    exact hmem
  obtain ⟨j, hj⟩ := hiR
  exact ⟨j, hj, fun j' hj' => (sbarOrderEmb S hS).injective (hj'.trans hj.symm)⟩

/-- An **Affine `x`-Substitution (`AffineXSubst F m₀ S`)** representing `L_S = {x_i - h_i}_{i ∈ S}`
where each `h_i ∈ F[u, y, x_{S̄}]` is free of all `x_j` with `j ∈ S`. -/
structure AffineXSubst (F : Type) [CommSemiring F] (m₀ : ℕ) (S : Finset (Fin (10 * m₀))) where
  -- Affine linear form `h_i ∈ F[u, y, x_{S̄}]` substituted for `x_i` when `i ∈ S`.
  h : Fin (10 * m₀) → LinearForm F (30 * m₀)
  -- No `h_i` (`i ∈ S`) mentions any eliminated variable `x_j` (`j ∈ S`).
  h_free : ∀ i ∈ S, ∀ j ∈ S, (h i).coeffs (xIdx m₀ j) = 0

/-- Expand an `AffineXSubst F m₀ S` into a full substitution `Fin (30 * m₀) → LinearForm F (30 * m₀)`
fixing `u`, `y`, and `x_{S̄}`, and sending `x_i ↦ σ.h i` for `i ∈ S`. -/
def AffineXSubst.toFullSubst [CommSemiring F] {m₀ : ℕ} {S : Finset (Fin (10 * m₀))}
    (σ : AffineXSubst F m₀ S) : Fin (30 * m₀) → LinearForm F (30 * m₀) :=
  fun v =>
    if hv : 20 * m₀ ≤ v.val then
      let i : Fin (10 * m₀) := ⟨v.val - 20 * m₀, by omega⟩
      if i ∈ S then σ.h i else varLinearForm F v
    else
      varLinearForm F v

/-- `σ.toFullSubst` fixes every `u`-variable. -/
@[simp] theorem AffineXSubst.toFullSubst_uIdx [CommSemiring F] {m₀ : ℕ}
    {S : Finset (Fin (10 * m₀))} (σ : AffineXSubst F m₀ S) (i : Fin (10 * m₀)) :
    σ.toFullSubst (uIdx m₀ i) = varLinearForm F (uIdx m₀ i) := by
  have hlt : ¬ (20 * m₀ ≤ (uIdx m₀ i).val) := by simp [uIdx]; omega
  simp [AffineXSubst.toFullSubst, hlt]

/-- `σ.toFullSubst` fixes every `y`-variable. -/
@[simp] theorem AffineXSubst.toFullSubst_yIdx [CommSemiring F] {m₀ : ℕ}
    {S : Finset (Fin (10 * m₀))} (σ : AffineXSubst F m₀ S) (i : Fin (10 * m₀)) :
    σ.toFullSubst (yIdx m₀ i) = varLinearForm F (yIdx m₀ i) := by
  have hlt : ¬ (20 * m₀ ≤ (yIdx m₀ i).val) := by simp [yIdx]; omega
  simp [AffineXSubst.toFullSubst, hlt]

/-- On `xIdx m₀ i`, `σ.toFullSubst` yields `σ.h i` if `i ∈ S` and `varLinearForm F (xIdx m₀ i)`
otherwise. -/
@[simp] theorem AffineXSubst.toFullSubst_xIdx [CommSemiring F] {m₀ : ℕ}
    {S : Finset (Fin (10 * m₀))} (σ : AffineXSubst F m₀ S) (i : Fin (10 * m₀)) :
    σ.toFullSubst (xIdx m₀ i) = if i ∈ S then σ.h i else varLinearForm F (xIdx m₀ i) := by
  have hge : 20 * m₀ ≤ (xIdx m₀ i).val := by simp [xIdx]
  have hsub : (⟨(xIdx m₀ i).val - 20 * m₀, by omega⟩ : Fin (10 * m₀)) = i := by
    ext; simp [xIdx]
  simp only [AffineXSubst.toFullSubst, hge, ↓reduceDIte, hsub]

/-- Specialization map `u_S = 0, u_{S̄} = 1, x_S = 0` projecting `Fin (30 * m₀)` into the reduced
`(y, x_{S̄})` space `Fin (19 * m₀)` (mapping `x_{sbarOrderEmb j} ↦ redXIdx j` and
`y_i ↦ redYIdx i`). -/
noncomputable def uEvalAndProjectSubst [CommSemiring F] {m₀ : ℕ}
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) :
    Fin (30 * m₀) → LinearForm F (19 * m₀) := by
  classical
  exact fun v =>
    if hv1 : v.val < 10 * m₀ then
      let i : Fin (10 * m₀) := ⟨v.val, hv1⟩
      ⟨if i ∈ S then 0 else 1, fun _ => 0⟩
    else if hv2 : v.val < 20 * m₀ then
      varLinearForm F (redYIdx m₀ ⟨v.val - 10 * m₀, by omega⟩)
    else
      let i : Fin (10 * m₀) := ⟨v.val - 20 * m₀, by omega⟩
      if hi : i ∈ S then
        ⟨0, fun _ => 0⟩
      else
        varLinearForm F (redXIdx m₀ (Classical.choose (exists_unique_sbarOrderEmb S hS hi).exists))

/-- On `uIdx m₀ i`, `uEvalAndProjectSubst` evaluates to constant `0` if `i ∈ S` and `1` if `i ∉ S`. -/
theorem uEvalAndProjectSubst_uIdx [CommSemiring F] {m₀ : ℕ}
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) (i : Fin (10 * m₀)) :
    (uEvalAndProjectSubst (F := F) S hS (uIdx m₀ i)).toMvPoly =
      if i ∈ S then 0 else 1 := by
  classical
  by_cases hi : i ∈ S <;> simp [uEvalAndProjectSubst, uIdx, LinearForm.toMvPoly, hi]

/-- On `yIdx m₀ i`, `uEvalAndProjectSubst` yields `varLinearForm F (redYIdx m₀ i)`. -/
theorem uEvalAndProjectSubst_yIdx [CommSemiring F] {m₀ : ℕ}
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) (i : Fin (10 * m₀)) :
    uEvalAndProjectSubst (F := F) S hS (yIdx m₀ i) = varLinearForm F (redYIdx m₀ i) := by
  classical
  have h1 : ¬ ((yIdx m₀ i).val < 10 * m₀) := by simp [yIdx]
  have h2 : (yIdx m₀ i).val < 20 * m₀ := by simp [yIdx]; omega
  have heq : (⟨(yIdx m₀ i).val - 10 * m₀, by omega⟩ : Fin (10 * m₀)) = i := by
    ext; simp [yIdx]
  simp only [uEvalAndProjectSubst, h1, h2, ↓reduceDIte, heq]

/-- On `xIdx m₀ (sbarOrderEmb S hS j)`, `uEvalAndProjectSubst` yields
`varLinearForm F (redXIdx m₀ j)`. -/
theorem uEvalAndProjectSubst_xIdx_sbar [CommSemiring F] {m₀ : ℕ}
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) (j : Fin (9 * m₀)) :
    uEvalAndProjectSubst (F := F) S hS (xIdx m₀ (sbarOrderEmb S hS j)) =
      varLinearForm F (redXIdx m₀ j) := by
  classical
  have h1 : ¬ ((xIdx m₀ (sbarOrderEmb S hS j)).val < 10 * m₀) := by simp [xIdx]; omega
  have h2 : ¬ ((xIdx m₀ (sbarOrderEmb S hS j)).val < 20 * m₀) := by simp [xIdx]
  have heq : (⟨(xIdx m₀ (sbarOrderEmb S hS j)).val - 20 * m₀, by omega⟩ : Fin (10 * m₀)) =
      sbarOrderEmb S hS j := by ext; simp [xIdx]
  have hnot : sbarOrderEmb S hS j ∉ S := sbarOrderEmb_not_mem S hS j
  simp only [uEvalAndProjectSubst, h1, h2, ↓reduceDIte, heq, hnot]
  have hch : Classical.choose (exists_unique_sbarOrderEmb S hS hnot).exists = j :=
    (sbarOrderEmb S hS).injective (Classical.choose_spec (exists_unique_sbarOrderEmb S hS hnot).exists)
  rw [hch]

/-- Combined affine restriction `f_{⟨L_S⟩, u_S = 0}` mapping `Fin (30 * m₀)` into `Fin (19 * m₀)`:
first applies `σ : AffineXSubst F m₀ S`, then sets `u_S = 0, u_{S̄} = 1` and projects to
`(y, x_{S̄})`. -/
noncomputable def restrictToSBarSubst [CommSemiring F] {m₀ : ℕ}
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) (σ : AffineXSubst F m₀ S) :
    Fin (30 * m₀) → LinearForm F (19 * m₀) :=
  substComp σ.toFullSubst (uEvalAndProjectSubst (F := F) S hS)

/-- The polynomial restriction `f ↦ f_{⟨L_S⟩, u_S = 0} ∈ F[y, x_{S̄}]`. -/
noncomputable def restrictToSBar [CommSemiring F] {m₀ : ℕ}
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) (σ : AffineXSubst F m₀ S) :
    MvPolynomial (Fin (30 * m₀)) F →+* MvPolynomial (Fin (19 * m₀)) F :=
  substLinearForm (restrictToSBarSubst S hS σ)

/-- `restrictToSBar` evaluates `uIdx m₀ i` to `0` for `i ∈ S` and `1` for `i ∉ S`. -/
theorem restrictToSBar_uIdx [CommSemiring F] {m₀ : ℕ}
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) (σ : AffineXSubst F m₀ S)
    (i : Fin (10 * m₀)) :
    restrictToSBar S hS σ (MvPolynomial.X (uIdx m₀ i)) = if i ∈ S then 0 else 1 := by
  simp only [restrictToSBar, restrictToSBarSubst, substLinearForm, substComp,
    MvPolynomial.eval₂Hom_X', σ.toFullSubst_uIdx, substInLinearForm_varLinearForm]
  exact uEvalAndProjectSubst_uIdx S hS i

/-- `restrictToSBar` maps `yIdx m₀ i` to `MvPolynomial.X (redYIdx m₀ i)`. -/
theorem restrictToSBar_yIdx [CommSemiring F] {m₀ : ℕ}
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) (σ : AffineXSubst F m₀ S)
    (i : Fin (10 * m₀)) :
    restrictToSBar S hS σ (MvPolynomial.X (yIdx m₀ i)) = MvPolynomial.X (redYIdx m₀ i) := by
  simp only [restrictToSBar, restrictToSBarSubst, substLinearForm, substComp,
    MvPolynomial.eval₂Hom_X', σ.toFullSubst_yIdx, substInLinearForm_varLinearForm,
    uEvalAndProjectSubst_yIdx, varLinearForm_toMvPoly]

/-- `restrictToSBar` maps `xIdx m₀ (sbarOrderEmb S hS j)` to `MvPolynomial.X (redXIdx m₀ j)`. -/
theorem restrictToSBar_xIdx_sbar [CommSemiring F] {m₀ : ℕ}
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) (σ : AffineXSubst F m₀ S)
    (j : Fin (9 * m₀)) :
    restrictToSBar S hS σ (MvPolynomial.X (xIdx m₀ (sbarOrderEmb S hS j))) =
      MvPolynomial.X (redXIdx m₀ j) := by
  have hnot := sbarOrderEmb_not_mem S hS j
  simp only [restrictToSBar, restrictToSBarSubst, substLinearForm, substComp,
    MvPolynomial.eval₂Hom_X', σ.toFullSubst_xIdx, hnot, ↓reduceIte,
    substInLinearForm_varLinearForm, uEvalAndProjectSubst_xIdx_sbar, varLinearForm_toMvPoly]

/-- Any `x`-free linear form `L` in `Fin (30 * m₀)` stays `x_{S̄}`-free after `uEvalAndProjectSubst`. -/
private theorem uEvalAndProjectSubst_preserves_xFree [CommSemiring F] {m₀ : ℕ}
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) {L : LinearForm F (30 * m₀)}
    (hL : linearFormIsXFree m₀ L) :
    ∀ z ∈ ZVars (isRedY m₀), (substInLinearForm (uEvalAndProjectSubst (F := F) S hS) L).coeffs z = 0 := by
  classical
  intro z hz
  have hzge : 10 * m₀ ≤ z.val := by
    have := (Finset.mem_filter.mp hz).2
    simpa [isRedY] using this
  change (∑ v : Fin (30 * m₀), L.coeffs v * (uEvalAndProjectSubst (F := F) S hS v).coeffs z) = 0
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv1 : v.val < 10 * m₀
  · simp [uEvalAndProjectSubst, hv1]
  · by_cases hv2 : v.val < 20 * m₀
    · have hne : z ≠ redYIdx m₀ ⟨v.val - 10 * m₀, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; simp only [redYIdx] at this; omega
      simp [uEvalAndProjectSubst, hv1, hv2, varLinearForm, hne]
    · have hveq : v = xIdx m₀ ⟨v.val - 20 * m₀, by omega⟩ := by
        ext; simp only [xIdx]; omega
      rw [hveq, hL ⟨v.val - 20 * m₀, by omega⟩, zero_mul]

/-- Single-variable `x`-pivot elimination on `Fin (30 * m₀)`: eliminates `xIdx m₀ p` using
`L(u, y, x) = 0` when `L.coeffs (xIdx m₀ p) ≠ 0`, leaving all other variables untouched. -/
private def pivotXSubst [Field F] {m₀ : ℕ} (L : LinearForm F (30 * m₀)) (p : Fin (10 * m₀)) :
    Fin (30 * m₀) → LinearForm F (30 * m₀) :=
  fun v =>
    if v = xIdx m₀ p then
      ⟨-(L.coeffs (xIdx m₀ p))⁻¹ * L.const,
        fun w => if w = xIdx m₀ p then 0 else -(L.coeffs (xIdx m₀ p))⁻¹ * L.coeffs w⟩
    else
      varLinearForm F v

/-- Pivoting on `xIdx m₀ p` annihilates `L` identically when `L.coeffs (xIdx m₀ p) ≠ 0`. -/
private theorem substInLinearForm_pivotXSubst_eq_zero [Field F] {m₀ : ℕ}
    (L : LinearForm F (30 * m₀)) (p : Fin (10 * m₀)) (hp : L.coeffs (xIdx m₀ p) ≠ 0) :
    (substInLinearForm (pivotXSubst L p) L).toMvPoly = 0 := by
  classical
  have hconst : (substInLinearForm (pivotXSubst L p) L).const = 0 := by
    change L.const + ∑ v : Fin (30 * m₀), L.coeffs v * (pivotXSubst L p v).const = 0
    rw [Finset.sum_eq_single (xIdx m₀ p)]
    · simp only [pivotXSubst, ↓reduceIte]
      have hmul : L.coeffs (xIdx m₀ p) * (-(L.coeffs (xIdx m₀ p))⁻¹ * L.const) = -L.const := by
        calc L.coeffs (xIdx m₀ p) * (-(L.coeffs (xIdx m₀ p))⁻¹ * L.const)
            = -(L.coeffs (xIdx m₀ p) * (L.coeffs (xIdx m₀ p))⁻¹) * L.const := by ring
          _ = -1 * L.const := by rw [mul_inv_cancel₀ hp]
          _ = -L.const := by ring
      rw [hmul, add_neg_cancel]
    · intro v _ hv; simp [pivotXSubst, hv, varLinearForm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hcoeffs : ∀ w : Fin (30 * m₀), (substInLinearForm (pivotXSubst L p) L).coeffs w = 0 := by
    intro w
    change (∑ v : Fin (30 * m₀), L.coeffs v * (pivotXSubst L p v).coeffs w) = 0
    by_cases hw : w = xIdx m₀ p
    · subst hw
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v = xIdx m₀ p
      · subst hv; simp [pivotXSubst]
      · simp [pivotXSubst, hv, varLinearForm, Ne.symm hv]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (xIdx m₀ p))]
      have h1 : (pivotXSubst L p (xIdx m₀ p)).coeffs w =
          -(L.coeffs (xIdx m₀ p))⁻¹ * L.coeffs w := by simp [pivotXSubst, hw]
      have h2 : (∑ v ∈ Finset.univ.erase (xIdx m₀ p),
          L.coeffs v * (pivotXSubst L p v).coeffs w) = L.coeffs w := by
        rw [Finset.sum_eq_single w]
        · simp [pivotXSubst, hw, varLinearForm]
        · intro v hv hvw
          have hvp : v ≠ xIdx m₀ p := (Finset.mem_erase.mp hv).1
          simp [pivotXSubst, hvp, varLinearForm, Ne.symm hvw]
        · intro hnot
          exact absurd (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩) hnot
      rw [h1, h2]
      calc L.coeffs (xIdx m₀ p) * (-(L.coeffs (xIdx m₀ p))⁻¹ * L.coeffs w) + L.coeffs w
          = (1 - L.coeffs (xIdx m₀ p) * (L.coeffs (xIdx m₀ p))⁻¹) * L.coeffs w := by ring
        _ = (1 - 1) * L.coeffs w := by rw [mul_inv_cancel₀ hp]
        _ = 0 := by ring
  unfold LinearForm.toMvPoly
  rw [hconst, map_zero, zero_add]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [hcoeffs w, map_zero, zero_mul]

/-- Any `x`-free linear form is fixed verbatim by `AffineXSubst.toFullSubst`. -/
private theorem substInLinearForm_toFullSubst_of_xFree [CommSemiring F] {m₀ : ℕ}
    {S : Finset (Fin (10 * m₀))} (σ : AffineXSubst F m₀ S)
    {L : LinearForm F (30 * m₀)} (hL : linearFormIsXFree m₀ L) :
    substInLinearForm σ.toFullSubst L = L := by
  classical
  cases L with
  | mk c cs =>
      have hL' : ∀ i : Fin (10 * m₀), cs (xIdx m₀ i) = 0 := hL
      simp only [substInLinearForm]
      refine congrArg₂ LinearForm.mk ?_ (funext fun w => ?_)
      · have hsum : (∑ v : Fin (30 * m₀), cs v * (σ.toFullSubst v).const) = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          by_cases hv : 20 * m₀ ≤ v.val
          · have hveq : v = xIdx m₀ ⟨v.val - 20 * m₀, by omega⟩ := by ext; simp only [xIdx]; omega
            rw [hveq, hL' ⟨v.val - 20 * m₀, by omega⟩, zero_mul]
          · simp [AffineXSubst.toFullSubst, hv, varLinearForm]
        rw [hsum, add_zero]
      · by_cases hw : 20 * m₀ ≤ w.val
        · have hweq : w = xIdx m₀ ⟨w.val - 20 * m₀, by omega⟩ := by ext; simp only [xIdx]; omega
          rw [hweq, hL' ⟨w.val - 20 * m₀, by omega⟩]
          refine Finset.sum_eq_zero fun v _ => ?_
          by_cases hv : 20 * m₀ ≤ v.val
          · have hveq : v = xIdx m₀ ⟨v.val - 20 * m₀, by omega⟩ := by ext; simp only [xIdx]; omega
            rw [hveq, hL' ⟨v.val - 20 * m₀, by omega⟩, zero_mul]
          · have hvw : xIdx m₀ ⟨w.val - 20 * m₀, by omega⟩ ≠ v := by
              intro h; have := congrArg Fin.val h; simp only [xIdx] at this; omega
            simp [AffineXSubst.toFullSubst, hv, varLinearForm, hvw]
        · rw [Finset.sum_eq_single w]
          · simp [AffineXSubst.toFullSubst, hw, varLinearForm]
          · intro v _ hvw
            by_cases hv : 20 * m₀ ≤ v.val
            · have hveq : v = xIdx m₀ ⟨v.val - 20 * m₀, by omega⟩ := by ext; simp only [xIdx]; omega
              rw [hveq, hL' ⟨v.val - 20 * m₀, by omega⟩, zero_mul]
            · simp [AffineXSubst.toFullSubst, hv, varLinearForm, Ne.symm hvw]
          · intro hnot; exact absurd (Finset.mem_univ w) hnot

/-- After applying `σ.toFullSubst`, no `x_j` with `j ∈ S` appears in any substituted linear form. -/
private theorem substInLinearForm_toFullSubst_elim_S [CommSemiring F] {m₀ : ℕ}
    {S : Finset (Fin (10 * m₀))} (σ : AffineXSubst F m₀ S)
    (L : LinearForm F (30 * m₀)) {j : Fin (10 * m₀)} (hj : j ∈ S) :
    (substInLinearForm σ.toFullSubst L).coeffs (xIdx m₀ j) = 0 := by
  change (∑ v : Fin (30 * m₀), L.coeffs v * (σ.toFullSubst v).coeffs (xIdx m₀ j)) = 0
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : 20 * m₀ ≤ v.val
  · let i : Fin (10 * m₀) := ⟨v.val - 20 * m₀, by omega⟩
    have hveq : v = xIdx m₀ i := by ext; simp only [xIdx, i]; omega
    rw [hveq, σ.toFullSubst_xIdx]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, σ.h_free i hi j hj, mul_zero]
    · have hij : xIdx m₀ j ≠ xIdx m₀ i := fun heq => hi (xIdx_inj heq ▸ hj)
      simp [hi, varLinearForm, hij]
  · have hne : xIdx m₀ j ≠ v := fun heq => by
      have := congrArg Fin.val heq; simp only [xIdx] at this; omega
    simp [AffineXSubst.toFullSubst, hv, varLinearForm, hne]

/-- Composing `σ : AffineXSubst F m₀ S` with a single `x`-pivot at `p ∉ S` produces a valid
`AffineXSubst F m₀ (insert p S)` whose `toFullSubst` equals `substComp σ.toFullSubst (pivotXSubst L' p)`. -/
private def AffineXSubst.extendPivot [Field F] {m₀ : ℕ} {S : Finset (Fin (10 * m₀))}
    (σ : AffineXSubst F m₀ S) (L' : LinearForm F (30 * m₀))
    (hL'S : ∀ j ∈ S, L'.coeffs (xIdx m₀ j) = 0) (p : Fin (10 * m₀)) :
    AffineXSubst F m₀ (insert p S) where
  h := fun i =>
    if i = p then
      pivotXSubst L' p (xIdx m₀ p)
    else
      substInLinearForm (pivotXSubst L' p) (σ.h i)
  h_free := by
    intro i hi j hj
    have hpiv_free : ∀ q ∈ insert p S,
        (pivotXSubst L' p (xIdx m₀ p)).coeffs (xIdx m₀ q) = 0 := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · simp [pivotXSubst]
      · by_cases hqp : q = p
        · subst hqp; simp [pivotXSubst]
        · have hne : xIdx m₀ q ≠ xIdx m₀ p := fun h => hqp (xIdx_inj h)
          simp [pivotXSubst, hne, hL'S q hqS]
    by_cases hip : i = p
    · subst hip
      simpa using hpiv_free j hj
    · have hiS : i ∈ S := (Finset.mem_insert.mp hi).resolve_left hip
      simp only [hip, ↓reduceIte]
      change (∑ v : Fin (30 * m₀), (σ.h i).coeffs v * (pivotXSubst L' p v).coeffs (xIdx m₀ j)) = 0
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hvp : v = xIdx m₀ p
      · subst hvp; rw [hpiv_free j hj, mul_zero]
      · by_cases hvj : v = xIdx m₀ j
        · subst hvj
          have hjS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left fun hjp => hvp (by rw [hjp])
          rw [σ.h_free i hiS j hjS, zero_mul]
        · simp [pivotXSubst, hvp, varLinearForm, Ne.symm hvj]

/-- `σ.extendPivot` agrees with `substComp σ.toFullSubst (pivotXSubst L' p)` on every coordinate. -/
private theorem AffineXSubst.extendPivot_toFullSubst [Field F] {m₀ : ℕ}
    {S : Finset (Fin (10 * m₀))} (σ : AffineXSubst F m₀ S)
    (L' : LinearForm F (30 * m₀)) (hL'S : ∀ j ∈ S, L'.coeffs (xIdx m₀ j) = 0)
    {p : Fin (10 * m₀)} (hp : p ∉ S) :
    (σ.extendPivot L' hL'S p).toFullSubst = substComp σ.toFullSubst (pivotXSubst L' p) := by
  funext v
  simp only [substComp]
  by_cases hv : 20 * m₀ ≤ v.val
  · let i : Fin (10 * m₀) := ⟨v.val - 20 * m₀, by omega⟩
    have hveq : v = xIdx m₀ i := by ext; simp only [xIdx, i]; omega
    rw [hveq, (σ.extendPivot L' hL'S p).toFullSubst_xIdx, σ.toFullSubst_xIdx]
    by_cases hip : i = p
    · subst hip
      simp [AffineXSubst.extendPivot, hp]
    · by_cases hiS : i ∈ S
      · simp [AffineXSubst.extendPivot, hip, hiS]
      · have hne : xIdx m₀ i ≠ xIdx m₀ p := fun h => hip (xIdx_inj h)
        simp [hip, hiS, pivotXSubst, hne]
  · have hvp : v ≠ xIdx m₀ p := fun h => by
      have := congrArg Fin.val h; simp only [xIdx] at this; omega
    simp [AffineXSubst.toFullSubst, hv, pivotXSubst, hvp]

/-- **Iterative Heavy-Gate `x`-Elimination (`Obs. 10 & 11`):**
Given any list `heavy` of product gates in `Fin (30 * m₀)`, produces `S : Finset (Fin (10 * m₀))`
with `S.card ≤ heavy.length` and `σ : AffineXSubst F m₀ S` such that every gate `G ∈ heavy`
either evaluates to `0` under `σ.toFullSubst` or has all `x`-free factors. -/
theorem kst16_iterative_x_elim [Field F] [DecidableEq F] {m₀ : ℕ}
    (heavy : List (Depth3ProdGate F (30 * m₀))) :
    ∃ (S : Finset (Fin (10 * m₀))) (σ : AffineXSubst F m₀ S),
      S.card ≤ heavy.length ∧
      ∀ G ∈ heavy,
        (substInProdGate σ.toFullSubst G).toMvPoly = 0 ∨
          ∀ L ∈ (substInProdGate σ.toFullSubst G).factors, linearFormIsXFree m₀ L := by
  induction heavy with
  | nil =>
      refine ⟨∅, ⟨fun _ => ⟨0, fun _ => 0⟩, fun _ hi => by simp at hi⟩, le_refl _, ?_⟩
      intro G hG; cases hG
  | cons G tl ih =>
      obtain ⟨S, σ, hScard, htl⟩ := ih
      let G' := substInProdGate σ.toFullSubst G
      by_cases hfree : ∀ L ∈ G'.factors, linearFormIsXFree m₀ L
      · refine ⟨S, σ, by simp only [List.length_cons]; omega, fun H hH => ?_⟩
        rcases List.mem_cons.mp hH with rfl | hHtl
        · exact Or.inr hfree
        · exact htl H hHtl
      · push Not at hfree
        obtain ⟨L', hL'mem, hL'not⟩ := hfree
        unfold linearFormIsXFree at hL'not
        push Not at hL'not
        obtain ⟨p, hpne⟩ := hL'not
        have hL'S : ∀ j ∈ S, L'.coeffs (xIdx m₀ j) = 0 := by
          intro j hj
          obtain ⟨L₀, _, rfl⟩ := List.mem_map.mp hL'mem
          exact substInLinearForm_toFullSubst_elim_S σ L₀ hj
        have hp_not : p ∉ S := fun hpS => hpne (hL'S p hpS)
        let σ' := σ.extendPivot L' hL'S p
        have hcomp : σ'.toFullSubst = substComp σ.toFullSubst (pivotXSubst L' p) :=
          σ.extendPivot_toFullSubst L' hL'S hp_not
        refine ⟨insert p S, σ', ?_, fun H hH => ?_⟩
        · rw [Finset.card_insert_of_notMem hp_not, List.length_cons]; omega
        · rcases List.mem_cons.mp hH with rfl | hHtl
          · left
            rw [substInProdGate_toMvPoly, hcomp, substLinearForm_comp, ← substInProdGate_toMvPoly]
            change substLinearForm (pivotXSubst L' p) G'.toMvPoly = 0
            rw [← substInProdGate_toMvPoly]
            unfold substInProdGate Depth3ProdGate.toMvPoly
            have hz : (0 : MvPolynomial (Fin (30 * m₀)) F) ∈
                ((G'.factors.map (substInLinearForm (pivotXSubst L' p))).map LinearForm.toMvPoly) := by
              rw [List.mem_map]
              exact ⟨substInLinearForm (pivotXSubst L' p) L',
                List.mem_map.mpr ⟨L', hL'mem, rfl⟩,
                substInLinearForm_pivotXSubst_eq_zero L' p hpne⟩
            rw [List.prod_eq_zero hz, mul_zero]
          · rcases htl H hHtl with h0 | hall
            · left
              rw [substInProdGate_toMvPoly, hcomp, substLinearForm_comp, ← substInProdGate_toMvPoly,
                h0, map_zero]
            · right
              intro L hL
              obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
              have hL1 : linearFormIsXFree m₀ (substInLinearForm σ.toFullSubst L₀) :=
                hall _ (List.mem_map.mpr ⟨L₀, hL₀, rfl⟩)
              rw [hcomp, substInLinearForm_substComp]
              intro q
              change (∑ v : Fin (30 * m₀),
                (substInLinearForm σ.toFullSubst L₀).coeffs v *
                  (pivotXSubst L' p v).coeffs (xIdx m₀ q)) = 0
              refine Finset.sum_eq_zero fun v _ => ?_
              by_cases hv : 20 * m₀ ≤ v.val
              · have hveq : v = xIdx m₀ ⟨v.val - 20 * m₀, by omega⟩ := by
                  ext; simp only [xIdx]; omega
                rw [hveq, hL1 ⟨v.val - 20 * m₀, by omega⟩, zero_mul]
              · have hvp : v ≠ xIdx m₀ p := fun h => by
                  have := congrArg Fin.val h; simp only [xIdx] at this; omega
                have hvq : xIdx m₀ q ≠ v := fun h => by
                  have := congrArg Fin.val h; simp only [xIdx] at this; omega
                simp [pivotXSubst, hvp, varLinearForm, hvq]

/-- Pad an `AffineXSubst F m₀ S` (`S.card ≤ m₀`) up to a superset `S' ⊇ S` of exact size `m₀` by
setting the extra `x`-variables `j ∈ S' \ S` to `0`. -/
private def AffineXSubst.padZero [CommSemiring F] {m₀ : ℕ}
    {S S' : Finset (Fin (10 * m₀))} (_hsub : S ⊆ S') (σ : AffineXSubst F m₀ S) :
    AffineXSubst F m₀ S' where
  h := fun i =>
    if i ∈ S then
      ⟨(σ.h i).const, fun v =>
        if hv : 20 * m₀ ≤ v.val then
          if (⟨v.val - 20 * m₀, by omega⟩ : Fin (10 * m₀)) ∈ S' then 0 else (σ.h i).coeffs v
        else (σ.h i).coeffs v⟩
    else ⟨0, fun _ => 0⟩
  h_free := by
    intro i _ j hj
    by_cases hi : i ∈ S
    · have hge : 20 * m₀ ≤ (xIdx m₀ j).val := by simp [xIdx]
      have hsub_j : (⟨(xIdx m₀ j).val - 20 * m₀, by omega⟩ : Fin (10 * m₀)) = j := by
        ext; simp [xIdx]
      simp [hi, hge, hsub_j, hj]
    · simp [hi]

/-- Padding `σ` to `S' ⊇ S` via `padZero` equals composing `σ.toFullSubst` with the zeroing
substitution `x_j ↦ 0` for `j ∈ S' \ S`. -/
private def zeroExtraX [CommSemiring F] {m₀ : ℕ} (S' : Finset (Fin (10 * m₀))) :
    Fin (30 * m₀) → LinearForm F (30 * m₀) :=
  fun v =>
    if hv : 20 * m₀ ≤ v.val then
      if (⟨v.val - 20 * m₀, by omega⟩ : Fin (10 * m₀)) ∈ S' then ⟨0, fun _ => 0⟩
      else varLinearForm F v
    else varLinearForm F v

private theorem AffineXSubst.padZero_toFullSubst [CommSemiring F] {m₀ : ℕ}
    {S S' : Finset (Fin (10 * m₀))} (hsub : S ⊆ S') (σ : AffineXSubst F m₀ S) :
    (σ.padZero hsub).toFullSubst = substComp σ.toFullSubst (zeroExtraX S') := by
  classical
  funext v
  simp only [substComp]
  by_cases hv : 20 * m₀ ≤ v.val
  · let i : Fin (10 * m₀) := ⟨v.val - 20 * m₀, by omega⟩
    have hveq : v = xIdx m₀ i := by ext; simp only [xIdx, i]; omega
    rw [hveq, (σ.padZero hsub).toFullSubst_xIdx, σ.toFullSubst_xIdx]
    by_cases hiS : i ∈ S
    · have hiS' : i ∈ S' := hsub hiS
      simp only [hiS, hiS', ↓reduceIte, AffineXSubst.padZero]
      cases hhi : σ.h i with
      | mk c cs =>
          simp only [substInLinearForm]
          refine congrArg₂ LinearForm.mk ?_ (funext fun w => ?_)
          · have hsum : (∑ u : Fin (30 * m₀), cs u * (zeroExtraX S' u).const) = 0 := by
              refine Finset.sum_eq_zero fun u _ => ?_
              unfold zeroExtraX
              split_ifs <;> simp [varLinearForm]
            exact ((congrArg (c + ·) hsum).trans (add_zero c)).symm
          · by_cases hw : 20 * m₀ ≤ w.val
            · by_cases hwS' : (⟨w.val - 20 * m₀, by omega⟩ : Fin (10 * m₀)) ∈ S'
              · simp only [hw, hwS', ↓reduceDIte, ↓reduceIte]
                refine (Finset.sum_eq_zero fun u _ => ?_).symm
                by_cases hu : 20 * m₀ ≤ u.val
                · by_cases huS' : (⟨u.val - 20 * m₀, by omega⟩ : Fin (10 * m₀)) ∈ S'
                  · simp [zeroExtraX, hu, huS']
                  · have huw : w ≠ u := fun heq => huS' (by subst heq; exact hwS')
                    simp [zeroExtraX, hu, huS', varLinearForm, huw]
                · have huw : w ≠ u := fun heq => hu (heq ▸ hw)
                  simp [zeroExtraX, hu, varLinearForm, huw]
              · simp only [hw, hwS', ↓reduceDIte, ↓reduceIte]
                rw [Finset.sum_eq_single w]
                · simp [zeroExtraX, hw, hwS', varLinearForm]
                · intro u _ huw
                  unfold zeroExtraX
                  split_ifs <;> simp [varLinearForm, Ne.symm huw]
                · intro hnot; exact absurd (Finset.mem_univ w) hnot
            · simp only [hw, ↓reduceDIte]
              rw [Finset.sum_eq_single w]
              · simp [zeroExtraX, hw, varLinearForm]
              · intro u _ huw
                unfold zeroExtraX
                split_ifs <;> simp [varLinearForm, Ne.symm huw]
              · intro hnot; exact absurd (Finset.mem_univ w) hnot
    · by_cases hiS' : i ∈ S'
      · have hge : 20 * m₀ ≤ (xIdx m₀ i).val := by simp [xIdx]
        have hsub_i : (⟨(xIdx m₀ i).val - 20 * m₀, by omega⟩ : Fin (10 * m₀)) = i := by
          ext; simp [xIdx]
        simp [hiS, hiS', AffineXSubst.padZero, zeroExtraX, hge, hsub_i]
      · have hge : 20 * m₀ ≤ (xIdx m₀ i).val := by simp [xIdx]
        have hsub_i : (⟨(xIdx m₀ i).val - 20 * m₀, by omega⟩ : Fin (10 * m₀)) = i := by
          ext; simp [xIdx]
        simp [hiS, hiS', zeroExtraX, hge, hsub_i]
  · simp [AffineXSubst.toFullSubst, hv, zeroExtraX]

/-- `gateXDeg` cannot increase under `σ.toFullSubst`. -/
private theorem gateXDeg_substInProdGate_le [CommSemiring F] [DecidableEq F] {m₀ : ℕ}
    {S : Finset (Fin (10 * m₀))} (σ : AffineXSubst F m₀ S) (G : Depth3ProdGate F (30 * m₀)) :
    gateXDeg m₀ (substInProdGate σ.toFullSubst G) ≤ gateXDeg m₀ G := by
  unfold gateXDeg substInProdGate
  dsimp only
  induction G.factors with
  | nil => simp
  | cons L tl ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hL : linearFormIsXFree m₀ L
      · have hL' : linearFormIsXFree m₀ (substInLinearForm σ.toFullSubst L) := by
          rw [substInLinearForm_toFullSubst_of_xFree σ hL]; exact hL
        simp only [hL, hL', not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [hL, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
        by_cases hL' : linearFormIsXFree m₀ (substInLinearForm σ.toFullSubst L)
        · simp only [hL', not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [hL', not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]; omega

/-- `depth3ProdGateZDeg` after `uEvalAndProjectSubst` is at most `gateXDeg`. -/
private theorem depth3ProdGateZDeg_project_le [Field F] [DecidableEq F] {m₀ : ℕ}
    (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) (G : Depth3ProdGate F (30 * m₀)) :
    depth3ProdGateZDeg F (isRedY m₀)
      (substInProdGate (uEvalAndProjectSubst (F := F) S hS) G) ≤ gateXDeg m₀ G := by
  unfold depth3ProdGateZDeg gateXDeg substInProdGate
  dsimp only
  induction G.factors with
  | nil => simp
  | cons L tl ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hL : linearFormIsXFree m₀ L
      · have hno : ¬ ∃ z ∈ ZVars (isRedY m₀),
            (substInLinearForm (uEvalAndProjectSubst (F := F) S hS) L).coeffs z ≠ 0 := by
          push Not
          exact uEvalAndProjectSubst_preserves_xFree S hS hL
        simp only [hL, hno, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [hL, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
        by_cases hno : ∃ z ∈ ZVars (isRedY m₀),
            (substInLinearForm (uEvalAndProjectSubst (F := F) S hS) L).coeffs z ≠ 0
        · simp only [hno, decide_true, ↓reduceIte, List.length_cons]; omega
        · simp only [hno, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

-- Replace any gate that evaluates to `0` under `φ` with the empty zero gate `⟨0, []⟩`.
open Classical in
private noncomputable def pruneZeroGates [CommSemiring F] {n m : ℕ}
    (φ : Fin n → LinearForm F m) (C : SigmaPiSigma F n) : SigmaPiSigma F m :=
  ⟨C.gates.map fun G =>
    if (substInProdGate φ G).toMvPoly = 0 then ⟨0, []⟩ else substInProdGate φ G⟩

private theorem pruneZeroGates_toMvPoly [CommSemiring F] {n m : ℕ}
    (φ : Fin n → LinearForm F m) (C : SigmaPiSigma F n) :
    (pruneZeroGates φ C).toMvPoly = substLinearForm φ C.toMvPoly := by
  rw [← substInDepth3SPS_toMvPoly φ C]
  unfold pruneZeroGates substInDepth3SPS Depth3SPS.toMvPoly
  rw [List.map_map, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun G _ => ?_
  dsimp only [Function.comp_apply]
  split_ifs with hz
  · rw [hz]; simp [Depth3ProdGate.toMvPoly]
  · rfl

private theorem pruneZeroGates_size [CommSemiring F] {n m : ℕ}
    (φ : Fin n → LinearForm F m) (C : SigmaPiSigma F n) :
    (pruneZeroGates φ C).size = C.size := by
  simp [pruneZeroGates, Depth3SPS.size]

private theorem pruneZeroGates_nz_le [CommSemiring F] {n m : ℕ}
    (φ : Fin n → LinearForm F m) (C : SigmaPiSigma F n) :
    ((pruneZeroGates φ C).gates.filter fun G => 1 ≤ G.factors.length).length ≤
      (C.gates.filter fun G => 1 ≤ G.factors.length).length := by
  unfold pruneZeroGates
  dsimp only
  induction C.gates with
  | nil => simp
  | cons G tl ih =>
      simp only [List.map_cons, List.filter_cons]
      split_ifs <;> (simp_all [substInProdGate_factors_length]; try omega)

/-- **KST '16 Lemma 6 & Corollary 7 (Affine-Subspace Heavy-Gate Pruning over Every Field):**
If `C : SigmaPiSigma F (30 * m₀)` has at most `m₀` gates of `x`-degree `≥ D_thr` (`1 ≤ D_thr`),
then there exist `S : Finset (Fin (10 * m₀))` with `S.card = m₀`, an affine substitution
`σ : AffineXSubst F m₀ S`, and a pruned circuit `D : SigmaPiSigma F (19 * m₀)` computing
`restrictToSBar S hS σ C.toMvPoly` such that:
1. `D.size ≤ C.size`,
2. positive-fan-in gate count does not increase, and
3. every gate `G ∈ D.gates` has `depth3ProdGateZDeg F (isRedY m₀) G < D_thr`. -/
theorem kst16_lemma6_and_cor7_affine_pruning [Field F] [DecidableEq F] {m₀ D_thr : ℕ}
    (hD : 1 ≤ D_thr) (C : SigmaPiSigma F (30 * m₀))
    (hheavy : (C.gates.filter fun G => D_thr ≤ gateXDeg m₀ G).length ≤ m₀) :
    ∃ (S : Finset (Fin (10 * m₀))) (hS : S.card = m₀) (σ : AffineXSubst F m₀ S)
      (D : SigmaPiSigma F (19 * m₀)),
      D.toMvPoly = restrictToSBar S hS σ C.toMvPoly ∧
      D.size ≤ C.size ∧
      (D.gates.filter fun G => 1 ≤ G.factors.length).length ≤
        (C.gates.filter fun G => 1 ≤ G.factors.length).length ∧
      ∀ G ∈ D.gates, depth3ProdGateZDeg F (isRedY m₀) G < D_thr := by
  classical
  let heavy := C.gates.filter fun G => D_thr ≤ gateXDeg m₀ G
  obtain ⟨S₀, σ₀, hS₀card, hS₀elim⟩ := kst16_iterative_x_elim heavy
  have hS₀_le : S₀.card ≤ m₀ := hS₀card.trans hheavy
  have hcomp_card : m₀ - S₀.card ≤ (Finset.univ \ S₀ : Finset (Fin (10 * m₀))).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hcomp_card
  have hdisj : Disjoint S₀ E := Finset.disjoint_left.mpr fun j hjS hjE =>
    (Finset.mem_sdiff.mp (hEsub hjE)).2 hjS
  let S : Finset (Fin (10 * m₀)) := S₀ ∪ E
  have hS : S.card = m₀ := by
    rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
  let σ : AffineXSubst F m₀ S := σ₀.padZero Finset.subset_union_left
  let φ := restrictToSBarSubst S hS σ
  let D : SigmaPiSigma F (19 * m₀) := pruneZeroGates φ C
  refine ⟨S, hS, σ, D, pruneZeroGates_toMvPoly φ C, le_of_eq (pruneZeroGates_size φ C),
    pruneZeroGates_nz_le φ C, ?_⟩
  intro G' hG'
  unfold D pruneZeroGates at hG'
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hG'
  by_cases hz : (substInProdGate φ G).toMvPoly = 0
  · simp only [hz, ↓reduceIte, depth3ProdGateZDeg, List.filter_nil, List.length_nil]
    omega
  · simp only [hz, ↓reduceIte]
    by_cases hhv : D_thr ≤ gateXDeg m₀ G
    · have hGmem : G ∈ heavy := List.mem_filter.mpr ⟨hG, decide_eq_true hhv⟩
      have hpad_comp : σ.toFullSubst = substComp σ₀.toFullSubst (zeroExtraX S) :=
        σ₀.padZero_toFullSubst Finset.subset_union_left
      rcases hS₀elim G hGmem with h0 | hall
      · exfalso
        apply hz
        rw [substInProdGate_toMvPoly]
        dsimp only [φ, restrictToSBarSubst]
        rw [substLinearForm_comp, hpad_comp, substLinearForm_comp, ← substInProdGate_toMvPoly,
          h0, map_zero, map_zero]
      · have hall_pad : ∀ L ∈ (substInProdGate σ.toFullSubst G).factors,
            linearFormIsXFree m₀ L := by
          intro L hL
          obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
          have hL1 : linearFormIsXFree m₀ (substInLinearForm σ₀.toFullSubst L₀) :=
            hall _ (List.mem_map.mpr ⟨L₀, hL₀, rfl⟩)
          rw [hpad_comp, substInLinearForm_substComp]
          intro q
          change (∑ v : Fin (30 * m₀),
            (substInLinearForm σ₀.toFullSubst L₀).coeffs v *
              (zeroExtraX S v).coeffs (xIdx m₀ q)) = 0
          refine Finset.sum_eq_zero fun v _ => ?_
          by_cases hv : 20 * m₀ ≤ v.val
          · have hveq : v = xIdx m₀ ⟨v.val - 20 * m₀, by omega⟩ := by
              ext; simp only [xIdx]; omega
            rw [hveq, hL1 ⟨v.val - 20 * m₀, by omega⟩, zero_mul]
          · have hvq : xIdx m₀ q ≠ v := fun h => by
              have := congrArg Fin.val h; simp only [xIdx] at this; omega
            simp [zeroExtraX, hv, varLinearForm, hvq]
        have hxdeg0 : gateXDeg m₀ (substInProdGate σ.toFullSubst G) = 0 := by
          unfold gateXDeg
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro L hL; simp [hall_pad L hL]
        have hcomp_gate : substInProdGate φ G =
            substInProdGate (uEvalAndProjectSubst (F := F) S hS)
              (substInProdGate σ.toFullSubst G) := by
          simp only [substInProdGate, List.map_map, φ, restrictToSBarSubst]
          congr 1
          refine List.map_congr_left fun L _ => ?_
          exact substInLinearForm_substComp σ.toFullSubst (uEvalAndProjectSubst (F := F) S hS) L
        rw [hcomp_gate]
        have hle := depth3ProdGateZDeg_project_le S hS (substInProdGate σ.toFullSubst G)
        omega
    · have hcomp_gate : substInProdGate φ G =
          substInProdGate (uEvalAndProjectSubst (F := F) S hS)
            (substInProdGate σ.toFullSubst G) := by
        simp only [substInProdGate, List.map_map, φ, restrictToSBarSubst]
        congr 1
        refine List.map_congr_left fun L _ => ?_
        exact substInLinearForm_substComp σ.toFullSubst (uEvalAndProjectSubst (F := F) S hS) L
      rw [hcomp_gate]
      have h1 := depth3ProdGateZDeg_project_le S hS (substInProdGate σ.toFullSubst G)
      have h2 := gateXDeg_substInProdGate_le σ G
      omega

end AffinePruning

/-! ## Section 4: Multilinear Derivatives, Bonferroni, and Shifted-Cone Intersection (`Prop. 19`) -/

section ConeAndBonferroni

/-- Product of distinct `MvPolynomial.X` variables equals `MvPolynomial.monomial (subsetMono T) 1`. -/
theorem prod_X_eq_monomial_subsetMono {R : Type} [CommRing R] {N : ℕ} (T : Finset (Fin N)) :
    (∏ v ∈ T, (MvPolynomial.X v : MvPolynomial (Fin N) R)) =
      MvPolynomial.monomial (subsetMono T) (1 : R) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      have h0 : subsetMono (∅ : Finset (Fin N)) = 0 := by ext v; simp
      simp [h0]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      apply congrArg (fun m => MvPolynomial.monomial m (1 : R))
      ext v
      by_cases hva : v = a
      · subst hva; simp [subsetMono_apply, ha]
      · simp [subsetMono_apply, hva]

/-- Exact `ldv` of a multilinear `y`-monomial times a `y`-free polynomial along a list of `k`
distinct variables. -/
theorem ldv_prod_X_mul_yFree {F : Type} [Field F] {N k : ℕ} (w : Fin k → Fin N)
    (hw : Function.Injective w) (T : Finset (Fin N)) (hTcard : T.card = k)
    {g : MvPolynomial (Fin N) F} (hg : ∀ i : Fin k, g.degreeOf (w i) = 0) :
    ldv F (List.ofFn w) ((∏ v ∈ T, (MvPolynomial.X v : MvPolynomial (Fin N) F)) * g) =
      if T = Finset.univ.image w then g else 0 := by
  classical
  have hg_list : ∀ v ∈ List.ofFn w, g.degreeOf v = 0 := fun v hv => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv; exact hg i
  have hcomm : ldv F (List.ofFn w) ((∏ v ∈ T, MvPolynomial.X v) * g) =
      g * ldv F (List.ofFn w) (∏ v ∈ T, MvPolynomial.X v) := by
    rw [mul_comm, ldv_mul_of_forall_degreeOf_eq_zero F _ hg_list]
  rw [hcomm, prod_X_eq_monomial_subsetMono]
  have hldv_mono : ∀ (l : List (Fin N)) (U : Finset (Fin N)), l.Nodup →
      ldv F l (MvPolynomial.monomial (subsetMono U) (1 : F)) =
        if l.toFinset ⊆ U then MvPolynomial.monomial (subsetMono (U \ l.toFinset)) (1 : F) else 0 := by
    intro l
    induction l with
    | nil => intro U _; simp [ldv]
    | cons a tl ih =>
        intro U hnd
        obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnd
        rw [ldv_cons, ih U htl_nd]
        by_cases hsub : tl.toFinset ⊆ U
        · simp only [hsub, ↓reduceIte]
          by_cases haU : a ∈ U
          · have ha_sdiff : a ∈ U \ tl.toFinset :=
              Finset.mem_sdiff.mpr ⟨haU, by simpa using ha_not⟩
            have hcons_sub : (a :: tl).toFinset ⊆ U := by
              intro x hx
              simp only [List.toFinset_cons, Finset.mem_insert] at hx
              rcases hx with rfl | hxtl
              · exact haU
              · exact hsub hxtl
            simp only [hcons_sub, ↓reduceIte]
            have hsplit : subsetMono (U \ tl.toFinset) =
                subsetMono (U \ (a :: tl).toFinset) + Finsupp.single a 1 := by
              ext v
              by_cases hva : v = a
              · subst hva; simp [subsetMono_apply, ha_sdiff]
              · simp [subsetMono_apply, hva]
            rw [hsplit, MvPolynomial.pderiv_monomial]
            have hcoeff : ((subsetMono (U \ (a :: tl).toFinset) + Finsupp.single a 1 : Fin N →₀ ℕ) a : F) = 1 := by
              simp [subsetMono_apply]
            have hsub_single : subsetMono (U \ (a :: tl).toFinset) + Finsupp.single a 1 - Finsupp.single a 1 =
                subsetMono (U \ (a :: tl).toFinset) := add_tsub_cancel_right _ _
            rw [hcoeff, hsub_single, mul_one]
          · have hnot_sub : ¬ ((a :: tl).toFinset ⊆ U) := fun h => haU (h (by simp))
            simp only [hnot_sub, ↓reduceIte]
            apply pderiv_eq_zero_of_degreeOf_eq_zero F a
            rw [MvPolynomial.degreeOf_eq_sup]
            refine Nat.eq_zero_of_le_zero (Finset.sup_le fun μ hμ => ?_)
            have hμeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
            rw [hμeq, subsetMono_apply]
            have ha_not_sd : a ∉ U \ tl.toFinset := fun hm => haU (Finset.mem_sdiff.mp hm).1
            simp [ha_not_sd]
        · have hnot_sub : ¬ ((a :: tl).toFinset ⊆ U) := fun h =>
            hsub (fun x hx => h (by simp [hx]))
          simp only [hsub, hnot_sub, ↓reduceIte, map_zero]
  have hnd_w : (List.ofFn w).Nodup := List.nodup_ofFn.mpr hw
  have htoFin_w : (List.ofFn w).toFinset = Finset.univ.image w := by ext v; simp [List.mem_ofFn]
  rw [hldv_mono _ T hnd_w, htoFin_w]
  by_cases heq : T = Finset.univ.image w
  · subst heq
    have h0 : subsetMono (Finset.univ.image w \ Finset.univ.image w) = 0 := by
      simp only [Finset.sdiff_self]; ext v; simp
    simp only [Finset.Subset.refl, ↓reduceIte, h0, MvPolynomial.monomial_zero', map_one, mul_one]
  · have hnot_sub : ¬ (Finset.univ.image w ⊆ T) := by
      intro hsub
      have hcard_img : (Finset.univ.image w).card = k := by
        rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]
      exact heq (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    simp [heq, hnot_sub]

/-- **Exact `ℕ` Bonferroni Inclusion-Exclusion Inequality:**
For any finite family of finsets `B : ι → Finset α`,
`2 * ∑ i ∈ s, (B i).card ≤ 2 * (s.biUnion B).card + ∑ i ∈ s, ∑ j ∈ s.erase i, (B i ∩ B j).card`. -/
theorem bonferroni_biUnion_card_ge {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (B : ι → Finset α) :
    2 * ∑ i ∈ s, (B i).card ≤
      2 * (s.biUnion B).card + ∑ i ∈ s, ∑ j ∈ s.erase i, (B i ∩ B j).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.biUnion_insert]
      have hunion := Finset.card_union_add_card_inter (B a) (t.biUnion B)
      have hinter_le : (B a ∩ t.biUnion B).card ≤ ∑ j ∈ t, (B a ∩ B j).card := by
        rw [Finset.inter_biUnion]
        exact Finset.card_biUnion_le
      have hpair_split :
          ∑ i ∈ insert a t, ∑ j ∈ (insert a t).erase i, (B i ∩ B j).card =
            2 * (∑ j ∈ t, (B a ∩ B j).card) +
              ∑ i ∈ t, ∑ j ∈ t.erase i, (B i ∩ B j).card := by
        rw [Finset.sum_insert ha, Finset.erase_insert ha]
        have hrest : ∑ i ∈ t, ∑ j ∈ (insert a t).erase i, (B i ∩ B j).card =
            (∑ i ∈ t, (B a ∩ B i).card) + ∑ i ∈ t, ∑ j ∈ t.erase i, (B i ∩ B j).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          have her : (insert a t).erase i = insert a (t.erase i) := Finset.erase_insert_of_ne hia.symm
          have ha_not : a ∉ t.erase i := fun hm => ha (Finset.mem_of_mem_erase hm)
          rw [her, Finset.sum_insert ha_not, Finset.inter_comm (B i) (B a)]
        rw [hrest]; ring
      rw [hpair_split]
      omega

/-- **KST '16 Proposition 19 (Shifted-Cone Intersection Bound):**
If `L₁, L₂ ⊆ Fin N` satisfy `d ≤ (L₂ \ L₁).card` and `d ≤ ℓ`, then the intersection of shifted
cones `(monosLE S ℓ).image (· + subsetMono L₁)` and `(monosLE S ℓ).image (· + subsetMono L₂)`
has cardinality at most `Nat.choose (S.card + (ℓ - d)) S.card`. -/
theorem kst16_prop19_cone_intersection {N : ℕ} (S L₁ L₂ : Finset (Fin N)) (ℓ d : ℕ)
    (hd : d ≤ (L₂ \ L₁).card) (hdℓ : d ≤ ℓ) :
    (((monosLE S ℓ).image (fun μ => μ + subsetMono L₁)) ∩
      ((monosLE S ℓ).image (fun μ => μ + subsetMono L₂))).card ≤
      Nat.choose (S.card + (ℓ - d)) S.card := by
  classical
  let A₁ := (monosLE S ℓ).image (fun μ => μ + subsetMono L₁)
  let A₂ := (monosLE S ℓ).image (fun μ => μ + subsetMono L₂)
  have hsub : A₁ ∩ A₂ ⊆
      (monosLE S (ℓ - d)).image (fun μ₀ => μ₀ + subsetMono (L₂ \ L₁) + subsetMono L₁) := by
    intro ν hν
    rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hν
    obtain ⟨⟨μ₁, hμ₁, rfl⟩, ⟨μ₂, _, heq⟩⟩ := hν
    have hle : subsetMono (L₂ \ L₁) ≤ μ₁ := fun v => by
      rw [subsetMono_apply]
      split_ifs with hv
      · rw [Finset.mem_sdiff] at hv
        have hfv := DFunLike.congr_fun heq v
        simp only [Finsupp.add_apply, subsetMono_apply, hv.1, hv.2, ↓reduceIte] at hfv
        omega
      · exact Nat.zero_le _
    have hdeg_sd : (subsetMono (L₂ \ L₁)).degree = (L₂ \ L₁).card := by
      rw [Finsupp.degree_eq_sum]
      simp only [subsetMono_apply, Finset.sum_boole, Nat.cast_id]
      congr 1; ext v; simp [Finset.mem_sdiff]
    have hsplit : μ₁ = (μ₁ - subsetMono (L₂ \ L₁)) + subsetMono (L₂ \ L₁) :=
      (tsub_add_cancel_of_le hle).symm
    have hdeg1 : μ₁.degree ≤ ℓ := (mem_monosLE.mp hμ₁).2
    have hdeg0 : (μ₁ - subsetMono (L₂ \ L₁)).degree ≤ ℓ - d := by
      have hadd : μ₁.degree = (μ₁ - subsetMono (L₂ \ L₁)).degree + (subsetMono (L₂ \ L₁)).degree := by
        conv_lhs => rw [hsplit, map_add]
      omega
    have hsupp0 : (μ₁ - subsetMono (L₂ \ L₁)).support ⊆ S := fun v hv => by
      rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hv
      exact (mem_monosLE.mp hμ₁).1 (Finsupp.mem_support_iff.mpr (by omega))
    exact Finset.mem_image.mpr ⟨μ₁ - subsetMono (L₂ \ L₁), mem_monosLE.mpr ⟨hsupp0, hdeg0⟩,
      by rw [← hsplit]⟩
  calc (A₁ ∩ A₂).card
      ≤ ((monosLE S (ℓ - d)).image (fun μ₀ => μ₀ + subsetMono (L₂ \ L₁) + subsetMono L₁)).card :=
        Finset.card_le_card hsub
    _ ≤ (monosLE S (ℓ - d)).card := Finset.card_image_le
    _ = Nat.choose (S.card + (ℓ - d)) S.card := by rw [card_monosLE, Nat.choose_symm_add]

/-- Exact binomial ratio lower bound: for `1 ≤ ℓ` and `d ≤ ℓ`,
`(1 + (n : ℝ) / (ℓ : ℝ)) ^ d * (Nat.choose (n + (ℓ - d)) n : ℝ) ≤ (Nat.choose (n + ℓ) n : ℝ)`. -/
theorem choose_ratio_ge_one_add_pow {n ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hdℓ : d ≤ ℓ) :
    (1 + (n : ℝ) / (ℓ : ℝ)) ^ d * (Nat.choose (n + (ℓ - d)) n : ℝ) ≤
      (Nat.choose (n + ℓ) n : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hd' : d ≤ ℓ := by omega
      have hih := ih hd'
      have hstep : (1 + (n : ℝ) / (ℓ : ℝ)) * (Nat.choose (n + (ℓ - (d + 1))) n : ℝ) ≤
          (Nat.choose (n + (ℓ - d)) n : ℝ) := by
        have hid : (ℓ - d) * Nat.choose (n + (ℓ - d)) n =
            (n + (ℓ - d)) * Nat.choose (n + (ℓ - (d + 1))) n := by
          have h2 : ℓ - d = (ℓ - (d + 1)) + 1 := by omega
          have hsym1 : Nat.choose (n + (ℓ - d)) n = Nat.choose (n + (ℓ - d)) (ℓ - d) :=
            Nat.choose_symm_add
          have hsym2 : Nat.choose (n + (ℓ - (d + 1))) n = Nat.choose (n + (ℓ - (d + 1))) (ℓ - (d + 1)) :=
            Nat.choose_symm_add
          rw [hsym1, hsym2, Nat.add_comm n (ℓ - d), Nat.add_comm n (ℓ - (d + 1))]
          have hmul := Nat.add_one_mul_choose_eq (n + (ℓ - (d + 1))) (ℓ - (d + 1))
          have h3 : ℓ - (d + 1) + n = n + (ℓ - (d + 1)) := Nat.add_comm _ _
          have h4 : ℓ - d + n = n + (ℓ - (d + 1)) + 1 := by omega
          rw [h3, h4, h2]
          rw [Nat.mul_comm, ← hmul, Nat.mul_comm]
        have hidR : ((ℓ - d : ℕ) : ℝ) * (Nat.choose (n + (ℓ - d)) n : ℝ) =
            ((n + (ℓ - d) : ℕ) : ℝ) * (Nat.choose (n + (ℓ - (d + 1))) n : ℝ) := by
          exact_mod_cast hid
        have hpos1 : (0 : ℝ) < ((ℓ - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos2 : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle_den : ((ℓ - d : ℕ) : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr (by omega)
        have hfrac : 1 + (n : ℝ) / (ℓ : ℝ) ≤ ((n + (ℓ - d) : ℕ) : ℝ) / ((ℓ - d : ℕ) : ℝ) := by
          rw [le_div_iff₀ hpos1]
          push_cast
          have : (n : ℝ) / (ℓ : ℝ) * ((ℓ - d : ℕ) : ℝ) ≤ (n : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hpos2]
            exact mul_le_mul_of_nonneg_left hle_den (Nat.cast_nonneg n)
          linarith
        calc (1 + (n : ℝ) / (ℓ : ℝ)) * (Nat.choose (n + (ℓ - (d + 1))) n : ℝ)
            ≤ (((n + (ℓ - d) : ℕ) : ℝ) / ((ℓ - d : ℕ) : ℝ)) *
                (Nat.choose (n + (ℓ - (d + 1))) n : ℝ) :=
              mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
          _ = (Nat.choose (n + (ℓ - d)) n : ℝ) := by
              rw [div_mul_eq_mul_div, ← hidR, mul_div_cancel_left₀ _ hpos1.ne']
      calc (1 + (n : ℝ) / (ℓ : ℝ)) ^ (d + 1) * (Nat.choose (n + (ℓ - (d + 1))) n : ℝ)
          = (1 + (n : ℝ) / (ℓ : ℝ)) ^ d *
              ((1 + (n : ℝ) / (ℓ : ℝ)) * (Nat.choose (n + (ℓ - (d + 1))) n : ℝ)) := by
              rw [pow_succ]; ring
        _ ≤ (1 + (n : ℝ) / (ℓ : ℝ)) ^ d * (Nat.choose (n + (ℓ - d)) n : ℝ) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ (Nat.choose (n + ℓ) n : ℝ) := hih

end ConeAndBonferroni

end PNP.KST16ShiftedPartialsAndPruningCore
