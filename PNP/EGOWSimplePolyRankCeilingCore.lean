/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.Depth3HomogeneousCircuitAndPDCore
import PNP.ShiftedPartialDerivativesCore

/-!
# EGOW Rank Ceilings and Generic Rank Lower Bounds for Tensors and Waring Powers

This module formalizes the barriers of Efremenko, Garg, Oliveira, and Wigderson (*ITCS 2018*,
`doi:10.4230/LIPIcs.ITCS.2018.1`) for `3`-tensors (`Theorem 1.1`), general `d`-tensors, and
Waring powers of linear forms (`Theorem 1.2`), paired with unconditional generic lower bounds
and explicit tightness witnesses over finite and infinite fields:

1. **Unconditional Generic Lower Bounds (`Section 1`):**
   - Proves the polynomial-map non-surjectivity lemma `poly_map_misses_point` over infinite fields
     (combining finite-dimensional monomial counting `finrank_degLe_le` and
     `mvPoly_eq_zero_of_eval_zero_grid`) together with finite-field cardinality counting.
   - Deduces unconditional generic tensor rank lower bounds `generic_dtensor_rank_lower_bound`
     (`Ω_d(n^{d-1})`) and `generic_3tensor_rank_lower_bound` (`Ω(n²)`), as well as the generic
     Waring rank lower bound `generic_waring_rank_lower_bound` (`Ω_d(n^d / (d · n))`) on
     `HomogPolySpace F n d` over **every** field `F` (finite or infinite).
2. **EGOW `3`-Tensor & `d`-Tensor Ceilings and Field-Extension Lifting (`Section 2`):**
   - Establishes the `O(n · r)` ceiling for `3`-tensors (`egow_3tensor_ceiling_over_field`),
     the symbolic algebraic-closure extension (`egow_3tensor_ceiling_symbolic`), and explicit
     prime-field extension lifting into `GaloisField p m` (`egow_3tensor_ceiling_zmod`).
   - Packages **EGOW Theorem 1.1** (`egow_3tensor_linear_rank_barrier`): any linear matrix-rank
     measure bounded by `r` on rank-1 `3`-tensors has global ceiling `(6 * n + 2) * r` (`O(n)`
     gap), whereas generic `3`-tensors require rank `Ω(n²)`.
3. **Ryser Polarization and EGOW Waring Rank Ceiling (`Section 3`):**
   - Proves Ryser's polarization identity `ryser_polarization` over any commutative ring `R`,
     deducing the `O_d(n^{⌊d/2⌋})` ceiling `egow_waring_rank_ceiling` (and algebraic-closure
     lifting `egow_waring_rank_ceiling_symbolic`) for homogeneous degree-`d` polynomials whenever
     `(d.factorial : F) ≠ 0`, forming **EGOW Theorem 1.2**.
4. **Sharpness / Tightness Witnesses (`Section 4`):**
   - Constructs `flatten3Mat` achieving `Θ(n)` on `3`-tensors (`1` on rank-1 vs. `n` on a
     diagonal tensor), `flattenDMat` achieving `Θ(n^{⌊d/2⌋})` on `d`-tensors, and a
     characteristic-free partial-derivative witness (`pdDimEq_waring_power_le_one` vs.
     `pdDimEq_sharp_witness_ge`) achieving `C(m, k) = Ω_d(n^{⌊d/2⌋})` over **every** field `F`.
-/

namespace PNP.EGOWSimplePolyRankCeilingCore

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.PartialDerivMatrixRankBounds
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.ShiftedPartialDerivativesCore
open PNP.EGOWSubadditiveRankMeasureCore

/-! ## Section 1: Polynomial Non-Surjectivity and Generic Rank Lower Bounds -/

/-- Combinatorial growth lemma: for any `M < N` and `δ ≥ 1`, there exists `D : Nat` such that
`Nat.choose (M + δ * D) M < Nat.choose (N + D) N`. -/
theorem exists_choose_lt_of_lt {M N δ : Nat} (hMN : M < N) :
    ∃ D : Nat, Nat.choose (M + δ * D) M < Nat.choose (N + D) N := by
  let D : Nat := N.factorial * (M + δ) ^ M + 1
  refine ⟨D, ?_⟩
  have hDpos : 1 ≤ D := by omega
  have hMfact : 1 ≤ M.factorial := Nat.factorial_pos M
  have hNfact : 1 ≤ N.factorial := Nat.factorial_pos N
  have hfac_pos : 0 < M.factorial * N.factorial := Nat.mul_pos hMfact hNfact
  have hmul_ub : Nat.choose (M + δ * D) M * M.factorial ≤ ((M + δ) * D) ^ M := by
    have hdf : (M + δ * D).descFactorial M = (M + δ * D).choose M * M.factorial :=
      (Nat.descFactorial_eq_factorial_mul_choose (M + δ * D) M).trans (Nat.mul_comm _ _)
    have hle_pow : (M + δ * D).descFactorial M ≤ (M + δ * D) ^ M :=
      Nat.descFactorial_le_pow (M + δ * D) M
    have hbase : M + δ * D ≤ (M + δ) * D := by
      have hMD : M ≤ M * D := Nat.le_mul_of_pos_right M hDpos
      nlinarith
    calc Nat.choose (M + δ * D) M * M.factorial
        = (M + δ * D).descFactorial M := hdf.symm
      _ ≤ (M + δ * D) ^ M := hle_pow
      _ ≤ ((M + δ) * D) ^ M := Nat.pow_le_pow_left hbase M
  have hmul_lb : D ^ N ≤ Nat.choose (N + D) N * N.factorial := by
    have hdf : (N + D).descFactorial N = (N + D).choose N * N.factorial :=
      (Nat.descFactorial_eq_factorial_mul_choose (N + D) N).trans (Nat.mul_comm _ _)
    rw [← hdf, Nat.descFactorial_eq_prod_range]
    calc D ^ N = ∏ _i ∈ Finset.range N, D := by simp
      _ ≤ ∏ i ∈ Finset.range N, (N + D - i) := by
          refine Finset.prod_le_prod fun i hi => ?_
          have hiN : i < N := Finset.mem_range.mp hi
          omega
  have hDM_pos : 0 < D ^ M := Nat.pow_pos hDpos
  have hstrict : M.factorial * N.factorial * Nat.choose (M + δ * D) M <
      M.factorial * N.factorial * Nat.choose (N + D) N := by
    calc M.factorial * N.factorial * Nat.choose (M + δ * D) M
        = N.factorial * (Nat.choose (M + δ * D) M * M.factorial) := by ring
      _ ≤ N.factorial * (((M + δ) * D) ^ M) := Nat.mul_le_mul_left _ hmul_ub
      _ = (N.factorial * (M + δ) ^ M) * D ^ M := by
          rw [mul_pow]; ring
      _ < D * D ^ M := Nat.mul_lt_mul_of_pos_right (by dsimp [D]; omega) hDM_pos
      _ = D ^ (M + 1) := by rw [pow_succ']
      _ ≤ D ^ N := Nat.pow_le_pow_right hDpos hMN
      _ ≤ M.factorial * D ^ N := Nat.le_mul_of_pos_left _ hMfact
      _ ≤ M.factorial * (Nat.choose (N + D) N * N.factorial) := Nat.mul_le_mul_left _ hmul_lb
      _ = M.factorial * N.factorial * Nat.choose (N + D) N := by ring
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- **Polynomial-Map Non-Surjectivity over Infinite Fields (`poly_map_misses_point`):**
Any polynomial map `Φ : Fin N → MvPolynomial (Fin M) F` with `M < N` and `(Φ j).totalDegree ≤ δ`
misses at least one target vector `z : Fin N → F` whenever `Infinite F`. -/
theorem poly_map_misses_point {F : Type} [Field F] [Infinite F] {M N δ : Nat}
    (hMN : M < N) (Φ : Fin N → MvPolynomial (Fin M) F)
    (hdeg : ∀ j : Fin N, (Φ j).totalDegree ≤ δ) :
    ∃ z : Fin N → F, ∀ w : Fin M → F, z ≠ fun j => (Φ j).eval w := by
  classical
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le M) hMN
  obtain ⟨D, hD_lt⟩ := exists_choose_lt_of_lt (δ := δ) hMN
  let monosN : Finset (Fin N →₀ Nat) := monosLE (Finset.univ : Finset (Fin N)) D
  have hcard_monos : Fintype.card ↥monosN = Nat.choose (N + D) N := by
    rw [Fintype.card_coe, card_monosLE, Finset.card_univ, Fintype.card_fin, Nat.choose_symm_add]
  have hfin_degLe : Module.finrank F (degLe F M (δ * D)) ≤ Nat.choose (M + δ * D) M :=
    finrank_degLe_le F M (δ * D)
  have hlt_card : Module.finrank F (degLe F M (δ * D)) < Fintype.card ↥monosN := by omega
  let prodTerm : ↥monosN → MvPolynomial (Fin M) F := fun μ => ∏ j : Fin N, Φ j ^ (μ.1 j)
  have hmem_degLe : ∀ μ : ↥monosN, prodTerm μ ∈ degLe F M (δ * D) := by
    intro μ
    rw [MvPolynomial.mem_restrictTotalDegree]
    have hdeg_le : (μ.1).degree ≤ D := (mem_monosLE.mp μ.2).2
    calc (∏ j : Fin N, Φ j ^ (μ.1 j)).totalDegree
        ≤ ∑ j : Fin N, (Φ j ^ (μ.1 j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ j : Fin N, μ.1 j * (Φ j).totalDegree := by
          refine Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow (Φ j) (μ.1 j)
      _ ≤ ∑ j : Fin N, μ.1 j * δ := by
          refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hdeg j)
      _ = (∑ j : Fin N, μ.1 j) * δ := by rw [← Finset.sum_mul]
      _ = (μ.1).degree * δ := by
          congr 1
          rw [Finsupp.degree_apply]
          exact (Finset.sum_subset (Finset.subset_univ _) fun _ _ hi =>
            Finsupp.notMem_support_iff.mp hi).symm
      _ ≤ D * δ := Nat.mul_le_mul_right δ hdeg_le
      _ = δ * D := Nat.mul_comm D δ
  let vecFam : ↥monosN → degLe F M (δ * D) := fun μ => ⟨prodTerm μ, hmem_degLe μ⟩
  have hnot_li : ¬ LinearIndependent F vecFam := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c, hc_sum, μ₀, hc_ne⟩ := hnot_li
  let P : MvPolynomial (Fin N) F := ∑ μ : ↥monosN, MvPolynomial.monomial μ.1 (c μ)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : MvPolynomial (Fin N) F => q.coeff μ₀.1) h0
    rw [MvPolynomial.coeff_sum] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
    have hsingle : (∑ μ : ↥monosN, (MvPolynomial.monomial μ.1 (c μ)).coeff μ₀.1) = c μ₀ := by
      rw [Finset.sum_eq_single μ₀]
      · simp
      · intro μ _ hne
        have hval : μ.1 ≠ μ₀.1 := fun h => hne (Subtype.ext h)
        simp [MvPolynomial.coeff_monomial, hval]
      · intro hnot; exact absurd (Finset.mem_univ μ₀) hnot
    rw [hsingle] at hcoeff
    exact hc_ne hcoeff
  have hP_deg : P.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun μ _ => ?_
    exact (MvPolynomial.totalDegree_monomial_le μ.1 (c μ)).trans (mem_monosLE.mp μ.2).2
  have hP_aeval : MvPolynomial.aeval Φ P = 0 := by
    have hae : MvPolynomial.aeval Φ P = ∑ μ : ↥monosN, c μ • prodTerm μ := by
      dsimp only [P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.smul_eq_C_mul]
      congr 1
      dsimp only [prodTerm, Finsupp.prod]
      exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
    rw [hae]
    have hc_val := congrArg Subtype.val hc_sum
    simpa [Submodule.coe_sum, Submodule.coe_smul, vecFam] using hc_val
  obtain ⟨S_grid, hS_card⟩ := Infinite.exists_subset_card_eq F (D + 1)
  have hS_ne : S_grid.Nonempty := Finset.card_pos.mp (by omega)
  have hnot_grid : ¬ ∀ z : Fin N → F, (∀ j : Fin N, z j ∈ S_grid) → P.eval z = 0 := by
    intro hall
    exact hP_ne (mvPoly_eq_zero_of_eval_zero_grid P S_grid hS_ne (fun j => by
      have := MvPolynomial.degreeOf_le_totalDegree P j
      omega) hall)
  push Not at hnot_grid
  obtain ⟨z, _, hz_ne⟩ := hnot_grid
  refine ⟨z, fun w hw => ?_⟩
  apply hz_ne
  have hev : P.eval z = (MvPolynomial.aeval Φ P).eval w := by
    rw [hw]
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [hev, hP_aeval]
  simp

/-- **Unconditional Generic `d`-Tensor Rank Lower Bound (`generic_dtensor_rank_lower_bound`):**
Over **every** field `F` (finite or infinite), for any `d, n, r : Nat` with `1 ≤ n` and
`d * r * n < n ^ d`, there exists a `d`-tensor `T : TensorSpace F d n` that does **not** have
tensor rank `≤ r`. -/
theorem generic_dtensor_rank_lower_bound (F : Type) [Field F] {d n r : Nat}
    (_hn : 1 ≤ n) (hgap : d * r * n < n ^ d) :
    ∃ T : TensorSpace F d n, ¬ HasTensorRankAtMost T r := by
  classical
  by_cases hFin : Finite F
  · let : Fintype F := Fintype.ofFinite F
    let idxMap : (Fin r → Fin d → Fin n → F) → TensorSpace F d n :=
      fun vs => ∑ t : Fin r, rankOneTensor (vs t)
    have hcard_dom : Fintype.card (Fin r → Fin d → Fin n → F) =
        (Fintype.card F) ^ (d * r * n) := by
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    have hcard_cod : Fintype.card (TensorSpace F d n) = (Fintype.card F) ^ (n ^ d) := by
      simp [TensorSpace, Fintype.card_pi]
    have hlt_q : 1 < Fintype.card F := Fintype.one_lt_card
    have hcard_lt : Fintype.card (Fin r → Fin d → Fin n → F) <
        Fintype.card (TensorSpace F d n) := by
      rw [hcard_dom, hcard_cod]
      exact pow_lt_pow_right₀ hlt_q hgap
    have hnot_surj : ¬ Function.Surjective idxMap := by
      intro hsurj
      have hle := Fintype.card_le_of_surjective idxMap hsurj
      omega
    rw [Function.Surjective] at hnot_surj
    push Not at hnot_surj
    obtain ⟨T, hT⟩ := hnot_surj
    exact ⟨T, fun ⟨vs, hvs⟩ => hT vs hvs.symm⟩
  · have : Infinite F := not_finite_iff_infinite.mp hFin
    let eDom : (Fin r × Fin d × Fin n) ≃ Fin (d * r * n) :=
      Fintype.equivFinOfCardEq (by simp; ring)
    let eCod : (Fin d → Fin n) ≃ Fin (n ^ d) :=
      Fintype.equivFinOfCardEq (by simp)
    let Φ : Fin (n ^ d) → MvPolynomial (Fin (d * r * n)) F := fun j =>
      ∑ t : Fin r, ∏ m : Fin d, MvPolynomial.X (eDom (t, m, eCod.symm j m))
    have hdeg : ∀ j : Fin (n ^ d), (Φ j).totalDegree ≤ d := by
      intro j
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      refine Finset.sup_le fun t _ => ?_
      calc (∏ m : Fin d, MvPolynomial.X (eDom (t, m, eCod.symm j m))).totalDegree
          ≤ ∑ _m : Fin d, (MvPolynomial.X (R := F) _).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _m : Fin d, 1 := Finset.sum_le_sum fun m _ =>
            (MvPolynomial.totalDegree_X (R := F) _).le
        _ = d := by simp
    obtain ⟨z, hz⟩ := poly_map_misses_point (δ := d) hgap Φ hdeg
    let T : TensorSpace F d n := fun idx => z (eCod idx)
    refine ⟨T, fun ⟨vs, hvs⟩ => ?_⟩
    let w : Fin (d * r * n) → F := fun a =>
      let p := eDom.symm a
      vs p.1 p.2.1 p.2.2
    apply hz w
    ext j
    simp only [Φ, map_sum, map_prod, MvPolynomial.eval_X, w, Equiv.symm_apply_apply]
    have hT := congrFun hvs (eCod.symm j)
    simpa [T, Equiv.apply_symm_apply, rankOneTensor] using hT

/-- **Unconditional Generic `3`-Tensor Rank Lower Bound (`generic_3tensor_rank_lower_bound`):**
Over **every** field `F` (finite or infinite), whenever `3 * r * n < n ^ 3` (i.e. `r < n² / 3`),
there exists an `n × n × n` `3`-tensor requiring tensor rank strictly greater than `r`. -/
theorem generic_3tensor_rank_lower_bound (F : Type) [Field F] {n r : Nat}
    (hn : 1 ≤ n) (hgap : 3 * r * n < n ^ 3) :
    ∃ T : TensorSpace F 3 n, ¬ HasTensorRankAtMost T r :=
  generic_dtensor_rank_lower_bound F hn hgap

/-- Submodule of homogeneous degree-`d` polynomials in `n` variables over `F`. -/
noncomputable abbrev HomogPolySpace (F : Type) [Field F] (n d : Nat) :
    Submodule F (MvPolynomial (Fin n) F) :=
  MvPolynomial.homogeneousSubmodule (Fin n) F d

/-- Index set of monomial exponents of total degree `d` in `n` variables. -/
noncomputable def homogMonoSet (n d : Nat) : Finset (Fin n →₀ Nat) :=
  (Finset.univ : Finset (Fin n)).finsuppAntidiag d

/-- Membership in `homogMonoSet n d` characterizes degree-`d` exponent vectors. -/
theorem mem_homogMonoSet {n d : Nat} {μ : Fin n →₀ Nat} :
    μ ∈ homogMonoSet n d ↔ μ.degree = d := by
  unfold homogMonoSet
  rw [Finset.mem_finsuppAntidiag, and_iff_left (Finset.subset_univ _)]
  have hsum : Finset.univ.sum μ = μ.degree := by
    rw [Finsupp.degree_apply]
    exact (Finset.sum_subset (Finset.subset_univ μ.support)
      fun _ _ hi => Finsupp.notMem_support_iff.mp hi).symm
  rw [hsum]

/-- Exact cardinality of `homogMonoSet n d`: `Nat.choose (n + d - 1) d`. -/
theorem card_homogMonoSet (n d : Nat) :
    (homogMonoSet n d).card = Nat.choose (n + d - 1) d := by
  unfold homogMonoSet
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]

/-- A polynomial belongs to `HomogPolySpace F n d` if and only if every monomial in its support
lies in `homogMonoSet n d`. -/
theorem mem_homogPolySpace_iff {F : Type} [Field F] {n d : Nat}
    {f : MvPolynomial (Fin n) F} :
    f ∈ HomogPolySpace F n d ↔ ∀ μ ∈ f.support, μ ∈ homogMonoSet n d := by
  have hw : ∀ ν : Fin n →₀ Nat, Finsupp.weight (1 : Fin n → Nat) ν = ν.degree := fun ν => by
    change (Finsupp.linearCombination ℕ (1 : Fin n → ℕ) ν) = ∑ i ∈ ν.support, ν i
    rw [Finsupp.linearCombination_apply]
    simp [Finsupp.sum]
  rw [MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.IsHomogeneous]
  constructor
  · intro h μ hμ
    exact mem_homogMonoSet.mpr ((hw μ).symm.trans (h (MvPolynomial.mem_support_iff.mp hμ)))
  · intro h μ hμ
    exact (hw μ).trans (mem_homogMonoSet.mp (h μ (MvPolynomial.mem_support_iff.mpr hμ)))

/-- Linear isomorphism between `HomogPolySpace F n d` and coefficient vectors indexed by
`↥(homogMonoSet n d)`. -/
noncomputable def homogCoeffEquiv (F : Type) [Field F] (n d : Nat) :
    HomogPolySpace F n d ≃ₗ[F] (↥(homogMonoSet n d) → F) where
  toFun f μ := f.1.coeff μ.1
  map_add' f g := by ext μ; simp
  map_smul' c f := by ext μ; simp
  invFun v :=
    ⟨∑ μ : ↥(homogMonoSet n d), MvPolynomial.monomial μ.1 (v μ), by
      refine Submodule.sum_mem _ fun μ _ => ?_
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_monomial (v μ) (mem_homogMonoSet.mp μ.2)⟩
  left_inv f := by
    classical
    apply Subtype.ext
    dsimp only
    conv_rhs => rw [MvPolynomial.as_sum f.1]
    have hsum_sub : (∑ μ ∈ f.1.support, MvPolynomial.monomial μ (f.1.coeff μ)) =
        ∑ μ ∈ homogMonoSet n d, MvPolynomial.monomial μ (f.1.coeff μ) := by
      rw [← Finset.sum_subset (show f.1.support ⊆ homogMonoSet n d from
        fun μ hμ => mem_homogPolySpace_iff.mp f.2 μ hμ)]
      intro μ _ hnsupp
      have h0 : f.1.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hnsupp
      simp [h0]
    rw [hsum_sub]
    exact Finset.sum_coe_sort (homogMonoSet n d) (fun μ => MvPolynomial.monomial μ (f.1.coeff μ))
  right_inv v := by
    classical
    ext μ
    dsimp only
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single μ]
    · simp
    · intro ν _ hne
      have hval : ν.1 ≠ μ.1 := fun h => hne (Subtype.ext h)
      simp [MvPolynomial.coeff_monomial, hval]
    · intro hnot; exact absurd (Finset.mem_univ μ) hnot

/-- Exact dimension `dim HomogPolySpace F n d = Nat.choose (n + d - 1) d`. -/
theorem finrank_homogPolySpace (F : Type) [Field F] (n d : Nat) :
    Module.finrank F (HomogPolySpace F n d) = Nat.choose (n + d - 1) d := by
  rw [(homogCoeffEquiv F n d).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    card_homogMonoSet]

/-- Waring rank upper bound predicate: `IsWaringRankAtMost f r` holds when `f` is a linear
combination of at most `r` `d`-th powers of homogeneous linear forms `∑_{t=1}^r c_t L_t(x)^d`. -/
def IsWaringRankAtMost {F : Type} [CommSemiring F] (n d : Nat)
    (f : MvPolynomial (Fin n) F) (r : Nat) : Prop :=
  ∃ (c : Fin r → F) (L : Fin r → HomogLinearForm F n),
    f = ∑ t : Fin r, MvPolynomial.C (c t) * (L t).toMvPoly ^ d

/-- Helper lemma extracting the `μ`-th monomial coefficient of `(∑ i, C (L i) * X i) ^ d` as an
explicit polynomial in `L`. -/
theorem coeff_pow_linearForm_eq_poly {F : Type} [Field F] (n d : Nat) (μ : Fin n →₀ Nat) :
    ∃ Q : MvPolynomial (Fin n) F,
      Q.totalDegree ≤ d ∧
      ∀ v : Fin n → F,
        ((HomogLinearForm.mk v).toMvPoly ^ d).coeff μ = Q.eval v := by
  classical
  refine ⟨∑ e : Fin d → Fin n,
      if (∑ j : Fin d, Finsupp.single (e j) 1) = μ then
        ∏ j : Fin d, MvPolynomial.X (e j)
      else 0, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun e _ => ?_
    split_ifs
    · calc (∏ j : Fin d, (MvPolynomial.X (e j) : MvPolynomial (Fin n) F)).totalDegree
          ≤ ∑ _j : Fin d, (MvPolynomial.X (R := F) _).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _j : Fin d, 1 := Finset.sum_le_sum fun j _ =>
            (MvPolynomial.totalDegree_X (R := F) _).le
        _ = d := by simp
    · simp
  · intro v
    have hpow : (HomogLinearForm.mk v).toMvPoly ^ d =
        ∑ e : Fin d → Fin n,
          (∏ j : Fin d, v (e j)) •
            MvPolynomial.monomial (∑ j : Fin d, Finsupp.single (e j) 1) (1 : F) := by
      calc (HomogLinearForm.mk v).toMvPoly ^ d
          = ∏ _j : Fin d, ∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i := by
              simp [HomogLinearForm.toMvPoly, Finset.prod_const]
        _ = ∑ e : Fin d → Fin n, ∏ j : Fin d, MvPolynomial.C (v (e j)) * MvPolynomial.X (e j) :=
              Fintype.prod_sum (fun _ i => MvPolynomial.C (v i) * MvPolynomial.X i)
        _ = ∑ e : Fin d → Fin n,
              (∏ j : Fin d, v (e j)) •
                MvPolynomial.monomial (∑ j : Fin d, Finsupp.single (e j) 1) (1 : F) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.prod_mul_distrib, ← map_prod, ← MvPolynomial.smul_eq_C_mul]
              congr 1
              have hprodX : ∀ s : Finset (Fin d),
                  (∏ j ∈ s, (MvPolynomial.X (e j) : MvPolynomial (Fin n) F)) =
                    MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (e j) 1) (1 : F) := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | insert j s hj ih =>
                    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, MvPolynomial.X,
                      MvPolynomial.monomial_mul_monomial, one_mul]
              exact hprodX Finset.univ
    rw [hpow, MvPolynomial.coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs with he
    · simp [map_prod, MvPolynomial.eval_X]
    · simp

/-- **Unconditional Generic Waring Rank Lower Bound (`generic_waring_rank_lower_bound`):**
Over **every** field `F` (finite or infinite), whenever `r * (n + 1) < Nat.choose (n + d - 1) d`,
there exists a homogeneous degree-`d` polynomial `f ∈ HomogPolySpace F n d` that cannot be
expressed as a sum of `r` powers `∑ t, c_t · L_t(x)^d`. -/
theorem generic_waring_rank_lower_bound (F : Type) [Field F] {n d r : Nat}
    (hgap : r * (n + 1) < Nat.choose (n + d - 1) d) :
    ∃ f ∈ HomogPolySpace F n d, ¬ IsWaringRankAtMost n d f r := by
  classical
  let mN : Nat := Nat.choose (n + d - 1) d
  let eCod : ↥(homogMonoSet n d) ≃ Fin mN :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_homogMonoSet])
  by_cases hFin : Finite F
  · let : Fintype F := Fintype.ofFinite F
    let idxMap : ((Fin r → F) × (Fin r → Fin n → F)) → HomogPolySpace F n d := fun p =>
      ⟨∑ t : Fin r, MvPolynomial.C (p.1 t) * (HomogLinearForm.mk (p.2 t)).toMvPoly ^ d, by
        refine Submodule.sum_mem _ fun t _ => ?_
        have hhom : ((HomogLinearForm.mk (p.2 t)).toMvPoly ^ d).IsHomogeneous d := by
          simpa using ((HomogLinearForm.mk (p.2 t)).isHomogeneous_one).pow d
        have hC : (MvPolynomial.C (p.1 t) : MvPolynomial (Fin n) F).IsHomogeneous 0 :=
          MvPolynomial.isHomogeneous_C _ _
        rw [MvPolynomial.mem_homogeneousSubmodule]
        simpa using hC.mul hhom⟩
    have hcard_dom : Fintype.card ((Fin r → F) × (Fin r → Fin n → F)) =
        (Fintype.card F) ^ (r * (n + 1)) := by
      simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    let hFinCod : Fintype ↥(HomogPolySpace F n d) :=
      Fintype.ofEquiv (↥(homogMonoSet n d) → F) (homogCoeffEquiv F n d).toEquiv.symm
    have hcard_cod : @Fintype.card ↥(HomogPolySpace F n d) hFinCod = (Fintype.card F) ^ mN := by
      rw [Fintype.card_congr (homogCoeffEquiv F n d).toEquiv, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_coe, card_homogMonoSet]
    have hlt_q : 1 < Fintype.card F := Fintype.one_lt_card
    have hcard_lt : Fintype.card ((Fin r → F) × (Fin r → Fin n → F)) <
        @Fintype.card ↥(HomogPolySpace F n d) hFinCod := by
      rw [hcard_dom, hcard_cod]
      exact pow_lt_pow_right₀ hlt_q hgap
    have hnot_surj : ¬ Function.Surjective idxMap := by
      intro hsurj
      have hle := @Fintype.card_le_of_surjective _ _ _ hFinCod idxMap hsurj
      omega
    rw [Function.Surjective] at hnot_surj
    push Not at hnot_surj
    obtain ⟨f, hf⟩ := hnot_surj
    refine ⟨f.1, f.2, ?_⟩
    rintro ⟨c, L, hEq⟩
    apply hf (c, fun t => (L t).coeffs)
    apply Subtype.ext
    dsimp [idxMap]
    exact hEq.symm
  · have : Infinite F := not_finite_iff_infinite.mp hFin
    have hpowPoly : ∀ μ : Fin n →₀ Nat, ∃ Q : MvPolynomial (Fin n) F,
        Q.totalDegree ≤ d ∧
        ∀ v : Fin n → F, ((HomogLinearForm.mk v).toMvPoly ^ d).coeff μ = Q.eval v :=
      fun μ => coeff_pow_linearForm_eq_poly n d μ
    let Qμ : (Fin n →₀ Nat) → MvPolynomial (Fin n) F :=
      fun μ => Classical.choose (hpowPoly μ)
    have hQμ_deg : ∀ μ, (Qμ μ).totalDegree ≤ d :=
      fun μ => (Classical.choose_spec (hpowPoly μ)).1
    have hQμ_ev : ∀ μ (v : Fin n → F),
        ((HomogLinearForm.mk v).toMvPoly ^ d).coeff μ = (Qμ μ).eval v :=
      fun μ v => (Classical.choose_spec (hpowPoly μ)).2 v
    let eDom : (Fin r × (Unit ⊕ Fin n)) ≃ Fin (r * (n + 1)) :=
      Fintype.equivFinOfCardEq (by
        simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]
        ring)
    let Φ : Fin mN → MvPolynomial (Fin (r * (n + 1))) F := fun j =>
      ∑ t : Fin r, MvPolynomial.X (eDom (t, Sum.inl ())) *
        MvPolynomial.rename (fun i : Fin n => eDom (t, Sum.inr i)) (Qμ (eCod.symm j).1)
    have hdeg : ∀ j : Fin mN, (Φ j).totalDegree ≤ d + 1 := by
      intro j
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      refine Finset.sup_le fun t _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hren : (MvPolynomial.rename (fun i : Fin n => eDom (t, Sum.inr i))
          (Qμ (eCod.symm j).1)).totalDegree ≤ d := by
        refine (MvPolynomial.totalDegree_rename_le _ _).trans (hQμ_deg _)
      have hx : (MvPolynomial.X (R := F) (eDom (t, Sum.inl ()))).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_X (R := F) _).le
      omega
    obtain ⟨z, hz⟩ := poly_map_misses_point (δ := d + 1) hgap Φ hdeg
    let f : HomogPolySpace F n d := (homogCoeffEquiv F n d).symm (fun μ => z (eCod μ))
    refine ⟨f.1, f.2, ?_⟩
    rintro ⟨c, L, hEq⟩
    let w : Fin (r * (n + 1)) → F := fun a =>
      match eDom.symm a with
      | (t, Sum.inl ()) => c t
      | (t, Sum.inr i) => (L t).coeffs i
    apply hz w
    ext j
    simp only [Φ, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff (eCod.symm j).1) hEq
    have hLcoeff : f.1.coeff (eCod.symm j).1 = z j := by
      have hr := (homogCoeffEquiv F n d).right_inv (fun μ => z (eCod μ))
      have hsub := congrFun hr (eCod.symm j)
      simp [homogCoeffEquiv, f] at hsub ⊢
    rw [hLcoeff, MvPolynomial.coeff_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hw_c : w (eDom (t, Sum.inl ())) = c t := by simp [w, Equiv.symm_apply_apply]
    have hw_L : w ∘ (fun i : Fin n => eDom (t, Sum.inr i)) = (L t).coeffs := by
      ext i; simp [w, Equiv.symm_apply_apply]
    rw [hw_c, hw_L, MvPolynomial.coeff_C_mul, hQμ_ev]

/-! ## Section 2: EGOW `3`-Tensor & `d`-Tensor Ceilings and Field-Extension Lifting -/

/-- **EGOW `3`-Tensor Linear Matrix-Rank Ceiling (`egow_3tensor_ceiling_over_field`):**
Direct alias of `egow_3tensor_rank_ceiling` for `TensorSpace F 3 n`. -/
theorem egow_3tensor_ceiling_over_field {F I J : Type*} [Field F] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {n r : Nat}
    (M : LinearRankMeasure F (TensorSpace F 3 n) I J)
    (hrank : ∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ r)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin)
    (T : TensorSpace F 3 n) :
    M.rank T ≤ (6 * n + 2) * r :=
  egow_3tensor_rank_ceiling M hrank hF T

/-- **EGOW `3`-Tensor Symbolic-Rank Ceiling (`egow_3tensor_ceiling_symbolic`):**
Universal `O(n · r)` ceiling over **any** field `F` (including `F₂` and small finite fields)
whenever `M` has rank at most `r` on all rank-1 `3`-tensors over `AlgebraicClosure F`. -/
theorem egow_3tensor_ceiling_symbolic {F I J : Type*} [Field F] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {n r : Nat}
    (M : LinearRankMeasure F (TensorSpace F 3 n) I J)
    (hrank_alg : ∀ v : Fin 3 → (Fin n → AlgebraicClosure F),
      (∑ idx : Fin 3 → Fin n,
        (rankOneTensor v idx) • (M.mat (basisTensor idx)).map
          (algebraMap F (AlgebraicClosure F))).rank ≤ r)
    (T : TensorSpace F 3 n) :
    M.rank T ≤ (6 * n + 2) * r := by
  have h := egow_tensor_rank_ceiling_symbolic M hrank_alg T
  have hsum : ∑ s ∈ Finset.Icc 1 (3 / 2), Nat.choose 3 s * n ^ s = 3 * n := by
    have hIcc : Finset.Icc 1 (3 / 2) = {1} := by decide
    rw [hIcc, Finset.sum_singleton]
    norm_num
  rw [hsum] at h
  linarith

/-- **Prime-Field `GaloisField` Extension Lifting (`egow_3tensor_ceiling_zmod`):**
Over any finite prime field `ZMod p` (`Fact p.Prime`), if a linear matrix-rank measure `M` on
`TensorSpace (ZMod p) 3 n` satisfies `M_K.rank (rankOneTensor v) ≤ r` over `GaloisField p m`
for some `m ≥ 1` with `r + 2 ≤ p ^ m`, then `M.rank T ≤ (6 * n + 2) * r` for every `T`. -/
theorem egow_3tensor_ceiling_zmod {p m n r : Nat} [Fact p.Prime] (hm : m ≠ 0)
    (hm_card : r + 2 ≤ p ^ m) {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (M : LinearRankMeasure (ZMod p) (TensorSpace (ZMod p) 3 n) I J)
    (hrank_ext : ∀ v : Fin 3 → (Fin n → GaloisField p m),
      (∑ idx : Fin 3 → Fin n,
        (rankOneTensor v idx) • (M.mat (basisTensor idx)).map
          (algebraMap (ZMod p) (GaloisField p m))).rank ≤ r)
    (T : TensorSpace (ZMod p) 3 n) :
    M.rank T ≤ (6 * n + 2) * r := by
  let K := GaloisField p m
  let hFin : Fintype K := Fintype.ofFinite K
  have hcardK : r + 2 ≤ @Fintype.card K hFin := by
    have hnat : @Fintype.card K hFin = Nat.card K := Nat.card_eq_fintype_card.symm
    rw [hnat, GaloisField.card p m hm]
    exact hm_card
  let M_K : LinearRankMeasure K (TensorSpace K 3 n) I J :=
    { mat :=
        { toFun := fun T_K => ∑ idx : Fin 3 → Fin n,
            T_K idx • (M.mat (basisTensor idx)).map (algebraMap (ZMod p) K)
          map_add' := fun X Y => by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c X => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] } }
  have hbound := egow_3tensor_ceiling_over_field M_K hrank_ext (Or.inr ⟨hFin, hcardK⟩)
    (fun idx => algebraMap (ZMod p) K (T idx))
  have hmap_sum : ∀ (s : Finset (Fin 3 → Fin n)) (u : (Fin 3 → Fin n) → Matrix I J (ZMod p)),
      (∑ idx ∈ s, u idx).map (algebraMap (ZMod p) K) =
        ∑ idx ∈ s, (u idx).map (algebraMap (ZMod p) K) := by
    intro s u; ext i j; simp [Matrix.sum_apply]
  have hmap_eq : M_K.mat (fun idx => algebraMap (ZMod p) K (T idx)) =
      (M.mat T).map (algebraMap (ZMod p) K) := by
    change (∑ idx : Fin 3 → Fin n,
      (algebraMap (ZMod p) K (T idx)) • (M.mat (basisTensor idx)).map (algebraMap (ZMod p) K)) =
      (M.mat T).map (algebraMap (ZMod p) K)
    conv_rhs => rw [eq_sum_basisTensor T, map_sum]
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    ext i j
    simp [map_smul]
  have hrank_eq : M.rank T = M_K.rank (fun idx => algebraMap (ZMod p) K (T idx)) := by
    unfold LinearRankMeasure.rank
    rw [hmap_eq, rank_map_fieldHom]
  rw [hrank_eq]
  exact hbound

/-- **EGOW Theorem 1.1 (`egow_3tensor_linear_rank_barrier`):**
Over **every** field `F` with `1 ≤ n`:
1. Every linear matrix-rank measure `M` on `TensorSpace F 3 n` bounded by `r` on all rank-1
   `3`-tensors over `AlgebraicClosure F` obeys the linear ceiling `M.rank T ≤ (6 * n + 2) * r`
   for all `T : TensorSpace F 3 n`.
2. Yet whenever `3 * B * n < n ^ 3` (in particular for `B = ⌊(n² - 1) / (3n)⌋ = Ω(n²)`),
   there exists a `3`-tensor `T : TensorSpace F 3 n` whose true tensor rank strictly exceeds `B`. -/
theorem egow_3tensor_linear_rank_barrier (F : Type) [Field F] {n r B : Nat}
    (hn : 1 ≤ n) (hgap : 3 * B * n < n ^ 3) :
    (∀ {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (M : LinearRankMeasure F (TensorSpace F 3 n) I J),
      (∀ v : Fin 3 → (Fin n → AlgebraicClosure F),
        (∑ idx : Fin 3 → Fin n,
          (rankOneTensor v idx) • (M.mat (basisTensor idx)).map
            (algebraMap F (AlgebraicClosure F))).rank ≤ r) →
      ∀ T : TensorSpace F 3 n, M.rank T ≤ (6 * n + 2) * r) ∧
    (∃ T : TensorSpace F 3 n, ¬ HasTensorRankAtMost T B) :=
  ⟨fun M hrank T => egow_3tensor_ceiling_symbolic M hrank T,
    generic_3tensor_rank_lower_bound F hn hgap⟩

/-- **EGOW `d`-Tensor Rank Barrier Package (`egow_dtensor_linear_rank_barrier`):**
For any `d, n` with `1 ≤ n` and `d * B * n < n ^ d`, contrasts the universal EGOW `O_d(n^{⌊d/2⌋})`
symbolic rank ceiling against the unconditional `Ω_d(n^{d-1})` generic `d`-tensor rank. -/
theorem egow_dtensor_linear_rank_barrier (F : Type) [Field F] {d n r B : Nat}
    (hn : 1 ≤ n) (hgap : d * B * n < n ^ d) :
    (∀ {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (M : LinearRankMeasure F (TensorSpace F d n) I J),
      (∀ v : Fin d → (Fin n → AlgebraicClosure F),
        (∑ idx : Fin d → Fin n,
          (rankOneTensor v idx) • (M.mat (basisTensor idx)).map
            (algebraMap F (AlgebraicClosure F))).rank ≤ r) →
      ∀ T : TensorSpace F d n,
        M.rank T ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s)) ∧
    (∃ T : TensorSpace F d n, ¬ HasTensorRankAtMost T B) :=
  ⟨fun M hrank T => egow_tensor_rank_ceiling_symbolic M hrank T,
    generic_dtensor_rank_lower_bound F hn hgap⟩

/-! ## Section 3: Ryser Polarization and EGOW Waring Rank Ceiling -/

/-- **Characteristic-Free Ryser Polarization Identity (`ryser_polarization`):**
Over every commutative ring `R`,
`(d! : R) • ∏ j : Fin d, x j = ∑ S : Finset (Fin d), ((-1 : ℤ) ^ (d - S.card)) • (∑ j ∈ S, x j) ^ d`.
This holds over `ZMod p` for every `d < p` as well as in characteristic `0`. -/
theorem ryser_polarization {R : Type*} [CommRing R] (d : Nat) (x : Fin d → R) :
    ((d.factorial : ℤ) : R) • ∏ j : Fin d, x j =
      ∑ S : Finset (Fin d), ((-1 : ℤ) ^ (d - S.card)) • (∑ j ∈ S, x j) ^ d := by
  classical
  have hpow : ∀ S : Finset (Fin d),
      (∑ j ∈ S, x j) ^ d =
        ∑ g : Fin d → Fin d, if ∀ i : Fin d, g i ∈ S then ∏ i : Fin d, x (g i) else 0 := by
    intro S
    have hsumS : (∑ j ∈ S, x j) = ∑ j : Fin d, if j ∈ S then x j else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp
    calc (∑ j ∈ S, x j) ^ d
        = ∏ _i : Fin d, ∑ j : Fin d, (if j ∈ S then x j else 0) := by
            rw [hsumS, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ g : Fin d → Fin d, ∏ i : Fin d, (if g i ∈ S then x (g i) else 0) :=
            Fintype.prod_sum (fun _ j => if j ∈ S then x j else 0)
      _ = ∑ g : Fin d → Fin d, if ∀ i : Fin d, g i ∈ S then ∏ i : Fin d, x (g i) else 0 := by
          refine Finset.sum_congr rfl fun g _ => ?_
          by_cases h : ∀ i : Fin d, g i ∈ S
          · split_ifs
            exact Finset.prod_congr rfl fun i _ => by simp [h i]
          · split_ifs
            push Not at h
            obtain ⟨i₀, hi₀⟩ := h
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  have hzsmul : ∀ (c : ℤ) (P : Prop) [Decidable P] (a : R),
      c • (if P then a else 0) = if P then c • a else 0 := by
    intro c P _ a; split_ifs <;> simp
  simp_rw [hpow, Finset.smul_sum, hzsmul]
  rw [Finset.sum_comm]
  have hcoeff : ∀ g : Fin d → Fin d,
      (∑ S : Finset (Fin d),
        if ∀ i : Fin d, g i ∈ S then ((-1 : ℤ) ^ (d - S.card)) • ∏ i : Fin d, x (g i) else 0) =
      if Function.Bijective g then (1 : ℤ) • ∏ i : Fin d, x (g i) else 0 := by
    intro g
    by_cases hbij : Function.Bijective g
    · split_ifs
      rw [Finset.sum_eq_single (Finset.univ : Finset (Fin d))]
      · simp
      · intro S _ hne
        have hnot : ¬ ∀ i : Fin d, g i ∈ S := by
          intro hall
          apply hne
          ext a
          simp only [Finset.mem_univ, iff_true]
          obtain ⟨i, rfl⟩ := hbij.2 a
          exact hall i
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · split_ifs
      have hnsurj : ¬ Function.Surjective g := by
        intro hsurj
        exact hbij ⟨(Finite.injective_iff_surjective).mpr hsurj, hsurj⟩
      rw [Function.Surjective] at hnsurj
      push Not at hnsurj
      obtain ⟨u, hu⟩ := hnsurj
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin d) => u ∈ S)]
      have hbij_sum :
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => u ∈ S),
            if ∀ i, g i ∈ S then ((-1 : ℤ) ^ (d - S.card)) • ∏ i, x (g i) else 0) =
          - (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => u ∉ S),
            if ∀ i, g i ∈ S then ((-1 : ℤ) ^ (d - S.card)) • ∏ i, x (g i) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun S _ => S.erase u) ?_ ?_ ?_ ?_
        · intro S _
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Finset.notMem_erase u S⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1 : u ∈ S₁ := (Finset.mem_filter.mp hS₁).2
          have h2 : u ∈ S₂ := (Finset.mem_filter.mp hS₂).2
          rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
        · intro T hT
          have hTu : u ∉ T := (Finset.mem_filter.mp hT).2
          refine ⟨insert u T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self u T⟩,
            Finset.erase_insert hTu⟩
        · intro S hS
          have huS : u ∈ S := (Finset.mem_filter.mp hS).2
          have hiff : (∀ i, g i ∈ S) ↔ (∀ i, g i ∈ S.erase u) := by
            constructor
            · intro h i
              exact Finset.mem_erase.mpr ⟨fun heq => hu i heq, h i⟩
            · intro h i
              exact (Finset.mem_erase.mp (h i)).2
          by_cases hg : ∀ i, g i ∈ S
          · have hg' : ∀ i, g i ∈ S.erase u := hiff.mp hg
            split_ifs
            have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
            have hScard_le : S.card ≤ d := by
              simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
            have hce : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem huS
            rw [hce, show d - (S.card - 1) = (d - S.card) + 1 by omega, pow_succ']
            simp only [neg_one_mul, neg_smul, neg_neg]
          · have hg' : ¬ ∀ i, g i ∈ S.erase u := fun h => hg (hiff.mpr h)
            split_ifs
            exact (neg_zero : -(0 : R) = 0).symm
      rw [hbij_sum, neg_add_cancel]
  simp_rw [hcoeff]
  have hequiv :
      (∑ g : Fin d → Fin d, if Function.Bijective g then (1 : ℤ) • ∏ i : Fin d, x (g i) else 0) =
      ∑ _σ : Equiv.Perm (Fin d), ∏ i : Fin d, x i := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun g hg => Equiv.ofBijective g (Finset.mem_filter.mp hg).2)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro g₁ _ g₂ _ heq
      funext i
      exact congrArg (fun σ : Equiv.Perm (Fin d) => σ i) heq
    · intro σ _
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, ?_⟩
      ext i; rfl
    · intro g hg
      have hσ : Function.Bijective g := (Finset.mem_filter.mp hg).2
      rw [one_zsmul]
      exact Equiv.prod_comp (Equiv.ofBijective g hσ) x
  rw [hequiv, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  simp only [nsmul_eq_mul, smul_eq_mul, Int.cast_natCast]

/-- Build a homogeneous linear form directly from a coefficient vector `v : Fin n → F`. -/
noncomputable def linFormVec {F : Type} [CommSemiring F] {n : Nat} (v : Fin n → F) :
    MvPolynomial (Fin n) F :=
  (HomogLinearForm.mk v).toMvPoly

/-- `linFormVec` is linear in `v` and sends `basisVec i` to `MvPolynomial.X i`. -/
theorem linFormVec_basisVec {F : Type} [CommSemiring F] [DecidableEq F] {n : Nat} (i : Fin n) :
    linFormVec (basisVec (F := F) i) = MvPolynomial.X i := by
  unfold linFormVec HomogLinearForm.toMvPoly basisVec
  simp only
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Multilinear product map `(Fin d → Fin n → F) → HomogPolySpace F n d` sending linear-form
coefficient tuples `(v₀, ..., v_{d-1})` to `∏ j, linFormVec (v j)`. -/
noncomputable def homogProdMultilinear (F : Type) [Field F] (n d : Nat) :
    MultilinearMap F (fun _ : Fin d => (Fin n → F)) (HomogPolySpace F n d) where
  toFun v :=
    ⟨∏ j : Fin d, linFormVec (v j), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun j : Fin d => linFormVec (v j))
        (fun _ => 1) fun j _ => (HomogLinearForm.mk (v j)).isHomogeneous_one
      simpa using h⟩
  map_update_add' v m₀ u w := by
    classical
    apply Subtype.ext
    have hlin : ∀ a b : Fin n → F, linFormVec (a + b) = linFormVec a + linFormVec b := by
      intro a b
      simp [linFormVec, HomogLinearForm.toMvPoly, map_add, add_mul, Finset.sum_add_distrib]
    change (∏ j : Fin d, linFormVec (Function.update v m₀ (u + w) j)) =
      (∏ j : Fin d, linFormVec (Function.update v m₀ u j)) +
      (∏ j : Fin d, linFormVec (Function.update v m₀ w j))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    have h1 : (∏ j ∈ Finset.univ.erase m₀, linFormVec (Function.update v m₀ (u + w) j)) =
        ∏ j ∈ Finset.univ.erase m₀, linFormVec (Function.update v m₀ u j) :=
      Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have h2 : (∏ j ∈ Finset.univ.erase m₀, linFormVec (Function.update v m₀ (u + w) j)) =
        ∏ j ∈ Finset.univ.erase m₀, linFormVec (Function.update v m₀ w j) :=
      Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp only [Function.update_self, hlin]
    rw [← h1, ← h2]
    ring
  map_update_smul' v m₀ c u := by
    classical
    apply Subtype.ext
    have hlin : ∀ (s : F) (a : Fin n → F), linFormVec (s • a) = s • linFormVec a := by
      intro s a
      simp [linFormVec, HomogLinearForm.toMvPoly, MvPolynomial.smul_eq_C_mul, Finset.mul_sum,
        mul_assoc]
    change (∏ j : Fin d, linFormVec (Function.update v m₀ (c • u) j)) =
      c • (∏ j : Fin d, linFormVec (Function.update v m₀ u j))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    have h1 : (∏ j ∈ Finset.univ.erase m₀, linFormVec (Function.update v m₀ (c • u) j)) =
        ∏ j ∈ Finset.univ.erase m₀, linFormVec (Function.update v m₀ u j) :=
      Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp only [Function.update_self, hlin]
    rw [h1, smul_mul_assoc]

/-- Every monomial `x^μ` of degree `d` equals `∏ j : Fin d, X (e j)` for some tuple `e`. -/
theorem exists_fin_prod_X_eq_monomial {F : Type} [CommSemiring F] {n : Nat} :
    ∀ {d : Nat} {μ : Fin n →₀ Nat}, μ.degree = d →
      ∃ e : Fin d → Fin n,
        (∏ j : Fin d, (MvPolynomial.X (e j) : MvPolynomial (Fin n) F)) =
          MvPolynomial.monomial μ 1
  | 0, μ, hdeg => by
      have h0 : μ = 0 := by
        ext i
        by_contra hi
        have hpos : 1 ≤ μ i := Nat.pos_of_ne_zero hi
        have hle : μ i ≤ μ.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hi)
        omega
      subst h0
      exact ⟨Fin.elim0, by simp⟩
  | k + 1, μ, hdeg => by
      have hne0 : μ ≠ 0 := by
        intro h0
        rw [h0] at hdeg
        simp at hdeg
      obtain ⟨a, ha_supp⟩ := Finsupp.support_nonempty_iff.mpr hne0
      have ha_pos : 0 < μ a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha_supp)
      let μ' : Fin n →₀ Nat := μ - Finsupp.single a 1
      have hadd : μ = Finsupp.single a 1 + μ' := by
        ext i
        by_cases hi : i = a
        · subst hi; simp [μ']; omega
        · simp [μ', hi]
      have hdeg' : μ'.degree = k := by
        have h := congrArg Finsupp.degree hadd
        rw [map_add, Finsupp.degree_single a 1] at h
        omega
      obtain ⟨e', he'⟩ := exists_fin_prod_X_eq_monomial (F := F) hdeg'
      refine ⟨Fin.cons a e', ?_⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [he', hadd, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

/-- **EGOW Multilinear Homogeneous-Polynomial Ceiling (`egow_homog_multilinear_rank_ceiling`):**
For any linear matrix-rank measure `M` on `HomogPolySpace F n d` bounded by `r` on every product of
`d` homogeneous linear forms (with `Infinite F` or `r + 2 ≤ Fintype.card F`), every `f` in
`HomogPolySpace F n d` satisfies
`M.rank f ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s)`. -/
theorem egow_homog_multilinear_rank_ceiling {F : Type} {I J : Type*} [Field F] [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] {n d r : Nat}
    (M : LinearRankMeasure F (HomogPolySpace F n d) I J)
    (hrank : ∀ v : Fin d → (Fin n → F), M.rank (homogProdMultilinear F n d v) ≤ r)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin)
    (f : HomogPolySpace F n d) :
    M.rank f ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s) := by
  let hdec : DecidableEq F := Classical.decEq F
  have hmem : f ∈ Submodule.span F
      (Set.range fun e : Fin d → Fin n =>
        (homogProdMultilinear F n d) (fun j => basisVec (e j))) := by
    have hcoeff : f = ∑ μ : ↥(homogMonoSet n d),
        (f.1.coeff μ.1) • (⟨MvPolynomial.monomial μ.1 (1 : F), by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          exact MvPolynomial.isHomogeneous_monomial 1 (mem_homogMonoSet.mp μ.2)⟩ :
          HomogPolySpace F n d) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      conv_lhs => rw [MvPolynomial.as_sum f.1]
      have hsum_sub : (∑ μ ∈ f.1.support, MvPolynomial.monomial μ (f.1.coeff μ)) =
          ∑ μ ∈ homogMonoSet n d, MvPolynomial.monomial μ (f.1.coeff μ) := by
        rw [← Finset.sum_subset (show f.1.support ⊆ homogMonoSet n d from
          fun μ hμ => mem_homogPolySpace_iff.mp f.2 μ hμ)]
        intro μ _ hnsupp
        simp [MvPolynomial.notMem_support_iff.mp hnsupp]
      rw [hsum_sub, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [MvPolynomial.smul_monomial]
    rw [hcoeff]
    refine Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ ?_
    obtain ⟨e, he⟩ := exists_fin_prod_X_eq_monomial (F := F) (mem_homogMonoSet.mp μ.2)
    refine Submodule.subset_span ⟨e, Subtype.ext ?_⟩
    dsimp [homogProdMultilinear]
    simp_rw [@linFormVec_basisVec F _ hdec n]
    exact he
  exact @egow_multilinear_rank_ceiling F (Fin n → F) (HomogPolySpace F n d) I J
    _ _ _ _ _ _ _ _ _ d n r (homogProdMultilinear F n d) M basisVec hrank hF f hmem

/-- Helper building the homogeneous polynomial `L^d` inside `HomogPolySpace F n d`. -/
noncomputable def homogPowElement {F : Type} [Field F] {n d : Nat} (v : Fin n → F) :
    HomogPolySpace F n d :=
  ⟨linFormVec v ^ d, by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa [linFormVec] using ((HomogLinearForm.mk v).isHomogeneous_one).pow d⟩

/-- **EGOW Waring Rank Ceiling (`egow_waring_rank_ceiling`):**
Suppose `(d.factorial : F) ≠ 0` and a linear matrix-rank measure `M` on `HomogPolySpace F n d`
satisfies `M.rank (L^d) ≤ r` for every homogeneous linear form `L` (with `Infinite F` or
`2^d * r + 2 ≤ Fintype.card F`). Then every homogeneous degree-`d` polynomial `f` satisfies
`M.rank f ≤ 2 * (2 ^ d * r) * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s)`
(`O_d(r · n^{⌊d/2⌋})`). -/
theorem egow_waring_rank_ceiling {F : Type} {I J : Type*} [Field F] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {n d r : Nat}
    (hd_fac : (d.factorial : F) ≠ 0)
    (M : LinearRankMeasure F (HomogPolySpace F n d) I J)
    (hrank : ∀ v : Fin n → F, M.rank (homogPowElement (d := d) v) ≤ r)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), 2 ^ d * r + 2 ≤ @Fintype.card F hFin)
    (f : HomogPolySpace F n d) :
    M.rank f ≤ 2 * (2 ^ d * r) *
      (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s) := by
  have hprod_le : ∀ v : Fin d → (Fin n → F),
      M.rank (homogProdMultilinear F n d v) ≤ 2 ^ d * r := by
    intro v
    have hry := ryser_polarization d (fun j : Fin d => linFormVec (F := F) (v j))
    let pS : Finset (Fin d) → HomogPolySpace F n d :=
      fun S => homogPowElement (fun i => ∑ j ∈ S, v j i)
    have hlinS : ∀ S : Finset (Fin d),
        (pS S).1 = (∑ j ∈ S, linFormVec (v j)) ^ d := by
      intro S
      dsimp [pS, homogPowElement, linFormVec, HomogLinearForm.toMvPoly]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Finset.sum_mul, map_sum]
    have hdecomp : homogProdMultilinear F n d v =
        ((d.factorial : F)⁻¹) • ∑ S : Finset (Fin d),
          (((-1 : ℤ) ^ (d - S.card) : ℤ) : F) • pS S := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_sum]
      simp_rw [Submodule.coe_smul, hlinS]
      have hsub_eq : (∑ S : Finset (Fin d),
          (((-1 : ℤ) ^ (d - S.card) : ℤ) : F) • (∑ j ∈ S, linFormVec (v j)) ^ d) =
          ((d.factorial : ℤ) : F) • (homogProdMultilinear F n d v).1 := by
        calc (∑ S : Finset (Fin d),
            (((-1 : ℤ) ^ (d - S.card) : ℤ) : F) • (∑ j ∈ S, linFormVec (v j)) ^ d)
            = ∑ S : Finset (Fin d), ((-1 : ℤ) ^ (d - S.card)) •
                (∑ j ∈ S, linFormVec (v j)) ^ d := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [← Int.cast_smul_eq_zsmul F]
          _ = ((d.factorial : ℤ) : MvPolynomial (Fin n) F) •
                ∏ j : Fin d, linFormVec (v j) := hry.symm
          _ = ((d.factorial : ℤ) : F) • (homogProdMultilinear F n d v).1 := by
              rw [Int.cast_smul_eq_zsmul F]
              simp only [homogProdMultilinear, zsmul_eq_mul, Int.cast_natCast]
              rfl
      rw [hsub_eq, smul_smul, Int.cast_natCast, inv_mul_cancel₀ hd_fac, one_smul]
    rw [hdecomp]
    refine (M.rank_smul_le _ _).trans ?_
    refine (M.toSubadditiveMeasure.finset_sum_le _ _).trans ?_
    calc ∑ S : Finset (Fin d),
          M.rank ((((-1 : ℤ) ^ (d - S.card) : ℤ) : F) • pS S)
        ≤ ∑ S : Finset (Fin d), r := by
          refine Finset.sum_le_sum fun S _ => ?_
          exact (M.rank_smul_le _ _).trans (hrank _)
      _ = 2 ^ d * r := by simp [Finset.card_univ, Fintype.card_fin]
  exact egow_homog_multilinear_rank_ceiling M hprod_le hF f

/-- **Symbolic EGOW Waring Rank Ceiling (Arbitrary Field `F` with `(d! : F) ≠ 0`):**
Removes any cardinality requirement on `F` by lifting `M` to `AlgebraicClosure F`. -/
theorem egow_waring_rank_ceiling_symbolic {F : Type} {I J : Type*} [Field F] [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] {n d r : Nat}
    (hd_fac : (d.factorial : F) ≠ 0)
    (M : LinearRankMeasure F (HomogPolySpace F n d) I J)
    (hrank_alg : ∀ v : Fin n → AlgebraicClosure F,
      (∑ μ : ↥(homogMonoSet n d),
        ((homogPowElement (F := AlgebraicClosure F) (d := d) v).1.coeff μ.1) •
          (M.mat ⟨MvPolynomial.monomial μ.1 (1 : F), by
            rw [MvPolynomial.mem_homogeneousSubmodule]
            exact MvPolynomial.isHomogeneous_monomial 1 (mem_homogMonoSet.mp μ.2)⟩).map
              (algebraMap F (AlgebraicClosure F))).rank ≤ r)
    (f : HomogPolySpace F n d) :
    M.rank f ≤ 2 * (2 ^ d * r) *
      (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s) := by
  let K := AlgebraicClosure F
  have hd_fac_K : (d.factorial : K) ≠ 0 := by
    intro h0
    apply hd_fac
    have hinj := (algebraMap F K).injective
    apply hinj
    simpa [map_natCast] using h0
  let monoElem : ↥(homogMonoSet n d) → HomogPolySpace F n d := fun μ =>
    ⟨MvPolynomial.monomial μ.1 (1 : F), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_monomial 1 (mem_homogMonoSet.mp μ.2)⟩
  let M_K : LinearRankMeasure K (HomogPolySpace K n d) I J :=
    { mat :=
        { toFun := fun g => ∑ μ : ↥(homogMonoSet n d),
            (g.1.coeff μ.1) • (M.mat (monoElem μ)).map (algebraMap F K)
          map_add' := fun X Y => by
            simp only [Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul,
              Finset.sum_add_distrib]
          map_smul' := fun c X => by
            simp only [Submodule.coe_smul_of_tower, MvPolynomial.coeff_smul, smul_eq_mul,
              RingHom.id_apply, mul_smul, Finset.smul_sum] } }
  have hbound := egow_waring_rank_ceiling hd_fac_K M_K hrank_alg (Or.inl inferInstance)
    ⟨MvPolynomial.map (algebraMap F K) f.1, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact ((MvPolynomial.mem_homogeneousSubmodule d f.1).mp f.2).map _⟩
  have hf_sum : f = ∑ μ : ↥(homogMonoSet n d), (f.1.coeff μ.1) • monoElem μ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [MvPolynomial.as_sum f.1]
    have hsum_sub : (∑ μ ∈ f.1.support, MvPolynomial.monomial μ (f.1.coeff μ)) =
        ∑ μ ∈ homogMonoSet n d, MvPolynomial.monomial μ (f.1.coeff μ) := by
      rw [← Finset.sum_subset (show f.1.support ⊆ homogMonoSet n d from
        fun μ hμ => mem_homogPolySpace_iff.mp f.2 μ hμ)]
      intro μ _ hnsupp
      simp [MvPolynomial.notMem_support_iff.mp hnsupp]
    rw [hsum_sub, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp [monoElem, MvPolynomial.smul_monomial]
  have hmap_sum : ∀ (s : Finset ↥(homogMonoSet n d))
      (u : ↥(homogMonoSet n d) → Matrix I J F),
      (∑ μ ∈ s, u μ).map (algebraMap F K) = ∑ μ ∈ s, (u μ).map (algebraMap F K) := by
    intro s u; ext i j; simp [Matrix.sum_apply]
  have hmap_eq : M_K.mat ⟨MvPolynomial.map (algebraMap F K) f.1, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact ((MvPolynomial.mem_homogeneousSubmodule d f.1).mp f.2).map _⟩ =
      (M.mat f).map (algebraMap F K) := by
    change (∑ μ : ↥(homogMonoSet n d),
      ((MvPolynomial.map (algebraMap F K) f.1).coeff μ.1) •
        (M.mat (monoElem μ)).map (algebraMap F K)) = (M.mat f).map (algebraMap F K)
    conv_rhs =>
      rw [hf_sum, map_sum]
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ext i j
    simp [map_smul, MvPolynomial.coeff_map]
  have hrank_eq : M.rank f =
      M_K.rank ⟨MvPolynomial.map (algebraMap F K) f.1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        exact ((MvPolynomial.mem_homogeneousSubmodule d f.1).mp f.2).map _⟩ := by
    unfold LinearRankMeasure.rank
    rw [hmap_eq, rank_map_fieldHom]
  rw [hrank_eq]
  exact hbound

/-- **EGOW Theorem 1.2 (Homogeneous Waring Rank Barrier):**
Over every field `F` with `(d.factorial : F) ≠ 0` and `r * (n + 1) < Nat.choose (n + d - 1) d`:
1. Any linear matrix-rank measure `M` on `HomogPolySpace F n d` bounded by `r₀` on powers `L^d`
   over `AlgebraicClosure F` cannot exceed `2 * (2^d * r₀) * (1 + ∑_{s=1}^{⌊d/2⌋} C(d,s) n^s)`,
   i.e., `O_d(r₀ · n^{⌊d/2⌋})`.
2. Yet generic degree-`d` polynomials have Waring rank exceeding `r = Ω_d(n^{d-1})`. -/
theorem egow_waring_linear_rank_barrier (F : Type) [Field F] {n d r₀ r : Nat}
    (hd_fac : (d.factorial : F) ≠ 0)
    (hgap : r * (n + 1) < Nat.choose (n + d - 1) d) :
    (∀ {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (M : LinearRankMeasure F (HomogPolySpace F n d) I J),
      (∀ v : Fin n → AlgebraicClosure F,
        (∑ μ : ↥(homogMonoSet n d),
          ((homogPowElement (F := AlgebraicClosure F) (d := d) v).1.coeff μ.1) •
            (M.mat ⟨MvPolynomial.monomial μ.1 (1 : F), by
              rw [MvPolynomial.mem_homogeneousSubmodule]
              exact MvPolynomial.isHomogeneous_monomial 1 (mem_homogMonoSet.mp μ.2)⟩).map
                (algebraMap F (AlgebraicClosure F))).rank ≤ r₀) →
      ∀ f ∈ HomogPolySpace F n d,
        ∃ fSub : HomogPolySpace F n d, fSub.1 = f ∧
          M.rank fSub ≤ 2 * (2 ^ d * r₀) *
            (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s)) ∧
    (∃ f ∈ HomogPolySpace F n d, ¬ IsWaringRankAtMost n d f r) := by
  refine ⟨fun M hrank f hf => ⟨⟨f, hf⟩, rfl, ?_⟩, generic_waring_rank_lower_bound F hgap⟩
  exact egow_waring_rank_ceiling_symbolic hd_fac M hrank ⟨f, hf⟩

/-! ## Section 4: Sharpness and Tightness Witnesses -/

/-- **Optimal `3`-Tensor Flattening Measure (`flatten3Mat`):**
Flattens an `n × n × n` `3`-tensor `T` into an `n × n²` matrix `M(T)_{i, (j, k)} = T(i, j, k)`. -/
def flatten3Mat (F : Type*) [Field F] (n : Nat) :
    LinearRankMeasure F (TensorSpace F 3 n) (Fin n) (Fin n × Fin n) where
  mat :=
    { toFun := fun T => Matrix.of fun i jk => T ![i, jk.1, jk.2]
      map_add' := fun X Y => by ext i jk; simp
      map_smul' := fun c X => by ext i jk; simp }

/-- `flatten3Mat` assigns rank at most `1` to every rank-1 `3`-tensor `v₀ ⊗ v₁ ⊗ v₂`. -/
theorem flatten3Mat_rankOne_le (F : Type*) [Field F] (n : Nat)
    (v : Fin 3 → (Fin n → F)) :
    (flatten3Mat F n).rank (rankOneTensor v) ≤ 1 := by
  unfold LinearRankMeasure.rank flatten3Mat
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have heq : (Matrix.of fun (i : Fin n) (jk : Fin n × Fin n) =>
      rankOneTensor v ![i, jk.1, jk.2]) =
      Matrix.of (fun (i : Fin n) (_ : Unit) => v 0 i) *
      Matrix.of (fun (_ : Unit) (jk : Fin n × Fin n) => v 1 jk.1 * v 2 jk.2) := by
    ext i jk
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, rankOneTensor,
      Fin.prod_univ_three]
    simp [mul_assoc]
  rw [heq]
  have hmat1 : (Matrix.of (fun (i : Fin n) (_u : Unit) => v 0 i)).rank ≤ 1 := by
    simpa using Matrix.rank_le_card_width (Matrix.of fun (i : Fin n) (_u : Unit) => v 0 i)
  exact (Matrix.rank_mul_le_left _ _).trans hmat1

/-- Explicit diagonal `3`-tensor achieving `rank = n` under `flatten3Mat`. -/
def diagFlatten3Witness (F : Type*) [Zero F] [One F] (n : Nat) : TensorSpace F 3 n :=
  fun idx => if idx 0 = idx 1 ∧ (idx 2).1 = 0 then 1 else 0

/-- **Sharpness for `3`-Tensors:** `flatten3Mat` achieves exact rank `n` on `diagFlatten3Witness`
whenever `1 ≤ n` (matching EGOW's `O(n)` ceiling up to constant factors). -/
theorem flatten3Mat_sharp_witness (F : Type*) [Field F] {n : Nat} (hn : 1 ≤ n) :
    (flatten3Mat F n).rank (diagFlatten3Witness F n) = n := by
  unfold LinearRankMeasure.rank flatten3Mat
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  let A := Matrix.of fun (i : Fin n) (jk : Fin n × Fin n) =>
    diagFlatten3Witness F n ![i, jk.1, jk.2]
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height A
  · let z0 : Fin n := ⟨0, hn⟩
    have hz0 : z0.1 = 0 := rfl
    have hsub : A.submatrix id (fun j : Fin n => (j, z0)) = 1 := by
      ext i j
      simp only [A, Matrix.submatrix_apply, id_eq, Matrix.of_apply, diagFlatten3Witness,
        Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hz0]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 h1.1
      · exfalso; exact h1 ⟨h2, trivial⟩
      · rfl
    have h1 : (1 : Matrix (Fin n) (Fin n) F).rank ≤ A.rank := by
      rw [← hsub]
      exact Matrix.rank_submatrix_le A id (fun j : Fin n => (j, z0))
    simpa [Matrix.rank_one] using h1

/-- **Balanced `d`-Tensor Flattening Measure (`flattenDMat`):**
Flattens a `d`-tensor into a `(Fin (d / 2) → Fin n) × (Fin (d - d / 2) → Fin n)` matrix. -/
def flattenDMat (F : Type*) [Field F] (d n : Nat) :
    LinearRankMeasure F (TensorSpace F d n)
      (Fin (d / 2) → Fin n) (Fin (d - d / 2) → Fin n) where
  mat :=
    { toFun := fun T => Matrix.of fun rowIdx colIdx =>
        T (fun j => if hj : j.1 < d / 2 then rowIdx ⟨j.1, hj⟩ else colIdx ⟨j.1 - d / 2, by omega⟩)
      map_add' := fun X Y => by ext r c; simp
      map_smul' := fun s X => by ext r c; simp }

/-- `flattenDMat` assigns rank at most `1` to every rank-1 `d`-tensor. -/
theorem flattenDMat_rankOne_le (F : Type*) [Field F] (d n : Nat)
    (v : Fin d → (Fin n → F)) :
    (flattenDMat F d n).rank (rankOneTensor v) ≤ 1 := by
  unfold LinearRankMeasure.rank flattenDMat
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  let L : (Fin (d / 2) → Fin n) → F := fun rowIdx =>
    ∏ a : Fin (d / 2), v ⟨a.1, by omega⟩ (rowIdx a)
  let R : (Fin (d - d / 2) → Fin n) → F := fun colIdx =>
    ∏ b : Fin (d - d / 2), v ⟨d / 2 + b.1, by omega⟩ (colIdx b)
  have heq : (Matrix.of fun rowIdx colIdx =>
      rankOneTensor v (fun j : Fin d =>
        if hj : j.1 < d / 2 then rowIdx ⟨j.1, hj⟩ else colIdx ⟨j.1 - d / 2, by omega⟩)) =
      Matrix.of (fun r (_u : Unit) => L r) * Matrix.of (fun (_u : Unit) c => R c) := by
    ext rowIdx colIdx
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, rankOneTensor, L, R]
    let e : Fin (d / 2) ⊕ Fin (d - d / 2) ≃ Fin d :=
      Equiv.trans finSumFinEquiv (finCongr (by omega : d / 2 + (d - d / 2) = d))
    rw [← Fintype.prod_equiv e
      (fun s : Fin (d / 2) ⊕ Fin (d - d / 2) => match s with
        | Sum.inl a => v ⟨a.1, by omega⟩ (rowIdx a)
        | Sum.inr b => v ⟨d / 2 + b.1, by omega⟩ (colIdx b))
      (fun j : Fin d => v j (if hj : j.1 < d / 2 then rowIdx ⟨j.1, hj⟩
        else colIdx ⟨j.1 - d / 2, by omega⟩))
      (fun s => by
        cases s with
        | inl a =>
            have ha : (e (Sum.inl a)).1 < d / 2 := by simp [e]
            split_ifs
            rfl
        | inr b =>
            have hb : ¬ (e (Sum.inr b)).1 < d / 2 := by simp [e]
            split_ifs
            dsimp only
            have hidx : (⟨d / 2 + b.1, by omega⟩ : Fin d) = e (Sum.inr b) :=
              Fin.ext (by simp [e])
            have hcol : b = ⟨(e (Sum.inr b)).1 - d / 2, by omega⟩ :=
              Fin.ext (by simp [e])
            rw [hidx, ← hcol])]
    rw [Fintype.prod_sum_type]
  rw [heq]
  have hmat1 : (Matrix.of (fun (r : Fin (d / 2) → Fin n) (_u : Unit) => L r)).rank ≤ 1 := by
    simpa using Matrix.rank_le_card_width
      (Matrix.of fun (r : Fin (d / 2) → Fin n) (_u : Unit) => L r)
  exact (Matrix.rank_mul_le_left _ _).trans hmat1

/-- Explicit identity `d`-tensor witness achieving rank `n ^ (d / 2)` under `flattenDMat`
whenever `d / 2 ≤ d - d / 2` (which holds for all `d`). -/
def diagFlattenDWitness (F : Type*) [Zero F] [One F] (d n : Nat) : TensorSpace F d n :=
  fun idx =>
    if (∀ a : Fin (d / 2), idx ⟨a.1, by omega⟩ = idx ⟨d / 2 + a.1, by omega⟩) ∧
       (∀ j : Fin d, 2 * (d / 2) ≤ j.1 → (idx j).1 = 0)
    then 1 else 0

/-- **Sharpness for `d`-Tensors:** `flattenDMat` achieves exact rank `n ^ (d / 2)` on
`diagFlattenDWitness` whenever `1 ≤ n` (matching EGOW's `O_d(n^{⌊d/2⌋})` ceiling up to
constant factors). -/
theorem flattenDMat_sharp_witness (F : Type*) [Field F] (d n : Nat) (hn : 1 ≤ n) :
    (flattenDMat F d n).rank (diagFlattenDWitness F d n) = n ^ (d / 2) := by
  unfold LinearRankMeasure.rank flattenDMat
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  let A := Matrix.of fun (r : Fin (d / 2) → Fin n) (c : Fin (d - d / 2) → Fin n) =>
    diagFlattenDWitness F d n
      (fun j => if hj : j.1 < d / 2 then r ⟨j.1, hj⟩ else c ⟨j.1 - d / 2, by omega⟩)
  apply le_antisymm
  · simpa [Fintype.card_pi] using Matrix.rank_le_card_height A
  · let z0 : Fin n := ⟨0, hn⟩
    let pad : (Fin (d / 2) → Fin n) → (Fin (d - d / 2) → Fin n) := fun r b =>
      if hb : b.1 < d / 2 then r ⟨b.1, hb⟩ else z0
    have hsub : A.submatrix id pad = 1 := by
      ext r₁ r₂
      simp only [A, Matrix.submatrix_apply, id_eq, Matrix.of_apply, diagFlattenDWitness,
        Matrix.one_apply]
      have hlhs : (∀ a : Fin (d / 2),
          (if hj : a.1 < d / 2 then r₁ ⟨a.1, hj⟩ else pad r₂ ⟨a.1 - d / 2, by omega⟩) =
          (if hj : d / 2 + a.1 < d / 2 then r₁ ⟨d / 2 + a.1, hj⟩
           else pad r₂ ⟨d / 2 + a.1 - d / 2, by omega⟩)) ↔ r₁ = r₂ := by
        constructor
        · intro h
          ext a
          have ha := h a
          have h1 : a.1 < d / 2 := a.isLt
          have h2 : ¬ d / 2 + a.1 < d / 2 := by omega
          simp only [h1, ↓reduceDIte, h2, pad, show d / 2 + a.1 - d / 2 = a.1 by omega] at ha
          exact congrArg Fin.val ha
        · intro h a
          subst h
          have h1 : a.1 < d / 2 := a.isLt
          have h2 : ¬ d / 2 + a.1 < d / 2 := by omega
          simp only [h1, ↓reduceDIte, h2, pad, show d / 2 + a.1 - d / 2 = a.1 by omega]
      have hrhs : ∀ j : Fin d, 2 * (d / 2) ≤ j.1 →
          ((if hj : j.1 < d / 2 then r₁ ⟨j.1, hj⟩
            else pad r₂ ⟨j.1 - d / 2, by omega⟩) : Fin n).1 = 0 := by
        intro j hj2
        have hj1 : ¬ j.1 < d / 2 := by omega
        have hjpad : ¬ j.1 - d / 2 < d / 2 := by omega
        simp [hj1, pad, hjpad, z0]
      split_ifs with hcond heq heq
      · rfl
      · exfalso; exact heq (hlhs.mp hcond.1)
      · exfalso; exact hcond ⟨hlhs.mpr heq, hrhs⟩
      · rfl
    have h1 : (1 : Matrix (Fin (d / 2) → Fin n) (Fin (d / 2) → Fin n) F).rank ≤ A.rank := by
      rw [← hsub]
      exact Matrix.rank_submatrix_le A id pad
    simpa [Matrix.rank_one, Fintype.card_pi] using h1

/-- **Partial-Derivative Upper Bound on Powers of Linear Forms (`pdDimEq_waring_power_le_one`):**
Every `k`-th partial derivative of `L.toMvPoly ^ d` is a scalar multiple of `L.toMvPoly ^ (d - k)`
(or `0` when `k > d`), so `pdDimEq F k (L.toMvPoly ^ d) ≤ 1` for **every** `k`, `d`, `L` and
every field `F`. -/
theorem pdDimEq_waring_power_le_one (F : Type) [Field F] {n d k : Nat}
    (L : HomogLinearForm F n) :
    pdDimEq F k (L.toMvPoly ^ d) ≤ 1 := by
  have hmem : ∀ (k : Nat) (w : Fin k → Fin n),
      tuplePDeriv w (L.toMvPoly ^ d) ∈
        Submodule.span F ({L.toMvPoly ^ (d - k)} : Set (MvPolynomial (Fin n) F)) := by
    intro k
    induction k with
    | zero =>
        intro w
        rw [tuplePDeriv_zero, Nat.sub_zero]
        exact Submodule.subset_span rfl
    | succ k ih =>
        intro w
        rw [tuplePDeriv_succ]
        have hprev := ih (fun j => w j.succ)
        rw [Submodule.mem_span_singleton] at hprev ⊢
        obtain ⟨c, hc⟩ := hprev
        rw [← hc, pderiv_smul]
        by_cases hkd : d - k = 0
        · rw [hkd, pow_zero, MvPolynomial.pderiv_one, smul_zero]
          exact ⟨0, zero_smul F _⟩
        · have hsucc : d - k = (d - (k + 1)) + 1 := by omega
          rw [hsucc, pow_succ, MvPolynomial.pderiv_mul]
          have hpderiv_L : MvPolynomial.pderiv (w 0) L.toMvPoly = MvPolynomial.C (L.coeffs (w 0)) := by
            have := linearForm_pderiv_toMvPoly L.toLinearForm (w 0)
            rw [HomogLinearForm.toLinearForm_toMvPoly] at this
            exact this
          have hpow_der : ∀ e : Nat,
              MvPolynomial.pderiv (w 0) (L.toMvPoly ^ e) =
                MvPolynomial.C ((e : F) * L.coeffs (w 0)) * L.toMvPoly ^ (e - 1) := by
            intro e
            induction e with
            | zero => simp
            | succ e ihe =>
                rw [pow_succ, MvPolynomial.pderiv_mul, hpderiv_L, ihe]
                cases e with
                | zero =>
                    simp
                | succ e' =>
                    simp only [Nat.add_sub_cancel]
                    rw [show L.toMvPoly ^ (e' + 1) = L.toMvPoly ^ e' * L.toMvPoly by ring]
                    rw [show ((e' + 1 + 1 : Nat) : F) = (e' + 1 : Nat) + (1 : F) by push_cast; ring]
                    simp only [map_add, map_mul, map_one]
                    ring
          rw [hpow_der (d - (k + 1)), hpderiv_L]
          cases hdk1 : d - (k + 1) with
          | zero =>
              simp only [Nat.cast_zero, zero_mul, map_zero, pow_zero, zero_add]
              refine ⟨c * L.coeffs (w 0), ?_⟩
              rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul]
              ring
          | succ m =>
              simp only [Nat.add_sub_cancel]
              refine ⟨c * (((m + 1 : Nat) : F) * L.coeffs (w 0) + L.coeffs (w 0)), ?_⟩
              simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_add]
              rw [show L.toMvPoly ^ (m + 1) = L.toMvPoly ^ m * L.toMvPoly by ring]
              ring
  have hle : pdSpaceEq F k (L.toMvPoly ^ d) ≤
      Submodule.span F ({L.toMvPoly ^ (d - k)} : Set (MvPolynomial (Fin n) F)) := by
    rw [pdSpaceEq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact hmem k w
  have hfin : (Submodule.span F ({L.toMvPoly ^ (d - k)} : Set (MvPolynomial (Fin n) F))) =
      Submodule.span F (({L.toMvPoly ^ (d - k)} : Finset (MvPolynomial (Fin n) F)) :
        Set (MvPolynomial (Fin n) F)) := by simp
  refine (Submodule.finrank_mono hle).trans ?_
  rw [hfin]
  exact (finrank_span_finset_le_card _).trans (by simp)

/-- Characteristic-free bipartite symmetric polynomial of degree `2 * k` in `2 * m` variables:
`∑ T ∈ univ.powersetCard k, ∏ i ∈ T, X (inl i) * X (inr i)`. -/
noncomputable def bipartiteDiagSymPoly (F : Type) [CommSemiring F] (m k : Nat) :
    MvPolynomial (Fin m ⊕ Fin m) F :=
  ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
    ∏ i ∈ T, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)

/-- **Characteristic-Free Sharpness Witness for Partial Derivatives (`pdDimEq_sharp_witness_ge`):**
Over **every** field `F` (including characteristic `2`), `bipartiteDiagSymPoly F m k` has
`pdDimEq F k (bipartiteDiagSymPoly F m k) ≥ Nat.choose m k`, matching the `Θ_d(n^{⌊d/2⌋})`
EGOW Waring/depth-3 ceiling whenever `2 * m ≤ n` and `d = 2 * k`. -/
theorem pdDimEq_sharp_witness_ge (F : Type) [Field F] (m k : Nat) :
    Nat.choose m k ≤
      pdDimEq F k (MvPolynomial.rename
        (Fintype.equivFin (Fin m ⊕ Fin m)) (bipartiteDiagSymPoly F m k)) := by
  classical
  let e := Fintype.equivFin (Fin m ⊕ Fin m)
  let N := Fintype.card (Fin m ⊕ Fin m)
  let f : MvPolynomial (Fin N) F := MvPolynomial.rename e (bipartiteDiagSymPoly F m k)
  let ι := ↥((Finset.univ : Finset (Fin m)).powersetCard k)
  have hcard : Fintype.card ι = Nat.choose m k := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  let leftSet : ι → Finset (Fin N) := fun T => T.1.image (fun i => e (Sum.inl i))
  let rightSet : ι → Finset (Fin N) := fun T => T.1.image (fun i => e (Sum.inr i))
  have hleft_card : ∀ T : ι, (leftSet T).card = k := by
    intro T
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      have := e.injective hab; injection this)]
    exact (Finset.mem_powersetCard.mp T.2).2
  let g : ι → MvPolynomial (Fin N) F := fun T => subsetPDeriv (leftSet T) f
  let μ : ι → (Fin N →₀ Nat) := fun T => subsetMono (rightSet T)
  have hdisj_lr : ∀ (A B : Finset (Fin m)),
      Disjoint (A.image fun i => e (Sum.inl i)) (B.image fun i => e (Sum.inr i)) := by
    intro A B
    rw [Finset.disjoint_left]
    rintro x hx hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hba⟩ := Finset.mem_image.mp hy
    have := e.injective hba
    injection this
  have hf_sum : f = ∑ T' : ι, MvPolynomial.monomial (subsetMono (leftSet T' ∪ rightSet T')) (1 : F) := by
    dsimp only [f, bipartiteDiagSymPoly]
    rw [map_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun T' _ => ?_
    rw [map_prod]
    simp_rw [map_mul, MvPolynomial.rename_X]
    rw [Finset.prod_mul_distrib]
    have hprodX : ∀ S : Finset (Fin N),
        (∏ x ∈ S, (MvPolynomial.X x : MvPolynomial (Fin N) F)) =
          MvPolynomial.monomial (subsetMono S) 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [subsetMono_empty]
      | insert a s ha ih =>
          have hadd : subsetMono (insert a s) = Finsupp.single a 1 + subsetMono s := by
            unfold subsetMono
            rw [Finset.sum_insert ha]
          rw [Finset.prod_insert ha, ih, hadd, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
    have hleft_eq : (∏ i ∈ T'.1, (MvPolynomial.X (e (Sum.inl i)) :
        MvPolynomial (Fin N) F)) = MvPolynomial.monomial (subsetMono (leftSet T')) 1 := by
      rw [← Finset.prod_image (f := fun x : Fin N => (MvPolynomial.X x : MvPolynomial (Fin N) F))
        (g := fun i => e (Sum.inl i)) (fun a _ b _ hab => by
          have := e.injective hab; injection this)]
      exact hprodX (leftSet T')
    have hright_eq : (∏ i ∈ T'.1, (MvPolynomial.X (e (Sum.inr i)) :
        MvPolynomial (Fin N) F)) = MvPolynomial.monomial (subsetMono (rightSet T')) 1 := by
      rw [← Finset.prod_image (f := fun x : Fin N => (MvPolynomial.X x : MvPolynomial (Fin N) F))
        (g := fun i => e (Sum.inr i)) (fun a _ b _ hab => by
          have := e.injective hab; injection this)]
      exact hprodX (rightSet T')
    rw [hleft_eq, hright_eq, MvPolynomial.monomial_mul_monomial, one_mul,
      ← subsetMono_union (hdisj_lr T'.1 T'.1)]
  have hcoeff_all : ∀ (T₀ T : ι), (g T).coeff (μ T₀) = if T = T₀ then 1 else 0 := by
    intro T₀ T
    dsimp only [g, μ]
    rw [subsetPDeriv_coeff_subsetMono (hdisj_lr T.1 T₀.1), hf_sum, MvPolynomial.coeff_sum]
    have hunion_eq : ∀ T' : ι,
        subsetMono (leftSet T' ∪ rightSet T') = subsetMono (leftSet T ∪ rightSet T₀) ↔
          T' = T ∧ T' = T₀ := by
      intro T'
      rw [@Function.Injective.eq_iff _ _ (subsetMono (n := N)) (subsetMono_injective N)]
      constructor
      · intro hset
        have hT'T : T' = T := by
          apply Subtype.ext
          ext i
          have hmem : e (Sum.inl i) ∈ leftSet T' ∪ rightSet T' ↔
              e (Sum.inl i) ∈ leftSet T ∪ rightSet T₀ := by rw [hset]
          have hnot_r : ∀ A : Finset (Fin m),
              e (Sum.inl i) ∉ A.image (fun x => e (Sum.inr x)) := by
            intro A hA
            obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hA
            have := e.injective hb
            injection this
          simp only [Finset.mem_union, leftSet, rightSet, hnot_r, or_false] at hmem
          have hinj : ∀ A : Finset (Fin m),
              e (Sum.inl i) ∈ A.image (fun x => e (Sum.inl x)) ↔ i ∈ A := by
            intro A
            refine ⟨fun hA => ?_, fun hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
            obtain ⟨a, ha, hai⟩ := Finset.mem_image.mp hA
            have heq := e.injective hai
            injection heq with heq'
            exact heq' ▸ ha
          rwa [hinj, hinj] at hmem
        have hT'T₀ : T' = T₀ := by
          apply Subtype.ext
          ext i
          have hmem : e (Sum.inr i) ∈ leftSet T' ∪ rightSet T' ↔
              e (Sum.inr i) ∈ leftSet T ∪ rightSet T₀ := by rw [hset]
          have hnot_l : ∀ A : Finset (Fin m),
              e (Sum.inr i) ∉ A.image (fun x => e (Sum.inl x)) := by
            intro A hA
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hA
            have := e.injective ha
            injection this
          simp only [Finset.mem_union, leftSet, rightSet, hnot_l, false_or] at hmem
          have hinj : ∀ A : Finset (Fin m),
              e (Sum.inr i) ∈ A.image (fun x => e (Sum.inr x)) ↔ i ∈ A := by
            intro A
            refine ⟨fun hA => ?_, fun hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
            obtain ⟨b, hb, hbi⟩ := Finset.mem_image.mp hA
            have heq := e.injective hbi
            injection heq with heq'
            exact heq' ▸ hb
          rwa [hinj, hinj] at hmem
        exact ⟨hT'T, hT'T₀⟩
      · rintro ⟨rfl, rfl⟩; rfl
    by_cases hTT₀ : T = T₀
    · subst hTT₀
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single T]
      · dsimp only [leftSet, rightSet]
        simp
      · intro T' _ hne
        have hne_m : subsetMono (leftSet T' ∪ rightSet T') ≠
            subsetMono (T.1.image (fun i => e (Sum.inl i)) ∪
              T.1.image (fun i => e (Sum.inr i))) := by
          intro heq'
          exact hne ((hunion_eq T').mp heq').1
        simp [MvPolynomial.coeff_monomial, hne_m]
      · intro hnot; exact absurd (Finset.mem_univ T) hnot
    · simp only [hTT₀, ↓reduceIte]
      refine Finset.sum_eq_zero fun T' _ => ?_
      have hne_m : subsetMono (leftSet T' ∪ rightSet T') ≠
          subsetMono (T.1.image (fun i => e (Sum.inl i)) ∪
            T₀.1.image (fun i => e (Sum.inr i))) := by
        intro heq'
        have hpair := (hunion_eq T').mp heq'
        exact hTT₀ (hpair.1.symm.trans hpair.2)
      simp [MvPolynomial.coeff_monomial, hne_m]
  refine pdDimEq_ge_of_diag_coeff g (fun T => subsetPDeriv_mem_pdSpaceEq (hleft_card T) f) μ
    ?_ ?_
  · intro T
    rw [hcoeff_all T T]
    simp
  · intro T₀ T hne
    rw [hcoeff_all T₀ T]
    simp [hne.symm]

end PNP.EGOWSimplePolyRankCeilingCore
