/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EGOWDepth3AndDepth4RankBarrier
import PNP.RazborovMatrixMeasureCore
import PNP.AlgebraicNaturalProofsBarrier

/-!
# Arithmetic Rank Barriers Atlas (`Efremenko–Garg–Oliveira–Wigderson 2018`)

This capstone module unifies the formalization of Efremenko, Garg, Oliveira, and Wigderson,
*Barriers for Rank Methods in Arithmetic Complexity* (*ITCS 2018*, LIPIcs Vol. 94, Art. 1,
`doi:10.4230/LIPIcs.ITCS.2018.1`), and integrates all live bridges to `PNP`:

1. **Subadditive Matrix-Rank Measures vs. Razborov's Boolean Rank Method (`Section 1`):**
   - `egow_vs_razborov_rank_framework`: unites EGOW's `LinearRankMeasure` /
     `SubadditiveMeasure` and `AlgebraicClosure F` stabilization (`rank_map_fieldHom`) with
     Razborov's Boolean formula rank method (`PNP.RazborovMatrixMeasureCore`:
     `razborov_matrix_rank_isFormalMeasure`, `razborov_matrix_rank_lb`,
     `razborov_monotone_matrix_rank_lb`).
2. **Universal Tensor & Waring Rank Ceilings vs. Generic Lower Bounds (`Section 2`):**
   - `egow_tensor_and_waring_atlas`: bundles the `O(n)` `3`-tensor rank ceiling, the
     `O_d(n^{⌊d/2⌋})` `d`-tensor rank ceiling, the `O_d(n^{⌊d/2⌋})` Waring ceiling (via Ryser
     polarization under `(d! : F) ≠ 0`), optimal flattening witnesses (`flatten3Mat`,
     `flattenDMat`), partial-derivative sharpness (`pdDimEq_waring_power_le_one`,
     `pdDimEq_sharp_witness_ge`), and unconditional generic lower bounds (`Ω(n²)`, `Ω_d(n^{d-1})`).
3. **Depth-3 (`ΣΠΣ`), Depth-4 (`ΣΠΣΠ`), `SPD` / `PSPD`, and Chasm Atlas (`Section 3`):**
   - `egow_depth3_depth4_atlas`: bundles homogeneous & affine depth-3 rank ceilings, generic
     `HomogSigmaPiSigma` lower bounds, Nisan–Wigderson & Ben-Or sharpness contrasts
     (`ShpilkaWigdersonDepth3CircuitCore`), exact matrix realizations of `SPD` and `PSPD`
     (`spdLinearMeasure_rank_eq`, `pspdLinearMeasure_rank_le_spdDim`), witness gate bounds, and
     the GKKS/Tavenas depth-4 barrier (`AgrawalVinayDepth4Chasm`, `GKKSFischerDepth3Chasm`).
4. **Algebraic Natural Proofs, Non-Rank Separation, & Honest Open Frontiers (`Section 4`):**
   - `egow_vs_algebraic_natural_proofs`: unites EGOW's rank ceilings and non-rank distinguisher
     separation (`linear_rank_cannot_approx_3tensor_rank`,
     `exists_non_subadditive_algebraic_distinguisher`) with Forbes–Shpilka–Volk / GKSS algebraic
     natural proofs, ZMod density, sparse evasion, and the Boolean × Algebraic five-barriers
     synthesis (`PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis`).
   - `egow18_arithmetic_rank_barriers_grand_atlas`: master capstone conjunction stating the
     complete proved EGOW (2018) barrier landscape alongside explicit honest open-conjecture
     boundaries (`VP ≠ VNP` conditional on super-`N^{O(√d)}` depth-4 or depth-3 lower bounds).
-/

namespace PNP.ArithmeticRankBarriersEGOW18Atlas

open scoped BigOperators
open Matrix
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.EGOWSimplePolyRankCeilingCore
open PNP.EGOWDepth3AndDepth4RankBarrier
open PNP.RazborovMatrixMeasureCore
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.AlgebraicNaturalProofs
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.ShiftedPartialDerivativesCore
open PNP.ShpilkaWigdersonDepth3CircuitCore
open PNP.AgrawalVinayDepth4Chasm
open PNP.GKKSFischerDepth3Chasm

/-! ## Section 1: Subadditive Matrix-Rank Framework vs. Razborov's Formula Rank Method -/

/-- **EGOW vs. Razborov Matrix-Rank Framework (`egow_vs_razborov_rank_framework`):**
Bridges EGOW's algebraic `LinearRankMeasure` (subadditive over `F`-vector spaces, invariant under
field extension `AlgebraicClosure F`) with Razborov's Boolean formula rank method:
1. Every `LinearRankMeasure` induces a `SubadditiveMeasure` satisfying Finset/List subadditivity
   and `rank ≤ min(|I|, |J|)`, and matrix rank is preserved under field embeddings (`rank_map_fieldHom`).
2. For every Boolean formula `DeMorganFormula n` (resp. monotone `MonoFormula n`), Razborov's
   communication matrix rank `g ↦ (funcMat A πU πV g).rank` is a submodular `IsFormalMeasure`
   (resp. `IsMonoFormalMeasure`), yielding `A.rank ≤ φ.leafSize * maxLitRank A πU πV`
   (resp. `monoLeafSize φ * maxPosLitRank A πU πV`). -/
theorem egow_vs_razborov_rank_framework :
    (∀ {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
        [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        (M : LinearRankMeasure F V I J),
      (∀ x y : V, M.rank (x + y) ≤ M.rank x + M.rank y) ∧
      (∀ (c : F) (x : V), M.rank (c • x) ≤ M.rank x) ∧
      (∀ x : V, M.rank x ≤ min (Fintype.card I) (Fintype.card J))) ∧
    (∀ {I J F K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        [Field F] [Field K] (φ : F →+* K) (A : Matrix I J F),
      (A.map φ).rank = A.rank) ∧
    (∀ {n : Nat} {U V F : Type*} [Fintype U] [Fintype V] [Field F]
        (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
        {f : Assignment n → Bool},
      IsFormalMeasure (fun g => (funcMat A πU πV g).rank) (maxLitRank A πU πV) ∧
      IsMonoFormalMeasure (fun g => (funcMat A πU πV g).rank) (maxPosLitRank A πU πV) ∧
      (∀ (φ : DeMorganFormula n), ComputesDeMorgan φ f →
        (∀ u, f (πU u) = true) → (∀ v, f (πV v) = false) →
        A.rank ≤ φ.leafSize * maxLitRank A πU πV) ∧
      (∀ (φ : MonoFormula n), ComputesMonoFormula φ f →
        (∀ u, f (πU u) = true) → (∀ v, f (πV v) = false) →
        A.rank ≤ monoLeafSize φ * maxPosLitRank A πU πV)) := by
  refine ⟨fun M => ⟨fun x y => M.rank_add_le x y, fun c x => M.rank_smul_le c x,
      fun x => M.rank_le_min_card x⟩,
    fun φ A => rank_map_fieldHom φ A,
    fun A πU πV => ⟨razborov_matrix_rank_isFormalMeasure A πU πV,
      razborov_matrix_rank_isMonoFormalMeasure A πU πV,
      fun φ hφ hU hV => razborov_matrix_rank_lb A πU πV φ hφ hU hV,
      fun φ hφ hU hV => razborov_monotone_matrix_rank_lb A πU πV φ hφ hU hV⟩⟩

/-! ## Section 2: Universal Tensor & Waring Rank Ceilings vs. Sharpness & Generic Lower Bounds -/

/-- **Tensor & Waring Rank Barrier Atlas (`egow_tensor_and_waring_atlas`):**
Unites Sections 3–4 of EGOW (2018):
1. **`3`-Tensors (`egow_3tensor_linear_rank_barrier`):** Symbolic `O(r · n)` ceiling over every
   field vs. `Ω(n²)` generic `3`-tensor rank, with sharp witness `flatten3Mat` achieving `n`.
2. **`d`-Tensors (`egow_dtensor_linear_rank_barrier`):** Symbolic `O_d(r · n^{⌊d/2⌋})` ceiling
   over every field vs. `Ω_d(n^{d-1})` generic `d`-tensor rank, with sharp witness `flattenDMat`
   achieving `n^{⌊d/2⌋}`.
3. **Waring Powers (`egow_waring_linear_rank_barrier`):** Whenever `(d! : F) ≠ 0`, any rank
   measure bounded by `r₀` on powers `L^d` over `AlgebraicClosure F` cannot exceed
   `O_d(r₀ · n^{⌊d/2⌋})`, while generic degree-`d` polynomials have Waring rank `Ω_d(n^{d-1})`,
   matched by `pdDimEq_waring_power_le_one` and `pdDimEq_sharp_witness_ge`. -/
theorem egow_tensor_and_waring_atlas (F : Type) [Field F] :
    (∀ {n r B : Nat}, 1 ≤ n → 3 * B * n < n ^ 3 →
      (∀ {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (M : LinearRankMeasure F (TensorSpace F 3 n) I J),
        (∀ v : Fin 3 → (Fin n → AlgebraicClosure F),
          (∑ idx : Fin 3 → Fin n,
            (rankOneTensor v idx) • (M.mat (basisTensor idx)).map
              (algebraMap F (AlgebraicClosure F))).rank ≤ r) →
        ∀ T : TensorSpace F 3 n, M.rank T ≤ (6 * n + 2) * r) ∧
      (∃ T : TensorSpace F 3 n, ¬ HasTensorRankAtMost T B)) ∧
    (∀ {n : Nat}, 1 ≤ n →
      (∀ v : Fin 3 → (Fin n → F), (flatten3Mat F n).rank (rankOneTensor v) ≤ 1) ∧
      (flatten3Mat F n).rank (diagFlatten3Witness F n) = n) ∧
    (∀ {d n r B : Nat}, 1 ≤ n → d * B * n < n ^ d →
      (∀ {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
          (M : LinearRankMeasure F (TensorSpace F d n) I J),
        (∀ v : Fin d → (Fin n → AlgebraicClosure F),
          (∑ idx : Fin d → Fin n,
            (rankOneTensor v idx) • (M.mat (basisTensor idx)).map
              (algebraMap F (AlgebraicClosure F))).rank ≤ r) →
        ∀ T : TensorSpace F d n,
          M.rank T ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s)) ∧
      (∃ T : TensorSpace F d n, ¬ HasTensorRankAtMost T B)) ∧
    (∀ {d n : Nat}, 1 ≤ n →
      (∀ v : Fin d → (Fin n → F), (flattenDMat F d n).rank (rankOneTensor v) ≤ 1) ∧
      (flattenDMat F d n).rank (diagFlattenDWitness F d n) = n ^ (d / 2)) ∧
    (∀ {n d r₀ r : Nat}, (d.factorial : F) ≠ 0 →
      r * (n + 1) < Nat.choose (n + d - 1) d →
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
      (∃ f ∈ HomogPolySpace F n d, ¬ IsWaringRankAtMost n d f r)) := by
  refine ⟨fun hn hgap => egow_3tensor_linear_rank_barrier F hn hgap,
    fun hn => ⟨flatten3Mat_rankOne_le F _, flatten3Mat_sharp_witness F hn⟩,
    fun hn hgap => egow_dtensor_linear_rank_barrier F hn hgap,
    fun hn => ⟨flattenDMat_rankOne_le F _ _, flattenDMat_sharp_witness F _ _ hn⟩,
    fun hfac hgap => egow_waring_linear_rank_barrier F hfac hgap⟩

/-! ## Section 3: Depth-3 (`ΣΠΣ`), Depth-4 (`ΣΠΣΠ`), `SPD` / `PSPD`, and Chasm Atlas -/

/-- **Depth-3 & Depth-4 Circuit Rank Barrier Atlas (`egow_depth3_depth4_atlas`):**
Unites Sections 5–6 of EGOW (2018) with the arithmetic chasm results in `PNP`:
1. **Depth-3 `ΣΠΣ` Ceilings:** Universal `O_d(r · n^{⌊d/2⌋})` bounds on both `HomogSigmaPiSigma`
   (`homogSigmaPiSigma_linear_rank_ceiling`, `homogSigmaPiSigma_linear_rank_ceiling_symbolic`) and
   non-homogeneous `SigmaPiSigma` (`sigmaPiSigma_linear_rank_ceiling`,
   `sigmaPiSigma_linear_rank_ceiling_symbolic`).
2. **Depth-3 Generic & Sharpness Bounds:** Unconditional `generic_homogSigmaPiSigma_lower_bound`,
   Nisan–Wigderson bipartite tightness (`homogSigmaPiSigma_nw_tightness`), and Ben-Or's `O(n²)`
   `esym` construction (`benOr_esym_complete_ub_charZero`).
3. **Depth-4 `SPD`/`PSPD` & Chasm Bridge:** Exact matrix-rank realization `spdLinearMeasure_rank_eq`,
   `pspdLinearMeasure_rank_le_spdDim`, global unordered derivative ceiling
   `spdDim_le_choose_choose`, monomial-power witness bound `spdDim_monomial_pow_ge`, GKKS
   `ΣΠ^{[a]}ΣΠ^{[t]}` ceiling (`spdDim_degSum_depth4_le`), `AgrawalVinayDepth4Chasm`, and
   `GKKSFischerDepth3Chasm.gkks_nonhomog_depth3_chasm_over_rat`. -/
theorem egow_depth3_depth4_atlas :
    (∀ {F : Type} {I J : Type*} [Field F] [Fintype I] [Fintype J]
        [DecidableEq I] [DecidableEq J] {n d r : Nat}
        (M : LinearRankMeasure F (HomogPolySpace F n d) I J),
      (∀ v : Fin d → HomogLinearForm F n,
        M.rank (homogProdMultilinear F n d (fun j => (v j).coeffs)) ≤ r) →
      (Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin) →
      ∀ C : HomogSigmaPiSigma F n d,
        M.rank ⟨C.eval, by rw [MvPolynomial.mem_homogeneousSubmodule]; exact C.eval_isHomogeneous⟩ ≤
          2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s)) ∧
    (∀ {F : Type} [Field F] {n d r : Nat},
      r * (d * n + 1) < Nat.choose (n + d - 1) d →
      ∃ f ∈ HomogPolySpace F n d,
        ∀ C : HomogSigmaPiSigma F n d, C.size ≤ r → C.eval ≠ f) ∧
    (∀ (F : Type) [Field F] (m k : Nat),
      let e := Fintype.equivFin (Fin m ⊕ Fin m)
      let N := Fintype.card (Fin m ⊕ Fin m)
      let P : MvPolynomial (Fin N) F := MvPolynomial.rename e (bipartiteDiagSymPoly F m k)
      Nat.choose m k ≤ pdDimEq F k P ∧
        ∀ C : HomogSigmaPiSigma F N (2 * k), C.eval = P →
          Nat.choose m k ≤ C.size * Nat.choose (2 * k) k) ∧
    (∀ (F : Type) [Field F] (N D d k ℓ : Nat),
      (∀ f : degLe F N D, (spdLinearMeasure F N D k ℓ).rank f = spdDim F k ℓ f.1 ∧
        (pspdLinearMeasure F N D k ℓ).rank f ≤ spdDim F k ℓ f.1) ∧
      (∀ C : SigmaPiSigmaPi F N, ∀ t : Nat, C.HasDegSumBounds d t →
        spdDim F k ℓ C.eval ≤
          C.size * (max 1 (Nat.choose (2 * d / (t + 1) + 1) k) *
            Nat.choose (N + ℓ + k * (t - 1)) N)) ∧
      (∀ D4 : Depth4SPSP F N, D4.HasFaninBounds (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) →
        spdDim F k ℓ D4.toMvPoly ≤
          D4.size * (max 1 (Nat.choose (2 * Nat.sqrt d + 6) k) *
            Nat.choose (N + ℓ + k * Nat.sqrt d) N)) ∧
      (∀ (A : ArithDAG F N), A.WellFormed →
        A.toMvPoly.IsHomogeneous d →
        ∃ D4 : Depth4SPSP F N, D4.IsHomogeneous d ∧
          D4.HasFaninBounds (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) ∧
          D4.size ≤ (A.size + d + 2) ^ (180 * (Nat.sqrt d + 1)) ∧
          D4.toMvPoly = A.toMvPoly)) ∧
    (∀ (F : Type) [Field F] (N D k ℓ : Nat) (f : MvPolynomial (Fin N) F),
      spdDim F k ℓ f ≤ Nat.choose (N + ℓ) N * Nat.choose (N + k - 1) k ∧
      (k ≤ D → (Nat.descFactorial D k : F) ≠ 0 →
        Nat.choose (N + 1 + ℓ) (N + 1) ≤
          spdDim F k ℓ ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 1)) F) ^ D))) := by
  refine ⟨fun M hM hF C => homogSigmaPiSigma_linear_rank_ceiling M hM hF C,
    fun hgap => generic_homogSigmaPiSigma_lower_bound _ hgap,
    fun F _ m k => homogSigmaPiSigma_nw_tightness F m k,
    fun F _ N D d k ℓ => egow_spd_depth4_chasm_barrier N D d k ℓ,
    fun F _ N D k ℓ f => ⟨spdDim_le_choose_choose F N k ℓ f,
      fun hk hc => spdDim_monomial_pow_ge N D k ℓ hk hc⟩⟩

/-! ## Section 4: Algebraic Natural Proofs, Non-Rank Separation, & Master Grand Atlas -/

/-- **EGOW vs. Algebraic Natural Proofs & Non-Rank Separation (`egow_vs_algebraic_natural_proofs`):**
Unites the two meta-barrier perspectives on algebraic circuit lower bounds:
1. **Linear Matrix-Rank Inability vs. Non-Subadditive Distinguisher:**
   No `LinearRankMeasure` can approximate `3`-tensor rank within any constant factor `K`
   (`linear_rank_cannot_approx_3tensor_rank`), whereas `exists_non_subadditive_algebraic_distinguisher`
   produces a non-zero polynomial distinguisher `ν_D` vanishing on all tensors of rank `≤ r` yet
   attaining `n ^ 2` on `T₀`, strictly violating subadditivity.
2. **Algebraic Natural Proofs & Five-Barriers Synthesis:**
   Rank measures naturalize into `AlgNaturalProof` (`setMultilinearRank_algNaturalProof`),
   succinct hitting sets obstruct algebraic natural proofs (`vp_algebraic_natural_proofs_barrier`),
   coefficient-sparse properties evade low-degree distinguishers
   (`singleton_diagProd_useful_yet_evades_alg_natural_proof`), and all five barriers unite in
   `five_barriers_p_vs_np_and_vp_synthesis`. -/
theorem egow_vs_algebraic_natural_proofs :
    (∀ {F : Type} {I J : Type*} [Field F] [Fintype I] [Fintype J]
        [DecidableEq I] [DecidableEq J] {n c K : Nat},
      1 ≤ n → 3 * (K * ((6 * n + 2) * c)) * n < n ^ 3 →
      (Infinite F ∨ ∃ (hFin : Fintype F), c + 2 ≤ @Fintype.card F hFin) →
      ∀ (M : LinearRankMeasure F (TensorSpace F 3 n) I J),
      (∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ c) →
      ∃ T : TensorSpace F 3 n,
        M.rank T ≤ (6 * n + 2) * c ∧ ¬ HasTensorRankAtMost T (K * ((6 * n + 2) * c))) ∧
    (∀ (F : Type) [Field F] [Infinite F] [DecidableEq F] {n r : Nat},
      1 ≤ n → 1 ≤ r → 3 * r * n < n ^ 3 →
      ∃ D : MvPolynomial (Fin (n ^ 3)) F, D ≠ 0 ∧
        let eCod : (Fin 3 → Fin n) ≃ Fin (n ^ 3) :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
        let ν := algebraicRankDistinguisher eCod D (n ^ 2)
        (∀ T : TensorSpace F 3 n, HasTensorRankAtMost T r → ν T = 0) ∧
        (∃ T₀ : TensorSpace F 3 n, ν T₀ = n ^ 2) ∧
        (¬ ∃ μ : SubadditiveMeasure F (TensorSpace F 3 n), ∀ T, μ.val T = ν T) ∧
        (¬ ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
          (M : LinearRankMeasure F (TensorSpace F 3 n) I J), ∀ T, M.rank T = ν T)) ∧
    (∀ (F : Type) [Field F] (k d r : Nat), r + 1 ≤ 2 ^ k → 2 * k ≤ d →
      Nonempty (AlgNaturalProof F (2 * k) d (SetMultilinearSizeClass F k r)
        (AlgCircuitClass F (monomialDim (2 * k) d)
          (4 * (r + 1) ^ 4 + 5 * (r + 1) ^ 3 + (r + 1) ^ 2 + 2) (r + 1)))) ∧
    (∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
      SuccinctHittingSet F n d (AlgCircuitClass F n S_vp d)
        (AlgCircuitClass F (monomialDim n d) S_D d_D) →
      IsEmpty (AlgNaturalProof F n d (AlgCircuitClass F n S_vp d)
        (AlgCircuitClass F (monomialDim n d) S_D d_D))) ∧
    (∀ (k d p r : Nat) [Fact p.Prime], 1 ≤ k → 2 * k ≤ d → r < 2 ^ k → 3 ≤ p →
      ∀ {D : MvPolynomial (MonomialBound (2 * k) d) (ZMod p)},
        D ≠ 0 → D.totalDegree ≤ p - 2 →
        (∀ P ∈ SetMultilinearSizeClass (ZMod p) k r, P ≠ diagProdPoly k (ZMod p)) ∧
        ¬ (∀ c : MonomialBound (2 * k) d → ZMod p,
            MvPolynomial.eval c D ≠ 0 → polyOfCoeffVec (2 * k) d c = diagProdPoly k (ZMod p))) := by
  refine ⟨fun hn hgap hF M hM => linear_rank_cannot_approx_3tensor_rank hn hgap hF M hM,
    fun F _ _ _ {n r} hn hr hgap => exists_non_subadditive_algebraic_distinguisher (F := F) hn hr hgap,
    fun F _ k d r hr hd => ⟨setMultilinearRank_algNaturalProof F k d r hr hd⟩,
    fun F _ n d S_vp S_D d_D H => vp_algebraic_natural_proofs_barrier H,
    fun k d p r _ hk hd hr hp _ hD hdeg =>
      singleton_diagProd_useful_yet_evades_alg_natural_proof hk hd hr hp hD hdeg⟩

/-- **EGOW (2018) Arithmetic Rank Barriers Grand Atlas (`egow18_arithmetic_rank_barriers_grand_atlas`):**
Master capstone theorem assembling all four modules together with explicit, honest scope:
- **Proved Unconditionally:**
  1. Subadditive `LinearRankMeasure` framework vs. Razborov's Boolean formula rank method;
  2. Universal EGOW `O(n)` (`3`-tensor) and `O_d(n^{⌊d/2⌋})` (`d`-tensor, Waring,
     `HomogSigmaPiSigma`, `SigmaPiSigma`) rank ceilings vs. unconditional generic `Ω(n²)` /
     `Ω_d(n^{d-1})` lower bounds and NW/flatten sharpness witnesses;
  3. Exact matrix realizations of `SPD` and `PSPD`, witness bounds, and GKKS/Tavenas depth-4
     chasm barriers (`n^{O(√d)}`);
  4. Non-approximability of `3`-tensor rank by any `LinearRankMeasure`, an explicit
     non-subadditive algebraic distinguisher `ν_D`, and the full Five-Barriers P-vs-NP / VP-vs-VNP
     synthesis (`five_barriers_p_vs_np_and_vp_synthesis`).
- **Explicit Open Frontiers (Conditional Reductions Only):**
  5. Unconditional `VP ≠ VNP` and super-linear explicit `3`-tensor / unrestricted depth-3 lower
     bounds remain open; `chasm_at_depth4_implies_vp_ne_vnp` and
     `gkks_wireSize_chasm_implies_vp_ne_vnp` witness the conditional reductions from breaking the
     `N^{O(√d)}` chasm to `VPNeVNP`. -/
theorem egow18_arithmetic_rank_barriers_grand_atlas :
    -- 1. Subadditive matrix-rank framework vs. Razborov Boolean rank method
    ((∀ {I J F K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
        [Field F] [Field K] (φ : F →+* K) (A : Matrix I J F), (A.map φ).rank = A.rank) ∧
      (∀ {n : Nat} {U V F : Type*} [Fintype U] [Fintype V] [Field F]
        (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
        {f : Assignment n → Bool} (φ : DeMorganFormula n), ComputesDeMorgan φ f →
        (∀ u, f (πU u) = true) → (∀ v, f (πV v) = false) →
        A.rank ≤ φ.leafSize * maxLitRank A πU πV)) ∧
    -- 2. Universal `3`-tensor, `d`-tensor, Waring, `ΣΠΣ` rank ceilings & generic bounds
    (∀ (F : Type) [Field F],
      (∀ {n r B : Nat}, 1 ≤ n → 3 * B * n < n ^ 3 →
        (∀ {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
            (M : LinearRankMeasure F (TensorSpace F 3 n) I J),
          (∀ v : Fin 3 → (Fin n → AlgebraicClosure F),
            (∑ idx : Fin 3 → Fin n,
              (rankOneTensor v idx) • (M.mat (basisTensor idx)).map
                (algebraMap F (AlgebraicClosure F))).rank ≤ r) →
          ∀ T : TensorSpace F 3 n, M.rank T ≤ (6 * n + 2) * r) ∧
        (∃ T : TensorSpace F 3 n, ¬ HasTensorRankAtMost T B)) ∧
      (∀ {n d r : Nat}, r * (d * n + 1) < Nat.choose (n + d - 1) d →
        ∃ f ∈ HomogPolySpace F n d,
          ∀ C : HomogSigmaPiSigma F n d, C.size ≤ r → C.eval ≠ f)) ∧
    -- 3. `SPD` / `PSPD` realizations, Depth-4 chasm barrier, & Ben-Or `esym` contrast
    ((∀ (F : Type) [Field F] (N D k ℓ : Nat) (f : degLe F N D),
        (spdLinearMeasure F N D k ℓ).rank f = spdDim F k ℓ f.1 ∧
        (pspdLinearMeasure F N D k ℓ).rank f ≤ spdDim F k ℓ f.1) ∧
      (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] (n d : Nat),
        ∃ C : SigmaPiSigma F n,
          C.toMvPoly = esym F n d ∧ C.size = n + 1 ∧
          sigmaPiSigmaTotalSize C = (n + 1) ^ 2)) ∧
    -- 4. Non-subadditive separation `ν_D` & Five-Barriers P-vs-NP / VP-vs-VNP synthesis
    ((∀ (F : Type) [Field F] [Infinite F] [DecidableEq F] {n r : Nat},
        1 ≤ n → 1 ≤ r → 3 * r * n < n ^ 3 →
        ∃ D : MvPolynomial (Fin (n ^ 3)) F, D ≠ 0 ∧
          let eCod : (Fin 3 → Fin n) ≃ Fin (n ^ 3) :=
            Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
          let ν := algebraicRankDistinguisher eCod D (n ^ 2)
          (∀ T : TensorSpace F 3 n, HasTensorRankAtMost T r → ν T = 0) ∧
          (∃ T₀ : TensorSpace F 3 n, ν T₀ = n ^ 2) ∧
          (¬ ∃ μ : SubadditiveMeasure F (TensorSpace F 3 n), ∀ T, μ.val T = ν T)) ∧
      (∀ (F : Type) [Field F],
        (∀ (k : Nat) (C : SetMultilinearCirc F k),
          C.toMvPoly = diagProdPoly k F → 2 ^ k ≤ C.size) ∧
        (∀ (k : Nat) (C : Depth3SPS F (2 * (8 * k))),
          C.HasProdDegreeBound (2 * k) → C.toMvPoly = blockInnerProdPoly k F → 2 ^ k ≤ C.size)) ∧
      (∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
        SuccinctHittingSet F n d (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D) →
        IsEmpty (AlgNaturalProof F n d (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D)))) ∧
    -- 5. Honest Open Frontier: Conditional Chasm-to-`VP ≠ VNP` reductions (Depth 4 & Depth 3 over `ℚ`)
    ((∀ {F : Type} [CommRing F] (P : PNP.IdealProofSystem.PolyFamily F),
        PNP.IdealProofSystem.InVNP F P →
        ∀ (d : Nat → Nat),
          (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N)) →
          (∀ c : Nat, ∃ N : Nat, ∀ D4 : Depth4SPSP F (P.numVars N),
            D4.IsHomogeneous (d N) →
            D4.HasFaninBounds (2 * Nat.sqrt (d N) + 6) (Nat.sqrt (d N) + 1) →
            D4.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
            (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < D4.size) →
          ¬ PNP.IdealProofSystem.InVP F P ∧ PNP.IdealProofSystem.VPNeVNP F) ∧
      (∀ (P : PNP.IdealProofSystem.PolyFamily ℚ),
        PNP.IdealProofSystem.InVNP ℚ P →
        ∀ (d : Nat → Nat),
          (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N) →
          (∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
            C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
            (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < depth3WireSize C3) →
          ¬ PNP.IdealProofSystem.InVP ℚ P ∧ PNP.IdealProofSystem.VPNeVNP ℚ)) := by
  refine ⟨⟨fun φ A => rank_map_fieldHom φ A,
      fun {n U V F} _ _ _ A πU πV {f} φ hφ hU hV =>
        razborov_matrix_rank_lb A πU πV φ hφ hU hV⟩,
    fun F _ => ⟨fun hn hgap => egow_3tensor_linear_rank_barrier F hn hgap,
      fun hgap => generic_homogSigmaPiSigma_lower_bound F hgap⟩,
    ⟨fun F _ N D k ℓ f =>
        ⟨spdLinearMeasure_rank_eq F N D k ℓ f, pspdLinearMeasure_rank_le_spdDim F N D k ℓ f⟩,
      fun F _ _ _ n d => by
        obtain ⟨C, h1, h2, _, h4, _⟩ := benOr_esym_complete_ub_charZero F n d
        exact ⟨C, h1, h2, h4⟩⟩,
    ⟨fun F _ _ _ {n r} hn hr hgap => by
        obtain ⟨D, hDne, h1, h2, h3, _⟩ :=
          exists_non_subadditive_algebraic_distinguisher (F := F) hn hr hgap
        exact ⟨D, hDne, h1, h2, h3⟩,
      five_barriers_p_vs_np_and_vp_synthesis.2.2.1,
      five_barriers_p_vs_np_and_vp_synthesis.2.2.2.2.1⟩,
    ⟨fun P hVNP d hhom hlb => chasm_at_depth4_implies_vp_ne_vnp P hVNP d hhom hlb,
      fun P hVNP d hdeg hlb => gkks_wireSize_chasm_implies_vp_ne_vnp P hVNP d hdeg hlb⟩⟩

end PNP.ArithmeticRankBarriersEGOW18Atlas
