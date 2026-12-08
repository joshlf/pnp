/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under the Apache 2.0 license as described in the file LICENSE.
-/
import PNP.CaiChenLiCharNe2HessianCore
import PNP.CaiChenLiCharNe2DetLowerBoundTheorem
import PNP.LandsbergRessayreEquivDetCore
import PNP.ABV17HypersurfaceSingularLocusDetCore
import PNP.ValiantPermanentAssembly
import PNP.IdealProofSystemAndValiant
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.AlgebraicNaturalProofsBarrier
import PNP.RazPermanentDeterminantMultilinearLB
import PNP.GIMOWWMulmuleyNNLAndNullConeBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Beyond Mignon–Ressayre: Determinantal Complexity Atlas

This atlas unifies three peer-reviewed post-Mignon–Ressayre breakthroughs in determinantal
complexity and bridges them to the repository's algebraic and Boolean complexity-barrier
infrastructure:

1. **Pillar I — Characteristic `≠ 2` Quadratic Permanent Lower Bound (Cai–Chen–Li 2010):**
   J.-Y. Cai, X. Chen, and D. Li, *A quadratic lower bound for the permanent and determinant
   problem over any characteristic `≠ 2`*, Comput. Complex. **19**(1):37–56, 2010,
   `doi:10.1007/s00037-009-0284-2`.
   Formalizes the formal-Hessian rank method over every field of characteristic `≠ 2`,
   explicitly handles the modular degeneracies at `p ∈ {3, 5, 23}` via two-parameter rank
   recovery, and contrasts the quadratic lower bound against the Euler-identity Hessian rank
   ceiling `N^2 - 1` whenever `p ∣ N - 1`.
2. **Pillar II — Exact Equivariant Determinantal Complexity (Landsberg–Ressayre 2017):**
   J. M. Landsberg and N. Ressayre, *Permanent v. determinant: An exponential lower bound
   assuming symmetry and a potential path towards Valiant's conjecture*, Diff. Geom. Appl.
   **55**:146–166, 2017, `doi:10.1016/j.difgeo.2017.03.017`.
   Formalizes the exact left-equivariant (`2^m - 1`, Grenet) and two-sided equivariant
   (`Nat.choose (2 * m) m - 1`) determinantal complexities of the permanent, together with the
   `M + 1` exact equivariant determinantal complexity of nondegenerate quadrics and the
   explicit stabilizer characterization of `Λ_k`.
3. **Pillar III — Hypersurface Singular-Locus Determinantal Complexity (Alper–Bogart–Velasco
   2017):**
   J. Alper, T. Bogart, and M. Velasco, *A lower bound for the determinantal complexity of a
   hypersurface*, Found. Comput. Math. **17**(4):899–936, 2017,
   `doi:10.1007/s10208-015-9300-x`.
   Formalizes the hyperbolic-quadric isotropic-subspace bound, the regular and general
   singular-locus codimension lower bounds, the exact determinantal complexity `dc(perm_3) = 7`
   over every field of characteristic `≠ 2`, the `codim(Sing(perm_n)) ≤ 2n` ceiling on the
   singular-locus method, and the exact determinantal complexity `dc(x y^2 + y t^2 + z^3) = 5`
   over every field with `2 ≠ 0` and `3 ≠ 0`.
4. **Pillar IV — Valiant Permanent, IPS, Algebraic Natural Proofs, Multilinear Formulas, and
   GCT Bridges:**
   Connects Pillars I–III to `ValiantPermanentAssembly`, `IdealProofSystemAndValiant`,
   `AlgebraicChasmAndVPBarrierAtlas`, `AlgebraicNaturalProofsBarrier`,
   `RazPermanentDeterminantMultilinearLB`, and `GIMOWWMulmuleyNNLAndNullConeBarrier`.
5. **Pillar V — Peano-Free Complexity Barriers & Isolated Grand Barrier Capstone:**
   Connects the algebraic determinantal-complexity suite to algebrization
   (`AlgebrizationBarrier`), Razborov–Rudich natural proofs and PA switching equivalences
   (`NaturalProofsBarrier`), bounded-arithmetic witnessing separations
   (`PichVTC0AndVNC1Unprovability`), and the seven-way `¬InP satWord` equivalence
   (`GrandBarrierSynthesis`), while keeping `[FFL.Entailment.Consistent Peano]` strictly
   isolated in a single capstone theorem (`beyond_mignon_ressayre_grand_barrier_capstone`).

**Prior art and scope.** Earlier formalizations in this area include `complexitylib`
(`DeterminantalComplexity` and `BorderDeterminantal`, in `cslib-frontier`), `openai/math`
(`OAI/Algebra/Determinantal/Main`), `LeanPool` (`PermanentFormulaLowerBound`), and independent
permanent/determinant libraries by `lluiseriksson`, `Troto2`, and `grwtsk/math`. Every theorem
here formalizes unconditional lower bounds, exact small-degree complexities, or established
barriers; Valiant's `VP vs VNP` conjecture and unrelativized `P vs NP` remain open.
-/

namespace PNP.BeyondMignonRessayreDetCompAtlas

open PNP.CaiChenLiCharNe2HessianCore
open PNP.CaiChenLiCharNe2DetLowerBoundTheorem
open PNP.LandsbergRessayreEquivDetCore
open PNP.ABV17HypersurfaceSingularLocusDetCore
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

universe u

/-! ## Pillar I: Cai–Chen–Li (2010) Characteristic `≠ 2` Quadratic Permanent Lower Bound -/

/-- **Pillar I (`pillar_I_caiChenLi_charNe2_det_lb`):**
Packages the Cai–Chen–Li (2010, `doi:10.1007/s00037-009-0284-2`) quadratic determinantal
complexity lower bound over every odd-prime and characteristic-zero field, the explicit modular
degeneracy-and-recovery witnesses at `p ∈ {3, 5, 23}`, and the contrast between the Euler
Hessian-rank cap `N^2 - 1` (when `p ∣ N - 1`) and the surviving quadratic lower bound. -/
theorem pillar_I_caiChenLi_charNe2_det_lb :
    (∀ (F : Type u) [Field F] {p : ℕ} [CharP F p], Nat.Prime p → p ≠ 2 →
      ∀ {N m : ℕ}, HasDetRep F (permPoly F N) m → (N - p - 2) * (N - p - 3) ≤ 2 * m) ∧
    (∀ (F : Type u) [Field F] [CharZero F] {n m : ℕ},
      HasDetRep F (permPoly F (n + 1)) m → (n - 2) * (n - 3) ≤ 2 * m) ∧
    (∀ {n m : ℕ}, (n : ZMod 23) = -2 →
      HasDetRep (ZMod 23) (permPoly (ZMod 23) (n + 1)) m →
      ((-46 : ZMod 23) = 0) ∧ ((-60 : ZMod 23) ≠ 0) ∧ (n - 2) * (n - 3) ≤ 2 * m) ∧
    (∀ {n m : ℕ}, (n : ZMod 3) = -1 →
      HasDetRep (ZMod 3) (permPoly (ZMod 3) (n + 1)) m →
      ((-60 : ZMod 3) = 0) ∧ ((-46 : ZMod 3) ≠ 0) ∧ (n - 2) * (n - 3) ≤ 2 * m) ∧
    (∀ {n m : ℕ}, (n : ZMod 5) = -1 →
      HasDetRep (ZMod 5) (permPoly (ZMod 5) (n + 1)) m →
      ((-60 : ZMod 5) = 0) ∧ ((-46 : ZMod 5) ≠ 0) ∧ (n - 2) * (n - 3) ≤ 2 * m) ∧
    (∀ (F : Type u) [Field F] {p : ℕ} [CharP F p], Nat.Prime p → p ≠ 2 →
      ∀ {N m : ℕ}, 1 ≤ N → p ∣ N - 1 → HasDetRep F (permPoly F N) m →
      (∀ A : Matrix (Fin N) (Fin N) F, A ≠ 0 →
        (formalHessian (permPoly F N) (Function.uncurry A)).rank ≤ N ^ 2 - 1) ∧
      (N - p - 2) * (N - p - 3) ≤ 2 * m) :=
  ⟨fun _ _ _ _ hp hp2 _ _ hrep => ccl_quadratic_lower_bound_odd_prime hp hp2 hrep,
   fun _ _ _ _ _ hrep => ccl_quadratic_lower_bound_charZero hrep,
   fun hn hrep => ccl_p23_degeneracy_and_recovery hn hrep,
   fun hn hrep => ccl_p3_degeneracy_and_recovery hn hrep,
   fun hn hrep => ccl_p5_degeneracy_and_recovery hn hrep,
   fun _ _ _ _ hp hp2 _ _ hN hdvd hrep => euler_cap_vs_ccl_lower_bound hp hp2 hN hdvd hrep⟩

/-! ## Pillar II: Landsberg–Ressayre (2017) Exact Equivariant Determinantal Complexity -/

/-- **Pillar II (`pillar_II_landsbergRessayre_equiv_det`):**
Packages the Landsberg–Ressayre (2017, `doi:10.1016/j.difgeo.2017.03.017`) exact equivariant
determinantal complexity theorems: Grenet's `2^m - 1` upper bound over any commutative ring,
the `Nat.choose (2 * m) m - 1` two-sided equivariant upper bound, the stabilizer
characterization of `Λ_k`, exact left-equivariant (`2^m - 1`, Theorem 2.8) and two-sided
equivariant (`Nat.choose (2 * m) m - 1`, Theorem 2.1) permanent complexity, and exact
`M + 1` equivariant complexity of nondegenerate quadrics (Proposition 2.11). -/
theorem pillar_II_landsbergRessayre_equiv_det :
    (∀ (R : Type u) [CommRing R] {m : ℕ}, 1 ≤ m → HasDetRep R (permPoly R m) (2 ^ m - 1)) ∧
    (∀ (F : Type u) [Field F] {m : ℕ}, 1 ≤ m → (Nat.factorial m : F) ≠ 0 →
      HasDetRep F (permPoly F m) (Nat.choose (2 * m) m - 1)) ∧
    (∀ (F : Type u) [Field F] {k : ℕ} (A B : Matrix (Fin (k + 1)) (Fin (k + 1)) F),
      IsUnit A.det → IsUnit B.det → B 0 0 = 1 →
      (A * canonLambda F k = canonLambda F k * B ↔
        ∃ s : StabZeroLambda F k, A = s.leftMat ∧ B = s.rightMat)) ∧
    (∀ (F : Type u) [Field F] {m : ℕ}, 3 ≤ m → (2 : F) ≠ 0 → (Nat.factorial m : F) ≠ 0 →
      HasDetRep F (permPoly F m) (2 ^ m - 1) ∧
        ∀ k : ℕ, Nonempty (LeftSignedAltEquivPermRep F m k) → 2 ^ m - 1 ≤ k + 1) ∧
    (∀ (F : Type u) [Field F] {m : ℕ}, 3 ≤ m → (2 : F) ≠ 0 → (Nat.factorial m : F) ≠ 0 →
      HasDetRep F (permPoly F m) (Nat.choose (2 * m) m - 1) ∧
        ∀ k : ℕ, Nonempty (TwoSidedSignedAltEquivPermRep F m k) →
          Nat.choose (2 * m) m - 1 ≤ k + 1) ∧
    (∀ (F : Type u) [Field F] (M : ℕ), (2 : F) ≠ 0 →
      HasDetRep F (sumSqQuadric F M) (M + 1) ∧
        ∀ k : ℕ, Nonempty (SignEquivQuadricRep F M k) → M + 1 ≤ k + 1) :=
  ⟨fun R _ _ hm => grenet_hasDetRep R hm,
   fun F _ _ hm hfac => lr_hasDetRep F hm hfac,
   fun _ _ _ A B hA hB hB00 => stabilizer_characterization A B hA hB hB00,
   fun _ _ _ hm h2 hfac => lr_thm2_8_exact hm h2 hfac,
   fun _ _ _ hm h2 hfac => lr_thm2_1_exact hm h2 hfac,
   fun _ _ M h2 => quadric_edc_exact M h2⟩

/-! ## Pillar III: Alper–Bogart–Velasco (2017) Singular-Locus Determinantal Complexity -/

/-- **Pillar III (`pillar_III_abv_singular_locus_det`):**
Packages the Alper–Bogart–Velasco (2017, `doi:10.1007/s10208-015-9300-x`) singular-locus
determinantal complexity theorems: Theorem 1.2 (regular and general pullback-codimension
forms), Corollary 1.6 for nonsingular hypersurfaces, the unconditional exact evaluation
`dc(perm_3) = 7` over every field of characteristic `≠ 2` (Corollary 1.4), the linear ceiling
`codim(Sing(perm_n)) ≤ 2n` (Remark 1.5), and the exact cubic surface evaluation
`dc(x y^2 + y t^2 + z^3) = 5` over every field with `2 ≠ 0` and `3 ≠ 0` (Theorem 1.8). -/
theorem pillar_III_abv_singular_locus_det :
    (∀ (F : Type u) [Field F] (σ : Type u) [Fintype σ]
      {f : MvPolynomial σ F} {m d : ℕ}, f.IsHomogeneous d → 3 ≤ d →
      ∀ (rep : AffineDetRep F f m), rep.constPart.rank + 1 = m →
      ∃ K : Submodule F (σ → F),
        (∀ x ∈ K, x ∈ SingLocus F f) ∧ Fintype.card σ ≤ (m - 1) + Module.finrank F K) ∧
    (∀ (F : Type u) [Field F] (σ : Type u) [Fintype σ]
      {f : MvPolynomial σ F} {m d codimSing : ℕ}, f.IsHomogeneous d → 3 ≤ d →
      4 < codimSing →
      (∀ K : Submodule F (σ → F),
        (∀ x ∈ K, x ∈ SingLocus F f) → codimSing ≤ Fintype.card σ - Module.finrank F K) →
      ∀ (rep : AffineDetRep F f m), PullbackCodimBound rep codimSing → codimSing + 1 ≤ m) ∧
    (∀ (F : Type u) [Field F] (σ : Type u) [Fintype σ]
      {f : MvPolynomial σ F} {m d : ℕ}, f.IsHomogeneous d → 3 ≤ d →
      SingLocus F f ⊆ {0} → ∀ (rep : AffineDetRep F f m),
      (rep.constPart.rank + 1 = m → Fintype.card σ + 1 ≤ m) ∧
      (4 < Fintype.card σ → PullbackCodimBound rep (Fintype.card σ) → Fintype.card σ + 1 ≤ m)) ∧
    (∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
      HasDetRep F (permPoly F 3) 7 ∧ ∀ m : ℕ, HasDetRep F (permPoly F 3) m → 7 ≤ m) ∧
    (∀ (F : Type u) [Field F] {n : ℕ}, 2 ≤ n →
      ∃ K : Submodule F (Fin n × Fin n → F),
        (∀ x ∈ K, x ∈ SingLocus F (permPoly F n)) ∧
        Fintype.card (Fin n × Fin n) - Module.finrank F K = 2 * n) ∧
    (∀ (F : Type u) [Field F], (2 : F) ≠ 0 → (3 : F) ≠ 0 →
      HasDetRep F (abvCubic F) 5 ∧ ∀ m : ℕ, HasDetRep F (abvCubic F) m → 5 ≤ m) :=
  ⟨fun _ _ _ _ _ _ _ hhom hd rep hreg => abv_thm1_2_regular hhom hd rep hreg,
   fun _ _ _ _ _ _ _ _ hhom hd hgt hlin rep hpb => abv_thm1_2_general hhom hd hgt hlin rep hpb,
   fun _ _ _ _ _ _ _ hhom hd hns rep => abv_cor1_6_nonsingular hhom hd hns rep,
   fun _ _ h2 => abv_cor1_4_perm3_exact h2,
   fun _ _ _ hn => abv_remark1_5_sing_perm_codim_le_two_mul hn,
   fun _ _ h2 h3 => abv_thm1_8_cubic_surface h2 h3⟩

/-! ## Pillar IV: Valiant Permanent, IPS, Algebraic Natural Proofs, Multilinear LB, and GCT -/

/-- **Pillar IV (`pillar_IV_valiant_vp_vnp_gct_algebraic_barriers`):**
Bridges the determinantal complexity suite to the repository's algebraic complexity backbone:
Valiant's permanent encoding of 3-CNF `#SAT`/`UNSAT`, Grochow–Pitassi IPS-to-`VP ≠ VNP`
implications and the conditional chasm suite, the algebraic natural-proofs / hitting-set
dichotomy and anti-large escape, Raz's superpolynomial multilinear formula lower bounds for
both permanent and determinant, and the GIMOWW / Mulmuley NNL geometric complexity theory
obstructions. -/
theorem pillar_IV_valiant_vp_vnp_gct_algebraic_barriers :
    (∀ {n : Nat} (Φ : PNP.ValiantPermanentSelfReduce.ThreeCNF n),
      PNP.ValiantPermanentSelfReduce.permMat
        (PNP.ValiantPermanentAssembly.valiantDim n Φ.length)
        (PNP.ValiantPermanentAssembly.valiantMatrix Φ) =
      4 ^ (3 * Φ.length) * (PNP.ValiantPermanentSelfReduce.satCount3 Φ : ℤ)) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      ¬PNP.FiniteSearch.Satisfiable f ↔
        PNP.ValiantPermanentSelfReduce.permMat
          (PNP.ValiantPermanentAssembly.valiantDim
            (PNP.ValiantPermanentSelfReduce.formula3CNFVars f)
            (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f).length)
          (PNP.ValiantPermanentAssembly.valiantMatrix
            (PNP.ValiantPermanentSelfReduce.formulaTo3CNF f)) = 0) ∧
    (∀ (R : Type) [CommRing R] (F : PNP.IdealProofSystem.ExplicitUnsatCNFFamily),
      PNP.IdealProofSystem.RequiresSuperpolyIPS R F →
      PNP.IdealProofSystem.VNPNotInAlgPolySize R ∧ PNP.IdealProofSystem.VPNeVNP R) ∧
    (∀ (R : Type) [CommRing R] (F : PNP.IdealProofSystem.ExplicitUnsatCNFFamily),
      PNP.IdealProofSystem.RequiresSuperpolyPolyDegIPS R F →
      PNP.IdealProofSystem.VPNeVNP R) ∧
    (∀ {F : Type} [CommSemiring F] {n d : Nat}
      (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
      (Ds : List (MvPolynomial (PNP.AlgebraicNaturalProofsCore.MonomialBound n d) F)),
      Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C { D | D ∈ Ds }) ∨
        ∃ H : PNP.AlgebraicNaturalProofs.SuccinctHittingSet F n d C { D | D ∈ Ds },
          H.points.length ≤ Ds.length) ∧
    (∀ (F : Type) [Field F] (c k : Nat),
      ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
        ∀ Φ : PNP.MultilinearFormulaAndLogProdCore.MultilinearFormula F (n * n),
          Φ.toMvPoly = PNP.MultilinearFormulaAndLogProdCore.permPoly F n →
          c * (n + 2) ^ k < Φ.size) ∧
    (∀ (F : Type) [Field F] (c k : Nat),
      ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
        ∀ Φ : PNP.MultilinearFormulaAndLogProdCore.MultilinearFormula F (n * n),
          Φ.toMvPoly = PNP.MultilinearFormulaAndLogProdCore.detPoly F n →
          c * (n + 2) ^ k < Φ.size) ∧
    (∀ (R : Type) [CommRing R],
      (∀ dec : (n : Nat) → PNP.GIMOWWMulmuleyNNLAndNullConeBarrier.Hypergraph3 n → Bool,
        PNP.GIMOWWMulmuleyNNLAndNullConeBarrier.DecidesST3NullCone dec →
        ∀ (n : Nat) (H : PNP.GIMOWWMulmuleyNNLAndNullConeBarrier.Hypergraph3 n),
          dec n H = true ↔ PNP.GIMOWWMulmuleyNNLAndNullConeBarrier.HasPerfect3DM H) ∧
      (PNP.IdealProofSystem.InVNP R
          (PNP.GIMOWWMulmuleyNNLAndNullConeBarrier.gimowwPfaffianKFamily R) ∧
        (¬PNP.IdealProofSystem.InVP R
            (PNP.IdealProofSystem.permanentFamily R) →
          ¬PNP.GIMOWWMulmuleyNNLAndNullConeBarrier.HasSuccinctSLInvariantGenerators R))) ∧
    (∀ c k : Nat, ∃ N : Nat, ∀ n ≥ N,
      c * (3 * n + 1) ^ k <
        PNP.DerksenMakamMatrixSemiInvariantsCore.cubicNullConeLowerBound n ∧
      c * (3 * n + 1) ^ k <
        PNP.DerksenMakamMatrixSemiInvariantsCore.tensor3NullConeLowerBound n ∧
      (∀ {V R : Type*} [Zero R] (I : Set (V → R)) (degOf : (V → R) → Nat),
        (∃ v : V, ¬PNP.GIMOWWMulmuleyNNLAndNullConeBarrier.InAbstractNullCone I v ∧
          ∀ f ∈ I, degOf f <
            PNP.DerksenMakamMatrixSemiInvariantsCore.cubicNullConeLowerBound n → f v = 0) →
        ¬PNP.GIMOWWMulmuleyNNLAndNullConeBarrier.HasBoundedDegreeHSOP I degOf
          (c * (3 * n + 1) ^ k))) :=
  ⟨fun Φ => PNP.ValiantPermanentAssembly.valiant_threeCNF_perm_eq Φ,
   fun f => PNP.ValiantPermanentAssembly.valiant_formula_unsat_iff f,
   fun R _ F hlb => PNP.IdealProofSystem.grochow_pitassi_ips_lb_implies_vp_ne_vnp R F hlb,
   fun R _ F hlb => PNP.IdealProofSystem.grochow_pitassi_polyDeg_ips_lb_implies_vp_ne_vnp R F hlb,
   fun C Ds => PNP.AlgebraicNaturalProofs.alg_natural_proof_or_finite_hitting_set_dichotomy C Ds,
   fun F _ c k => PNP.RazPermanentDeterminantMultilinearLB.raz_perm_multilinear_formula_superpoly_lb
     F c k,
   fun F _ c k => PNP.RazPermanentDeterminantMultilinearLB.raz_det_multilinear_formula_superpoly_lb
     F c k,
   fun R _ => PNP.GIMOWWMulmuleyNNLAndNullConeBarrier.gimoww_both_counterexamples_guardrail R,
   fun c k => PNP.GIMOWWMulmuleyNNLAndNullConeBarrier.mulmuley_nnl_no_poly_degree_hsop_for_tensors
     c k⟩

/-! ## Pillar V: Peano-Free Complexity Barriers and Unconditional Atlas -/

/-- **Pillar V (`pillar_V_peano_free_complexity_barriers`):**
Packages the Peano-consistency-free Boolean and proof-complexity barrier witnesses:
algebrization (`AlgebrizationBarrier`), Razborov–Rudich natural proofs plus syntactic PA
switching equivalences (`NaturalProofsBarrier`), the `V⁰ / VTC⁰ / VNC¹` bounded-arithmetic
witnessing contrast (`PichVTC0AndVNC1Unprovability`), the conditional algebraic chasm suite
(`AlgebraicChasmAndVPBarrierAtlas`), and the seven-way `¬InP satWord` equivalence
(`GrandBarrierSynthesis`). -/
theorem pillar_V_peano_free_complexity_barriers :
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (Peano ⊢
      PNP.NaturalProofsBarrier.switchedGuardASTSentence 🡘 Peano.consistent.val) ∧
    (Peano ⊢
      PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence 🡘 Peano.consistent.val) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.SelfReduciblePSPACE.bstarQBF)
        (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF)) ∧
    ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    ((∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ))) :=
  ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   PNP.NaturalProofsBarrier.pa_switchedGuardAST_iff_consistent,
   PNP.NaturalProofsBarrier.pa_switchedNonCollapse_iff_consistent,
   PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.1,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.1⟩⟩

/-- **Unconditional Peano-Free Beyond-Mignon–Ressayre Atlas
(`beyond_mignon_ressayre_unconditional_atlas`):**
Combines all five Peano-consistency-free pillars (Cai–Chen–Li 2010, Landsberg–Ressayre 2017,
Alper–Bogart–Velasco 2017, Valiant/VP-vs-VNP/GCT algebraic barriers, and Peano-free complexity
barriers, plus the conditional algebraic chasm suite) with zero consistency assumptions beyond
Lean's core logic. -/
theorem beyond_mignon_ressayre_unconditional_atlas :
    (∀ (F : Type u) [Field F] {p : ℕ} [CharP F p], Nat.Prime p → p ≠ 2 →
      ∀ {N m : ℕ}, HasDetRep F (permPoly F N) m → (N - p - 2) * (N - p - 3) ≤ 2 * m) ∧
    (∀ (F : Type u) [Field F] {m : ℕ}, 3 ≤ m → (2 : F) ≠ 0 → (Nat.factorial m : F) ≠ 0 →
      HasDetRep F (permPoly F m) (2 ^ m - 1) ∧
        ∀ k : ℕ, Nonempty (LeftSignedAltEquivPermRep F m k) → 2 ^ m - 1 ≤ k + 1) ∧
    (∀ (F : Type u) [Field F] {m : ℕ}, 3 ≤ m → (2 : F) ≠ 0 → (Nat.factorial m : F) ≠ 0 →
      HasDetRep F (permPoly F m) (Nat.choose (2 * m) m - 1) ∧
        ∀ k : ℕ, Nonempty (TwoSidedSignedAltEquivPermRep F m k) →
          Nat.choose (2 * m) m - 1 ≤ k + 1) ∧
    (∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
      HasDetRep F (permPoly F 3) 7 ∧ ∀ m : ℕ, HasDetRep F (permPoly F 3) m → 7 ≤ m) ∧
    (∀ (F : Type u) [Field F], (2 : F) ≠ 0 → (3 : F) ≠ 0 →
      HasDetRep F (abvCubic F) 5 ∧ ∀ m : ℕ, HasDetRep F (abvCubic F) m → 5 ≤ m) ∧
    (∀ (F : PNP.IdealProofSystem.ExplicitUnsatCNFFamily),
      PNP.IdealProofSystem.RequiresSuperpolyIPS ℚ F →
      PNP.IdealProofSystem.VNPNotInAlgPolySize ℚ ∧ PNP.IdealProofSystem.VPNeVNP ℚ) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨pillar_I_caiChenLi_charNe2_det_lb.1,
   pillar_II_landsbergRessayre_equiv_det.2.2.2.1,
   pillar_II_landsbergRessayre_equiv_det.2.2.2.2.1,
   pillar_III_abv_singular_locus_det.2.2.2.1,
   pillar_III_abv_singular_locus_det.2.2.2.2.2,
   PNP.AlgebraicChasmAndVPBarrierAtlas.vp_ne_vnp_conditional_chasm_suite.1,
   ⟨pillar_V_peano_free_complexity_barriers.2.2.2.1.1,
    pillar_V_peano_free_complexity_barriers.2.2.2.2.1⟩⟩

/-! ## Strictly Isolated Peano-Consistent Grand Barrier Capstone -/

/-- **Strictly Isolated Grand Barrier Capstone (`beyond_mignon_ressayre_grand_barrier_capstone`):**
The sole theorem in this five-module determinantal-complexity suite carrying the explicit
consistency hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
Pairs the unconditional beyond-Mignon–Ressayre determinantal-complexity atlas with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization vs.
non-extensionality, natural proofs vs. anti-large usefulness, time-space tradeoffs, and
Williams/meta-complexity thresholds). -/
theorem beyond_mignon_ressayre_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (F : Type u) [Field F] {p : ℕ} [CharP F p], Nat.Prime p → p ≠ 2 →
      ∀ {N m : ℕ}, HasDetRep F (permPoly F N) m → (N - p - 2) * (N - p - 3) ≤ 2 * m) ∧
    (∀ (F : Type u) [Field F] {m : ℕ}, 3 ≤ m → (2 : F) ≠ 0 → (Nat.factorial m : F) ≠ 0 →
      HasDetRep F (permPoly F m) (Nat.choose (2 * m) m - 1) ∧
        ∀ k : ℕ, Nonempty (TwoSidedSignedAltEquivPermRep F m k) →
          Nat.choose (2 * m) m - 1 ≤ k + 1) ∧
    (∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
      HasDetRep F (permPoly F 3) 7 ∧ ∀ m : ℕ, HasDetRep F (permPoly F 3) m → 7 ≤ m) ∧
    (∀ (F : Type u) [Field F], (2 : F) ≠ 0 → (3 : F) ≠ 0 →
      HasDetRep F (abvCubic F) 5 ∧ ∀ m : ℕ, HasDetRep F (abvCubic F) m → 5 ≤ m) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : List Bool,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨beyond_mignon_ressayre_unconditional_atlas.1,
   beyond_mignon_ressayre_unconditional_atlas.2.2.1,
   beyond_mignon_ressayre_unconditional_atlas.2.2.2.1,
   beyond_mignon_ressayre_unconditional_atlas.2.2.2.2.1,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1⟩

end PNP.BeyondMignonRessayreDetCompAtlas
