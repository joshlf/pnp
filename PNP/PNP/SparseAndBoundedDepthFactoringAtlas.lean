/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSVNewtonPolytopeFactorSparsityCore
import PNP.BSVDeterministicSparseFactoring
import PNP.DSYBoundedDepthRootClosureAndKT90
import PNP.KaltofenVPFactorClosureTheorem
import PNP.MultivariateHenselFactorLifting
import PNP.MonicShiftAndMultiplicityElimCore
import PNP.AlgebraicFactorClosureAtlas
import PNP.KS01DeterministicSparsePITTheorem
import PNP.KS07DeterministicDepth3PITTheorem
import PNP.SV15ReadOncePITTheorem
import PNP.KabanetsImpagliazzoPITLowerBound
import PNP.AlgebraicNaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Sparse, Bounded-Depth, and Black-Box Algebraic Factoring Atlas

This capstone atlas unites our three new sparse, bounded-depth, and black-box algebraic
factoring modules with ten existing algebraic-complexity, `PIT`, and barrier modules across
the repository (`0` direct `Mathlib` imports here):

1. **Sparse Factoring via Newton Polytopes & `KS01` (`BSV '20`):**
   - Ostrowski's Minkowski-sum identity (`NP(f * g) = NP(f) + NP(g)`), `ℓ_∞` Approximate
     Carathéodory on lattice vertices, the `s^{O(d^2 log n)}` sparse-factor bound, and the
     concrete 21-variable degree-34 sparsity blowup counterexample `(x_0^64 - 1)`
     (`PNP.BSVNewtonPolytopeFactorSparsityCore`).
   - Deterministic `SigmaPiCircuit` enumeration and `KS01` black-box certification in
     characteristic zero (`bsv_charZero_sparse_factoring`) and finite fields via univariate
     factoring oracles and Klivans–Spielman geometric monomial isolation
     (`bsv_finiteField_sparse_factoring_of_oracle`, `PNP.BSVDeterministicSparseFactoring`).

2. **Bounded-Depth Root Closure (`DSY '09`) & Black-Box Factoring / GCD (`KT '90`):**
   - Dvir–Shpilka–Yehudayoff (*SICOMP '09*, `doi:10.1137/080735850`) characteristic-guarded
     depth-`(d + 3)` root closure (`dsy_bounded_depth_root_closure`,
     `dsy_bounded_depth_root_closure_of_le`), plus the explicit `ZMod 2` Frobenius
     inseparability counterexample (`dsy_char2_frobenius_counterexample`).
   - Kaltofen–Trager (*JSC '90*, `doi:10.1016/S0747-7171(08)80015-6`) `(D + 1)^2`-query 2D
     Lagrange black-box plane recovery, bivariate Hensel factor/GCD evaluation
     (`kt90_blackbox_factor_eval_correct`, `kt90_blackbox_gcd_correct`), and Schwartz–Zippel
     good-direction density (`kt90_good_direction_count_le`).

3. **Novelty Relative to Prior White-Box Formalizations & `formal-papers`:**
   - Distinct from white-box characteristic-zero `VP` closure (`KaltofenVPFactorClosureTheorem`)
     and distinct from DeepMind's https://github.com/google-deepmind/formal-papers
     (`FactorClosure`, `PosCharFactor`, `BorderFactorClosure` existential `VP` closure
     formalizations), this atlas provides explicit deterministic sparse (`SigmaPiCircuit` + `KS01`)
     factoring (`BSV '20`, `doi:10.1145/3365667` / `doi:10.1109/FOCS.2018.00053`), bounded-depth
     Catalan-tree root closure (`DSY '09`) with a mechanized `ZMod 2` counterexample, and a
     black-box oracle multivariate factor/GCD evaluator (`KT '90`), connected to `KS07`, `SV15`,
     Kabanets–Impagliazzo, Algebraic Natural Proofs, and the repository's barrier synthesis.
   - `FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano` is isolated strictly to the
     single final capstone theorem (`sparse_bounded_depth_and_blackbox_factoring_grand_atlas`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SparseAndBoundedDepthFactoringAtlas

open scoped BigOperators Polynomial Pointwise
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.KS01IsolatingWeightCore
open PNP.KS01SparseHittingSetCore
open PNP.KS01DeterministicSparsePITTheorem
open PNP.KaltofenVPFactorClosureTheorem
open PNP.ClockedAlternationCore
open PNP.WilliamsBinaryInstantiation
open PNP.AlgebraicNaturalProofsCore
open PNP.AlgebraicNaturalProofs
open PNP.BSVNewtonPolytopeFactorSparsityCore
open PNP.BSVDeterministicSparseFactoring
open PNP.DSYBoundedDepthRootClosureAndKT90

/-! ## Section 1: `BSV '20` Newton-Polytope Sparsity & Deterministic `KS01` Factoring -/

section BSVPillar

/-- **Pillar 1A (`BSV '20` Newton Polytopes, Carathéodory, Sparsity Bound, & Counterexample):**
Unites Ostrowski's Minkowski-sum identity, `ℓ_∞` Approximate Carathéodory on lattice vertices,
the `s^{O(d^2 log n)}` factor-sparsity theorem, and the `decide`-verified `(x_0^64 - 1)`
sparsity counterexample (`2`-sparse product, `64`-sparse cyclotomic factor). -/
theorem bsv20_newton_polytope_and_sparsity_pillar :
    (∀ {n : Nat} (f g : MvPolynomial (Fin n) Real),
      newtonPolytope (f * g) = newtonPolytope f + newtonPolytope g) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n d : Nat}
      {f g : MvPolynomial (Fin n) F},
      f ≠ 0 → (∀ i : Fin n, f.degreeOf i ≤ d) → g ∣ f →
      (∀ i : Fin n, g.degreeOf i ≤ d) ∧
      g.support.card ≤ bsvFactorSparsityBound n d f.support.card) ∧
    (poly65Sparsity x64MinusOne65 = 2 ∧
      poly65Sparsity cyclotomicQuot65 = 64 ∧
      mulXSubOne65 cyclotomicQuot65 = x64MinusOne65) ∧
    (let x : MvPolynomial (Fin 1) Rat := MvPolynomial.X 0
     let f : MvPolynomial (Fin 1) Rat := x ^ 64 - 1
     let g : MvPolynomial (Fin 1) Rat := ∑ i ∈ Finset.range 64, x ^ i
     f = (x - 1) * g ∧ g ∣ f ∧ f.support.card = 2 ∧ g.support.card = 64) := by
  exact ⟨fun f g => ostrowski_newtonPolytope_mul f g,
    fun F _ _ n d f g hf hdeg hdvd => bsv_factor_sparsity_bound hf hdeg hdvd,
    x64_minus_one_sparsity_counterexample_decide,
    x64_minus_one_mvPoly_counterexample⟩

/-- **Pillar 1B (`BSV '20` Deterministic Sparse Factoring + `KS01` PIT Bridge):**
Combines characteristic-zero `BSV '20` + Kaltofen/Hensel sparse factoring, finite-field
parameterized `BSV '20` via `UnivariateFactorOracle`, geometric monomial isolation, `KS01`
factor certification equivalence, and the underlying `KS01` black-box sparse `PIT` theorems. -/
theorem bsv20_deterministic_sparse_factoring_and_ks01_pillar :
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] {n d s : Nat}
      (C_f : AlgCircuit F n) {f g : MvPolynomial (Fin n) F},
      C_f.toMvPoly = f → f ≠ 0 → IsSparse f s →
      (∀ i : Fin n, f.degreeOf i ≤ d) → g ∣ f →
      ∃ (C_g_sp C_h_sp : SigmaPiCircuit F n) (C_g_alg : AlgCircuit F n)
        (m_h : Fin n →₀ Nat),
        C_g_sp.toMvPoly = g ∧
        C_g_sp.sparsity ≤ bsvFactorSparsityBound n d s ∧
        C_h_sp.sparsity ≤ bsvFactorSparsityBound n d s ∧
        (∀ m ∈ g.support, m + m_h ∈ bsvCandidateLattice n d f) ∧
        ks01BlackBoxPITCharZero F n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2)
          (fun a => MvPolynomial.eval a f - C_g_sp.eval a * C_h_sp.eval a) = true ∧
        C_g_alg.toMvPoly = g ∧
        C_g_alg.formalDegree ≤ g.totalDegree ∧
        C_g_alg.size ≤ kaltofenFactorSizeBound n C_f.formalDegree C_f.size g.totalDegree) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (oracle : UnivariateFactorOracle F) {n d s : Nat} {f g : MvPolynomial (Fin n) F},
      f ≠ 0 → IsSparse f s → (∀ i : Fin n, f.degreeOf i ≤ d) → g ∣ f →
      ks01GeomUniDegBound n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2) <
        Fintype.card F →
      ∃ (C_g C_h : SigmaPiCircuit F n) (m_h : Fin n →₀ Nat),
        C_g.toMvPoly = g ∧
        C_g.sparsity ≤ bsvFactorSparsityBound n d s ∧
        C_h.sparsity ≤ bsvFactorSparsityBound n d s ∧
        (∀ m ∈ g.support, m + m_h ∈ bsvCandidateLattice n d f) ∧
        ks01BlackBoxPIT n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2)
          (Finset.univ : Finset F).toList
          (fun a => MvPolynomial.eval a f - C_g.eval a * C_h.eval a) = true ∧
        ∀ w : Fin n → Nat, substWeights w f ≠ 0 →
          Associated (oracle.factor (substWeights w f)).prod (substWeights w f) ∧
          substWeights w g ∣ substWeights w f) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [DecidableEq R]
      {n d s : Nat} {pts : List R} {P : MvPolynomial (Fin n) R},
      IsSparse P s → IsTotalDegLe P d → pts.Nodup →
      ks01GeomUniDegBound n d s < pts.length →
      (ks01BlackBoxPIT n d s pts (fun a => MvPolynomial.eval a P) = true ↔ P = 0)) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [DecidableEq R]
      {n d s : Nat} {pts : List R} (C : AlgCircuit R n),
      IsSparse C.toMvPoly s → IsTotalDegLe C.toMvPoly d → pts.Nodup →
      ks01GeomUniDegBound n d s < pts.length →
      (ks01BlackBoxPIT n d s pts C.eval = true ↔ C.IsZeroPoly)) := by
  refine ⟨fun F _ _ _ n d s C_f f g hCf hf hsp hdeg hdvd =>
      bsv_charZero_sparse_factoring C_f hCf hf hsp hdeg hdvd,
    ?_,
    fun R _ _ _ n d s pts P hsp hdeg hnod hlen =>
      ks01_blackbox_sparse_pit_iff hsp hdeg hnod hlen,
    fun R _ _ _ n d s pts C hsp hdeg hnod hlen =>
      ks01_blackbox_algCircuit_sparse_pit_iff C hsp hdeg hnod hlen⟩
  intro F _ _ _ oracle n d s f g hf hsp hdeg hdvd hcard
  exact bsv_finiteField_sparse_factoring_of_oracle oracle hf hsp hdeg hdvd hcard

end BSVPillar

/-! ## Section 2: `DSY '09` Bounded-Depth Root Closure & `KT '90` Black-Box Factoring/GCD -/

section DSYAndKT90Pillar

/-- **Pillar 2A (`DSY '09` Bounded-Depth Root Closure, `char = 2` Barrier, & Depth-3/ROF PIT):**
Combines characteristic-guarded depth-`(d + 3)` root closure (`char = 0 ∨ r < char`, and the
`r ≤ m` / `char > m` corollary), the `ZMod 2` Frobenius counterexample `y^2 - (1 + x)`,
positive-characteristic `pderiv (Q^p) = 0`, Kayal–Saxena depth-3 `PIT`, and Shpilka–Volkovich
read-once formula `PIT`. -/
theorem dsy09_bounded_depth_factoring_and_char2_pillar :
    (∀ (F : Type) [Field F] [DecidableEq F] {n m r : Nat},
      (ringChar F = 0 ∨ m < ringChar F) → r ≤ m →
      ∀ (P : BoundedDepthCircuit F (n + 1)), P.toMvPoly ≠ 0 →
      (MvPolynomial.finSuccEquiv F n P.toMvPoly).natDegree ≤ r →
      ∀ {f : MvPolynomial (Fin n) F}, f.totalDegree ≤ m →
      (MvPolynomial.finSuccEquiv F n P.toMvPoly).eval f = 0 →
      ∀ (S : Finset F), r + 1 ≤ S.card → 2 * m * P.formalDegree + 1 ≤ S.card →
      P.formalDegree + r * m < S.card →
      ∃ C_f : BoundedDepthCircuit F n,
        C_f.toMvPoly = f ∧
        C_f.depth ≤ P.depth + 3 ∧
        C_f.size ≤ dsySizeBound P.size P.formalDegree m r) ∧
    (let x : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0
     let P : Polynomial (MvPolynomial (Fin 1) (ZMod 2)) :=
       Polynomial.X ^ 2 - Polynomial.C (1 + x)
     Polynomial.derivative P = 0 ∧
     (¬ ∃ f : MvPolynomial (Fin 1) (ZMod 2), P.eval f = 0)) ∧
    (∀ (F : Type) [CommRing F] {p : Nat} [CharP F p] {σ : Type}
      (i : σ) (Q : MvPolynomial σ F), (MvPolynomial.pderiv i) (Q ^ p) = 0) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n k d : Nat}
      (C : PNP.KS07Depth3.Depth3Circuit F n k) (S : Finset F)
      (cert : PNP.KS07Depth3.RankCert F n k),
      C.DegreeLE d → d < S.card →
      (PNP.KS07Depth3.Depth3Circuit.ks07IsZero C S cert = true ↔ C.evalPoly = 0)) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n k : Nat}, 1 ≤ k →
      ∀ (α : Fin n ↪ F) (S : Finset F), n * n < S.card →
      (PNP.SV15GeneratorAndJustificationCore.svHittingSet (3 * k - 2) α S).card ≤
        S.card ^ (2 * (3 * k - 2)) ∧
      ∀ Φ : Fin k → PNP.SV15ReadOnceFormulaCore.ROF F (Fin n),
        (∑ m : Fin k, (Φ m).toMvPoly) = 0 ↔
          ∀ x ∈ PNP.SV15GeneratorAndJustificationCore.svHittingSet (3 * k - 2) α S,
            (∑ m : Fin k, (Φ m).eval x) = 0) := by
  refine ⟨fun F _ _ n m r hchar hrm P hP hPy f hf hroot S hSy hSt hSa =>
      dsy_bounded_depth_root_closure_of_le hchar hrm P hP hPy hf hroot S hSy hSt hSa,
    ?_,
    fun F _ p _ σ i Q => PNP.AlgebraicFactorClosureAtlas.pderiv_pow_char_eq_zero i Q,
    fun F _ _ n k d C S cert hd hS =>
      PNP.KS07Depth3.Depth3Circuit.ks07_pit_sound_and_complete C S cert d hd hS,
    fun F _ _ n k hk α S hS =>
      PNP.SV15ReadOncePITTheorem.sv15_sum_of_k_rofs_blackbox_pit hk α S hS⟩
  have hce := dsy_char2_frobenius_counterexample
  exact ⟨hce.1, hce.2.1⟩

/-- **Pillar 2B (`KT '90` Black-Box Factoring / GCD & White-Box Kaltofen / Hensel Bridge):**
Unites `(D + 1)^2`-query black-box plane recovery, `KT '90` bivariate-Hensel black-box factor
evaluation (`kt90_blackbox_factor_eval_correct`), black-box multivariate GCD evaluation
(`kt90_blackbox_gcd_correct`), and Schwartz–Zippel good-direction density with white-box
Kaltofen factoring, multivariate Hensel lifting, and affine monic shifts. -/
theorem kt90_blackbox_factoring_and_gcd_pillar :
    (∀ (F : Type) [Field F] {n D : Nat} {f g h : MvPolynomial (Fin n) F},
      f = g * h → f ≠ 0 → f.totalDegree ≤ D →
      ∀ (a b : Fin n → F) (tPts sPts : Fin (D + 1) → F),
      Function.Injective tPts → Function.Injective sPts →
      ∀ {g₀ h₀ u₀ v₀ : Polynomial F},
      g₀ = lineRestrict a b g → h₀ = lineRestrict a b h →
      g₀.Monic → u₀ * g₀ + v₀ * h₀ = 1 → g.totalDegree = g₀.natDegree →
      ∀ x : Fin n → F,
        kt90EvalFactor (fun pt => MvPolynomial.eval pt f) a b tPts sPts g₀ h₀ v₀ x =
          MvPolynomial.eval x g) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n D : Nat} {f g d q : MvPolynomial (Fin n) F},
      f = d * q → f ≠ 0 → f.totalDegree ≤ D → g.totalDegree ≤ D →
      ∀ (a b : Fin n → F) (tPts sPts : Fin (D + 1) → F),
      Function.Injective tPts → Function.Injective sPts →
      (lineRestrict a b d).Monic →
      d.totalDegree = (lineRestrict a b d).natDegree →
      Associated (EuclideanDomain.gcd (lineRestrict a b f) (lineRestrict a b g))
        (lineRestrict a b d) →
      IsCoprime (lineRestrict a b d) (lineRestrict a b q) →
      ∀ x : Fin n → F,
        kt90EvalGCD (fun pt => MvPolynomial.eval pt f) (fun pt => MvPolynomial.eval pt g)
          a b tPts sPts x = MvPolynomial.eval x d) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat}
      (a : Fin n → F) {P : MvPolynomial (Fin n) F}, P ≠ 0 → ∀ (S : Finset F),
      ((gridPoints n S).filter fun b => (lineRestrict a b P).natDegree < P.totalDegree).card ≤
        P.totalDegree * S.card ^ (n - 1)) ∧
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] {ℓ : Nat}
      (C_red : AlgCircuit F (ℓ + 1)) {f_t g_t h_t : MvPolynomial (Fin (ℓ + 1)) F},
      C_red.toMvPoly = f_t → f_t = g_t * h_t →
      (MvPolynomial.finSuccEquiv F ℓ g_t).Monic →
      (MvPolynomial.finSuccEquiv F ℓ h_t).Monic →
      IsCoprime
        ((MvPolynomial.finSuccEquiv F ℓ g_t).map (MvPolynomial.eval 0 : _ →+* F))
        ((MvPolynomial.finSuccEquiv F ℓ h_t).map (MvPolynomial.eval 0 : _ →+* F)) →
      let d_g := (MvPolynomial.finSuccEquiv F ℓ g_t).natDegree
      let d_h := (MvPolynomial.finSuccEquiv F ℓ h_t).natDegree
      ∃ C_gt : AlgCircuit F (ℓ + 1),
        C_gt.toMvPoly = g_t ∧
        C_gt.formalDegree ≤ g_t.totalDegree ∧
        C_gt.numGates ≤
          PNP.MultivariateHenselFactorLifting.henselFactorGateBound
            ℓ g_t.totalDegree d_g d_h C_red.numGates) ∧
    (∀ (R : Type) [CommRing R] {ℓ : Nat} (a : Fin ℓ → R) (C : AlgCircuit R (ℓ + 1)),
      (PNP.MonicShiftAndMultiplicityElimCore.monicShiftCircuit a C).toMvPoly =
        PNP.MonicShiftAndMultiplicityElimCore.monicShiftHom a C.toMvPoly ∧
      (PNP.MonicShiftAndMultiplicityElimCore.monicShiftCircuit a C).numGates =
        C.numGates + 4 * ℓ + 4 ∧
      (PNP.MonicShiftAndMultiplicityElimCore.monicShiftCircuit a C).formalDegree ≤
        C.formalDegree) := by
  refine ⟨fun F _ n D f g h hfm hf hfd a b tPts sPts hti hsi g₀ h₀ u₀ v₀ hg hh hm hb hd x =>
      kt90_blackbox_factor_eval_correct hfm hf hfd a b tPts sPts hti hsi hg hh hm hb hd x,
    fun F _ _ n D f g d q hfm hf hfd hgd a b tPts sPts hti hsi hm hd ha hc x =>
      kt90_blackbox_gcd_correct hfm hf hfd hgd a b tPts sPts hti hsi hm hd ha hc x,
    fun F _ _ n a P hP S => kt90_good_direction_count_le a hP S,
    fun F _ _ _ ℓ C_red f_t g_t h_t hCr hft hgm hhm hcop =>
      PNP.MultivariateHenselFactorLifting.hensel_monic_factor_circuit
        C_red hCr hft hgm hhm hcop,
    fun R _ ℓ a C => PNP.MonicShiftAndMultiplicityElimCore.monicShiftCircuit_spec a C⟩

end DSYAndKT90Pillar

/-! ## Section 3: Hardness–Randomness, `VP` Closure, & Five-Barriers Synthesis -/

section HardnessRandomnessSynthesis

/-- **Factoring, `PIT`, Hardness–Randomness, & Five-Barriers Synthesis
(`factoring_pit_hardness_randomness_synthesis`):**
Connects Kaltofen's characteristic-zero `InVP` closure atlas (`AlgebraicFactorClosureAtlas`),
Kabanets–Impagliazzo's `PIT ∈ P → (NEXP ⊄ P/poly ∨ Perm ∉ VP)` dichotomy
(`KabanetsImpagliazzoPITLowerBound`), and the Boolean × Algebraic five-barriers synthesis
(`AlgebraicNaturalProofsBarrier`). Note: zero `Peano` consistency assumptions appear here. -/
theorem factoring_pit_hardness_randomness_synthesis :
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F],
      ∀ {P Q : PolyFamily F},
      InVP F P →
      (hvars : ∀ n : Nat, Q.numVars n = P.numVars n) →
      (∀ n : Nat, familyPoly P n ≠ 0 →
        MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly Q n) ∣ familyPoly P n) →
      (∀ n : Nat, familyPoly P n = 0 → familyPoly Q n = 0) →
      InVP F Q) ∧
    (InBM_P PNP.SchwartzZippelPIT.circuitPITLang →
      ((∃ L : List Bool → Bool, InBM_NEXP L ∧
          ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
        ¬ InBitBoundedVP (permanentFamily Int)) ∧
      ((∃ L : List Bool → Bool, InBM_NEXP L ∧
          ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
        ¬ InUnitConstVP (permanentFamily Int))) ∧
    (∀ (F : Type) [Field F],
      (∀ (k : Nat) (C : SetMultilinearCirc F k),
        C.toMvPoly = diagProdPoly k F → 2 ^ k ≤ C.size) ∧
      (∀ (k : Nat) (C : Depth3SPS F (2 * (8 * k))),
        C.HasProdDegreeBound (2 * k) →
        C.toMvPoly = blockInnerProdPoly k F → 2 ^ k ≤ C.size)) ∧
    (∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
      SuccinctHittingSet F n d (AlgCircuitClass F n S_vp d)
        (AlgCircuitClass F (monomialDim n d) S_D d_D) →
      IsEmpty (AlgNaturalProof F n d (AlgCircuitClass F n S_vp d)
        (AlgCircuitClass F (monomialDim n d) S_D d_D))) := by
  have hfive := five_barriers_p_vs_np_and_vp_synthesis
  refine ⟨fun F _ _ _ P Q hP hvars hdvd hzero =>
      (PNP.AlgebraicFactorClosureAtlas.kaltofen_vp_factor_closure_atlas F).2.2.1
        hP hvars hdvd hzero,
    fun hpit => PNP.KabanetsImpagliazzoPITLowerBound.kabanets_impagliazzo_pit_in_p_dichotomy hpit,
    hfive.2.2.1,
    hfive.2.2.2.2.1⟩

end HardnessRandomnessSynthesis

/-! ## Section 4: Grand Unified Capstone (With Isolated `Peano` Consistency) -/

section GrandCapstone

/-- **Grand Unified Capstone (`sparse_bounded_depth_and_blackbox_factoring_grand_atlas`):**
Synthesizes the entire sparse, bounded-depth, and black-box algebraic factoring hierarchy
(`BSV '20` + `KS01`, `DSY '09` + `char = 2` Frobenius obstruction, `KT '90` + Kaltofen/Hensel,
Kabanets–Impagliazzo, and Five-Barriers algebraic lower bounds) alongside the repository's
constructive `[propext, Quot.sound]` separations and four-barrier escape-route synthesis.
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly here. -/
theorem sparse_bounded_depth_and_blackbox_factoring_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- 1. `BSV '20` Newton-polytope sparsity & `(x_0^64 - 1)` counterexample:
    ((∀ {n : Nat} (f g : MvPolynomial (Fin n) Real),
        newtonPolytope (f * g) = newtonPolytope f + newtonPolytope g) ∧
      poly65Sparsity x64MinusOne65 = 2 ∧
      poly65Sparsity cyclotomicQuot65 = 64 ∧
      mulXSubOne65 cyclotomicQuot65 = x64MinusOne65) ∧
    -- 2. `BSV '20` deterministic `SigmaPiCircuit` + `KS01` factoring (char `0` & finite fields):
    ((∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] {n d s : Nat}
        (C_f : AlgCircuit F n) {f g : MvPolynomial (Fin n) F},
        C_f.toMvPoly = f → f ≠ 0 → IsSparse f s →
        (∀ i : Fin n, f.degreeOf i ≤ d) → g ∣ f →
        ∃ (C_g_sp C_h_sp : SigmaPiCircuit F n) (C_g_alg : AlgCircuit F n)
          (m_h : Fin n →₀ Nat),
          C_g_sp.toMvPoly = g ∧
          C_g_sp.sparsity ≤ bsvFactorSparsityBound n d s ∧
          C_h_sp.sparsity ≤ bsvFactorSparsityBound n d s ∧
          (∀ m ∈ g.support, m + m_h ∈ bsvCandidateLattice n d f) ∧
          ks01BlackBoxPITCharZero F n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2)
            (fun a => MvPolynomial.eval a f - C_g_sp.eval a * C_h_sp.eval a) = true ∧
          C_g_alg.toMvPoly = g ∧
          C_g_alg.formalDegree ≤ g.totalDegree ∧
          C_g_alg.size ≤ kaltofenFactorSizeBound n C_f.formalDegree C_f.size g.totalDegree) ∧
      (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (oracle : UnivariateFactorOracle F) {n d s : Nat} {f g : MvPolynomial (Fin n) F},
        f ≠ 0 → IsSparse f s → (∀ i : Fin n, f.degreeOf i ≤ d) → g ∣ f →
        ks01GeomUniDegBound n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2) <
          Fintype.card F →
        ∃ (C_g C_h : SigmaPiCircuit F n) (m_h : Fin n →₀ Nat),
          C_g.toMvPoly = g ∧
          C_g.sparsity ≤ bsvFactorSparsityBound n d s ∧
          C_h.sparsity ≤ bsvFactorSparsityBound n d s ∧
          (∀ m ∈ g.support, m + m_h ∈ bsvCandidateLattice n d f) ∧
          ks01BlackBoxPIT n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2)
            (Finset.univ : Finset F).toList
            (fun a => MvPolynomial.eval a f - C_g.eval a * C_h.eval a) = true ∧
          ∀ w : Fin n → Nat, substWeights w f ≠ 0 →
            Associated (oracle.factor (substWeights w f)).prod (substWeights w f) ∧
            substWeights w g ∣ substWeights w f)) ∧
    -- 3. `DSY '09` bounded-depth root closure + `char = 2` Frobenius obstruction:
    ((∀ (F : Type) [Field F] [DecidableEq F] {n m r : Nat},
        (ringChar F = 0 ∨ m < ringChar F) → r ≤ m →
        ∀ (P : BoundedDepthCircuit F (n + 1)), P.toMvPoly ≠ 0 →
        (MvPolynomial.finSuccEquiv F n P.toMvPoly).natDegree ≤ r →
        ∀ {f : MvPolynomial (Fin n) F}, f.totalDegree ≤ m →
        (MvPolynomial.finSuccEquiv F n P.toMvPoly).eval f = 0 →
        ∀ (S : Finset F), r + 1 ≤ S.card → 2 * m * P.formalDegree + 1 ≤ S.card →
        P.formalDegree + r * m < S.card →
        ∃ C_f : BoundedDepthCircuit F n,
          C_f.toMvPoly = f ∧
          C_f.depth ≤ P.depth + 3 ∧
          C_f.size ≤ dsySizeBound P.size P.formalDegree m r) ∧
      (let x : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0
       let P : Polynomial (MvPolynomial (Fin 1) (ZMod 2)) :=
         Polynomial.X ^ 2 - Polynomial.C (1 + x)
       Polynomial.derivative P = 0 ∧
       (¬ ∃ f : MvPolynomial (Fin 1) (ZMod 2), P.eval f = 0))) ∧
    -- 4. `KT '90` black-box factor/GCD evaluation & good-direction density:
    ((∀ (F : Type) [Field F] {n D : Nat} {f g h : MvPolynomial (Fin n) F},
        f = g * h → f ≠ 0 → f.totalDegree ≤ D →
        ∀ (a b : Fin n → F) (tPts sPts : Fin (D + 1) → F),
        Function.Injective tPts → Function.Injective sPts →
        ∀ {g₀ h₀ u₀ v₀ : Polynomial F},
        g₀ = lineRestrict a b g → h₀ = lineRestrict a b h →
        g₀.Monic → u₀ * g₀ + v₀ * h₀ = 1 → g.totalDegree = g₀.natDegree →
        ∀ x : Fin n → F,
          kt90EvalFactor (fun pt => MvPolynomial.eval pt f) a b tPts sPts g₀ h₀ v₀ x =
            MvPolynomial.eval x g) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] {n D : Nat} {f g d q : MvPolynomial (Fin n) F},
        f = d * q → f ≠ 0 → f.totalDegree ≤ D → g.totalDegree ≤ D →
        ∀ (a b : Fin n → F) (tPts sPts : Fin (D + 1) → F),
        Function.Injective tPts → Function.Injective sPts →
        (lineRestrict a b d).Monic →
        d.totalDegree = (lineRestrict a b d).natDegree →
        Associated (EuclideanDomain.gcd (lineRestrict a b f) (lineRestrict a b g))
          (lineRestrict a b d) →
        IsCoprime (lineRestrict a b d) (lineRestrict a b q) →
        ∀ x : Fin n → F,
          kt90EvalGCD (fun pt => MvPolynomial.eval pt f) (fun pt => MvPolynomial.eval pt g)
            a b tPts sPts x = MvPolynomial.eval x d) ∧
      (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat}
        (a : Fin n → F) {P : MvPolynomial (Fin n) F}, P ≠ 0 → ∀ (S : Finset F),
        ((gridPoints n S).filter fun b => (lineRestrict a b P).natDegree < P.totalDegree).card ≤
          P.totalDegree * S.card ^ (n - 1))) ∧
    -- 5. Kabanets–Impagliazzo `PIT` dichotomy & Five-Barriers algebraic lower bounds:
    ((InBM_P PNP.SchwartzZippelPIT.circuitPITLang →
        ((∃ L : List Bool → Bool, InBM_NEXP L ∧
            ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
          ¬ InBitBoundedVP (permanentFamily Int)) ∧
        ((∃ L : List Bool → Bool, InBM_NEXP L ∧
            ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
          ¬ InUnitConstVP (permanentFamily Int))) ∧
      (∀ (F : Type) [Field F],
        (∀ (k : Nat) (C : SetMultilinearCirc F k),
          C.toMvPoly = diagProdPoly k F → 2 ^ k ≤ C.size) ∧
        (∀ (k : Nat) (C : Depth3SPS F (2 * (8 * k))),
          C.HasProdDegreeBound (2 * k) →
          C.toMvPoly = blockInnerProdPoly k F → 2 ^ k ≤ C.size))) ∧
    -- 6. Constructive `diagonalHardLang ∉ P/poly` (`B1a`) & Boolean four-barrier synthesis:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((∀ (p : BinaryMachine.Program) (x : List Bool) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)))) := by
  have hbsv1 := bsv20_newton_polytope_and_sparsity_pillar
  have hbsv2 := bsv20_deterministic_sparse_factoring_and_ks01_pillar
  have hdsy := dsy09_bounded_depth_factoring_and_char2_pillar
  have hkt := kt90_blackbox_factoring_and_gcd_pillar
  have hsyn := factoring_pit_hardness_randomness_synthesis
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨hbsv1.1, hbsv1.2.2.1⟩,
    ⟨hbsv2.1, hbsv2.2.1⟩,
    ⟨hdsy.1, hdsy.2.1⟩,
    ⟨hkt.1, hkt.2.1, hkt.2.2.1⟩,
    ⟨hsyn.2.1, hsyn.2.2.1⟩,
    ⟨hpan.1.1.1, hbar.2.2.1.1, hbar.2.2.1.2.1⟩⟩

end GrandCapstone

end PNP.SparseAndBoundedDepthFactoringAtlas
