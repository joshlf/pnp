/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS01IsolatingWeightCore
import PNP.KS01SparseHittingSetCore
import PNP.KS01DeterministicSparsePITTheorem
import PNP.AgrawalVinayTavenasDepth4Chasm
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.IdealProofSystemAndValiant

/-!
# Klivans–Spielman (STOC 2001) Sparse Polynomial Identity Testing — Four-Pillar Atlas

This capstone atlas unites the formalization of Adam R. Klivans and Daniel Spielman,
*"Randomness efficient identity testing of multivariate polynomials"*, *Proceedings of the
Thirty-Third Annual ACM Symposium on Theory of Computing (STOC 2001)*, pp. 216–223, 2001,
`doi:10.1145/380752.380801`, across four pillars and bridges live into the published algebraic
complexity and depth-4 chasm library (`PNP.SchwartzZippelAndPITCore`,
`PNP.AgrawalVinayTavenasDepth4Chasm`, `PNP.AlgebraicChasmAndVPBarrierAtlas`, and
`PNP.IdealProofSystemAndValiant`):

1. **Pillar 1 (`IsolatingWeightVectors`, `PNP.KS01IsolatingWeightCore`):**
   - Base-`(d + 1)` Kronecker substitution injectivity (`kronecker_injective`), zero-testing
     equivalence (`kroneckerSubst_eq_zero_iff`), and exponential univariate degree witness
     `(d + 1)^n - 1` (`kroneckerSubst_natDegree_exp_witness`).
   - Explicit pure-`ℕ` Chebyshev prime lower bound (`card_primesLE_gt`) and modular Kronecker
     all-pairs isolation (`ks01_prime_mod_isolation`) over primes `p ≤ O(n s^2 log(d + 2) log(...))`.
   - Klivans–Spielman geometric `(1, k, k^2, ...) mod p` single-monomial (`ks01_geom_single_isolation`),
     all-pairs (`ks01_geom_all_pairs_isolation`), and simultaneous multi-set
     (`ks01_geom_simultaneous_isolation`) isolation with a single Bertrand prime `p = O(d + n s)`.

2. **Pillar 2 (`ExplicitPolySizeHittingSet`, `PNP.KS01SparseHittingSetCore`):**
   - Univariate monomial-curve root counting (`card_filter_eval_pow_zero_le`) and surviving
     isolated-monomial coefficients (`coeff_substWeights_of_isolates`,
     `substWeights_natDegree_and_leadingCoeff_of_isIsolatingWeight`).
   - Explicit polynomial-size black-box hitting sets (`ks01SparseHittingSet`,
     `ks01SparseHittingSetCharZero`, `ks01KroneckerHittingSet`) with closed-form polynomial
     cardinality bounds (`ks01SparseHittingSet_card_poly`) and completeness
     (`ks01_hitting_set_complete`, `ks01_hitting_set_charZero_complete`).
   - Randomness-efficient sparse `PIT` (`ks01_randomized_pit_error_bound`) using only
     `O(log(n + d + s + invEps + 2))` random bits (`ks01_random_bits_bound`), strictly improving
     naive Schwartz–Zippel's `Ω(n log(d / ε))` bits (`ks01_random_bits_strictly_improves_sz`).

3. **Pillar 3 (`BlackBoxSparseAndProductPIT`, `PNP.KS01DeterministicSparsePITTheorem`):**
   - Computable polynomial-query black-box `PIT` (`ks01BlackBoxPIT`, `ks01BlackBoxPITCharZero`)
     with exact iff correctness for `MvPolynomial`, depth-2 `SigmaPiCircuit`, and sparse
     `AlgCircuit` (`ks01_blackbox_sparse_pit_iff`, `ks01_blackbox_sigmapi_pit_iff`,
     `ks01_blackbox_algCircuit_sparse_pit_iff`).
   - `ΠΣΠ` product-of-sparse closure (`ks01_product_of_sparse_hitting_set`,
     `ks01_blackbox_product_of_sparse_pit_iff`), exponential-expansion witness
     `∏_{j < r} (1 + X_j)` (`prod_one_add_X_support_card`), and product-of-linear-forms (`ΠΣ`)
     corollary (`ks01_product_of_linear_forms_hitting_set`).
   - Linear-algebraic sparsity-necessity lower bounds (`exists_nonzero_vanishing_poly_of_card_lt`,
     `dense_indivDeg_vanishing_poly_exists`, `dense_multilinear_vanishing_poly_exists`,
     `dense_totalDeg_vanishing_poly_exists`).

4. **Pillar 4 (`PublishedAlgebraicBridges`):**
   - Live bridge to `PNP.SchwartzZippelAndPITCore.IsHittingSetFor`: proves
     `ks01SparseHittingSet` is an explicit polynomial-size `IsHittingSetFor` for all `s`-sparse
     degree-`≤ d` `AlgCircuit`s (`ks01_isHittingSetFor_sparseAlgCircuits`).
   - Live bridge to `PNP.AgrawalVinayTavenasDepth4Chasm`: proves every `Depth4BotSum` (`ΣΠ`
     bottom gate) is `S.terms.length`-sparse of degree `≤ S.botProdFanin` and is hit by
     `ks01SparseHittingSet` (`ks01_hits_depth4BotSum`), and every nonzero `Depth4TopGate`
     (`ΠΣΠ` product of `Depth4BotSum`s inside a `Depth4SPSP` chasm circuit!) is deterministically
     hit by `ks01ProdHittingSet` in polynomial size (`ks01_hits_depth4TopGate`).
   - Live bridge to `PNP.IdealProofSystemAndValiant` (`inVP_subset_inVNP`, `permanent_in_vnp`) and
     `PNP.AlgebraicChasmAndVPBarrierAtlas` (`algCircuit_depth_reduction_cascade`,
     `vp_ne_vnp_conditional_chasm_suite`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SparseIdentityTestingKS01Atlas

open scoped BigOperators Polynomial
open PNP.KS01IsolatingWeightCore
open PNP.KS01SparseHittingSetCore
open PNP.KS01DeterministicSparsePITTheorem
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.AgrawalVinayDepth4Chasm
open PNP.AlgebraicChasmAndVPBarrierAtlas

/-! ## Section 1: Live Bridges to `SchwartzZippelAndPITCore` and `AgrawalVinayTavenasDepth4Chasm` -/

section PublishedBridges

/-- **Schwartz–Zippel Interface Bridge (`ks01_isHittingSetFor_sparseAlgCircuits`):**
Over any integral domain `R`, `ks01SparseHittingSet n d s S` satisfies the published
`PNP.SchwartzZippelPIT.IsHittingSetFor` specification for all `s`-sparse, degree-`≤ d` algebraic
circuits `AlgCircuit R n` whenever `ks01GeomUniDegBound n d s < S.card`. -/
theorem ks01_isHittingSetFor_sparseAlgCircuits {R : Type} [CommRing R] [IsDomain R]
    [DecidableEq R] {n d s : ℕ} {S : Finset R}
    (hS : ks01GeomUniDegBound n d s < S.card) :
    IsHittingSetFor R (ks01SparseHittingSet n d s S)
      (fun C : AlgCircuit R n => IsSparse C.toMvPoly s ∧ IsTotalDegLe C.toMvPoly d) := by
  intro C hC hnz
  have hP : C.toMvPoly ≠ 0 := by
    intro h0
    exact hnz (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr h0)
  obtain ⟨a, ha_mem, ha_ne⟩ := ks01_hitting_set_complete hP hC.1 hC.2 hS
  refine ⟨a, ha_mem, ?_⟩
  rw [← eval_toMvPoly_eq_eval]
  exact ha_ne

/-- Helper: every `Depth4Monom` denotes a polynomial with at most `1` monomial in its support. -/
theorem depth4Monom_isSparse_one {F : Type} [CommSemiring F] {n : ℕ}
    (m : Depth4Monom F n) : IsSparse m.toMvPoly 1 := by
  classical
  have hprod_mon : ∀ (vs : List (Fin n)),
      ∃ e : Fin n →₀ ℕ, ((vs.map MvPolynomial.X).prod : MvPolynomial (Fin n) F) =
        MvPolynomial.monomial e (1 : F) := by
    intro vs
    induction vs with
    | nil =>
        refine ⟨0, ?_⟩
        simp [MvPolynomial.monomial_zero']
    | cons v vs ih =>
        obtain ⟨e, he⟩ := ih
        refine ⟨Finsupp.single v 1 + e, ?_⟩
        simp only [List.map_cons, List.prod_cons, he, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
  obtain ⟨e, he⟩ := hprod_mon m.vars
  have hto : m.toMvPoly = MvPolynomial.monomial e m.coeff := by
    unfold Depth4Monom.toMvPoly
    rw [he, MvPolynomial.C_mul_monomial, mul_one]
  unfold IsSparse
  rw [hto]
  have hsub : (MvPolynomial.monomial e m.coeff).support ⊆ {e} :=
    MvPolynomial.support_monomial_subset
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Helper: every `Depth4Monom` has total degree at most `m.vars.length`. -/
theorem depth4Monom_isTotalDegLe {F : Type} [CommSemiring F] {n : ℕ}
    (m : Depth4Monom F n) : IsTotalDegLe m.toMvPoly m.vars.length :=
  m.toMvPoly_isHomogeneous.totalDegree_le

/-- Every bottom `ΣΠ` gate `S : Depth4BotSum F n` in a depth-4 chasm circuit has support size at
most `S.terms.length`. -/
theorem depth4BotSum_isSparse {F : Type} [CommSemiring F] {n : ℕ}
    (S : Depth4BotSum F n) : IsSparse S.toMvPoly S.terms.length := by
  classical
  rcases S with ⟨deg, ts⟩
  unfold IsSparse Depth4BotSum.toMvPoly
  dsimp only
  induction ts with
  | nil => simp
  | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc
        (m.toMvPoly + (ms.map Depth4Monom.toMvPoly).sum).support.card
            ≤ (m.toMvPoly.support ∪ (ms.map Depth4Monom.toMvPoly).sum.support).card :=
          Finset.card_le_card MvPolynomial.support_add
        _ ≤ m.toMvPoly.support.card + (ms.map Depth4Monom.toMvPoly).sum.support.card :=
          Finset.card_union_le _ _
        _ ≤ 1 + ms.length := Nat.add_le_add (depth4Monom_isSparse_one m) ih
        _ = ms.length + 1 := Nat.add_comm 1 ms.length

/-- Every bottom `ΣΠ` gate `S : Depth4BotSum F n` has formal total degree at most
`S.botProdFanin`. -/
theorem depth4BotSum_isTotalDegLe {F : Type} [CommSemiring F] {n : ℕ}
    (S : Depth4BotSum F n) : IsTotalDegLe S.toMvPoly S.botProdFanin := by
  rcases S with ⟨deg, ts⟩
  unfold IsTotalDegLe Depth4BotSum.toMvPoly Depth4BotSum.botProdFanin
  dsimp only
  induction ts with
  | nil => simp
  | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (le_trans (depth4Monom_isTotalDegLe m) (le_max_left _ _))
          (le_trans ih (le_max_right _ _)))

/-- **Depth-4 Bottom-`ΣΠ` Hitting Bridge (`ks01_hits_depth4BotSum`):**
Every nonzero bottom `ΣΠ` gate `B : Depth4BotSum F n` with `B.terms.length ≤ s` and
`B.botProdFanin ≤ d` is deterministically hit by `ks01SparseHittingSet n d s S` whenever
`ks01GeomUniDegBound n d s < S.card`. -/
theorem ks01_hits_depth4BotSum {F : Type} [CommRing F] [IsDomain F] [DecidableEq F]
    {n d s : ℕ} {B : Depth4BotSum F n} {S : Finset F}
    (hne : B.toMvPoly ≠ 0) (hs : B.terms.length ≤ s) (hd : B.botProdFanin ≤ d)
    (hS : ks01GeomUniDegBound n d s < S.card) :
    ∃ a ∈ ks01SparseHittingSet n d s S, MvPolynomial.eval a B.toMvPoly ≠ 0 :=
  ks01_hitting_set_complete hne (le_trans (depth4BotSum_isSparse B) hs)
    (le_trans (depth4BotSum_isTotalDegLe B) hd) hS

/-- **Depth-4 Top-`ΠΣΠ` Gate Hitting Bridge (`ks01_hits_depth4TopGate`):**
Every nonzero middle-layer product gate `g : Depth4TopGate F n` inside a `Depth4SPSP` chasm circuit
(where each bottom `ΣΠ` factor `B ∈ g.factors` has at most `s` monomials and bottom product fan-in
at most `d`) is deterministically hit by `ks01ProdHittingSet n d s g.factors.length S` whenever
`ks01ProdUniDegBound n d s g.factors.length < S.card`! -/
theorem ks01_hits_depth4TopGate {F : Type} [CommRing F] [IsDomain F] [DecidableEq F]
    {n d s : ℕ} {g : Depth4TopGate F n} {S : Finset F}
    (hne : g.toMvPoly ≠ 0)
    (hs : ∀ B ∈ g.factors, B.terms.length ≤ s)
    (hd : ∀ B ∈ g.factors, B.botProdFanin ≤ d)
    (hS : ks01ProdUniDegBound n d s g.factors.length < S.card) :
    ∃ a ∈ ks01ProdHittingSet n d s g.factors.length S, MvPolynomial.eval a g.toMvPoly ≠ 0 := by
  let r : ℕ := g.factors.length
  let Q : Fin r → MvPolynomial (Fin n) F := fun j => (g.factors.get j).toMvPoly
  have hprod_eq : (g.factors.map Depth4BotSum.toMvPoly).prod = ∏ j : Fin r, Q j := by
    have hlist : g.factors.map Depth4BotSum.toMvPoly = List.ofFn Q := by
      apply List.ext_getElem
      · simp [r]
      · intro i hi1 hi2
        simp [Q]
    rw [hlist, List.prod_ofFn]
  have hcoeff_ne : g.coeff ≠ 0 := by
    intro hc
    apply hne
    unfold Depth4TopGate.toMvPoly
    rw [hc, map_zero, zero_mul]
  have hprod_ne : (∏ j : Fin r, Q j) ≠ 0 := by
    intro hp
    apply hne
    unfold Depth4TopGate.toMvPoly
    rw [hprod_eq, hp, mul_zero]
  have hsparse : ∀ j : Fin r, IsSparse (Q j) s := fun j =>
    le_trans (depth4BotSum_isSparse (g.factors.get j)) (hs _ (List.get_mem g.factors j))
  have hdeg : ∀ j : Fin r, IsTotalDegLe (Q j) d := fun j =>
    le_trans (depth4BotSum_isTotalDegLe (g.factors.get j)) (hd _ (List.get_mem g.factors j))
  obtain ⟨a, ha_mem, ha_prod⟩ := ks01_product_of_sparse_hitting_set hprod_ne hsparse hdeg hS
  refine ⟨a, ha_mem, ?_⟩
  unfold Depth4TopGate.toMvPoly
  rw [hprod_eq, map_mul, MvPolynomial.eval_C]
  exact mul_ne_zero hcoeff_ne ha_prod

end PublishedBridges

/-! ## Section 2: Four-Pillar Capstone Atlas Predicates & Master Theorem -/

section FourPillarAtlas

/-- **Pillar 1 (`IsolatingWeightVectors`):**
Kronecker substitution injectivity and exponential blowup witness, explicit Chebyshev prime lower
bound, Kronecker-mod-`p` all-pairs isolation, and Klivans–Spielman geometric `(1, k, k^2, ...) mod p`
single-monomial, all-pairs, and simultaneous multi-set isolation. -/
def IsolatingWeightVectors : Prop :=
  (∀ {n d : ℕ} {u v : Fin n →₀ ℕ},
    (∀ i, u i ≤ d) → (∀ i, v i ≤ d) → kroneckerEncode d u = kroneckerEncode d v → u = v) ∧
  (∀ (n d : ℕ),
    let mMax : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => d)
    let P : MvPolynomial (Fin n) ℚ := MvPolynomial.monomial mMax 1
    IsIndivDegLe P d ∧ IsSparse P 1 ∧ (kroneckerSubst d P).natDegree + 1 = (d + 1) ^ n) ∧
  (∀ {K : ℕ}, 1 ≤ K → K < (Nat.primesLE (primeSearchBound K)).card) ∧
  (∀ {n d s : ℕ} {M : Finset (Fin n →₀ ℕ)},
    M.card ≤ s → (∀ m ∈ M, ∀ i, m i ≤ d) →
    ∃ p ∈ Nat.primesLE (ks01KroneckerPrimeBound n d s),
      p.Prime ∧ p ≤ ks01KroneckerPrimeBound n d s ∧
      IsIsolatingWeight (modKroneckerWeight n d p) M) ∧
  (∀ {n d s : ℕ} {M : Finset (Fin n →₀ ℕ)},
    M.Nonempty → M.card ≤ s → (∀ m ∈ M, ∀ i, m i ≤ d) →
    ∃ k < (n - 1) * (s - 1) + 1,
      HasIsolatedMonomial (geomWeight n k (ks01GeomPrime n d s)) M) ∧
  (∀ {n d s r p : ℕ} {M : Fin r → Finset (Fin n →₀ ℕ)},
    p.Prime → d < p → r * ((n - 1) * (s - 1)) < p →
    (∀ j, (M j).Nonempty) → (∀ j, (M j).card ≤ s) → (∀ j, ∀ m ∈ M j, ∀ i, m i ≤ d) →
    ∃ k < r * ((n - 1) * (s - 1)) + 1,
      ∀ j : Fin r, HasIsolatedMonomial (geomWeight n k p) (M j))

/-- Proof of Pillar 1 (`isolatingWeightVectors`). -/
theorem isolatingWeightVectors : IsolatingWeightVectors :=
  ⟨fun hu hv heq => kronecker_injective hu hv heq,
   fun n d => kroneckerSubst_natDegree_exp_witness (F := ℚ) n d,
   fun hK => card_primesLE_gt hK,
   fun hcard hdeg => ks01_prime_mod_isolation hcard hdeg,
   fun hne hcard hdeg => ks01_geom_isolation_explicit hne hcard hdeg,
   fun hp hd hrns hne hcard hdeg =>
     ks01_geom_simultaneous_isolation hp hd hrns hne hcard hdeg⟩

/-- **Pillar 2 (`ExplicitPolySizeHittingSet`):**
Explicit polynomial-size hitting sets over integral domains and characteristic-zero rings (`ℚ`, `ℤ`),
Kronecker-mod-`p` hitting set completeness, randomized Klivans–Spielman `PIT` soundness, and
`O(log(n d s / ε))` random-bit efficiency strictly beating naive Schwartz–Zippel. -/
def ExplicitPolySizeHittingSet : Prop :=
  (∀ (R : Type) [CommRing R] [IsDomain R] [DecidableEq R]
      {n d s : ℕ} {P : MvPolynomial (Fin n) R} {S : Finset R},
    P ≠ 0 → IsSparse P s → IsTotalDegLe P d → ks01GeomUniDegBound n d s < S.card →
    ∃ a ∈ ks01SparseHittingSet n d s S, MvPolynomial.eval a P ≠ 0) ∧
  (∀ (n d s : ℕ),
    (ks01SparseHittingSetCharZero ℚ n d s).card ≤
      ((n - 1) * (s - 1) + 1) * (d * (2 * max d ((n - 1) * (s - 1)) + 1) + 1)) ∧
  (∀ {n d s : ℕ} {P : MvPolynomial (Fin n) ℚ},
    P ≠ 0 → IsSparse P s → IsTotalDegLe P d →
    ∃ a ∈ ks01SparseHittingSetCharZero ℚ n d s, MvPolynomial.eval a P ≠ 0) ∧
  (∀ (R : Type) [CommRing R] [IsDomain R] [DecidableEq R]
      {n d s invEps : ℕ} {S : Finset R} {P : MvPolynomial (Fin n) R},
    P ≠ 0 → IsSparse P s → IsTotalDegLe P d →
    2 * invEps * (d * (ks01RandPrime n d s invEps - 1)) ≤ S.card →
    invEps * (ks01RandBadPairs d s invEps S P).card ≤ (ks01RandSpace n d s invEps S).card) ∧
  (∀ (n d s invEps : ℕ),
    ks01RandSpaceSize n d s invEps < 2 ^ ks01RandomBitBudget n d s invEps ∧
    ks01RandomBitBudget n d s invEps ≤ 8 * (Nat.log 2 (n + d + s + invEps + 2) + 4)) ∧
  (∀ (d s invEps q : ℕ), 2 ≤ q →
    ∃ N : ℕ, ∀ n ≥ N,
      ks01RandomBitBudget n d s invEps < n * Nat.log 2 q ∧ 2 ^ (n * Nat.log 2 q) ≤ q ^ n)

/-- Proof of Pillar 2 (`explicitPolySizeHittingSet`). -/
theorem explicitPolySizeHittingSet : ExplicitPolySizeHittingSet := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ _ n d s P S hP hs hd hS
    exact ks01_hitting_set_complete hP hs hd hS
  · intro n d s
    exact ks01SparseHittingSetCharZero_card_poly ℚ n d s
  · intro n d s P hP hs hd
    exact ks01_hitting_set_charZero_complete hP hs hd
  · intro R _ _ _ n d s invEps S P hP hs hd hS
    exact ks01_randomized_pit_error_bound hP hs hd hS
  · intro n d s invEps
    exact ks01_random_bits_bound n d s invEps
  · intro d s invEps q hq
    exact ks01_random_bits_strictly_improves_sz d s invEps q hq

/-- **Pillar 3 (`BlackBoxSparseAndProductPIT`):**
Computable deterministic polynomial-query black-box `PIT` for `s`-sparse polynomials and `ΣΠ`
circuits, `ΠΣΠ` product-of-sparse closure with exponential-sparsity witness `∏ (1 + X_j)`,
product-of-linear-forms hitting set, and unconditional linear-algebraic sparsity necessity. -/
def BlackBoxSparseAndProductPIT : Prop :=
  (∀ (R : Type) [CommRing R] [IsDomain R] [DecidableEq R]
      {n d s : ℕ} {pts : List R} {P : MvPolynomial (Fin n) R},
    IsSparse P s → IsTotalDegLe P d → pts.Nodup → ks01GeomUniDegBound n d s < pts.length →
    (ks01BlackBoxPIT n d s pts (fun a => MvPolynomial.eval a P) = true ↔ P = 0)) ∧
  (∀ {n d s : ℕ} {P : MvPolynomial (Fin n) ℚ},
    IsSparse P s → IsTotalDegLe P d →
    (ks01BlackBoxPITCharZero ℚ n d s (fun a => MvPolynomial.eval a P) = true ↔ P = 0)) ∧
  (∀ (R : Type) [CommRing R] [IsDomain R] [DecidableEq R]
      {n d s : ℕ} {pts : List R} (C : SigmaPiCircuit R n),
    C.sparsity ≤ s → C.degBound ≤ d → pts.Nodup → ks01GeomUniDegBound n d s < pts.length →
    (ks01BlackBoxPIT n d s pts C.eval = true ↔ C.toMvPoly = 0)) ∧
  (∀ (R : Type) [CommRing R] [IsDomain R] [DecidableEq R]
      {n d s r : ℕ} {Q : Fin r → MvPolynomial (Fin n) R} {S : Finset R},
    (∏ j : Fin r, Q j) ≠ 0 → (∀ j, IsSparse (Q j) s) → (∀ j, IsTotalDegLe (Q j) d) →
    ks01ProdUniDegBound n d s r < S.card →
    ∃ a ∈ ks01ProdHittingSet n d s r S, MvPolynomial.eval a (∏ j : Fin r, Q j) ≠ 0) ∧
  (∀ r : ℕ, (∏ j : Fin r, (1 + MvPolynomial.X j : MvPolynomial (Fin r) ℚ)).support.card = 2 ^ r) ∧
  (∀ (R : Type) [CommRing R] [IsDomain R] [DecidableEq R]
      {n r : ℕ} {L : Fin r → MvPolynomial (Fin n) R} {S : Finset R},
    (∏ j : Fin r, L j) ≠ 0 → (∀ j, IsTotalDegLe (L j) 1) →
    ks01ProdUniDegBound n 1 (n + 1) r < S.card →
    ∃ a ∈ ks01ProdHittingSet n 1 (n + 1) r S, MvPolynomial.eval a (∏ j : Fin r, L j) ≠ 0) ∧
  (∀ (F : Type) [Field F] {n d : ℕ} (H : Finset (Fin n → F)),
    H.card < (d + 1) ^ n →
    ∃ P : MvPolynomial (Fin n) F, P ≠ 0 ∧ IsIndivDegLe P d ∧ ∀ a ∈ H, MvPolynomial.eval a P = 0) ∧
  (∀ (F : Type) [Field F] {n d : ℕ} (H : Finset (Fin n → F)),
    H.card < Nat.choose n d →
    ∃ P : MvPolynomial (Fin n) F, P ≠ 0 ∧ IsTotalDegLe P d ∧ ∀ a ∈ H, MvPolynomial.eval a P = 0)

/-- Proof of Pillar 3 (`blackBoxSparseAndProductPIT`). -/
theorem blackBoxSparseAndProductPIT : BlackBoxSparseAndProductPIT := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ _ n d s pts P hs hd hn hl
    exact ks01_blackbox_sparse_pit_iff hs hd hn hl
  · intro n d s P hs hd
    exact ks01_blackbox_sparse_pit_charZero_iff hs hd
  · intro R _ _ _ n d s pts C hs hd hn hl
    exact ks01_blackbox_sigmapi_pit_iff C hs hd hn hl
  · intro R _ _ _ n d s r Q S hne hs hd hS
    exact ks01_product_of_sparse_hitting_set hne hs hd hS
  · intro r
    exact prod_one_add_X_support_card (R := ℚ) r
  · intro R _ _ _ n r L S hne hlin hS
    exact ks01_product_of_linear_forms_hitting_set hne hlin hS
  · intro F _ n d H hlt
    exact dense_indivDeg_vanishing_poly_exists H hlt
  · intro F _ n d H hlt
    exact dense_totalDeg_vanishing_poly_exists H hlt

/-- **Pillar 4 (`PublishedAlgebraicBridges`):**
Live bridges connecting Klivans–Spielman sparse & product-of-sparse hitting sets to:
1. `PNP.SchwartzZippelAndPITCore.IsHittingSetFor` for sparse `AlgCircuit`s;
2. `PNP.AgrawalVinayTavenasDepth4Chasm` bottom `Depth4BotSum` (`ΣΠ`) and middle `Depth4TopGate`
   (`ΠΣΠ`) gates;
3. `PNP.IdealProofSystemAndValiant` (`VP ⊆ VNP`, `permanent_in_vnp`); and
4. `PNP.AlgebraicChasmAndVPBarrierAtlas` (`algCircuit_depth_reduction_cascade` into `Depth4SPSP`
   and `Depth3SPS`). -/
def PublishedAlgebraicBridges : Prop :=
  (∀ (R : Type) [CommRing R] [IsDomain R] [DecidableEq R] {n d s : ℕ} {S : Finset R},
    ks01GeomUniDegBound n d s < S.card →
    IsHittingSetFor R (ks01SparseHittingSet n d s S)
      (fun C : AlgCircuit R n => IsSparse C.toMvPoly s ∧ IsTotalDegLe C.toMvPoly d)) ∧
  (∀ (F : Type) [CommRing F] [IsDomain F] [DecidableEq F]
      {n d s : ℕ} {B : Depth4BotSum F n} {S : Finset F},
    B.toMvPoly ≠ 0 → B.terms.length ≤ s → B.botProdFanin ≤ d →
    ks01GeomUniDegBound n d s < S.card →
    ∃ a ∈ ks01SparseHittingSet n d s S, MvPolynomial.eval a B.toMvPoly ≠ 0) ∧
  (∀ (F : Type) [CommRing F] [IsDomain F] [DecidableEq F]
      {n d s : ℕ} {g : Depth4TopGate F n} {S : Finset F},
    g.toMvPoly ≠ 0 → (∀ B ∈ g.factors, B.terms.length ≤ s) →
    (∀ B ∈ g.factors, B.botProdFanin ≤ d) →
    ks01ProdUniDegBound n d s g.factors.length < S.card →
    ∃ a ∈ ks01ProdHittingSet n d s g.factors.length S, MvPolynomial.eval a g.toMvPoly ≠ 0) ∧
  (∀ (R : Type) [CommRing R] (P : PolyFamily R), InVP R P → InVNP R P) ∧
  InVNP ℚ (permanentFamily ℚ) ∧
  (∀ {n : ℕ} (C : AlgCircuit ℚ n), C.WellFormed = true →
    ∀ (d : ℕ), C.toMvPoly.IsHomogeneous d →
    ∃ D4 : Depth4SPSP ℚ n,
      D4.IsHomogeneous d ∧
      D4.HasFaninBounds (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) ∧
      D4.size ≤ (C.numGates + d + 2) ^ (180 * (Nat.sqrt d + 1)) ∧
      D4.toMvPoly = C.toMvPoly)

/-- Proof of Pillar 4 (`publishedAlgebraicBridges`). -/
theorem publishedAlgebraicBridges : PublishedAlgebraicBridges := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ _ n d s S hS
    exact ks01_isHittingSetFor_sparseAlgCircuits hS
  · intro F _ _ _ n d s B S hne hs hd hS
    exact ks01_hits_depth4BotSum hne hs hd hS
  · intro F _ _ _ n d s g S hne hs hd hS
    exact ks01_hits_depth4TopGate hne hs hd hS
  · intro R _ P h
    exact inVP_subset_inVNP h
  · exact permanent_in_vnp ℚ
  · intro n C hWF d hhom
    have hc := algCircuit_depth_reduction_cascade C hWF d hhom
    exact ⟨_, hc.2.1.1, hc.2.1.2.1, hc.2.1.2.2.1, hc.2.1.2.2.2⟩

/-- **Four-Pillar Klivans–Spielman (STOC 2001) Sparse `PIT` Capstone Atlas
(`sparse_identity_testing_ks01_atlas`):**
Jointly establishes `IsolatingWeightVectors`, `ExplicitPolySizeHittingSet`,
`BlackBoxSparseAndProductPIT`, and `PublishedAlgebraicBridges`. -/
theorem sparse_identity_testing_ks01_atlas :
    IsolatingWeightVectors ∧
    ExplicitPolySizeHittingSet ∧
    BlackBoxSparseAndProductPIT ∧
    PublishedAlgebraicBridges :=
  ⟨isolatingWeightVectors, explicitPolySizeHittingSet,
   blackBoxSparseAndProductPIT, publishedAlgebraicBridges⟩

end FourPillarAtlas

end PNP.SparseIdentityTestingKS01Atlas
