/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BT88PrimeEvaluationCore
import PNP.BT88HankelLocatorCore
import PNP.BT88SparsePolyInterpolationTheorem
import PNP.KS01DeterministicSparsePITTheorem
import PNP.SparseIdentityTestingKS01Atlas
import PNP.SchwartzZippelAndPITCore
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.IdealProofSystemAndValiant
import PNP.GrandBarrierSynthesis

/-!
# Ben-Or–Tiwari (STOC 1988) Deterministic Sparse Multivariate Polynomial Interpolation — Atlas

This capstone atlas unites the formalization of Michael Ben-Or and Prasoon Tiwari,
*"A deterministic algorithm for sparse multivariate polynomial interpolation"*, *Proceedings of
the Twentieth Annual ACM Symposium on Theory of Computing (STOC 1988)*, pp. 301–309, 1988,
`doi:10.1145/62212.62241`, across four pillars and bridges live into the published polynomial
identity testing, algebraic complexity, and barrier-synthesis library:

1. **Pillar 1 (`PrimeEvaluationAndFTACore`, `PNP.BT88PrimeEvaluationCore`):**
   - Canonical strictly increasing primes `bt88Primes n` (`2, 3, 5, 7, …`), prime-power monomial
     values `monVal p m = ∏ i, (p i) ^ (m i)`, computable repeated-division exponent decoder
     `decodeMonomial p v` (`decodeMonomial_monVal`), Fundamental Theorem of Arithmetic injectivity
     (`bt88_monVal_injective`, `bt88_monValCast_injective`), and the exact power-sum evaluation
     identity (`bt88_eval_prime_powers`).

2. **Pillar 2 (`HankelRankAndPronyLocator`, `PNP.BT88HankelLocatorCore`):**
   - Exact Vandermonde–diagonal Hankel factorization (`bt88_hankel_eq_vandermonde_mul_diag`) and
     determinant identity `det H_t = (∏ c_j) · (det V_t)^2`.
   - Exact sparsity rank criterion (`bt88_hankel_rank_eq_sparsity`, `bt88_hankel_det_ne_zero_iff`),
     positive-definite refinement (`bt88_hankel_det_ne_zero_iff_of_pos`), and computable sparsity
     recovery (`bt88_recoverSparsity_eq`).
   - Prony's monomial-locator polynomial uniqueness and exact root characterization
     (`bt88_locator_poly_unique_and_roots`, `bt88_locator_poly_nat_roots`).

3. **Pillar 3 (`DeterministicSparseInterpolationAndSharpness`,
   `PNP.BT88SparsePolyInterpolationTheorem`):**
   - Transposed Vandermonde coefficient recovery (`bt88_vandermonde_coeff_unique`).
   - Full `2 T`-query black-box reconstruction `bt88Interpolate` (`bt88Interpolate_eq_self`,
     `bt88_deterministic_sparse_interpolation`), sharp `T`-query deterministic sparse PIT
     (`bt88_deterministic_sparse_pit_T`, `bt88_deterministic_sparse_pit_2T`, `bt88_blackBoxPIT_iff`).
   - Concrete 3-variable, 3-sparse `ℚ` witness `5 x² y - 3 y z³ + 7`
     (`bt88_concrete_witness_end_to_end`).
   - Unconditional sharpness: `T - 1` queries fail for PIT (`bt88_pit_query_count_sharp`),
     `2 T - 1` queries fail for interpolation (`bt88_interp_query_count_sharp`), and prime-field
     characteristic `ZMod q` collapses `monValCast` and breaks PIT for every prime `q`
     (`bt88_char_pos_pit_failure`, `bt88_zmod7_concrete_collision`).

4. **Pillar 4 (`PublishedAlgebraicAndBarrierBridges`):**
   - `PNP.SchwartzZippelAndPITCore`: packages `bt88PrimePowSet F n T` (cardinality `≤ T`, exact `T`
     for `n ≥ 1`) directly as a `SchwartzZippelPIT.IsHittingSetFor` for all `T`-sparse `AlgCircuit`s
     with NO degree bound (`bt88_isHittingSetFor_sparseAlgCircuits`), plus full `AlgCircuit` and
     `SigmaPiCircuit` black-box interpolation.
   - `PNP.KS01DeterministicSparsePITTheorem` & `PNP.SparseIdentityTestingKS01Atlas`: formal contrast
     between Ben-Or–Tiwari (`T` queries for PIT / `2 T` for full interpolation over `CharZero`,
     degree-independent query count, `Ω(d · T)` coordinate/evaluation bit-length) and
     Klivans–Spielman (`poly(n, d, s)` queries over ANY sufficiently large integral domain including
     finite fields, polynomial coordinate size, PIT only).
   - `PNP.AlgebraicChasmAndVPBarrierAtlas` & `PNP.IdealProofSystemAndValiant`: `Depth4BotSum` (`ΣΠ`)
     hitting and exact reconstruction (`bt88_hits_and_interpolates_depth4BotSum`), situated alongside
     `VP ⊆ VNP`, `permanent_in_vnp`, and `algCircuit_depth_reduction_cascade`.
   - `PNP.GrandBarrierSynthesis`: live bridge to `unconditional_constructive_separations_choice_free`.

## Honest Scope & Quantitative Complexity Boundaries

- **Exact Query Complexity (`T` vs. `2 T`):** Pure zero-testing (`P = 0?`) requires strictly `T`
  black-box evaluations (`bt88_deterministic_sparse_pit_T`, sharp via `bt88_pit_query_count_sharp`),
  whereas full interpolation of both monomial support and exact coefficients requires strictly `2 T`
  evaluations (`bt88Interpolate_eq_self`, sharp via `bt88_interp_query_count_sharp`).
- **Bit-Length of Prime-Power Evaluations (`O(T · d · log p_n)`):** Evaluating a total-degree-`≤ d`
  polynomial at `(p_0^k, …, p_{n-1}^k)` for `k < 2 T` produces values whose monomial magnitudes lie
  in `[1, p_{n-1}^{d (2 T - 1)}]` (`bt88_eval_magnitude_bounds`), requiring `Θ(T · d · log p_n)`
  bit-length in `ℚ` (even when `T` is small). Modular and finite-field adaptations (e.g., choosing a
  prime modulus `M` with a primitive root of smooth order or Zippel/KS01 randomized-to-deterministic
  hybrids) trade exact `2 T` characteristic-zero queries for polynomial bit-length over finite fields.
- **Computability Boundary:** `monVal`, `primeVal`, `decodeMonomial`, `hankelMat`, `recoverSparsity`,
  `solveLocatorCoeffs`, `solveVandermondeCoeffs`, `ratToNat`, and `bt88BlackBoxPIT` are all
  computable; `bt88Interpolate` is `noncomputable` over arbitrary abstract `[Field F] [CharZero F]`
  because it extracts roots via Mathlib's `Polynomial.roots` and `natPreimage`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SparsePolyInterpBenOrTiwari88Atlas

open scoped BigOperators Polynomial Matrix
open PNP.BT88PrimeEvaluationCore
open PNP.BT88HankelLocatorCore
open PNP.BT88SparsePolyInterpolationTheorem
open PNP.KS01IsolatingWeightCore
open PNP.KS01SparseHittingSetCore
open PNP.KS01DeterministicSparsePITTheorem
open PNP.SparseIdentityTestingKS01Atlas
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.AgrawalVinayDepth4Chasm
open PNP.AlgebraicChasmAndVPBarrierAtlas
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Live Bridges to `SchwartzZippelAndPITCore`, `KS01`, & Algebraic Circuits -/

section PublishedBridges

/-- Exact definitional agreement between `BT88PrimeEvaluationCore.IsSparse` and
`KS01IsolatingWeightCore.IsSparse`. -/
theorem bt88_isSparse_iff_ks01_isSparse {F : Type*} [CommSemiring F] {n T : ℕ}
    (P : MvPolynomial (Fin n) F) :
    BT88PrimeEvaluationCore.IsSparse P T ↔ KS01IsolatingWeightCore.IsSparse P T :=
  Iff.rfl

/-- The finite set of the first `T` Ben-Or–Tiwari prime-power evaluation points
`{(p_0^k, …, p_{n-1}^k) | 0 ≤ k < T}` in `F^n`. -/
noncomputable def bt88PrimePowSet (F : Type) [Semiring F] [DecidableEq F]
    (n T : ℕ) : Finset (Fin n → F) :=
  (Finset.range T).image (primePowPoint F (bt88Primes n))

/-- The Ben-Or–Tiwari hitting set `bt88PrimePowSet F n T` has cardinality at most `T`. -/
theorem bt88PrimePowSet_card_le (F : Type) [Semiring F] [DecidableEq F] (n T : ℕ) :
    (bt88PrimePowSet F n T).card ≤ T := by
  unfold bt88PrimePowSet
  exact le_trans Finset.card_image_le (by simp)

/-- For `n ≥ 1` over a characteristic-zero semiring `F`, the `T` prime-power points are pairwise
distinct, so `(bt88PrimePowSet F n T).card = T`. -/
theorem bt88PrimePowSet_card_eq (F : Type) [Semiring F] [CharZero F] [DecidableEq F]
    {n : ℕ} (hn : 0 < n) (T : ℕ) :
    (bt88PrimePowSet F n T).card = T := by
  unfold bt88PrimePowSet
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro k₁ k₂ h
  have h0 := congrFun h ⟨0, hn⟩
  simp only [primePowPoint, bt88Primes, bt88Prime_zero] at h0
  have hnat : (2 : ℕ) ^ k₁ = (2 : ℕ) ^ k₂ := by
    apply Nat.cast_injective (R := F)
    simpa [Nat.cast_pow] using h0
  exact Nat.pow_right_injective (by norm_num) hnat

/-- **Schwartz–Zippel Interface Bridge (`bt88_isHittingSetFor_sparseAlgCircuits`):**
Over ANY characteristic-zero field `F`, `bt88PrimePowSet F n T` (size `≤ T`) satisfies
`PNP.SchwartzZippelPIT.IsHittingSetFor` for ALL `T`-sparse algebraic circuits `AlgCircuit F n` —
with NO total-degree bound required! -/
theorem bt88_isHittingSetFor_sparseAlgCircuits (F : Type) [Field F] [CharZero F] [DecidableEq F]
    (n T : ℕ) :
    IsHittingSetFor F (bt88PrimePowSet F n T)
      (fun C : AlgCircuit F n => BT88PrimeEvaluationCore.IsSparse C.toMvPoly T) := by
  intro C hC hnz
  have hP : C.toMvPoly ≠ 0 := by
    intro h0
    exact hnz (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr h0)
  have hnotall : ¬ ∀ k < T, evalPrimePow (bt88Primes n) C.toMvPoly k = 0 := by
    intro hall
    exact hP ((bt88_deterministic_sparse_pit_T (bt88Primes_isPrimeTuple n) hC).mpr hall)
  push Not at hnotall
  obtain ⟨k, hk, hne⟩ := hnotall
  refine ⟨primePowPoint F (bt88Primes n) k, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
  · rw [← eval_toMvPoly_eq_eval]
    exact hne

/-- **Black-Box `AlgCircuit` Sparse Interpolation Bridge (`bt88_algCircuit_interpolation`):**
Any `T`-sparse algebraic circuit `C : AlgCircuit F n` over a characteristic-zero field `F` has its
formal polynomial `C.toMvPoly` identically reconstructed from ONLY `2 * T` black-box evaluations
`fun k => C.eval (primePowPoint F (bt88Primes n) k.val)`. -/
theorem bt88_algCircuit_interpolation {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n T : ℕ} (C : AlgCircuit F n) (hT : BT88PrimeEvaluationCore.IsSparse C.toMvPoly T) :
    bt88Interpolate (bt88Primes n) T
      (fun k : Fin (2 * T) => C.eval (primePowPoint F (bt88Primes n) k.val)) = C.toMvPoly := by
  have hseq :
      (fun k : Fin (2 * T) => C.eval (primePowPoint F (bt88Primes n) k.val)) =
        evalSeq (bt88Primes n) C.toMvPoly (2 * T) := by
    ext k
    unfold evalSeq evalPrimePow
    exact (eval_toMvPoly_eq_eval C (primePowPoint F (bt88Primes n) k.val)).symm
  rw [hseq]
  exact bt88Interpolate_eq_self (bt88Primes_isPrimeTuple n) hT

/-- **Black-Box `SigmaPiCircuit` Interpolation & PIT Bridge (`bt88_sigmaPiCircuit_interp_and_pit`):**
Every depth-2 `SigmaPiCircuit F n` (`PNP.KS01DeterministicSparsePITTheorem`) with syntactic
sparsity `C.sparsity ≤ T` over a characteristic-zero field `F` is both zero-tested in `T` queries
and identically reconstructed in `2 * T` queries via Ben-Or–Tiwari. -/
theorem bt88_sigmaPiCircuit_interp_and_pit {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n T : ℕ} (C : SigmaPiCircuit F n) (hT : C.sparsity ≤ T) :
    (bt88BlackBoxPIT (bt88Primes n) T C.eval = true ↔ C.toMvPoly = 0) ∧
    bt88Interpolate (bt88Primes n) T
      (fun k : Fin (2 * T) => C.eval (primePowPoint F (bt88Primes n) k.val)) = C.toMvPoly := by
  have hsp : BT88PrimeEvaluationCore.IsSparse C.toMvPoly T :=
    isSparse_mono ((bt88_isSparse_iff_ks01_isSparse C.toMvPoly).mpr C.isSparse) hT
  have heval_eq : C.eval = fun a => MvPolynomial.eval a C.toMvPoly :=
    funext C.eval_eq_eval_toMvPoly
  refine ⟨?_, ?_⟩
  · rw [heval_eq]
    exact bt88_blackBoxPIT_iff (bt88Primes_isPrimeTuple n) hsp
  · have hseq :
        (fun k : Fin (2 * T) => C.eval (primePowPoint F (bt88Primes n) k.val)) =
          evalSeq (bt88Primes n) C.toMvPoly (2 * T) := by
      ext k
      simp [evalSeq, evalPrimePow, C.eval_eq_eval_toMvPoly]
    rw [hseq]
    exact bt88Interpolate_eq_self (bt88Primes_isPrimeTuple n) hsp

/-- **Depth-4 Bottom-`ΣΠ` Hitting & Interpolation Bridge (`bt88_hits_and_interpolates_depth4BotSum`):**
Every bottom `ΣΠ` gate `B : Depth4BotSum ℚ n` in a depth-4 chasm circuit with `B.terms.length ≤ T`
is hit by `bt88PrimePowSet ℚ n T` (in `T` queries, if nonzero) AND identically reconstructed from
`2 * T` prime-power evaluations via `bt88Interpolate`. -/
theorem bt88_hits_and_interpolates_depth4BotSum {n T : ℕ} (B : Depth4BotSum ℚ n)
    (hT : B.terms.length ≤ T) :
    (B.toMvPoly ≠ 0 → ∃ a ∈ bt88PrimePowSet ℚ n T, MvPolynomial.eval a B.toMvPoly ≠ 0) ∧
    bt88Interpolate (bt88Primes n) T (evalSeq (bt88Primes n) B.toMvPoly (2 * T)) = B.toMvPoly := by
  have hsp : BT88PrimeEvaluationCore.IsSparse B.toMvPoly T :=
    isSparse_mono ((bt88_isSparse_iff_ks01_isSparse B.toMvPoly).mpr (depth4BotSum_isSparse B)) hT
  refine ⟨?_, bt88Interpolate_eq_self (bt88Primes_isPrimeTuple n) hsp⟩
  intro hne
  have hnotall : ¬ ∀ k < T, evalPrimePow (bt88Primes n) B.toMvPoly k = 0 := by
    intro hall
    exact hne ((bt88_deterministic_sparse_pit_T (bt88Primes_isPrimeTuple n) hsp).mpr hall)
  push Not at hnotall
  obtain ⟨k, hk, hval⟩ := hnotall
  exact ⟨primePowPoint ℚ (bt88Primes n) k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩,
    hval⟩

/-! ## Section 2: Quantitative Bit-Length Bounds & Ben-Or–Tiwari vs. Klivans–Spielman Contrast -/

/-- Monomial-value upper and lower magnitude bounds under `bt88Primes n`:
1. Every total-degree-`≤ d` monomial `m` satisfies `monVal (bt88Primes n) m ≤ (bt88Prime (n - 1)) ^ d`,
   so its `k`-th prime-power evaluation is at most `(bt88Prime (n - 1)) ^ (d * k)`.
2. For `n ≥ 1`, the single-variable monomial `X_{n-1}^d` achieves
   `2 ^ (d * k) ≤ (monVal (bt88Primes n) m) ^ k`, witnessing exponential integer value growth
   (and `Ω(d · T)` bit-length) at `k = 2 * T - 1`. -/
theorem bt88_eval_magnitude_bounds {n d k : ℕ} (hn : 0 < n) :
    (∀ m : Fin n →₀ ℕ, (∑ i : Fin n, m i) ≤ d →
      (monVal (bt88Primes n) m) ^ k ≤ (bt88Prime (n - 1)) ^ (d * k)) ∧
    (let mMax : Fin n →₀ ℕ := Finsupp.single ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ d
     2 ^ (d * k) ≤ (monVal (bt88Primes n) mMax) ^ k ∧
     d * k ≤ Nat.log 2 ((monVal (bt88Primes n) mMax) ^ k)) := by
  refine ⟨?_, ?_⟩
  · intro m hdeg
    have hbase : monVal (bt88Primes n) m ≤ (bt88Prime (n - 1)) ^ d := by
      unfold monVal
      calc
        ∏ i : Fin n, (bt88Primes n i) ^ (m i)
            ≤ ∏ i : Fin n, (bt88Prime (n - 1)) ^ (m i) := by
              refine Finset.prod_le_prod fun i _ => ?_
              have hle : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
              exact Nat.pow_le_pow_left (bt88Prime_strictMono.monotone hle) (m i)
        _ = (bt88Prime (n - 1)) ^ (∑ i : Fin n, m i) := by
              rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ (bt88Prime (n - 1)) ^ d :=
              Nat.pow_le_pow_right (bt88Prime_pos (n - 1)) hdeg
    calc
      (monVal (bt88Primes n) m) ^ k
          ≤ ((bt88Prime (n - 1)) ^ d) ^ k := Nat.pow_le_pow_left hbase k
      _ = (bt88Prime (n - 1)) ^ (d * k) := (pow_mul _ d k).symm
  · dsimp only
    let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
    have hval : monVal (bt88Primes n) (Finsupp.single iLast d) = (bt88Prime (n - 1)) ^ d := by
      rw [monVal_single]
      rfl
    have h2le : 2 ≤ bt88Prime (n - 1) := bt88Prime_two_le (n - 1)
    have hpow : 2 ^ (d * k) ≤ (monVal (bt88Primes n) (Finsupp.single iLast d)) ^ k := by
      rw [hval, ← pow_mul]
      exact Nat.pow_le_pow_left h2le (d * k)
    refine ⟨hpow, ?_⟩
    exact (Nat.le_log_iff_pow_le (by norm_num)
      (Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos _) hpow))).mpr hpow

/-- **Ben-Or–Tiwari (1988) vs. Klivans–Spielman (2001) Formal Trade-Off Theorem
(`bt88_vs_ks01_sparse_pit_contrast`):**
Unites the complementary strengths and boundaries of both deterministic sparse black-box paradigms:
1. **Ben-Or–Tiwari (`CharZero`):** `T`-query degree-independent PIT (`bt88PrimePowSet` of size
   `≤ T`) and exact `2 T`-query full interpolation (`bt88Interpolate`), with `Ω(d · T)` bit-length
   prime-power evaluations and universal failure over every prime field `ZMod q`.
2. **Klivans–Spielman (any integral domain):** `poly(n, d, s)`-query PIT over ANY integral domain
   `R` with sufficiently large grid `S` (including finite fields `ZMod q` when `ks01GeomUniDegBound
   n d s < q`!). -/
theorem bt88_vs_ks01_sparse_pit_contrast :
    -- (1) Ben-Or–Tiwari: `T`-query degree-independent hitting set & `2T`-query full interpolation
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] (n T : ℕ),
      (bt88PrimePowSet F n T).card ≤ T ∧
      IsHittingSetFor F (bt88PrimePowSet F n T)
        (fun C : AlgCircuit F n => BT88PrimeEvaluationCore.IsSparse C.toMvPoly T) ∧
      ∀ P : MvPolynomial (Fin n) F, BT88PrimeEvaluationCore.IsSparse P T →
        bt88Interpolate (bt88Primes n) T (evalSeq (bt88Primes n) P (2 * T)) = P) ∧
    -- (2) Ben-Or–Tiwari characteristic barrier: fails over EVERY prime field `ZMod q`
    (∀ (n q : ℕ) [Fact q.Prime], 0 < n →
      ∃ P : MvPolynomial (Fin n) (ZMod q),
        P ≠ 0 ∧ BT88PrimeEvaluationCore.IsSparse P 2 ∧
        ∀ k : ℕ, evalPrimePow (bt88Primes n) P k = 0) ∧
    -- (3) Klivans–Spielman: succeeds over ANY prime field `ZMod q` with `ks01GeomUniDegBound < q`
    (∀ (n d s q : ℕ) [Fact q.Prime] {P : MvPolynomial (Fin n) (ZMod q)},
      P ≠ 0 → KS01IsolatingWeightCore.IsSparse P s → IsTotalDegLe P d →
      ks01GeomUniDegBound n d s < q →
      ∃ a ∈ ks01SparseHittingSet n d s (Finset.univ : Finset (ZMod q)),
        MvPolynomial.eval a P ≠ 0) ∧
    -- (4) Ben-Or–Tiwari evaluation bit-length lower bound `d * k ≤ log₂((monVal mMax)^k)`
    (∀ (n d k : ℕ) (hn : 0 < n),
      let mMax : Fin n →₀ ℕ := Finsupp.single ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ d
      d * k ≤ Nat.log 2 ((monVal (bt88Primes n) mMax) ^ k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ _ _ n T
    exact ⟨bt88PrimePowSet_card_le F n T,
      bt88_isHittingSetFor_sparseAlgCircuits F n T,
      fun P hT => bt88Interpolate_eq_self (bt88Primes_isPrimeTuple n) hT⟩
  · intro n q _ hn
    obtain ⟨m₁, m₂, _, _, hne, hsp, hvan⟩ := bt88_char_pos_pit_failure (q := q) hn (bt88Primes n)
    exact ⟨MvPolynomial.monomial m₁ 1 - MvPolynomial.monomial m₂ 1, hne, hsp, hvan⟩
  · intro n d s q _ P hP hs hd hq
    have hcard : ks01GeomUniDegBound n d s < (Finset.univ : Finset (ZMod q)).card := by
      simpa [ZMod.card] using hq
    exact ks01_hitting_set_complete hP hs hd hcard
  · intro n d k hn
    exact (bt88_eval_magnitude_bounds (n := n) (d := d) (k := k) hn).2.2

end PublishedBridges

/-! ## Section 3: Four-Pillar Capstone Atlas Predicates & Master Theorem -/

section FourPillarAtlas

/-- **Pillar 1 (`PrimeEvaluationAndFTACore`):**
Canonical prime-tuple strict monotonicity, Fundamental Theorem of Arithmetic monomial injectivity,
computable prime-factorization exponent decoding, and the exact power-sum evaluation identity. -/
def PrimeEvaluationAndFTACore : Prop :=
  (∀ n : ℕ, StrictMono (bt88Primes n) ∧ IsPrimeTuple (bt88Primes n)) ∧
  (∀ {n : ℕ} {p : Fin n → ℕ}, IsPrimeTuple p →
    ∀ m : Fin n →₀ ℕ, decodeMonomial p (monVal p m) = m) ∧
  (∀ {n : ℕ} {p : Fin n → ℕ}, IsPrimeTuple p →
    ∀ m₁ m₂ : Fin n →₀ ℕ, monVal p m₁ = monVal p m₂ ↔ m₁ = m₂) ∧
  (∀ (F : Type) [CommSemiring F] {n : ℕ} (p : Fin n → ℕ)
      (P : MvPolynomial (Fin n) F) (k : ℕ),
    evalPrimePow p P k = ∑ m ∈ P.support, P.coeff m * (monVal p m : F) ^ k)

/-- Proof of Pillar 1 (`primeEvaluationAndFTACore`). -/
theorem primeEvaluationAndFTACore : PrimeEvaluationAndFTACore :=
  ⟨fun n => ⟨bt88Primes_strictMono n, bt88Primes_isPrimeTuple n⟩,
   fun hp m => decodeMonomial_monVal hp m,
   fun hp m₁ m₂ => bt88_monVal_eq_iff hp m₁ m₂,
   fun _ _ _ p P k => bt88_eval_prime_powers p P k⟩

/-- **Pillar 2 (`HankelRankAndPronyLocator`):**
Exact Vandermonde–diagonal Hankel factorization, square determinant formula, rank = sparsity
criterion, computable sparsity recovery, and Prony's monomial-locator polynomial uniqueness and
exact root set theorem. -/
def HankelRankAndPronyLocator : Prop :=
  (∀ (F : Type) [CommRing F] {t : ℕ} (c v : Fin t → F) (r : ℕ),
    hankelMat (powerSumSeq c v) r = (rectVand v r)ᵀ * Matrix.diagonal c * rectVand v r) ∧
  (∀ (F : Type) [CommRing F] {t : ℕ} (c v : Fin t → F),
    (hankelMat (powerSumSeq c v) t).det =
      (∏ j : Fin t, c j) * (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2) ∧
  (∀ (F : Type) [CommRing F] [IsDomain F] {t r : ℕ} {c v : Fin t → F},
    (∀ j, c j ≠ 0) → Function.Injective v → t ≤ r →
    (hankelMat (powerSumSeq c v) r).rank = t) ∧
  (∀ (F : Type) [CommRing F] [IsDomain F] [DecidableEq F] {t T : ℕ} {c v : Fin t → F},
    (∀ j, c j ≠ 0) → Function.Injective v → t ≤ T →
    recoverSparsity (powerSumSeq c v) T = t) ∧
  (∀ (F : Type) [Field F] [DecidableEq F] {t : ℕ} {c v : Fin t → F},
    (∀ j, c j ≠ 0) → Function.Injective v →
    let a := powerSumSeq c v
    (∀ lam : Fin t → F, (hankelMat a t).mulVec lam = hankelNegTail a t ↔ lam = locatorCoeffs v) ∧
    recoveredLocatorPoly a t = locatorPoly v ∧
    (recoveredLocatorPoly a t).roots.toFinset = Finset.univ.image v)

/-- Proof of Pillar 2 (`hankelRankAndPronyLocator`). -/
theorem hankelRankAndPronyLocator : HankelRankAndPronyLocator := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ t c v r
    exact bt88_hankel_eq_vandermonde_mul_diag c v r
  · intro F _ t c v
    exact bt88_hankel_det_explicit c v
  · intro F _ _ t r c v hc hv hle
    exact bt88_hankel_rank_eq_sparsity hc hv hle
  · intro F _ _ _ t T c v hc hv hT
    exact bt88_recoverSparsity_eq hc hv T hT
  · intro F _ _ t c v hc hv
    have h := bt88_locator_poly_unique_and_roots hc hv
    exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩

/-- **Pillar 3 (`DeterministicSparseInterpolationAndSharpness`):**
Vandermonde coefficient recovery, full `2 T`-query `bt88Interpolate` exact reconstruction, sharp
`T`-query deterministic sparse PIT, concrete 3-variable 3-sparse `ℚ` witness, unconditional
`T - 1` / `2 T - 1` query-count sharpness, and prime-field `ZMod q` collapse. -/
def DeterministicSparseInterpolationAndSharpness : Prop :=
  (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] {n T : ℕ}
      {p : Fin n → ℕ}, IsPrimeTuple p → ∀ {P : MvPolynomial (Fin n) F},
    BT88PrimeEvaluationCore.IsSparse P T →
    bt88Interpolate p T (evalSeq p P (2 * T)) = P ∧
    (∀ Q : MvPolynomial (Fin n) F, BT88PrimeEvaluationCore.IsSparse Q T →
      evalSeq p Q (2 * T) = evalSeq p P (2 * T) → Q = P)) ∧
  (∀ (F : Type) [CommRing F] [IsDomain F] [CharZero F] {n T : ℕ}
      {p : Fin n → ℕ}, IsPrimeTuple p → ∀ {P : MvPolynomial (Fin n) F},
    BT88PrimeEvaluationCore.IsSparse P T →
    (P = 0 ↔ ∀ k < T, evalPrimePow p P k = 0)) ∧
  ((hankelMat (evalPrimePow (bt88Primes 3) witnessPoly) 3).det = -234169928782020 ∧
    bt88Interpolate (bt88Primes 3) 3 (evalSeq (bt88Primes 3) witnessPoly 6) = witnessPoly) ∧
  (∀ (F : Type) [CommRing F] [IsDomain F] [CharZero F] {n T : ℕ},
      0 < n → 1 ≤ T → ∀ {p : Fin n → ℕ}, IsPrimeTuple p →
    (∃ P : MvPolynomial (Fin n) F,
      P ≠ 0 ∧ BT88PrimeEvaluationCore.IsSparse P T ∧ ∀ k < T - 1, evalPrimePow p P k = 0) ∧
    (∃ P₁ P₂ : MvPolynomial (Fin n) F,
      P₁ ≠ P₂ ∧ BT88PrimeEvaluationCore.IsSparse P₁ T ∧ BT88PrimeEvaluationCore.IsSparse P₂ T ∧
      ∀ k < 2 * T - 1, evalPrimePow p P₁ k = evalPrimePow p P₂ k)) ∧
  (∀ (n q : ℕ) [Fact q.Prime], 0 < n →
    ∃ P : MvPolynomial (Fin n) (ZMod q),
      P ≠ 0 ∧ BT88PrimeEvaluationCore.IsSparse P 2 ∧
      ∀ k : ℕ, evalPrimePow (bt88Primes n) P k = 0)

/-- Proof of Pillar 3 (`deterministicSparseInterpolationAndSharpness`). -/
theorem deterministicSparseInterpolationAndSharpness :
    DeterministicSparseInterpolationAndSharpness := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ n T p hp P hT
    have h := bt88_deterministic_sparse_interpolation hp hT
    exact ⟨h.1, h.2.1⟩
  · intro F _ _ _ n T p hp P hT
    exact bt88_deterministic_sparse_pit_T hp hT
  · have hw := bt88_concrete_witness_end_to_end
    exact ⟨hw.1, hw.2.2.2.2.2⟩
  · intro F _ _ _ n T hn hT p hp
    exact ⟨bt88_pit_query_count_sharp hn hT hp, bt88_interp_query_count_sharp hn hT hp⟩
  · intro n q _ hn
    obtain ⟨m₁, m₂, _, _, hne, hsp, hvan⟩ := bt88_char_pos_pit_failure (q := q) hn (bt88Primes n)
    exact ⟨MvPolynomial.monomial m₁ 1 - MvPolynomial.monomial m₂ 1, hne, hsp, hvan⟩

/-- **Pillar 4 (`PublishedAlgebraicAndBarrierBridges`):**
Live bridges connecting Ben-Or–Tiwari sparse interpolation and PIT into:
1. `PNP.SchwartzZippelAndPITCore.IsHittingSetFor` for sparse `AlgCircuit`s;
2. `PNP.KS01DeterministicSparsePITTheorem` & `PNP.SparseIdentityTestingKS01Atlas` (formal
   Ben-Or–Tiwari vs. Klivans–Spielman contrast + `SigmaPiCircuit` interpolation + full KS01 atlas);
3. `PNP.AlgebraicChasmAndVPBarrierAtlas` & `PNP.IdealProofSystemAndValiant` (`Depth4BotSum`
   reconstruction, `VP ⊆ VNP`, `permanent_in_vnp`, `algCircuit_depth_reduction_cascade`);
4. `PNP.GrandBarrierSynthesis` (`unconditional_constructive_separations_choice_free`). -/
def PublishedAlgebraicAndBarrierBridges : Prop :=
  (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] (n T : ℕ),
    IsHittingSetFor F (bt88PrimePowSet F n T)
      (fun C : AlgCircuit F n => BT88PrimeEvaluationCore.IsSparse C.toMvPoly T) ∧
    ∀ C : AlgCircuit F n, BT88PrimeEvaluationCore.IsSparse C.toMvPoly T →
      bt88Interpolate (bt88Primes n) T
        (fun k : Fin (2 * T) => C.eval (primePowPoint F (bt88Primes n) k.val)) = C.toMvPoly) ∧
  (IsolatingWeightVectors ∧ ExplicitPolySizeHittingSet ∧
    BlackBoxSparseAndProductPIT ∧ PublishedAlgebraicBridges) ∧
  (∀ {n T : ℕ} (B : Depth4BotSum ℚ n), B.terms.length ≤ T →
    (B.toMvPoly ≠ 0 → ∃ a ∈ bt88PrimePowSet ℚ n T, MvPolynomial.eval a B.toMvPoly ≠ 0) ∧
    bt88Interpolate (bt88Primes n) T (evalSeq (bt88Primes n) B.toMvPoly (2 * T)) = B.toMvPoly) ∧
  ((∀ (R : Type) [CommRing R] (P : PolyFamily R), InVP R P → InVNP R P) ∧
    InVNP ℚ (permanentFamily ℚ)) ∧
  (∀ {n : ℕ} (C : AlgCircuit ℚ n), C.WellFormed = true →
    ∀ (d : ℕ), C.toMvPoly.IsHomogeneous d →
    ∃ D4 : Depth4SPSP ℚ n,
      D4.IsHomogeneous d ∧
      D4.HasFaninBounds (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) ∧
      D4.size ≤ (C.numGates + d + 2) ^ (180 * (Nat.sqrt d + 1)) ∧
      D4.toMvPoly = C.toMvPoly) ∧
  (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)

/-- Proof of Pillar 4 (`publishedAlgebraicAndBarrierBridges`). -/
theorem publishedAlgebraicAndBarrierBridges : PublishedAlgebraicAndBarrierBridges := by
  refine ⟨?_, sparse_identity_testing_ks01_atlas, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ n T
    exact ⟨bt88_isHittingSetFor_sparseAlgCircuits F n T,
      fun C hC => bt88_algCircuit_interpolation C hC⟩
  · intro n T B hT
    exact bt88_hits_and_interpolates_depth4BotSum B hT
  · exact ⟨fun _ _ _ h => inVP_subset_inVNP h, permanent_in_vnp ℚ⟩
  · intro n C hWF d hhom
    have hc := algCircuit_depth_reduction_cascade C hWF d hhom
    exact ⟨_, hc.2.1.1, hc.2.1.2.1, hc.2.1.2.2.1, hc.2.1.2.2.2⟩
  · exact unconditional_constructive_separations_choice_free.2.1

/-- **Four-Pillar Ben-Or–Tiwari (STOC 1988) Sparse Polynomial Interpolation Capstone Atlas
(`sparse_poly_interp_bt88_atlas`):**
Jointly establishes `PrimeEvaluationAndFTACore`, `HankelRankAndPronyLocator`,
`DeterministicSparseInterpolationAndSharpness`, and `PublishedAlgebraicAndBarrierBridges`. -/
theorem sparse_poly_interp_bt88_atlas :
    PrimeEvaluationAndFTACore ∧
    HankelRankAndPronyLocator ∧
    DeterministicSparseInterpolationAndSharpness ∧
    PublishedAlgebraicAndBarrierBridges :=
  ⟨primeEvaluationAndFTACore, hankelRankAndPronyLocator,
   deterministicSparseInterpolationAndSharpness, publishedAlgebraicAndBarrierBridges⟩

end FourPillarAtlas

end PNP.SparsePolyInterpBenOrTiwari88Atlas
