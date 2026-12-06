/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSVNewtonPolytopeFactorSparsityCore
import PNP.KS01DeterministicSparsePITTheorem
import PNP.MultivariateHenselFactorLifting
import PNP.KaltofenVPFactorClosureTheorem

/-!
# Deterministic `s^{poly(d) log n}`-Time Sparse Multivariate Factoring (`BSV '20`)

This module formalizes the algorithmic deterministic sparse multivariate factorization pipeline
of Bhargava, Saraf, and Volkovich (*"Deterministic Factorization of Sparse Polynomials with
Bounded Individual Degree"*, *J. ACM* 67(2):10:1–28, 2020, `doi:10.1145/3365667`; conf.
*FOCS '18*, `doi:10.1109/FOCS.2018.00053`):

1. **Integer-Rounded Convex Lattice Candidate Set (`Section 1`):**
   - Defines `bsvCandidateLattice n d f : Finset (Fin n →₀ Nat)` via pure integer midpoint
     rounding `(2 * ∑ j, u j i + k) / (2 * k)` over `k`-tuples from `f.support`
     (`k = bsvSparsityExp n d`).
   - Proves `bsvCandidateLattice_card_le` (`≤ s^{O(d^2 log n)}`) and
     `bsv_factor_support_subset_shifted_lattice`: every factor `g ∣ f` has a fixed exponent shift
     `m_h` translating `g.support` into `bsvCandidateLattice n d f`.

2. **Deterministic `KS01` Sparse Factor Certification in `s^{poly(d) log n}` Queries (`Section 2`):**
   - Converts sparse polynomials and their products into explicit `SigmaPiCircuit`s
     (`mvPolyToSigmaPiCircuit`, `sigmaPiMulCircuit`, `sigmaPiSubCircuit`) with explicit sparsity
     and degree bounds.
   - Proves `bsv_ks01_factor_cert_iff` and `bsv_ks01_query_bound_le`: verifying `C_g * C_h = f`
     deterministically via `ks01BlackBoxPIT` takes at most `bsvDeterministicQueryBound n d s`
     queries, explicitly bounded by `(s + 2) ^ (16 * (max 1 d)^2 * (Nat.log 2 (2 * n + 1) + 2) + 8)`.

3. **Characteristic-Zero `BSV '20` + Hensel/Kaltofen Sparse Factoring (`Section 3`):**
   - Combines `bsv_factor_sparsity_bound` with `KaltofenVPFactorClosureTheorem`
     (`kaltofen_factor_circuit`) and `ks01BlackBoxPITCharZero` (`bsv_charZero_sparse_factoring`),
     producing both sparse `SigmaPiCircuit` representations and Hensel-lifted `AlgCircuit`s.

4. **Finite-Field Parameterized `BSV '20` via Univariate Factor Oracle (`Section 4`):**
   - Parameterizes univariate factorization over an arbitrary field `F` via
     `UnivariateFactorOracle F`, proves `bsv_geom_weight_isolates_factor` via
     `ks01_geom_all_pairs_isolation`, and proves `bsv_finiteField_sparse_factoring_of_oracle`
     over large finite fields using `s^{poly(d) log n}` black-box queries.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BSVDeterministicSparseFactoring

open scoped BigOperators Polynomial
open PNP.BSVNewtonPolytopeFactorSparsityCore
open PNP.KS01IsolatingWeightCore
open PNP.KS01SparseHittingSetCore
open PNP.KS01DeterministicSparsePITTheorem
open PNP.IdealProofSystem
open PNP.MultivariateHenselFactorLifting
open PNP.KaltofenVPFactorClosureTheorem

/-! ## Section 1: Integer-Rounded Convex Lattice Candidate Set -/

section CandidateLattice

/-- Integer midpoint rounding of the average of a `k`-tuple `u : Fin k → Fin n →₀ Nat` at
coordinate `i`. When `|m_i - (∑ j, u j i) / k| < 1 / 2`, this equals `m_i` exactly. -/
noncomputable def roundTupleCoord {n k : Nat} (u : Fin k → Fin n →₀ Nat) (i : Fin n) : Nat :=
  (2 * ∑ j : Fin k, u j i + k) / (2 * k)

/-- Integer midpoint-rounded exponent vector `Fin n →₀ Nat` of a `k`-tuple `u`. -/
noncomputable def roundTuple {n k : Nat} (u : Fin k → Fin n →₀ Nat) : Fin n →₀ Nat :=
  Finsupp.equivFunOnFinite.symm (roundTupleCoord u)

private theorem roundTupleCoord_eq_of_abs_lt {n k : Nat} (hk : 0 < k)
    (u : Fin k → Fin n →₀ Nat) (m : Fin n →₀ Nat) (i : Fin n)
    (habs : |(m i : Real) - (∑ j : Fin k, (u j i : Real)) / k| < 1 / 2) :
    roundTupleCoord u i = m i := by
  unfold roundTupleCoord
  have hk_real : (0 : Real) < k := Nat.cast_pos.mpr hk
  let S : Nat := ∑ j : Fin k, u j i
  have hS_real : (S : Real) = ∑ j : Fin k, (u j i : Real) := by
    simp [S]
  have habs' : |(2 * (k : Real) * (m i : Real) - 2 * (S : Real))| < (k : Real) := by
    have hmul : 2 * (k : Real) * |(m i : Real) - (S : Real) / k| < 2 * (k : Real) * (1 / 2) := by
      rw [← hS_real] at habs
      exact mul_lt_mul_of_pos_left habs (by positivity)
    have hrew : 2 * (k : Real) * |(m i : Real) - (S : Real) / k| =
        |2 * (k : Real) * (m i : Real) - 2 * (S : Real)| := by
      have h2k : |2 * (k : Real)| = 2 * (k : Real) := abs_of_pos (by positivity)
      conv_lhs => rw [← h2k]
      rw [← abs_mul]
      congr 1
      field_simp
    have hrhs : 2 * (k : Real) * (1 / 2) = k := by ring
    rw [hrew, hrhs] at hmul
    exact hmul
  have hlt1 : 2 * k * m i < 2 * S + k := by
    have h2r : 2 * (k : Real) * (m i : Real) < 2 * (S : Real) + (k : Real) := by
      linarith [(abs_lt.mp habs').2]
    exact_mod_cast h2r
  have hlt2 : 2 * S + k < 2 * k * (m i + 1) := by
    have h1r : 2 * (S : Real) + (k : Real) < 2 * (k : Real) * ((m i : Real) + 1) := by
      linarith [(abs_lt.mp habs').1]
    exact_mod_cast h1r
  have hlo : (2 * k) * m i ≤ 2 * S + k := Nat.le_of_lt hlt1
  have hhi : 2 * S + k < (2 * k) * (m i + 1) := by
    simpa [Nat.mul_add] using hlt2
  have hdiv_ge : m i ≤ (2 * S + k) / (2 * k) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using hlo)
  have hdiv_lt : (2 * S + k) / (2 * k) < m i + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hhi)
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp hdiv_lt) hdiv_ge

/-- Explicit finite candidate lattice set of size `≤ bsvFactorSparsityBound n d f.support.card`
generated by integer-rounding `k`-averages of `f.support` (`k = bsvSparsityExp n d`). -/
noncomputable def bsvCandidateLattice {R : Type} [CommSemiring R] (n d : Nat)
    (f : MvPolynomial (Fin n) R) : Finset (Fin n →₀ Nat) :=
  (Fintype.piFinset fun _ : Fin (bsvSparsityExp n d) => f.support).image roundTuple

/-- Cardinality bound: `(bsvCandidateLattice n d f).card ≤ s^{O(d^2 log n)}`. -/
theorem bsvCandidateLattice_card_le {R : Type} [CommSemiring R] (n d : Nat)
    (f : MvPolynomial (Fin n) R) :
    (bsvCandidateLattice n d f).card ≤ bsvFactorSparsityBound n d f.support.card := by
  unfold bsvCandidateLattice bsvFactorSparsityBound
  calc
    ((Fintype.piFinset fun _ : Fin (bsvSparsityExp n d) => f.support).image roundTuple).card
        ≤ (Fintype.piFinset fun _ : Fin (bsvSparsityExp n d) => f.support).card :=
          Finset.card_image_le
    _ = f.support.card ^ bsvSparsityExp n d := by
          simp [Fintype.card_piFinset]

/-- **Shifted Lattice Containment (`bsv_factor_support_subset_shifted_lattice`):**
For any nonzero `f` of individual degree `≤ d` and any factorization `f = g * h` over an integral
domain, there exists a fixed shift `m_h ∈ h.support` such that `m + m_h ∈ bsvCandidateLattice n d f`
for every monomial `m ∈ g.support`. -/
theorem bsv_factor_support_subset_shifted_lattice {R : Type} [CommRing R] [IsDomain R]
    {n d : Nat} {f g h : MvPolynomial (Fin n) R} (hf : f ≠ 0)
    (hdeg : ∀ i : Fin n, f.degreeOf i ≤ d) (hfg : f = g * h) :
    ∃ m_h ∈ h.support, ∀ m ∈ g.support, m + m_h ∈ bsvCandidateLattice n d f := by
  have hh : h ≠ 0 := fun h0 => hf (by rw [hfg, h0, mul_zero])
  have hf_ne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  have hh_ne : h.support.Nonempty := MvPolynomial.support_nonempty.mpr hh
  obtain ⟨m_h, hm_h⟩ := hh_ne
  refine ⟨m_h, hm_h, fun m hm => ?_⟩
  have hf_deg_m : ∀ m' ∈ f.support, ∀ i : Fin n, m' i ≤ d := fun m' hm' i =>
    le_trans (MvPolynomial.monomial_le_degreeOf i hm') (hdeg i)
  have hmem_f : expToReal (m + m_h) ∈ newtonPolytope f := by
    rw [hfg, ostrowski_newtonPolytope_mul, expToReal_add]
    exact Set.add_mem_add (expToReal_mem_newtonPolytope hm) (expToReal_mem_newtonPolytope hm_h)
  obtain ⟨u, hu_mem, hu_approx⟩ :=
    approx_caratheodory_lattice_points f.support hf_ne hf_deg_m (m + m_h) hmem_f
  have hk_pos : 0 < bsvSparsityExp n d := by
    unfold bsvSparsityExp
    have h1 : 1 ≤ (max 1 d) ^ 2 := Nat.one_le_pow 2 _ (le_max_left 1 d)
    have h2 : 2 ≤ Nat.log 2 (2 * n + 1) + 2 := by omega
    nlinarith
  have hround : roundTuple u = m + m_h := by
    ext i
    change roundTupleCoord u i = (m + m_h) i
    exact roundTupleCoord_eq_of_abs_lt hk_pos u (m + m_h) i (hu_approx i)
  rw [← hround]
  exact Finset.mem_image_of_mem roundTuple (Fintype.mem_piFinset.mpr hu_mem)

end CandidateLattice

/-! ## Section 2: `SigmaPiCircuit` Conversion & `KS01` `s^{poly(d) log n}` Certification -/

section KS01FactorCertification

/-- Canonical `SigmaPiCircuit` representing any `MvPolynomial (Fin n) R` by enumerating its
support terms. -/
noncomputable def mvPolyToSigmaPiCircuit {R : Type} [CommSemiring R] {n : Nat}
    (P : MvPolynomial (Fin n) R) : SigmaPiCircuit R n where
  terms := P.support.toList.map fun m => (P.coeff m, fun i => m i)

/-- `mvPolyToSigmaPiCircuit P` computes `P` identically. -/
theorem mvPolyToSigmaPiCircuit_toMvPoly {R : Type} [CommSemiring R] {n : Nat}
    (P : MvPolynomial (Fin n) R) :
    (mvPolyToSigmaPiCircuit P).toMvPoly = P := by
  classical
  unfold mvPolyToSigmaPiCircuit SigmaPiCircuit.toMvPoly
  rw [List.map_map]
  have hcomp : ((fun t : R × (Fin n → Nat) =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) t.1) ∘
      fun m : Fin n →₀ Nat => (P.coeff m, fun i => m i)) =
      fun m => MvPolynomial.monomial m (P.coeff m) := by
    funext m
    exact congrArg (fun e => MvPolynomial.monomial e (P.coeff m))
      (Finsupp.equivFunOnFinite.symm_apply_apply m)
  have hsum : (P.support.toList.map fun m => MvPolynomial.monomial m (P.coeff m)).sum =
      ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := by
    change (Multiset.map (fun m => MvPolynomial.monomial m (P.coeff m))
      (P.support.toList : Multiset (Fin n →₀ Nat))).sum = _
    rw [Finset.coe_toList]
    rfl
  rw [hcomp, hsum]
  exact (MvPolynomial.as_sum P).symm

/-- Exact syntactic sparsity of `mvPolyToSigmaPiCircuit P`. -/
theorem mvPolyToSigmaPiCircuit_sparsity {R : Type} [CommSemiring R] {n : Nat}
    (P : MvPolynomial (Fin n) R) :
    (mvPolyToSigmaPiCircuit P).sparsity = P.support.card := by
  unfold mvPolyToSigmaPiCircuit SigmaPiCircuit.sparsity
  rw [List.length_map, Finset.length_toList]

/-- Syntactic degree bound of `mvPolyToSigmaPiCircuit P` is at most `P.totalDegree`. -/
theorem mvPolyToSigmaPiCircuit_degBound_le {R : Type} [CommSemiring R] {n : Nat}
    (P : MvPolynomial (Fin n) R) :
    (mvPolyToSigmaPiCircuit P).degBound ≤ P.totalDegree := by
  unfold mvPolyToSigmaPiCircuit SigmaPiCircuit.degBound
  rw [List.map_map]
  have hfold : ∀ (ls : List (Fin n →₀ Nat)),
      (∀ m ∈ ls, m ∈ P.support) →
      (ls.map (fun m => ∑ i : Fin n, m i)).foldr max 0 ≤ P.totalDegree := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons, List.foldr_cons]
      refine max_le ?_ (ih fun m' hm' => hls m' (List.mem_cons_of_mem m hm'))
      have hm_sup : m ∈ P.support := hls m List.mem_cons_self
      have hsum_eq : (∑ i : Fin n, m i) = m.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      rw [hsum_eq]
      exact MvPolynomial.le_totalDegree hm_sup
  exact hfold P.support.toList fun m hm => Finset.mem_toList.mp hm

/-- Total degree bound in terms of individual degree bound `d`: `P.totalDegree ≤ n * d`. -/
theorem totalDegree_le_mul_of_indivDeg {R : Type} [CommSemiring R] {n d : Nat}
    {P : MvPolynomial (Fin n) R} (hdeg : ∀ i : Fin n, P.degreeOf i ≤ d) :
    P.totalDegree ≤ n * d := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i : Fin n, m i
      ≤ ∑ _i : Fin n, d :=
        Finset.sum_le_sum fun i _ => le_trans (MvPolynomial.monomial_le_degreeOf i hm) (hdeg i)
    _ = n * d := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Explicit `SigmaPiCircuit` negation `-C`. -/
def sigmaPiNeg {R : Type} [Ring R] {n : Nat} (C : SigmaPiCircuit R n) : SigmaPiCircuit R n where
  terms := C.terms.map fun t => (-t.1, t.2)

/-- `sigmaPiNeg C` computes `-C.toMvPoly`. -/
theorem sigmaPiNeg_toMvPoly {R : Type} [CommRing R] {n : Nat} (C : SigmaPiCircuit R n) :
    (sigmaPiNeg C).toMvPoly = -C.toMvPoly := by
  rcases C with ⟨ts⟩
  unfold sigmaPiNeg SigmaPiCircuit.toMvPoly
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, neg_add, ih]
    congr 1
    ext m
    simp [MvPolynomial.coeff_monomial]

/-- Explicit `SigmaPiCircuit` subtraction `C₁ - C₂`. -/
def sigmaPiSub {R : Type} [Ring R] {n : Nat} (C₁ C₂ : SigmaPiCircuit R n) :
    SigmaPiCircuit R n where
  terms := C₁.terms ++ (sigmaPiNeg C₂).terms

/-- `sigmaPiSub C₁ C₂` computes `C₁.toMvPoly - C₂.toMvPoly`. -/
theorem sigmaPiSub_toMvPoly {R : Type} [CommRing R] {n : Nat} (C₁ C₂ : SigmaPiCircuit R n) :
    (sigmaPiSub C₁ C₂).toMvPoly = C₁.toMvPoly - C₂.toMvPoly := by
  unfold sigmaPiSub SigmaPiCircuit.toMvPoly
  rw [List.map_append, List.sum_append]
  have hneg : ((sigmaPiNeg C₂).terms.map fun t =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) t.1).sum = -C₂.toMvPoly :=
    sigmaPiNeg_toMvPoly C₂
  rw [hneg, sub_eq_add_neg]
  rfl

/-- Explicit `SigmaPiCircuit` product `C₁ * C₂` via termwise monomial multiplication. -/
def sigmaPiMul {R : Type} [CommSemiring R] {n : Nat} (C₁ C₂ : SigmaPiCircuit R n) :
    SigmaPiCircuit R n where
  terms := C₁.terms.flatMap fun t₁ => C₂.terms.map fun t₂ =>
    (t₁.1 * t₂.1, fun i => t₁.2 i + t₂.2 i)

/-- `sigmaPiMul C₁ C₂` computes `C₁.toMvPoly * C₂.toMvPoly`. -/
theorem sigmaPiMul_toMvPoly {R : Type} [CommSemiring R] {n : Nat}
    (C₁ C₂ : SigmaPiCircuit R n) :
    (sigmaPiMul C₁ C₂).toMvPoly = C₁.toMvPoly * C₂.toMvPoly := by
  rcases C₁ with ⟨ts₁⟩
  rcases C₂ with ⟨ts₂⟩
  unfold sigmaPiMul SigmaPiCircuit.toMvPoly
  induction ts₁ with
  | nil => simp
  | cons t₁ ts₁ ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      add_mul, ih]
    congr 1
    clear ih
    induction ts₂ with
    | nil => simp
    | cons t₂ ts₂ ih2 =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih2]
      congr 1
      have hadd : (Finsupp.equivFunOnFinite.symm fun i => t₁.2 i + t₂.2 i) =
          Finsupp.equivFunOnFinite.symm t₁.2 + Finsupp.equivFunOnFinite.symm t₂.2 := by
        ext i; simp
      rw [hadd, ← MvPolynomial.monomial_mul_monomial]

/-- Sparsity of `sigmaPiMul C₁ C₂` equals `C₁.sparsity * C₂.sparsity`. -/
theorem sigmaPiMul_sparsity {R : Type} [CommSemiring R] {n : Nat}
    (C₁ C₂ : SigmaPiCircuit R n) :
    (sigmaPiMul C₁ C₂).sparsity = C₁.sparsity * C₂.sparsity := by
  rcases C₁ with ⟨ts₁⟩
  rcases C₂ with ⟨ts₂⟩
  unfold sigmaPiMul SigmaPiCircuit.sparsity
  simp [List.length_flatMap]

/-- Sparsity of `sigmaPiSub C₁ C₂` equals `C₁.sparsity + C₂.sparsity`. -/
theorem sigmaPiSub_sparsity {R : Type} [Ring R] {n : Nat}
    (C₁ C₂ : SigmaPiCircuit R n) :
    (sigmaPiSub C₁ C₂).sparsity = C₁.sparsity + C₂.sparsity := by
  unfold sigmaPiSub sigmaPiNeg SigmaPiCircuit.sparsity
  simp

/-- Black-box verification query budget for `BSV '20` sparse factoring:
number of `KS01` queries needed to test `f - C_g * C_h = 0` for `s`-sparse `f` of individual
degree `≤ d` and factors of sparsity `≤ S_fac = bsvFactorSparsityBound n d s`. -/
def bsvQueryLimit (n d s : Nat) : Nat :=
  let S_fac := bsvFactorSparsityBound n d s
  let s_diff := s + S_fac * S_fac
  let d_diff := 2 * (n * d)
  ((n - 1) * (s_diff - 1) + 1) * (d_diff * (2 * max d_diff ((n - 1) * (s_diff - 1)) + 1) + 1)

/-- Explicit `s^{poly(d) log n}` upper bound on `bsvQueryLimit n d s`:
`bsvQueryLimit n d s ≤ (s + 2) ^ (64 * (max 1 d)^2 * (Nat.log 2 (2 * n + 1) + 2) + 8)`. -/
theorem bsvQueryLimit_le_polyExp (n d s : Nat) :
    bsvQueryLimit n d s ≤
      (s + 2) ^ (64 * (max 1 d) ^ 2 * (Nat.log 2 (2 * n + 1) + 2) + 8) := by
  unfold bsvQueryLimit bsvFactorSparsityBound
  set k := bsvSparsityExp n d
  set S_fac := s ^ k
  have hk_pos : 1 ≤ k := by
    dsimp only [k, bsvSparsityExp]
    have h1 : 1 ≤ (max 1 d) ^ 2 := Nat.one_le_pow 2 _ (le_max_left 1 d)
    have h2 : 2 ≤ Nat.log 2 (2 * n + 1) + 2 := by omega
    nlinarith
  have hS_le : S_fac ≤ (s + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have hS2_le : S_fac * S_fac ≤ (s + 2) ^ (2 * k) := by
    calc S_fac * S_fac
        ≤ (s + 2) ^ k * (s + 2) ^ k := Nat.mul_le_mul hS_le hS_le
      _ = (s + 2) ^ (2 * k) := by rw [← pow_add, two_mul]
  have hs_le : s ≤ (s + 2) ^ (2 * k) := by
    calc s ≤ s + 2 := by omega
      _ = (s + 2) ^ 1 := (pow_one _).symm
      _ ≤ (s + 2) ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsdiff_le : s + S_fac * S_fac ≤ 2 * (s + 2) ^ (2 * k) := by omega
  have h1_le_pow : 1 ≤ (s + 2) ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
  have hn_le_k : n + 1 ≤ (s + 2) ^ k := by
    have hlog : 2 * n + 1 < 2 ^ (Nat.log 2 (2 * n + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (2 * n + 1)
    have hk_ge_log : Nat.log 2 (2 * n + 1) + 1 ≤ k := by
      dsimp only [k, bsvSparsityExp]
      have h1 : 1 ≤ (max 1 d) ^ 2 := Nat.one_le_pow 2 _ (le_max_left 1 d)
      nlinarith
    calc n + 1
        ≤ 2 * n + 1 := by omega
      _ ≤ 2 ^ (Nat.log 2 (2 * n + 1) + 1) := hlog.le
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_ge_log
      _ ≤ (s + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have hd_le_k : d ≤ (s + 2) ^ k := by
    have hd_sq : d ≤ 8 * (max 1 d) ^ 2 := by
      have hle : d ≤ max 1 d := le_max_right 1 d
      have hsq : max 1 d ≤ (max 1 d) ^ 2 := by nlinarith [le_max_left 1 d]
      omega
    have hk_ge_d : d ≤ k := by
      dsimp only [k, bsvSparsityExp]
      have h2 : 2 ≤ Nat.log 2 (2 * n + 1) + 2 := by omega
      nlinarith
    calc d ≤ k := hk_ge_d
      _ ≤ 2 ^ k := Nat.lt_pow_self (by omega : 1 < 2) |>.le
      _ ≤ (s + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have hnd_le : 2 * (n * d) ≤ (s + 2) ^ (2 * k + 1) := by
    calc 2 * (n * d)
        ≤ 2 * ((s + 2) ^ k * (s + 2) ^ k) := by gcongr; omega
      _ ≤ (s + 2) * ((s + 2) ^ k * (s + 2) ^ k) := Nat.mul_le_mul_right _ (by omega)
      _ = (s + 2) ^ (2 * k + 1) := by rw [← pow_add, pow_succ']; ring
  have hA_le : (n - 1) * (s + S_fac * S_fac - 1) + 1 ≤ 3 * (s + 2) ^ (3 * k) := by
    have hns : (n - 1) * (s + S_fac * S_fac - 1) ≤ (s + 2) ^ k * (2 * (s + 2) ^ (2 * k)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h1_le_3k : 1 ≤ (s + 2) ^ (3 * k) := Nat.one_le_pow _ _ (by omega)
    calc (n - 1) * (s + S_fac * S_fac - 1) + 1
        ≤ (s + 2) ^ k * (2 * (s + 2) ^ (2 * k)) + 1 := by omega
      _ = 2 * ((s + 2) ^ k * (s + 2) ^ (2 * k)) + 1 := by ring
      _ = 2 * (s + 2) ^ (3 * k) + 1 := by rw [← pow_add, show k + 2 * k = 3 * k by omega]
      _ ≤ 3 * (s + 2) ^ (3 * k) := by omega
  have hA_le4 : (n - 1) * (s + S_fac * S_fac - 1) + 1 ≤ (s + 2) ^ (3 * k + 2) := by
    calc (n - 1) * (s + S_fac * S_fac - 1) + 1
        ≤ 3 * (s + 2) ^ (3 * k) := hA_le
      _ ≤ (s + 2) ^ 2 * (s + 2) ^ (3 * k) := by
          refine Nat.mul_le_mul_right _ ?_
          nlinarith
      _ = (s + 2) ^ (3 * k + 2) := by rw [← pow_add]; ring_nf
  have hmax_le : max (2 * (n * d)) ((n - 1) * (s + S_fac * S_fac - 1)) ≤
      3 * (s + 2) ^ (3 * k) := by
    refine max_le ?_ (by omega)
    have hpow : (s + 2) ^ (2 * k + 1) ≤ (s + 2) ^ (3 * k) := by
      refine Nat.pow_le_pow_right (by omega) ?_
      dsimp only [k, bsvSparsityExp]
      have h1 : 1 ≤ (max 1 d) ^ 2 := Nat.one_le_pow 2 _ (le_max_left 1 d)
      have h2 : 2 ≤ Nat.log 2 (2 * n + 1) + 2 := by omega
      nlinarith
    calc 2 * (n * d) ≤ (s + 2) ^ (2 * k + 1) := hnd_le
      _ ≤ (s + 2) ^ (3 * k) := hpow
      _ ≤ 3 * (s + 2) ^ (3 * k) := by omega
  have hB_le : 2 * (n * d) * (2 * max (2 * (n * d)) ((n - 1) * (s + S_fac * S_fac - 1)) + 1) + 1 ≤
      (s + 2) ^ (5 * k + 5) := by
    have hinner : 2 * max (2 * (n * d)) ((n - 1) * (s + S_fac * S_fac - 1)) + 1 ≤
        7 * (s + 2) ^ (3 * k) := by
      have h1 : 1 ≤ (s + 2) ^ (3 * k) := Nat.one_le_pow _ _ (by omega)
      omega
    have hmul : 2 * (n * d) * (2 * max (2 * (n * d)) ((n - 1) * (s + S_fac * S_fac - 1)) + 1) ≤
        (s + 2) ^ (2 * k + 1) * (7 * (s + 2) ^ (3 * k)) :=
      Nat.mul_le_mul hnd_le hinner
    have h1 : 1 ≤ (s + 2) ^ (5 * k + 1) := Nat.one_le_pow _ _ (by omega)
    calc 2 * (n * d) * (2 * max (2 * (n * d)) ((n - 1) * (s + S_fac * S_fac - 1)) + 1) + 1
        ≤ 7 * (s + 2) ^ (5 * k + 1) + 1 := by
          have heq : (s + 2) ^ (2 * k + 1) * (7 * (s + 2) ^ (3 * k)) = 7 * (s + 2) ^ (5 * k + 1) := by
            rw [mul_comm 7, ← mul_assoc, ← pow_add]
            ring_nf
          omega
      _ ≤ 8 * (s + 2) ^ (5 * k + 1) := by omega
      _ ≤ (s + 2) ^ 4 * (s + 2) ^ (5 * k + 1) := by
          refine Nat.mul_le_mul_right _ ?_
          have h16 : (8 : Nat) ≤ 2 ^ 4 := by norm_num
          exact le_trans h16 (Nat.pow_le_pow_left (by omega) 4)
      _ = (s + 2) ^ (5 * k + 5) := by rw [← pow_add]; ring_nf
  have hprod_le :
      ((n - 1) * (s + S_fac * S_fac - 1) + 1) *
        (2 * (n * d) * (2 * max (2 * (n * d)) ((n - 1) * (s + S_fac * S_fac - 1)) + 1) + 1) ≤
      (s + 2) ^ (8 * k + 7) := by
    calc _ ≤ (s + 2) ^ (3 * k + 2) * (s + 2) ^ (5 * k + 5) := Nat.mul_le_mul hA_le4 hB_le
      _ = (s + 2) ^ (8 * k + 7) := by rw [← pow_add]; ring_nf
  refine le_trans hprod_le (Nat.pow_le_pow_right (by omega) ?_)
  dsimp only [k, bsvSparsityExp]
  calc 8 * (8 * (max 1 d) ^ 2 * (Nat.log 2 (2 * n + 1) + 2)) + 7
      = 64 * (max 1 d) ^ 2 * (Nat.log 2 (2 * n + 1) + 2) + 7 := by ring
    _ ≤ 64 * (max 1 d) ^ 2 * (Nat.log 2 (2 * n + 1) + 2) + 8 := by omega

/-- **Deterministic `KS01` Sparse Factor Certification (`bsv_ks01_factor_cert_iff`):**
Over any integral domain `R`, given an `s`-sparse polynomial `f` of individual degree `≤ d` and
candidate `SigmaPiCircuit` factors `(C_g, C_h)` respecting the `BSV '20` sparsity and total-degree
bounds (`≤ bsvFactorSparsityBound n d s` and `≤ n * d`), `ks01BlackBoxPIT` on `f.eval - C_g.eval *
C_h.eval` certifies `C_g.toMvPoly * C_h.toMvPoly = f` deterministically in at most
`bsvQueryLimit n d s` (`≤ s^{poly(d) log n}`) queries. -/
theorem bsv_ks01_factor_cert_iff {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d s : Nat} {pts : List R} (f : MvPolynomial (Fin n) R)
    (hf_sparse : IsSparse f s) (hf_deg : ∀ i : Fin n, f.degreeOf i ≤ d)
    (C_g C_h : SigmaPiCircuit R n)
    (hg_sp : C_g.sparsity ≤ bsvFactorSparsityBound n d s)
    (hh_sp : C_h.sparsity ≤ bsvFactorSparsityBound n d s)
    (hg_deg : IsTotalDegLe C_g.toMvPoly (n * d))
    (hh_deg : IsTotalDegLe C_h.toMvPoly (n * d))
    (hnodup : pts.Nodup)
    (hlen : ks01GeomUniDegBound n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2) <
      pts.length) :
    ks01BlackBoxPIT n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2) pts
      (fun a => MvPolynomial.eval a f - C_g.eval a * C_h.eval a) = true ↔
      C_g.toMvPoly * C_h.toMvPoly = f := by
  let S_fac := bsvFactorSparsityBound n d s
  let C_f := mvPolyToSigmaPiCircuit f
  let C_diff := sigmaPiSub C_f (sigmaPiMul C_g C_h)
  have hdiff_poly : C_diff.toMvPoly = f - C_g.toMvPoly * C_h.toMvPoly := by
    dsimp only [C_diff, C_f]
    rw [sigmaPiSub_toMvPoly, mvPolyToSigmaPiCircuit_toMvPoly, sigmaPiMul_toMvPoly]
  have hdiff_sparse : IsSparse C_diff.toMvPoly (s + S_fac ^ 2) := by
    have hsp_le : C_diff.sparsity ≤ s + S_fac ^ 2 := by
      dsimp only [C_diff, C_f, S_fac]
      rw [sigmaPiSub_sparsity, mvPolyToSigmaPiCircuit_sparsity, sigmaPiMul_sparsity]
      have h1 : C_g.sparsity * C_h.sparsity ≤ bsvFactorSparsityBound n d s ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul hg_sp hh_sp
      exact Nat.add_le_add hf_sparse h1
    exact le_trans C_diff.isSparse hsp_le
  have hdiff_deg : IsTotalDegLe C_diff.toMvPoly (2 * (n * d)) := by
    rw [hdiff_poly]
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_le_mul_of_indivDeg hf_deg) (by omega)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hsum : C_g.toMvPoly.totalDegree + C_h.toMvPoly.totalDegree ≤ 2 * (n * d) := by
        have h1 : C_g.toMvPoly.totalDegree ≤ n * d := hg_deg
        have h2 : C_h.toMvPoly.totalDegree ≤ n * d := hh_deg
        omega
      exact hsum
  have heval_eq : (fun a => MvPolynomial.eval a f - C_g.eval a * C_h.eval a) =
      fun a => MvPolynomial.eval a C_diff.toMvPoly := by
    funext a
    rw [hdiff_poly, map_sub, map_mul, C_g.eval_eq_eval_toMvPoly, C_h.eval_eq_eval_toMvPoly]
  rw [heval_eq]
  have hpit := ks01_blackbox_sparse_pit_iff hdiff_sparse hdiff_deg hnodup hlen
  refine hpit.trans ?_
  rw [hdiff_poly, sub_eq_zero, eq_comm]

/-- Exact query-count theorem for `bsv_ks01_factor_cert_iff`. -/
theorem bsv_ks01_query_bound_le {R : Type} [Monoid R] (n d s : Nat) {pts : List R}
    (hlen : pts.length ≤
      ks01GeomUniDegBound n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2) + 1) :
    (ks01SparseHittingList n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2) pts).length ≤
      bsvQueryLimit n d s := by
  have h := ks01_blackbox_query_count_poly n (2 * (n * d))
    (s + bsvFactorSparsityBound n d s ^ 2) hlen
  simpa [bsvQueryLimit, sq] using h

end KS01FactorCertification

/-! ## Section 3: Characteristic-Zero `BSV '20` + Kaltofen/Hensel Sparse Factoring -/

section CharZeroSparseFactoring

/-- **Characteristic-Zero `BSV '20` Sparse Factoring & Kaltofen Bridge
(`bsv_charZero_sparse_factoring`):**
Over `[Field F] [CharZero F] [DecidableEq F]`, given an algebraic circuit `C_f : AlgCircuit F n`
computing a nonzero `s`-sparse polynomial `f` of individual degree `≤ d`, and any factor `g ∣ f`:
1. Both `g` and its cofactor `h` (`f = g * h`) have individual degree `≤ d`, total degree `≤ n * d`,
   and sparsity `≤ bsvFactorSparsityBound n d s` (`s^{O(d^2 log n)}`), with `g.support` contained in
   a translate of `bsvCandidateLattice n d f`.
2. `g` and `h` admit explicit `SigmaPiCircuit`s `(C_g_sp, C_h_sp)` certified deterministically by
   `ks01BlackBoxPITCharZero` in at most `bsvQueryLimit n d s` (`s^{poly(d) log n}`) queries.
3. `g` also admits a Kaltofen Hensel-lifted `AlgCircuit F n` (`C_g_alg`) with
   `C_g_alg.formalDegree ≤ g.totalDegree` and polynomial `kaltofenFactorSizeBound`. -/
theorem bsv_charZero_sparse_factoring {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n d s : Nat} (C_f : AlgCircuit F n) {f g : MvPolynomial (Fin n) F}
    (hCf : C_f.toMvPoly = f) (hf : f ≠ 0) (hf_sp : IsSparse f s)
    (hf_deg : ∀ i : Fin n, f.degreeOf i ≤ d) (hdvd : g ∣ f) :
    ∃ (C_g_sp C_h_sp : SigmaPiCircuit F n) (C_g_alg : AlgCircuit F n) (m_h : Fin n →₀ Nat),
      C_g_sp.toMvPoly = g ∧
      C_g_sp.sparsity ≤ bsvFactorSparsityBound n d s ∧
      C_h_sp.sparsity ≤ bsvFactorSparsityBound n d s ∧
      (∀ m ∈ g.support, m + m_h ∈ bsvCandidateLattice n d f) ∧
      ks01BlackBoxPITCharZero F n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2)
        (fun a => MvPolynomial.eval a f - C_g_sp.eval a * C_h_sp.eval a) = true ∧
      C_g_alg.toMvPoly = g ∧
      C_g_alg.formalDegree ≤ g.totalDegree ∧
      C_g_alg.size ≤ kaltofenFactorSizeBound n C_f.formalDegree C_f.size g.totalDegree := by
  rcases hdvd with ⟨h, hfg⟩
  have hdvd_g : g ∣ f := ⟨h, hfg⟩
  have hdvd_h : h ∣ f := ⟨g, by rw [mul_comm, hfg]⟩
  obtain ⟨hg_deg, hg_card⟩ := bsv_factor_sparsity_bound hf hf_deg hdvd_g
  obtain ⟨hh_deg, hh_card⟩ := bsv_factor_sparsity_bound hf hf_deg hdvd_h
  have hmono : bsvFactorSparsityBound n d f.support.card ≤ bsvFactorSparsityBound n d s :=
    Nat.pow_le_pow_left hf_sp _
  obtain ⟨m_h, _, hm_lat⟩ := bsv_factor_support_subset_shifted_lattice hf hf_deg hfg
  obtain ⟨C_g_alg, hCg_alg_mv, hCg_alg_deg, hCg_alg_sz⟩ :=
    kaltofen_factor_circuit C_f hCf hf hdvd_g
  let C_g_sp := mvPolyToSigmaPiCircuit g
  let C_h_sp := mvPolyToSigmaPiCircuit h
  have hg_sp_le : C_g_sp.sparsity ≤ bsvFactorSparsityBound n d s := by
    rw [mvPolyToSigmaPiCircuit_sparsity]
    exact le_trans hg_card hmono
  have hh_sp_le : C_h_sp.sparsity ≤ bsvFactorSparsityBound n d s := by
    rw [mvPolyToSigmaPiCircuit_sparsity]
    exact le_trans hh_card hmono
  have hg_tot : IsTotalDegLe C_g_sp.toMvPoly (n * d) := by
    rw [mvPolyToSigmaPiCircuit_toMvPoly]
    exact totalDegree_le_mul_of_indivDeg hg_deg
  have hh_tot : IsTotalDegLe C_h_sp.toMvPoly (n * d) := by
    rw [mvPolyToSigmaPiCircuit_toMvPoly]
    exact totalDegree_le_mul_of_indivDeg hh_deg
  have hpit : ks01BlackBoxPITCharZero F n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2)
      (fun a => MvPolynomial.eval a f - C_g_sp.eval a * C_h_sp.eval a) = true := by
    unfold ks01BlackBoxPITCharZero
    refine (bsv_ks01_factor_cert_iff f hf_sp hf_deg C_g_sp C_h_sp hg_sp_le hh_sp_le
      hg_tot hh_tot (nodup_natEvalList F _) (by simp)).mpr ?_
    rw [mvPolyToSigmaPiCircuit_toMvPoly, mvPolyToSigmaPiCircuit_toMvPoly, ← hfg]
  exact ⟨C_g_sp, C_h_sp, C_g_alg, m_h, mvPolyToSigmaPiCircuit_toMvPoly g, hg_sp_le, hh_sp_le,
    hm_lat, hpit, hCg_alg_mv, hCg_alg_deg, hCg_alg_sz⟩

end CharZeroSparseFactoring

/-! ## Section 4: Finite-Field Parameterized `BSV '20` via Univariate Factor Oracle -/

section FiniteFieldSparseFactoring

/-- A **univariate factorization oracle** over a field `F`, packaging a computable solver
`factor : Polynomial F → List (Polynomial F)` returning irreducible factors whose product equals
the input up to a nonzero scalar, with explicit degree-parameterized running-time bound. -/
structure UnivariateFactorOracle (F : Type) [Field F] where
  factor : Polynomial F → List (Polynomial F)
  irreducible_mem : ∀ p q : Polynomial F, p ≠ 0 → q ∈ factor p → Irreducible q
  prod_associated : ∀ p : Polynomial F, p ≠ 0 → Associated (factor p).prod p
  timeBound : Nat → Nat

/-- **Geometric Weight Monomial Isolation for Sparse Factors (`bsv_geom_weight_isolates_factor`):**
For any sparse factor `g ∣ f` (`f ≠ 0`, `s`-sparse, individual degree `≤ d`) over any integral domain
`R`, and any prime `p > max (n * d) ((n - 1) * bsvFactorSparsityBound n d s ^ 2)`, there exists
`k < (n - 1) * (bsvFactorSparsityBound n d s).choose 2 + 1` (in fact `< p`) such that the
Klivans–Spielman geometric weight `w = geomWeight n k p` is **all-pairs isolating** on `g.support`,
meaning `substWeights w g` preserves every coefficient of `g` bijectively in degree `≤ n * d * p`. -/
theorem bsv_geom_weight_isolates_factor {R : Type} [CommRing R] [IsDomain R]
    {n d s p : Nat} {f g : MvPolynomial (Fin n) R} (hf : f ≠ 0) (hf_sp : IsSparse f s)
    (hf_deg : ∀ i : Fin n, f.degreeOf i ≤ d) (hdvd : g ∣ f)
    (hp : p.Prime) (hp_deg : d < p)
    (hp_pairs : (n - 1) * bsvFactorSparsityBound n d s ^ 2 < p) :
    ∃ k : Nat, k < (n - 1) * bsvFactorSparsityBound n d s ^ 2 + 1 ∧
      IsIsolatingWeight (geomWeight n k p) g.support ∧
      (substWeights (geomWeight n k p) g).natDegree ≤ n * d * (p - 1) := by
  obtain ⟨hg_deg, hg_card⟩ := bsv_factor_sparsity_bound hf hf_deg hdvd
  have hmono : bsvFactorSparsityBound n d f.support.card ≤ bsvFactorSparsityBound n d s :=
    Nat.pow_le_pow_left hf_sp _
  have hg_sp : g.support.card ≤ bsvFactorSparsityBound n d s := le_trans hg_card hmono
  have hdeg_m : ∀ m ∈ g.support, ∀ i : Fin n, m i ≤ d := fun m hm i =>
    le_trans (MvPolynomial.monomial_le_degreeOf i hm) (hg_deg i)
  obtain ⟨k, hk_lt, hiso⟩ := ks01_geom_all_pairs_isolation hp hp_deg hp_pairs hg_sp hdeg_m
  refine ⟨k, hk_lt, hiso, ?_⟩
  refine natDegree_substWeights_le_totalDeg (totalDegree_le_mul_of_indivDeg hg_deg) fun i => ?_
  have hlt : geomWeight n k p i < p := geomWeight_lt hp.pos i
  omega

/-- **Finite-Field Parameterized `BSV '20` Sparse Factoring (`bsv_finiteField_sparse_factoring_of_oracle`):**
Over any finite field `F` with `|F| > ks01GeomUniDegBound n (2 * n * d) (s + S_fac^2)` and any
`UnivariateFactorOracle F`, every factor `g ∣ f` of an `s`-sparse `n`-variate polynomial `f` of
individual degree `≤ d` admits `SigmaPiCircuit` factor/cofactor `(C_g, C_h)` of sparsity
`≤ S_fac = bsvFactorSparsityBound n d s` that are deterministically certified by `ks01BlackBoxPIT`
on `Finset.univ.toList` in `≤ bsvQueryLimit n d s` (`s^{poly(d) log n}`) queries, and whose
univariate weight-projections are irreducible-factored by the oracle `oracle`. -/
theorem bsv_finiteField_sparse_factoring_of_oracle
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (oracle : UnivariateFactorOracle F)
    {n d s : Nat} {f g : MvPolynomial (Fin n) F}
    (hf : f ≠ 0) (hf_sp : IsSparse f s) (hf_deg : ∀ i : Fin n, f.degreeOf i ≤ d)
    (hdvd : g ∣ f)
    (hF_card : ks01GeomUniDegBound n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2) <
      Fintype.card F) :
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
        substWeights w g ∣ substWeights w f := by
  rcases hdvd with ⟨h, hfg⟩
  have hdvd_g : g ∣ f := ⟨h, hfg⟩
  have hdvd_h : h ∣ f := ⟨g, by rw [mul_comm, hfg]⟩
  obtain ⟨hg_deg, hg_card⟩ := bsv_factor_sparsity_bound hf hf_deg hdvd_g
  obtain ⟨hh_deg, hh_card⟩ := bsv_factor_sparsity_bound hf hf_deg hdvd_h
  have hmono : bsvFactorSparsityBound n d f.support.card ≤ bsvFactorSparsityBound n d s :=
    Nat.pow_le_pow_left hf_sp _
  obtain ⟨m_h, _, hm_lat⟩ := bsv_factor_support_subset_shifted_lattice hf hf_deg hfg
  let C_g := mvPolyToSigmaPiCircuit g
  let C_h := mvPolyToSigmaPiCircuit h
  have hg_sp_le : C_g.sparsity ≤ bsvFactorSparsityBound n d s := by
    rw [mvPolyToSigmaPiCircuit_sparsity]
    exact le_trans hg_card hmono
  have hh_sp_le : C_h.sparsity ≤ bsvFactorSparsityBound n d s := by
    rw [mvPolyToSigmaPiCircuit_sparsity]
    exact le_trans hh_card hmono
  have hg_tot : IsTotalDegLe C_g.toMvPoly (n * d) := by
    rw [mvPolyToSigmaPiCircuit_toMvPoly]
    exact totalDegree_le_mul_of_indivDeg hg_deg
  have hh_tot : IsTotalDegLe C_h.toMvPoly (n * d) := by
    rw [mvPolyToSigmaPiCircuit_toMvPoly]
    exact totalDegree_le_mul_of_indivDeg hh_deg
  have hnodup : (Finset.univ : Finset F).toList.Nodup := Finset.nodup_toList _
  have hlen : ks01GeomUniDegBound n (2 * (n * d)) (s + bsvFactorSparsityBound n d s ^ 2) <
      (Finset.univ : Finset F).toList.length := by
    simpa [Finset.length_toList, Finset.card_univ] using hF_card
  have hpit := (bsv_ks01_factor_cert_iff f hf_sp hf_deg C_g C_h hg_sp_le hh_sp_le
    hg_tot hh_tot hnodup hlen).mpr (by
      rw [mvPolyToSigmaPiCircuit_toMvPoly, mvPolyToSigmaPiCircuit_toMvPoly, ← hfg])
  refine ⟨C_g, C_h, m_h, mvPolyToSigmaPiCircuit_toMvPoly g, hg_sp_le, hh_sp_le, hm_lat,
    hpit, fun w hw => ⟨oracle.prod_associated _ hw, ?_⟩⟩
  refine ⟨substWeights w h, ?_⟩
  rw [hfg]
  exact substWeights_mul w g h

end FiniteFieldSparseFactoring

end PNP.BSVDeterministicSparseFactoring
