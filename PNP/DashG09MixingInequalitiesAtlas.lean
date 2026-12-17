/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DashG09MixingRankAndMIRProofCore
import PNP.DashG09MixingSeparationAndBasisCore
import PNP.DashG09MixingViolationAndMIRProofsCore
import PNP.DashG09MixingBoundsAndProofLengthCore
import PNP.DashG09MixingProofLengthTheorem
import PNP.DashG09MixingSplitAndPureClosureCore
import PNP.DashG09MixingBasisDenominatorCore
import PNP.DashG09MixingClosurePolyhedralTheorem

/-!
# Dash–Günlük (SIAM J. Optim. 2009) Mixing Inequalities Atlas

Unified entry point for the formalization of Sanjeeb Dash and Oktay Günlük, *"On Mixing
Inequalities: Rank, Closure, and Cutting-Plane Proofs"*, *SIAM Journal on Optimization*
**20**(2):1090–1109 (2009), `doi:10.1137/080735473`.

1. **Mixing sets, MIR inequalities, and validity (`DashG09MixingRankAndMIRProofCore`)**: the
   mixing set `mixingSet b`, the Type I and Type II mixing inequalities `mix1SetIneq` and
   `mix2SetIneq`, general mixing inequalities `mix1GenIneq` and `mix2GenIneq` for `A x ≥ b`, and
   their validity on the mixed-integer set.
2. **Split and MIR ranks, Section 2 (`DashG09MixingSeparationAndBasisCore`,
   `DashG09MixingViolationAndMIRProofsCore`, `DashG09MixingSplitAndPureClosureCore`)**: a Type I
   inequality with `k` terms has split rank at most `k`, a Type II inequality has split rank at
   most `k - 1`, the two-term Type I inequality has split rank exactly `2`, and the MIR closure
   equals the mixed-integer split closure.
3. **Violation bounds and separation, Section 3 (`DashG09MixingBoundsAndProofLengthCore`)**:
   the sharp violation caps `(1/2)(1 - 1/(t+1))` and `(1/2)(1 - 1/t)` and the separation
   problems `Mix-Sep-I` and `Mix-Sep-II` (Lemmas 3.3 and 3.4).
4. **Mixing closures, Section 4 (`DashG09MixingSplitAndPureClosureCore`,
   `DashG09MixingBasisDenominatorCore`, `DashG09MixingClosurePolyhedralTheorem`)**: Lemma 4.2 with
   the repaired bound `[DashG09-E2]`, Corollary 4.3, the term bounds of Theorem 4.4 and
   Corollary 4.5 (with the `[DashG09-E3]` erratum), and Theorem 4.6.
5. **MIR proofs of mixing inequalities, Section 5 (`DashG09MixingProofLengthTheorem`)**: MIR
   proofs of length `n(n+1)/2` and `n(n-1)/2` (Theorem 5.1) and the quadratic simulation of
   mixing proofs by MIR proofs (Corollary 5.2).
-/

set_option autoImplicit false

namespace PNP.DashG09MixingInequalitiesAtlas

open PNP.RationalPolyhedronBitSizeCore
open PNP.DashD21LatticeSplitClosuresCore
open PNP.DashG09MixingRankAndMIRProofCore
open PNP.DashG09MixingSeparationAndBasisCore
open PNP.DashG09MixingViolationAndMIRProofsCore
open PNP.DashG09MixingBoundsAndProofLengthCore
open PNP.DashG09MixingProofLengthTheorem
open PNP.DashG09MixingSplitAndPureClosureCore
open PNP.DashG09MixingBasisDenominatorCore
open PNP.DashG09MixingClosurePolyhedralTheorem

/-- **Split ranks (Section 2).** For `0 < b_1 < ... < b_n ≤ 1`, every Type I mixing inequality on
a set of `k` indices is valid on the `k`-th mixed-integer split closure of the mixing-set
relaxation, and every Type II mixing inequality on `k` indices is valid on the `(k - 1)`-th split
closure of the relaxed mixing set. -/
theorem mixing_split_rank_atlas {n : ℕ} {b : Fin n → ℚ} (hb_pos : ∀ j, 0 < b j)
    (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) :
    (∀ (k : ℕ) (I' : Finset (Fin n)) (hI' : I'.Nonempty), I'.card = k →
      ∀ x ∈ iterClosure (mixedSplitClosure (mixingIntVars n)) k (mixingSetLP b),
        (mix1SetIneq b I' hI').Satisfies x) ∧
    (∀ (k : ℕ) (I' : Finset (Fin n)) (hI' : I'.Nonempty), I'.card = k →
      ∀ x ∈ iterClosure (mixedSplitClosure (mixingIntVars n)) (k - 1) (mixingSetLP_relaxed b),
        (mix2SetIneq b I' hI').Satisfies x) :=
  ⟨mix1SetIneq_valid_on_iterSplitClosure hb_pos hb_le1 hb_mono,
    mix2SetIneq_valid_on_iterSplitClosure_relaxed hb_pos hb_le1 hb_mono⟩

/-- **Theorem 2.2 (two-term tightness).** For `0 < b₀ < b₁ < 1/2`, the two-term Type I mixing
inequality is not valid on the MIR closure (equivalently, the first split closure) of the mixing
set, but it is valid on the second split closure. -/
theorem mixing_twoTerm_rank_two_atlas {b₀ b₁ : ℚ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ < b₁)
    (hb₁ : b₁ < 1 / 2) :
    (∃ x ∈ mirClosure (mixingIntVars 2) (mixingMat 2) (mixingRhs ![b₀, b₁]),
      ¬ (mix1SetIneq ![b₀, b₁] Finset.univ ⟨0, Finset.mem_univ _⟩).Satisfies x) ∧
    (∃ x ∈ mixedSplitClosure (mixingIntVars 2) (mixingSetLP ![b₀, b₁]),
      ¬ (mix1SetIneq ![b₀, b₁] Finset.univ ⟨0, Finset.mem_univ _⟩).Satisfies x) ∧
    (∀ x ∈ iterClosure (mixedSplitClosure (mixingIntVars 2)) 2 (mixingSetLP ![b₀, b₁]),
      (mix1SetIneq ![b₀, b₁] Finset.univ ⟨0, Finset.mem_univ _⟩).Satisfies x) :=
  ⟨mix1_two_term_not_valid_on_mirClosure hb₀ hb₀₁ hb₁,
    theorem2_2_mix1_twoTerm_splitRank_two hb₀ hb₀₁ hb₁⟩

/-- **Violation bounds (Lemma 3.1 and Corollary 3.2).** On `gePoly A b`, a `t`-term Type I
mixing inequality is violated by at most `(1/2)(1 - 1/(t+1))` and a Type II one by at most
`(1/2)(1 - 1/t)`; both bounds are attained on the mixing-set relaxation. -/
theorem mixing_violation_atlas {m n t : ℕ} {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {Λ : Fin t → Fin m → ℚ}
    (hΛ : IsMixingMatrix I A b Λ) {x : Fin n → ℚ} (hx : x ∈ gePoly A b) :
    violGeIneq (mix1GenIneq hΛ.1 A b Λ) x ≤ (1 / 2 : ℚ) * (1 - 1 / ((t : ℚ) + 1)) ∧
    violGeIneq (mix2GenIneq hΛ.1 A b Λ) x ≤ (1 / 2 : ℚ) * (1 - 1 / (t : ℚ)) ∧
    violGeIneq (mix1SetIneq (fun k : Fin t => ((k.val + 1 : ℕ) : ℚ) / ((t + 1 : ℕ) : ℚ))
        Finset.univ ⟨⟨0, hΛ.1⟩, Finset.mem_univ _⟩)
      (Fin.cons 0 fun k : Fin t => ((k.val + 1 : ℕ) : ℚ) / ((t + 1 : ℕ) : ℚ)) =
      (1 / 2 : ℚ) * (1 - 1 / ((t : ℚ) + 1)) ∧
    violGeIneq (mix2SetIneq (fun k : Fin t => ((k.val + 1 : ℕ) : ℚ) / (t : ℚ))
        Finset.univ ⟨⟨0, hΛ.1⟩, Finset.mem_univ _⟩)
      (Fin.cons 0 fun k : Fin t => ((k.val + 1 : ℕ) : ℚ) / (t : ℚ)) =
      (1 / 2 : ℚ) * (1 - 1 / (t : ℚ)) :=
  ⟨corollary3_2_mix1_violation_le A b hΛ hx, corollary3_2_mix2_violation_le A b hΛ hx,
    (lemma3_1_mix1_tight t hΛ.1).2.2.2.2, (lemma3_1_mix2_tight t hΛ.1).2.2.2.2⟩

/-- **Term bounds (Theorem 4.4 and Corollary 4.5).** For integer data `(A, b)`, a point of
`gePoly A b` that violates some Type I (respectively Type II) mixing inequality violates one with
at most `mixTermBound A b` terms; the bound depends only on the entries of `[A | b]`. -/
theorem mixing_term_bound_atlas {m n : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) {x : Fin n → ℚ} (hx : x ∈ gePoly (intMatToRat A) (intVecToRat b)) :
    (∀ (t : ℕ) (Λ : Fin t → Fin m → ℚ)
        (hΛ : IsMixingMatrix I (intMatToRat A) (intVecToRat b) Λ),
      ¬ (mix1GenIneq hΛ.1 (intMatToRat A) (intVecToRat b) Λ).Satisfies x →
      ∃ (t' : ℕ) (Λ' : Fin t' → Fin m → ℚ)
        (hΛ' : IsMixingMatrix I (intMatToRat A) (intVecToRat b) Λ'),
        t' ≤ mixTermBound A b ∧
          ¬ (mix1GenIneq hΛ'.1 (intMatToRat A) (intVecToRat b) Λ').Satisfies x) ∧
    (∀ (t : ℕ) (Λ : Fin t → Fin m → ℚ)
        (hΛ : IsMixingMatrix I (intMatToRat A) (intVecToRat b) Λ),
      ¬ (mix2GenIneq hΛ.1 (intMatToRat A) (intVecToRat b) Λ).Satisfies x →
      ∃ (t' : ℕ) (Λ' : Fin t' → Fin m → ℚ)
        (hΛ' : IsMixingMatrix I (intMatToRat A) (intVecToRat b) Λ'),
        t' ≤ mixTermBound A b ∧
          ¬ (mix2GenIneq hΛ'.1 (intMatToRat A) (intVecToRat b) Λ').Satisfies x) :=
  ⟨fun _ Λ hΛ hv => theorem4_4_mix1_bounded_terms I A b hx Λ hΛ hv,
    fun _ Λ hΛ hv => corollary4_5_mix2_bounded_terms I A b hx Λ hΛ hv⟩

/-- **Polyhedrality of mixing closures (Corollary 4.3 and Theorem 4.6).** For every rational
system `A x ≥ b` and every set `I` of integer variables, the Type I closure, the Type II closure,
and the full elementary mixing closure are rational polyhedra; in the pure-integer case this
includes Corollary 4.3. -/
theorem mixing_closure_polyhedral_atlas {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    IsRationalPolyhedron (type1MixingClosure I A b) ∧
    IsRationalPolyhedron (type2MixingClosure I A b) ∧
    IsRationalPolyhedron (mixingClosure I A b) ∧
    mixingClosure I A b = type1MixingClosure I A b ∩ type2MixingClosure I A b :=
  ⟨theorem4_6_type1MixingClosure_isRationalPolyhedron I A b,
    theorem4_6_type2MixingClosure_isRationalPolyhedron I A b,
    theorem4_6_mixingClosure_isRationalPolyhedron I A b, mixingClosure_eq_inter I A b⟩

/-- **Corollary 4.3 (pure-integer Type I closure).** -/
theorem mixing_pureInt_closure_atlas {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) :
    IsRationalPolyhedron (type1MixingClosure Finset.univ (intMatToRat A) (intVecToRat b)) :=
  corollary4_3_pureInt_type1Closure_isRationalPolyhedron A b

/-- **Erratum `[DashG09-E3]`.** The published denominator bound `Ω f(A)²` uses `A` alone. For
`A = [[1], [0]]` and `b = (0, -11)` its value is `40320`, yet an optimal basis has determinant
`-11` and an inverse entry `-1/11`, which is not a multiple of `1/40320`. The published scaling
`D̄⁻¹ = f(A)^m (f(A) D̄)⁻¹` is also false; the correct identity is `D⁻¹ = f • (f • D)⁻¹`. -/
theorem mixing_erratumE3_atlas :
    erratumE3_basis.det = -11 ∧ erratumE3_basis⁻¹ 3 1 = -1 / 11 ∧
    (¬ ∃ w : ℤ, erratumE3_basis⁻¹ 3 1 = w / 40320) ∧
    (∀ {k : ℕ} (D : Matrix (Fin k) (Fin k) ℚ) {f : ℚ}, f ≠ 0 → D⁻¹ = f • (f • D)⁻¹) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ ≠
      (2 : ℚ) ^ 2 • ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ))⁻¹ :=
  ⟨erratumE3_basis_det, erratumE3_basisInv_entry, erratumE3_entry_not_multiple,
    fun D _ hf => inv_eq_smul_inv_smul D hf, erratumE3_pow_scaling_false⟩

/-- **Theorem 5.1 (MIR proofs of mixing inequalities).** For `0 < b_1 < ... < b_n ≤ 1`, the
Type I mixing inequality on all `n` indices has an MIR proof of length `n(n+1)/2` from the
mixing-set inequalities, and the Type II one has an MIR proof of length `n(n-1)/2`. -/
theorem mixing_mir_proof_atlas {n : ℕ} (hn : 1 ≤ n) {b : Fin n → ℚ} (hb_pos : ∀ j, 0 < b j)
    (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) :
    (∃ proof : List (GeIneq (n + 1)),
      proof.length = n * (n + 1) / 2 ∧
      IsMIRProof (mixingIntVars n) (baseIneqs (mixingMat n) (mixingRhs b)) proof ∧
      ∃ hne : 0 < proof.length,
        proof[proof.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) =
          mix1SetIneq b Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩) ∧
    (∃ proof : List (GeIneq (n + 1)),
      proof.length = n * (n - 1) / 2 ∧
      IsMIRProof (mixingIntVars n) (baseIneqs (mixingMat n) (mixingRhs b)) proof ∧
      ∀ (x : Fin (n + 1) → ℚ),
        (∀ g ∈ baseIneqs (mixingMat n) (mixingRhs b) ++ proof, g.Satisfies x) →
        (mix2SetIneq b Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩).Satisfies x) := by
  obtain ⟨p2, h1, h2, h3, -⟩ := theorem5_1_mix2_mirProof hn hb_pos hb_le1 hb_mono
  exact ⟨theorem5_1_mix1_mirProof hn hb_pos hb_le1 hb_mono, p2, h1, h2, h3⟩

/-- **Corollary 5.2 (quadratic simulation).** Every mixing cutting-plane proof using
inequalities with `t_1, ..., t_L` terms can be simulated by a weak MIR proof of length at most
`Σ t_i(t_i+1)/2`, so an MIR lower bound `L_mir` forces `2 L_mir ≤ T (T + 1)` with `T = Σ t_i`. -/
theorem mixing_simulation_atlas {n : ℕ} {I : Finset (Fin n)} {base steps : List (GeIneq n)}
    {terms : List ℕ} (hproof : IsMixingProof I base steps terms) :
    (∃ mirProof : List (GeIneq n),
      IsMIRWeakProof I base mirProof ∧
      mirProof.length ≤ (terms.map fun t => t * (t + 1) / 2).sum ∧
      (∀ g ∈ steps, g ∈ mirProof) ∧
      (steps ≠ [] → mirProof.getLast? = steps.getLast?)) ∧
    ∀ {L_mir : ℕ} {target : GeIneq n}, target ∈ steps →
      (∀ mirProof : List (GeIneq n),
        IsMIRWeakProof I base mirProof → target ∈ mirProof → L_mir ≤ mirProof.length) →
      2 * L_mir ≤ terms.sum * (terms.sum + 1) :=
  ⟨corollary5_2_mir_simulates_mixing hproof,
    fun htarget hlb => corollary5_2_quad_bound hproof htarget hlb⟩

end PNP.DashG09MixingInequalitiesAtlas
