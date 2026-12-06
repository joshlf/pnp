/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ChebyshevAGSPGappedChainCore
import PNP.PaturiMarkovChebyshevDegreeLB

/-!
# 1D Gapped Entanglement Area Law, Poly-Bond MPS, and Chebyshev Extremal Bridge

This module proves the Hastings ('07) / Arad–Landau–Vazirani ('12) / Arad–Landau–Vazirani–Vidick
('17) 1D gapped entanglement area law and polynomial-bond Matrix Product State (MPS) ground-state
approximation theorem from first principles, and bridges Chebyshev AGSP amplification directly to
`PNP.PaturiSymApprox.chebyshev_iterate_deriv_eval_one_le`:

1. **Gram–Schmidt, Greedy Rearrangement, & Rank-`k` Eckart–Young Overlap (`Section 1`):**
   Implements constructive orthonormalization `gramSchmidtList` on `ℝ^M`, proves Bessel's diagonal
   bound `0 ≤ cᵢ ≤ 1` with `∑ cᵢ ≤ k`, proves the greedy rearrangement inequality
   `∑ σᵢ² cᵢ ≤ 1 - schmidtTail σ k` for sorted Schmidt spectra, and derives the exact rank-`k`
   overlap bound `⟨ψ₀, W⟩² ≤ (1 - schmidtTail σ k) ‖W‖_F²`.
2. **AGSP Area Law Theorem (`D_AGSP · Δ < 1/2` ⇒ `3^{-k}` Tail & `O(log D)` Entropy, `Section 2`):**
   Given any Hermitian `(D, Δ)`-AGSP preserving `|ψ₀⟩` with `D ≥ 1` and `D · Δ < 1/2`, proves
   unconditionally:
   - Top Schmidt-value floor `3 / (4D) < σ₀²`;
   - Geometric Schmidt-tail contraction `schmidtTail σ (D * r) ≤ (1 / 3) * schmidtTail σ r`,
     hence `schmidtTail σ (D ^ k) ≤ (1 / 3)^k` for every `k : Nat`;
   - Entanglement entropy area law `entanglementEntropy σ ≤ (9 / 4) * Real.log D + 5`
     via discrete Gibbs' inequality and geometric series summation.
3. **ALV ('12) `Õ((log d)³ / γ)` Frustration-Free Law & Poly-Bond MPS (`Section 3`):**
   Packages the frustration-free `S(ρ_A) ≤ O((log d)³ / γ)` entropy bound under the ALV ('12)
   block-Chebyshev `(D, Δ)` regime and proves the multi-cut sequential truncation theorem:
   uniform `schmidtTail σ_c (D_max ^ k) ≤ ε² / N` yields total MPS truncation error `≤ ε²` at
   polynomial bond dimension `D_bond = D_max ^ ⌈log_3(N / ε²)⌉`.
4. **Chebyshev Extremal Bridge (`Section 4`):**
   Bridges `PNP.PaturiSymApprox.chebyshev_iterate_deriv_eval_one_le` (`T_ℓ^{(k)}(1) ≤ ℓ^{2k} / k!`)
   via polynomial Taylor expansion at `x = 1` to prove the upper amplification bound
   `|(T_ℓ).eval (1 + δ)| ≤ exp(ℓ² δ)` complementing Module 1's exponential damping lower bound.

## Credits & Literature

- Matthew B. Hastings, *J. Stat. Mech.* P08024 (2007), `doi:10.1088/1742-5468/2007/08/P08024`.
- Itai Arad, Zeph Landau, and Umesh Vazirani, *Phys. Rev. B* **85**:195145 (2012),
  `doi:10.1103/PhysRevB.85.195145`.
- Itai Arad, Zeph Landau, Umesh Vazirani, and Thomas Vidick, *Commun. Math. Phys.* **356**:65–105
  (2017), `doi:10.1007/s00220-017-2973-z` (*ITCS '17*, `doi:10.4230/LIPIcs.ITCS.2017.46`).
- Related Lean 4 MPS / tensor-network formalizations (credited, not duplicated):
  `https://github.com/quantum-atlas-ai/qatlib` (`Qatlib/Concepts/TensorNetwork/CanonicalMPS.lean`)
  and `https://github.com/google-deepmind/formal-papers-2026` (`2602.02245/MPS.lean`).
-/

set_option autoImplicit false

namespace PNP.OneDGappedAreaLawMPSTheorem

open scoped BigOperators
open Polynomial
open PNP.ChebyshevAGSPGappedChainCore

/-! ## Section 1: Constructive Gram–Schmidt, Rearrangement, & Rank-`k` Eckart–Young Overlap -/

/-- Orthonormality predicate for a list of vectors in `ℝ^M`: unit norm and pairwise orthogonality. -/
def IsOrthonormalList {M : Nat} : List (Fin M → ℝ) → Prop
  | [] => True
  | q :: qs => normSqVec q = 1 ∧ (∀ q' ∈ qs, dotVec q q' = 0) ∧ IsOrthonormalList qs

/-- Orthogonal component of `v` perpendicular to all vectors in `Q`. -/
def perpProj {M : Nat} (Q : List (Fin M → ℝ)) (v : Fin M → ℝ) : Fin M → ℝ :=
  fun i => v i - (Q.map fun q => dotVec q v * q i).sum

/-- Bilinearity of `dotVec` over a `List.map` linear combination. -/
private theorem dotVec_sum_map {M : Nat} (w : Fin M → ℝ) (Q : List (Fin M → ℝ))
    (f : (Fin M → ℝ) → ℝ) :
    dotVec w (fun j => (Q.map fun q => f q * q j).sum) =
      (Q.map fun q => f q * dotVec w q).sum := by
  induction Q with
  | nil => simp [dotVec]
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsplit : dotVec w (fun j => f q * q j + (qs.map fun q' => f q' * q' j).sum) =
        f q * dotVec w q + dotVec w (fun j => (qs.map fun q' => f q' * q' j).sum) := by
      conv_lhs => unfold dotVec
      have hterm : ∀ j : Fin M, w j * (f q * q j + (qs.map fun q' => f q' * q' j).sum) =
          f q * (w j * q j) + w j * (qs.map fun q' => f q' * q' j).sum := fun j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    rw [hsplit, ih]

/-- Sum of `0` over a `List.map` vanishes if each term vanishes. -/
private theorem list_map_sum_eq_zero {α : Type*} (L : List α) (f : α → ℝ)
    (hf : ∀ x ∈ L, f x = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [hf x List.mem_cons_self, zero_add]
    exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))

/-- Dot product of `q₀ ∈ Q` with `perpProj Q v` vanishes when `Q` is orthonormal. -/
theorem dotVec_perpProj_eq_zero {M : Nat} {Q : List (Fin M → ℝ)} (hQ : IsOrthonormalList Q)
    {q₀ : Fin M → ℝ} (hq₀ : q₀ ∈ Q) (v : Fin M → ℝ) :
    dotVec q₀ (perpProj Q v) = 0 := by
  have hsub : ∀ (L : List (Fin M → ℝ)),
      dotVec q₀ (perpProj L v) = dotVec q₀ v - (L.map fun q => dotVec q v * dotVec q₀ q).sum := by
    intro L
    unfold perpProj
    conv_lhs => unfold dotVec
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    exact dotVec_sum_map q₀ L (fun q => dotVec q v)
  rw [hsub Q]
  have hL : ∀ (L : List (Fin M → ℝ)), IsOrthonormalList L → q₀ ∈ L →
      (L.map fun q => dotVec q v * dotVec q₀ q).sum = dotVec q₀ v := by
    intro L hL hmem
    induction L with
    | nil => simp at hmem
    | cons q qs ih =>
      rcases hL with ⟨hq_norm, hq_orth, hqs⟩
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem_qs
      · have hzero : (qs.map fun q' => dotVec q' v * dotVec q₀ q').sum = 0 :=
          list_map_sum_eq_zero qs _ fun q' hq' => by rw [hq_orth q' hq', mul_zero]
        rw [dotVec_self, hq_norm, mul_one, hzero, add_zero]
      · have ho : dotVec q₀ q = 0 := by rw [dotVec_comm]; exact hq_orth q₀ hmem_qs
        rw [ho, mul_zero, zero_add]
        exact ih hqs hmem_qs
  rw [hL Q hQ hq₀, sub_self]

/-- Noncomputable Gram–Schmidt orthonormalization on `List (Fin M → ℝ)`. -/
noncomputable def gramSchmidtList {M : Nat} : List (Fin M → ℝ) → List (Fin M → ℝ)
  | [] => []
  | v :: vs =>
    let Q := gramSchmidtList vs
    let w := perpProj Q v
    if normSqVec w = 0 then Q
    else (fun i => (1 / Real.sqrt (normSqVec w)) * w i) :: Q

/-- `gramSchmidtList` never increases length. -/
theorem gramSchmidtList_length_le {M : Nat} (U : List (Fin M → ℝ)) :
    (gramSchmidtList U).length ≤ U.length := by
  induction U with
  | nil => simp [gramSchmidtList]
  | cons v vs ih =>
    unfold gramSchmidtList
    dsimp only
    split_ifs
    · exact ih.trans (Nat.le_succ _)
    · simp only [List.length_cons]
      omega

/-- `gramSchmidtList U` always produces an orthonormal list. -/
theorem gramSchmidtList_isOrthonormal {M : Nat} (U : List (Fin M → ℝ)) :
    IsOrthonormalList (gramSchmidtList U) := by
  induction U with
  | nil => simp [gramSchmidtList, IsOrthonormalList]
  | cons v vs ih =>
    unfold gramSchmidtList
    dsimp only
    split_ifs with h0
    · exact ih
    · refine ⟨?_, ?_, ih⟩
      · have hpos : 0 < normSqVec (perpProj (gramSchmidtList vs) v) :=
          lt_of_le_of_ne (normSqVec_nonneg _) (Ne.symm h0)
        let w := perpProj (gramSchmidtList vs) v
        have hsq : ∀ i : Fin M,
            ((1 / Real.sqrt (normSqVec w)) * w i) ^ 2 = (1 / normSqVec w) * (w i) ^ 2 := by
          intro i
          rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hpos.le]
          ring
        change ∑ i : Fin M, ((1 / Real.sqrt (normSqVec w)) * w i) ^ 2 = 1
        simp_rw [hsq]
        rw [← Finset.mul_sum]
        change (1 / normSqVec w) * normSqVec w = 1
        exact one_div_mul_cancel h0
      · intro q' hq'
        rw [dotVec_smul_left, dotVec_comm, dotVec_perpProj_eq_zero ih hq', mul_zero]

/-- Every vector in `U` lies in the span of `gramSchmidtList U` with exact coordinates `dotVec q v`. -/
theorem gramSchmidtList_span {M : Nat} (U : List (Fin M → ℝ)) :
    ∀ v ∈ U, ∀ i : Fin M,
      v i = ((gramSchmidtList U).map fun q => dotVec q v * q i).sum := by
  have hzero_vec : ∀ (w : Fin M → ℝ), normSqVec w = 0 → ∀ i, w i = 0 := by
    intro w hw i
    have hsq : (w i) ^ 2 ≤ normSqVec w :=
      Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
    have hle : (w i) ^ 2 ≤ 0 := hsq.trans hw.le
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hperp_step : ∀ (Q : List (Fin M → ℝ)) (v : Fin M → ℝ),
      IsOrthonormalList Q →
      ∀ u : Fin M → ℝ, (∀ i, u i = (Q.map fun q => dotVec q u * q i).sum) →
      let w := perpProj Q v
      normSqVec w ≠ 0 →
      let qn : Fin M → ℝ := fun i => (1 / Real.sqrt (normSqVec w)) * w i
      dotVec qn u = 0 ∧
      (∀ i, u i = ((qn :: Q).map fun q => dotVec q u * q i).sum) := by
    intro Q v hQ u hu w hw qn
    have hdot : dotVec qn u = 0 := by
      rw [dotVec_smul_left]
      have hwu : dotVec w u = 0 := by
        have h_eq : u = fun j => (Q.map fun q => dotVec q u * q j).sum := funext hu
        conv_lhs => rw [h_eq]
        rw [dotVec_sum_map w Q (fun q => dotVec q u)]
        exact list_map_sum_eq_zero Q _ fun q hq => by
          rw [dotVec_comm w q, dotVec_perpProj_eq_zero hQ hq v, mul_zero]
      rw [hwu, mul_zero]
    refine ⟨hdot, fun i => ?_⟩
    simp only [List.map_cons, List.sum_cons, hdot, zero_mul, zero_add]
    exact hu i
  induction U with
  | nil => intro v hv; simp at hv
  | cons v vs ih =>
    intro u hu i
    have hQ := gramSchmidtList_isOrthonormal vs
    rcases List.mem_cons.mp hu with rfl | hmem
    · unfold gramSchmidtList
      dsimp only
      split_ifs with h0
      · have hw0 := hzero_vec (perpProj (gramSchmidtList vs) u) h0 i
        unfold perpProj at hw0
        linarith
      · let Q := gramSchmidtList vs
        let w := perpProj Q u
        let qn : Fin M → ℝ := fun j => (1 / Real.sqrt (normSqVec w)) * w j
        have hpos : 0 < normSqVec w := lt_of_le_of_ne (normSqVec_nonneg _) (Ne.symm h0)
        have hdot_qn : dotVec qn u = Real.sqrt (normSqVec w) := by
          have hwu : dotVec w u = normSqVec w := by
            have hu_split : u = fun j => w j + (Q.map fun q => dotVec q u * q j).sum := by
              funext j
              change u j = (u j - (Q.map fun q => dotVec q u * q j).sum) + _
              ring
            have hadd : dotVec w u = dotVec w w +
                dotVec w (fun j => (Q.map fun q => dotVec q u * q j).sum) := by
              conv_lhs => rw [hu_split]
              conv_lhs => unfold dotVec
              simp_rw [mul_add, Finset.sum_add_distrib]
              rfl
            rw [hadd, dotVec_self, dotVec_sum_map w Q (fun q => dotVec q u)]
            have hvan : (Q.map fun q => dotVec q u * dotVec w q).sum = 0 :=
              list_map_sum_eq_zero Q _ fun q hq => by
                rw [dotVec_comm w q, dotVec_perpProj_eq_zero hQ hq u, mul_zero]
            rw [hvan, add_zero]
          rw [dotVec_smul_left, hwu, one_div, inv_mul_eq_div, Real.div_sqrt]
        simp only [List.map_cons, List.sum_cons]
        rw [hdot_qn]
        have hcancel : Real.sqrt (normSqVec w) * qn i = w i := by
          dsimp [qn]
          have hne : Real.sqrt (normSqVec w) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          field_simp
        rw [hcancel]
        change u i = (u i - (Q.map fun q => dotVec q u * q i).sum) +
          (Q.map fun q => dotVec q u * q i).sum
        ring
    · have ihu := ih u hmem
      unfold gramSchmidtList
      dsimp only
      split_ifs with h0
      · exact ihu i
      · exact (hperp_step (gramSchmidtList vs) v hQ u ihu h0).2 i

/-- Bessel diagonal bound for any orthonormal list `Q`:
for every coordinate `i : Fin M`, `0 ≤ ∑_{q ∈ Q} q(i)² ≤ 1`, and `∑_i ∑_{q ∈ Q} q(i)² = Q.length`. -/
theorem orthonormalList_coord_bessel {M : Nat} {Q : List (Fin M → ℝ)}
    (hQ : IsOrthonormalList Q) :
    (∀ i : Fin M, 0 ≤ (Q.map fun q => (q i) ^ 2).sum ∧
      (Q.map fun q => (q i) ^ 2).sum ≤ 1) ∧
    (∑ i : Fin M, (Q.map fun q => (q i) ^ 2).sum) = (Q.length : ℝ) := by
  have hbessel : ∀ (Q' : List (Fin M → ℝ)), IsOrthonormalList Q' →
      ∀ (x : Fin M → ℝ),
        (Q'.map fun q => (dotVec q x) ^ 2).sum ≤ normSqVec x := by
    intro Q' hQ' x
    let proj : Fin M → ℝ := fun j => (Q'.map fun q => dotVec q x * q j).sum
    have hnn : 0 ≤ normSqVec (x - proj) := normSqVec_nonneg _
    have hexp : normSqVec (x - proj) = normSqVec x - 2 * dotVec x proj + normSqVec proj := by
      unfold normSqVec dotVec
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        change (x j - proj j) ^ 2 = (x j) ^ 2 - 2 * (x j * proj j) + (proj j) ^ 2
        ring
    have hdot_proj : dotVec x proj = (Q'.map fun q => (dotVec q x) ^ 2).sum := by
      dsimp [proj]
      rw [dotVec_sum_map x Q' (fun q => dotVec q x)]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      rw [dotVec_comm x q, sq]
    have hnorm_proj : normSqVec proj = (Q'.map fun q => (dotVec q x) ^ 2).sum := by
      rw [← dotVec_self]
      clear hnn hexp hdot_proj
      induction Q' with
      | nil => simp [proj, dotVec]
      | cons q qs ihr =>
        rcases hQ' with ⟨hq_norm, hq_orth, hqs⟩
        let pqs : Fin M → ℝ := fun j => (qs.map fun q' => dotVec q' x * q' j).sum
        have hproj : ∀ j : Fin M, proj j = dotVec q x * q j + pqs j := by
          intro j
          simp [proj, pqs]
        have hdot_pqs : dotVec q pqs = 0 := by
          dsimp [pqs]
          rw [dotVec_sum_map q qs (fun q' => dotVec q' x)]
          exact list_map_sum_eq_zero qs _ fun q' hq' => by rw [hq_orth q' hq', mul_zero]
        have hsplit : dotVec proj proj =
            (dotVec q x) ^ 2 * normSqVec q + 2 * dotVec q x * dotVec q pqs + dotVec pqs pqs := by
          have hterm : ∀ j : Fin M,
              (dotVec q x * q j + pqs j) * (dotVec q x * q j + pqs j) =
                (dotVec q x) ^ 2 * (q j) ^ 2 + 2 * dotVec q x * (q j * pqs j) +
                  pqs j * pqs j := fun j => by ring
          have hlhs : dotVec proj proj =
              ∑ j : Fin M, (dotVec q x * q j + pqs j) * (dotVec q x * q j + pqs j) := by
            conv_lhs => unfold dotVec
            refine Finset.sum_congr rfl fun j _ => by rw [hproj j]
          have hd : normSqVec q = ∑ i : Fin M, (q i) ^ 2 := rfl
          have hp : dotVec pqs pqs = ∑ x : Fin M, pqs x * pqs x := rfl
          have hqp : dotVec q pqs = ∑ i : Fin M, q i * pqs i := rfl
          rw [hlhs, hd, hp, hqp]
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsplit, hq_norm, hdot_pqs, ihr hqs, List.map_cons, List.sum_cons]
        ring
    linarith
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · clear hbessel hQ
    induction Q with
    | nil => simp
    | cons q qs ihr =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (sq_nonneg _) ihr
  · let ei : Fin M → ℝ := fun j => if j = i then 1 else 0
    have hdot_ei : ∀ q : Fin M → ℝ, dotVec q ei = q i := by
      intro q
      unfold dotVec
      simp [ei]
    have hnorm_ei : normSqVec ei = 1 := by
      unfold normSqVec
      simp [ei]
    have hb := hbessel Q hQ ei
    simp_rw [hdot_ei, hnorm_ei] at hb
    exact hb
  · clear hbessel
    induction Q with
    | nil => simp
    | cons q qs ihr =>
      rcases hQ with ⟨hq_norm, _, hqs⟩
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      have hq_sum : ∑ i : Fin M, (q i) ^ 2 = 1 := hq_norm
      rw [hq_sum, ihr hqs, add_comm]

/-- A normalized sorted Schmidt spectrum `σ : Fin M → ℝ` (`σ₀ ≥ σ₁ ≥ ... ≥ 0`, `∑ σᵢ² = 1`). -/
structure SchmidtSpectrum (M : Nat) where
  -- Nonempty Hilbert-space index witness.
  dim_pos : 0 < M
  -- Nonincreasing nonnegative Schmidt values.
  val : Fin M → ℝ
  -- Nonnegativity of Schmidt values.
  nonneg : ∀ i, 0 ≤ val i
  -- Descending monotonicity: `i ≤ j → σ(j) ≤ σ(i)`.
  antitone : Antitone val
  -- Unit normalization `∑ σᵢ² = 1`.
  norm_one : ∑ i : Fin M, (val i) ^ 2 = 1

/-- Schmidt tail weight beyond rank `r`: `δ_r = ∑_{i ≥ r} σᵢ²`. -/
def schmidtTail {M : Nat} (σ : Fin M → ℝ) (r : Nat) : ℝ :=
  ∑ i : Fin M, if r ≤ i.1 then (σ i) ^ 2 else 0

/-- Basic bounds on `schmidtTail`: `0 ≤ δ_r ≤ 1` and monotone nonincreasing in `r`. -/
theorem schmidtTail_nonneg {M : Nat} (σ : Fin M → ℝ) (r : Nat) :
    0 ≤ schmidtTail σ r :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

/-- `schmidtTail` is at most `1` for any `SchmidtSpectrum`. -/
theorem schmidtTail_le_one {M : Nat} (S : SchmidtSpectrum M) (r : Nat) :
    schmidtTail S.val r ≤ 1 := by
  calc
    schmidtTail S.val r ≤ ∑ i : Fin M, (S.val i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    _ = 1 := S.norm_one

/-- `schmidtTail` is antitone in rank `r`: `r₁ ≤ r₂ → δ_{r₂} ≤ δ_{r₁}`. -/
theorem schmidtTail_antitone {M : Nat} (σ : Fin M → ℝ) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    schmidtTail σ r₂ ≤ schmidtTail σ r₁ := by
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h2 h1
  · exact le_rfl
  · omega
  · exact sq_nonneg _
  · exact le_rfl

/-- `schmidtTail` vanishes at rank `r ≥ M`. -/
theorem schmidtTail_eq_zero_of_ge {M : Nat} (σ : Fin M → ℝ) {r : Nat} (h : M ≤ r) :
    schmidtTail σ r = 0 := by
  unfold schmidtTail
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : ¬ r ≤ i.1 := by omega
  simp [hi]

/-- **Greedy Rearrangement Lemma:** for any sorted nonnegative `σ` and weights `0 ≤ cᵢ ≤ 1` with
`∑ cᵢ ≤ k`, `∑ σᵢ² cᵢ ≤ 1 - schmidtTail σ k`. -/
theorem weighted_tail_le_prefix_sum {M : Nat} (S : SchmidtSpectrum M) (c : Fin M → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (k : Nat)
    (hsum : ∑ i : Fin M, c i ≤ (k : ℝ)) :
    ∑ i : Fin M, (S.val i) ^ 2 * c i ≤ 1 - schmidtTail S.val k := by
  have hprefix : 1 - schmidtTail S.val k = ∑ i : Fin M, if i.1 < k then (S.val i) ^ 2 else 0 := by
    rw [← S.norm_one]
    unfold schmidtTail
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 < k
    · have hnot : ¬ k ≤ i.1 := by omega
      simp [hi, hnot]
    · have hge : k ≤ i.1 := by omega
      simp [hi, hge]
  rw [hprefix]
  by_cases hk : M ≤ k
  · refine Finset.sum_le_sum fun i _ => ?_
    have hi : i.1 < k := lt_of_lt_of_le i.isLt hk
    simp only [hi, ↓reduceIte]
    exact mul_le_of_le_one_right (sq_nonneg _) (hc1 i)
  · have hlt : k < M := Nat.lt_of_not_le hk
    let sk := S.val ⟨k, hlt⟩
    have hlow : 0 ≤ ∑ i : Fin M,
        if i.1 < k then ((S.val i) ^ 2 - sk ^ 2) * (1 - c i) else 0 := by
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs with hi
      · have hle : sk ≤ S.val i := S.antitone (Fin.mk_le_mk.mpr hi.le)
        have hsq : sk ^ 2 ≤ (S.val i) ^ 2 := by
          nlinarith [S.nonneg i, S.nonneg ⟨k, hlt⟩]
        exact mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr (hc1 i))
      · exact le_rfl
    have hhigh : 0 ≤ ∑ i : Fin M,
        if k ≤ i.1 then (sk ^ 2 - (S.val i) ^ 2) * c i else 0 := by
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs with hi
      · have hle : S.val i ≤ sk := S.antitone (Fin.mk_le_mk.mpr hi)
        have hsq : (S.val i) ^ 2 ≤ sk ^ 2 := by
          nlinarith [S.nonneg i, S.nonneg ⟨k, hlt⟩]
        exact mul_nonneg (sub_nonneg.mpr hsq) (hc0 i)
      · exact le_rfl
    have hid : (∑ i : Fin M, if i.1 < k then ((S.val i) ^ 2 - sk ^ 2) * (1 - c i) else 0) +
        (∑ i : Fin M, if k ≤ i.1 then (sk ^ 2 - (S.val i) ^ 2) * c i else 0) =
        (∑ i : Fin M, if i.1 < k then (S.val i) ^ 2 else 0) -
          (∑ i : Fin M, (S.val i) ^ 2 * c i) +
          sk ^ 2 * ((∑ i : Fin M, c i) - (k : ℝ)) := by
      have hk_count : (∑ i : Fin M, if i.1 < k then (1 : ℝ) else 0) = (k : ℝ) := by
        have hcard : (Finset.univ.filter fun i : Fin M => i.1 < k).card = k := by
          have heq : (Finset.univ.filter fun i : Fin M => i.1 < k) =
              Finset.image (fun j : Fin k => ⟨j.1, lt_of_lt_of_le j.isLt hlt.le⟩)
                Finset.univ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hi
              exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
            · rintro ⟨j, rfl⟩
              exact j.isLt
          rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)),
            Finset.card_fin]
        rw [← Finset.sum_filter]
        simp [hcard]
      have hcomb : (∑ i : Fin M, if i.1 < k then ((S.val i) ^ 2 - sk ^ 2) * (1 - c i) else 0) +
          (∑ i : Fin M, if k ≤ i.1 then (sk ^ 2 - (S.val i) ^ 2) * c i else 0) =
          (∑ i : Fin M, if i.1 < k then (S.val i) ^ 2 else 0) -
            (∑ i : Fin M, (S.val i) ^ 2 * c i) +
            sk ^ 2 * ((∑ i : Fin M, c i) -
              (∑ i : Fin M, if i.1 < k then (1 : ℝ) else 0)) := by
        rw [← Finset.sum_add_distrib, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 < k
        · have hnot : ¬ k ≤ i.1 := by omega
          simp [hi, hnot]
          ring
        · have hge : k ≤ i.1 := by omega
          simp [hi, hge]
          ring
      rw [hcomb, hk_count]
    have htail_le : sk ^ 2 * ((∑ i : Fin M, c i) - (k : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hsum)
    linarith

/-- Frobenius inner product of `diag(σ)` with a bipartite matrix `W`: `⟨ψ₀, W⟩ = ∑ i, σᵢ W_{ii}`. -/
def schmidtOverlap {M : Nat} (σ : Fin M → ℝ) (W : RealMat M) : ℝ :=
  ∑ i : Fin M, σ i * W i i

/-- Frobenius squared norm `‖W‖_F² = ∑ i j, W_{ij}²`. -/
def frobNormSq {M : Nat} (W : RealMat M) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin M, (W i j) ^ 2

/-- Rank-`k` bipartite matrix formed from `k` rank-`1` outer products `∑ t, u_t ⊗ v_t`. -/
def rankKMatrix {M k : Nat} (u v : Fin k → (Fin M → ℝ)) : RealMat M :=
  fun i j => ∑ t : Fin k, u t i * v t j

/-- **Eckart–Young Rank-`k` Overlap Theorem:**
for any sorted `SchmidtSpectrum M` and any rank-`k` bipartite state `W = ∑_{t < k} u_t ⊗ v_t`,
`⟨ψ₀, W⟩² ≤ (1 - schmidtTail S.val k) * ‖W‖_F²`. -/
theorem rank_k_schmidt_overlap_bound {M k : Nat} (S : SchmidtSpectrum M)
    (u v : Fin k → (Fin M → ℝ)) :
    (schmidtOverlap S.val (rankKMatrix u v)) ^ 2 ≤
      (1 - schmidtTail S.val k) * frobNormSq (rankKMatrix u v) := by
  let Q := gramSchmidtList (List.ofFn u)
  have hQ_orth : IsOrthonormalList Q := gramSchmidtList_isOrthonormal (List.ofFn u)
  have hQ_len : Q.length ≤ k := (gramSchmidtList_length_le (List.ofFn u)).trans (by simp)
  have hQ_span : ∀ t : Fin k, ∀ i : Fin M,
      u t i = (Q.map fun q => dotVec q (u t) * q i).sum := by
    intro t i
    exact gramSchmidtList_span (List.ofFn u) (u t) (List.mem_ofFn.mpr ⟨t, rfl⟩) i
  let β : (Fin M → ℝ) → (Fin M → ℝ) :=
    fun q j => ∑ t : Fin k, dotVec q (u t) * v t j
  have hW_eq : ∀ i j : Fin M, rankKMatrix u v i j = (Q.map fun q => q i * β q j).sum := by
    intro i j
    unfold rankKMatrix
    have hswap : ∑ t : Fin k, u t i * v t j =
        ∑ t : Fin k, (Q.map fun q => dotVec q (u t) * q i * v t j).sum := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hQ_span t i]
      clear hQ_span hQ_orth hQ_len
      induction Q with
      | nil => simp
      | cons q qs ihr =>
        simp only [List.map_cons, List.sum_cons]
        rw [add_mul, ihr]
    rw [hswap]
    clear hQ_span hQ_orth hQ_len hswap
    induction Q with
    | nil => simp
    | cons q qs ihr =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [← ihr]
      congr 1
      dsimp [β]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
  have hFrob_aux : ∀ (L : List (Fin M → ℝ)), IsOrthonormalList L →
      (∑ i : Fin M, ∑ j : Fin M, (L.map fun q => q i * β q j).sum ^ 2) =
        (L.map fun q => normSqVec (β q)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons q qs ihr =>
      rcases hL with ⟨hq_norm, hq_orth, hqs⟩
      have hcross : ∀ j : Fin M,
          ∑ i : Fin M, q i * β q j * (qs.map fun q' => q' i * β q' j).sum = 0 := by
        intro j
        clear ihr hq_norm
        induction qs with
        | nil => simp
        | cons q' rest ihqs =>
          simp only [List.map_cons, List.sum_cons]
          have hsp : ∑ i : Fin M, q i * β q j * (q' i * β q' j +
              (rest.map fun q'' => q'' i * β q'' j).sum) =
              β q j * β q' j * dotVec q q' +
                ∑ i : Fin M, q i * β q j * (rest.map fun q'' => q'' i * β q'' j).sum := by
            have hadd : ∀ i : Fin M, q i * β q j * (q' i * β q' j +
                (rest.map fun q'' => q'' i * β q'' j).sum) =
                q i * β q j * (q' i * β q' j) +
                  q i * β q j * (rest.map fun q'' => q'' i * β q'' j).sum := fun i => by ring
            simp_rw [hadd, Finset.sum_add_distrib]
            congr 1
            unfold dotVec
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hsp, hq_orth q' List.mem_cons_self, mul_zero, zero_add]
          exact ihqs (fun a ha => hq_orth a (List.mem_cons_of_mem _ ha)) hqs.2.2
      have hsplit : ∑ i : Fin M, ∑ j : Fin M,
          (q i * β q j + (qs.map fun q' => q' i * β q' j).sum) ^ 2 =
          normSqVec (β q) +
            ∑ i : Fin M, ∑ j : Fin M, (qs.map fun q' => q' i * β q' j).sum ^ 2 := by
        have hsq : ∑ i : Fin M, ∑ j : Fin M,
            (q i * β q j + (qs.map fun q' => q' i * β q' j).sum) ^ 2 =
            (∑ i : Fin M, ∑ j : Fin M, (q i) ^ 2 * (β q j) ^ 2) +
              2 * (∑ j : Fin M, ∑ i : Fin M,
                q i * β q j * (qs.map fun q' => q' i * β q' j).sum) +
              ∑ i : Fin M, ∑ j : Fin M, (qs.map fun q' => q' i * β q' j).sum ^ 2 := by
          have hexp : ∀ i j : Fin M,
              (q i * β q j + (qs.map fun q' => q' i * β q' j).sum) ^ 2 =
                (q i) ^ 2 * (β q j) ^ 2 +
                  2 * (q i * β q j * (qs.map fun q' => q' i * β q' j).sum) +
                  (qs.map fun q' => q' i * β q' j).sum ^ 2 := fun i j => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hcomm : ∑ i : Fin M, ∑ j : Fin M,
              q i * β q j * (qs.map fun q' => q' i * β q' j).sum =
              ∑ j : Fin M, ∑ i : Fin M,
                q i * β q j * (qs.map fun q' => q' i * β q' j).sum := Finset.sum_comm
          rw [hcomm]
        rw [hsq]
        have hvan : ∑ j : Fin M, ∑ i : Fin M,
            q i * β q j * (qs.map fun q' => q' i * β q' j).sum = 0 :=
          Finset.sum_eq_zero fun j _ => hcross j
        have hnorm_term : ∑ i : Fin M, ∑ j : Fin M, (q i) ^ 2 * (β q j) ^ 2 = normSqVec (β q) := by
          have hpull : ∀ i : Fin M, ∑ j : Fin M, (q i) ^ 2 * (β q j) ^ 2 =
              (q i) ^ 2 * normSqVec (β q) := by
            intro i
            unfold normSqVec
            rw [← Finset.mul_sum]
          simp_rw [hpull, ← Finset.sum_mul]
          change normSqVec q * normSqVec (β q) = normSqVec (β q)
          rw [hq_norm, one_mul]
        rw [hnorm_term, hvan, mul_zero, add_zero]
      simp only [List.map_cons, List.sum_cons]
      rw [hsplit, ihr hqs]
  have hFrob : frobNormSq (rankKMatrix u v) = (Q.map fun q => normSqVec (β q)).sum := by
    unfold frobNormSq
    simp_rw [hW_eq]
    exact hFrob_aux Q hQ_orth
  have hov_aux : ∀ (L : List (Fin M → ℝ)),
      (∑ i : Fin M, S.val i * (L.map fun q => q i * β q i).sum) =
        (L.map fun q => dotVec (fun i => S.val i * q i) (β q)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons q qs ihr =>
      simp only [List.map_cons, List.sum_cons]
      have hterm : ∑ i : Fin M, S.val i * (q i * β q i) =
          dotVec (fun i => S.val i * q i) (β q) := by
        unfold dotVec
        refine Finset.sum_congr rfl fun i _ => by ring
      have hmul : ∀ i : Fin M, S.val i * (q i * β q i +
          (qs.map fun q' => q' i * β q' i).sum) =
          S.val i * (q i * β q i) +
            S.val i * (qs.map fun q' => q' i * β q' i).sum := fun i => by ring
      simp_rw [hmul, Finset.sum_add_distrib]
      rw [hterm, ihr]
  have hov : schmidtOverlap S.val (rankKMatrix u v) =
      (Q.map fun q => dotVec (fun i => S.val i * q i) (β q)).sum := by
    unfold schmidtOverlap
    simp_rw [hW_eq]
    exact hov_aux Q
  have hcs_list : ∀ (L : List (Fin M → ℝ)),
      ((L.map fun q => dotVec (fun i => S.val i * q i) (β q)).sum) ^ 2 ≤
        (L.map fun q => normSqVec (fun i => S.val i * q i)).sum *
          (L.map fun q => normSqVec (β q)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons q qs ihL =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : (dotVec (fun i => S.val i * q i) (β q)) ^ 2 ≤
          normSqVec (fun i => S.val i * q i) * normSqVec (β q) := by
        unfold dotVec normSqVec
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => S.val i * q i) (β q)
      have ha_nn : 0 ≤ normSqVec (fun i => S.val i * q i) := normSqVec_nonneg _
      have hb_nn : 0 ≤ normSqVec (β q) := normSqVec_nonneg _
      have hc_nn : 0 ≤ (qs.map fun q => normSqVec (fun i => S.val i * q i)).sum := by
        clear ihL h1
        induction qs with
        | nil => simp
        | cons q' qs' ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (normSqVec_nonneg _) ih
      have hd_nn : 0 ≤ (qs.map fun q => normSqVec (β q)).sum := by
        clear ihL h1 hc_nn
        induction qs with
        | nil => simp
        | cons q' qs' ih =>
          change 0 ≤ normSqVec (β q') + (qs'.map fun q => normSqVec (β q)).sum
          exact add_nonneg (normSqVec_nonneg _) ih
      let x := dotVec (fun i => S.val i * q i) (β q)
      let y := (qs.map fun q => dotVec (fun i => S.val i * q i) (β q)).sum
      let a := normSqVec (fun i => S.val i * q i)
      let b := normSqVec (β q)
      let c := (qs.map fun q => normSqVec (fun i => S.val i * q i)).sum
      let d := (qs.map fun q => normSqVec (β q)).sum
      have h4 : (2 * x * y) ^ 2 ≤ (a * d + c * b) ^ 2 := by
        have hsq_x : x ^ 2 ≤ a * b := h1
        have hsq_y : y ^ 2 ≤ c * d := ihL
        calc
          (2 * x * y) ^ 2 = 4 * (x ^ 2 * y ^ 2) := by ring
          _ ≤ 4 * ((a * b) * (c * d)) := by gcongr
          _ = 4 * (a * d) * (c * b) := by ring
          _ ≤ (a * d + c * b) ^ 2 := by nlinarith [sq_nonneg (a * d - c * b)]
      have hxy : 2 * x * y ≤ a * d + c * b := by
        have had_nn : 0 ≤ a * d + c * b := add_nonneg (mul_nonneg ha_nn hd_nn) (mul_nonneg hc_nn hb_nn)
        exact (abs_le_of_sq_le_sq' h4 had_nn).2
      change (x + y) ^ 2 ≤ (a + c) * (b + d)
      nlinarith [h1, ihL, hxy]
  have hcoord := orthonormalList_coord_bessel hQ_orth
  let c : Fin M → ℝ := fun i => (Q.map fun q => (q i) ^ 2).sum
  have hc_sum_aux : ∀ (L : List (Fin M → ℝ)),
      (L.map fun q => normSqVec (fun i => S.val i * q i)).sum =
        ∑ i : Fin M, (S.val i) ^ 2 * (L.map fun q => (q i) ^ 2).sum := by
    intro L
    induction L with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hterm : normSqVec (fun i => S.val i * q i) = ∑ i : Fin M, (S.val i) ^ 2 * (q i) ^ 2 := by
        unfold normSqVec
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hterm, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_add]
  have hc_sum_eq : (Q.map fun q => normSqVec (fun i => S.val i * q i)).sum =
      ∑ i : Fin M, (S.val i) ^ 2 * c i := hc_sum_aux Q
  have hQ_len_r : (∑ i : Fin M, c i) ≤ (k : ℝ) := by
    rw [hcoord.2]
    exact_mod_cast hQ_len
  have htail := weighted_tail_le_prefix_sum S c
    (fun i => (hcoord.1 i).1) (fun i => (hcoord.1 i).2) k hQ_len_r
  rw [hov, hFrob]
  calc
    ((Q.map fun q => dotVec (fun i => S.val i * q i) (β q)).sum) ^ 2
      ≤ (Q.map fun q => normSqVec (fun i => S.val i * q i)).sum *
          (Q.map fun q => normSqVec (β q)).sum := hcs_list Q
    _ = (∑ i : Fin M, (S.val i) ^ 2 * c i) * (Q.map fun q => normSqVec (β q)).sum := by
          rw [hc_sum_eq]
    _ ≤ (1 - schmidtTail S.val k) * (Q.map fun q => normSqVec (β q)).sum := by
          gcongr
          clear htail hc_sum_eq hcoord hQ_len_r hcs_list hov hFrob hW_eq hQ_span hQ_orth hQ_len
          induction Q with
          | nil => simp
          | cons q qs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_nonneg (normSqVec_nonneg _) ih

/-! ## Section 2: AGSP Area Law (`D_AGSP · Δ < 1/2` ⇒ `3^{-k}` Tail & `O(log D)` Entropy) -/

/-- Action of a bipartite operator decomposition `K = ∑ α, A_α ⊗ B_α` on a bipartite state
matrix `W : RealMat M`, producing `(K W)_{ij} = ∑ α, (A_α W B_α^T)_{ij}`. -/
def applyBipOp {M : Nat} (K : BipartiteDecomp M M) (W : RealMat M) : RealMat M :=
  fun i j => (K.map fun pr => ∑ a : Fin M, ∑ b : Fin M, pr.1 i a * W a b * pr.2 j b).sum

/-- Applying `applyBipOp K` to a rank-`r` matrix `rankKMatrix u v` produces a matrix of explicit
rank `K.length * r`: `(A_α u_t) ⊗ (B_α v_t)`. -/
theorem applyBipOp_rankK_eq {M r : Nat} (K : BipartiteDecomp M M) (u v : Fin r → (Fin M → ℝ)) :
    ∃ u' v' : Fin (K.length * r) → (Fin M → ℝ),
      applyBipOp K (rankKMatrix u v) = rankKMatrix u' v' := by
  let e : Fin K.length × Fin r ≃ Fin (K.length * r) := finProdFinEquiv
  refine ⟨fun idx i =>
      let (α, t) := e.symm idx
      ∑ a : Fin M, (K.get α).1 i a * u t a,
    fun idx j =>
      let (α, t) := e.symm idx
      ∑ b : Fin M, (K.get α).2 j b * v t b, ?_⟩
  funext i j
  unfold applyBipOp rankKMatrix
  have hsum_fin : ∀ (L : BipartiteDecomp M M),
      (L.map fun pr => ∑ a : Fin M, ∑ b : Fin M,
        pr.1 i a * (∑ t : Fin r, u t a * v t b) * pr.2 j b).sum =
      ∑ α : Fin L.length, ∑ t : Fin r,
        (∑ a : Fin M, (L.get α).1 i a * u t a) * (∑ b : Fin M, (L.get α).2 j b * v t b) := by
    intro L
    induction L with
    | nil => simp
    | cons pr rest ih =>
      simp only [List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.length_cons,
        List.get_eq_getElem]
      rw [ih]
      congr 1
      have hterm : (∑ a : Fin M, ∑ b : Fin M, pr.1 i a * (∑ t : Fin r, u t a * v t b) * pr.2 j b) =
          ∑ t : Fin r, (∑ a : Fin M, pr.1 i a * u t a) * (∑ b : Fin M, pr.2 j b * v t b) := by
        have h1 : ∀ a b : Fin M, pr.1 i a * (∑ t : Fin r, u t a * v t b) * pr.2 j b =
            ∑ t : Fin r, (pr.1 i a * u t a) * (pr.2 j b * v t b) := by
          intro a b
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
        simp_rw [h1]
        have h2 : ∀ a : Fin M,
            (∑ b : Fin M, ∑ t : Fin r, (pr.1 i a * u t a) * (pr.2 j b * v t b)) =
              ∑ t : Fin r, ∑ b : Fin M, (pr.1 i a * u t a) * (pr.2 j b * v t b) :=
          fun a => Finset.sum_comm
        simp_rw [h2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        have h3 : ∀ a : Fin M,
            (∑ b : Fin M, (pr.1 i a * u t a) * (pr.2 j b * v t b)) =
              (pr.1 i a * u t a) * (∑ b : Fin M, pr.2 j b * v t b) :=
          fun a => (Finset.mul_sum _ _ _).symm
        simp_rw [h3, ← Finset.sum_mul]
      exact hterm
  rw [hsum_fin K, ← Fintype.sum_prod_type (fun p : Fin K.length × Fin r =>
    (∑ a : Fin M, (K.get p.1).1 i a * u p.2 a) *
      (∑ b : Fin M, (K.get p.1).2 j b * v p.2 b))]
  exact (Equiv.sum_comp e.symm (fun p : Fin K.length × Fin r =>
    (∑ a : Fin M, (K.get p.1).1 i a * u p.2 a) *
      (∑ b : Fin M, (K.get p.1).2 j b * v p.2 b))).symm

/-- A Hermitian `(D, Δ)`-AGSP preserving ground state `S : SchmidtSpectrum M` with `D * Δ < 1/2`. -/
structure AGSPCertificate (M : Nat) where
  -- Ground-state Schmidt spectrum `σ`.
  spec : SchmidtSpectrum M
  -- Bipartite operator Schmidt decomposition of `K`.
  op : BipartiteDecomp M M
  -- Nonzero operator Schmidt rank `D ≥ 1`.
  rank_pos : 1 ≤ op.length
  -- Excited-state contraction parameter `Δ`.
  delta : ℝ
  -- Nonnegativity of `Δ`.
  delta_nonneg : 0 ≤ delta
  -- ALV ('12) area-law condition `D * Δ < 1/2`.
  product_lt_half : (op.length : ℝ) * delta < 1 / 2
  -- Symmetry on ground overlap: `⟨ψ₀, K W⟩ = ⟨ψ₀, W⟩`.
  ground_overlap_pres : ∀ W : RealMat M,
    schmidtOverlap spec.val (applyBipOp op W) = schmidtOverlap spec.val W
  -- Ground-state preservation: `K |ψ₀⟩ = |ψ₀⟩`, hence for `W_⊥ = W - ⟨ψ₀, W⟩ ψ₀`,
  -- `⟨ψ₀, K W_⊥⟩ = 0` and `‖K W‖_F² = ⟨ψ₀, W⟩² + ‖K W_⊥‖_F² ≤ ⟨ψ₀, W⟩² + Δ² ‖W_⊥‖_F²`.
  excited_frob_contraction : ∀ W : RealMat M,
    frobNormSq (applyBipOp op W) ≤
      (schmidtOverlap spec.val W) ^ 2 +
        delta ^ 2 * (frobNormSq W - (schmidtOverlap spec.val W) ^ 2)

/-- Rank-`r` diagonal truncation matrix `ψ_r` of `SchmidtSpectrum`. -/
def rankRTruncMat {M : Nat} (σ : Fin M → ℝ) (r : Nat) : RealMat M :=
  fun i j => if i = j ∧ i.1 < r then σ i else 0

/-- `rankRTruncMat` is an explicit `rankKMatrix` of rank `r`. -/
theorem rankRTruncMat_eq_rankK {M : Nat} (σ : Fin M → ℝ) (r : Nat) :
    ∃ u v : Fin r → (Fin M → ℝ), rankRTruncMat σ r = rankKMatrix u v := by
  refine ⟨fun t i => if h : i.1 = t.1 then σ i else 0,
    fun t j => if j.1 = t.1 then 1 else 0, ?_⟩
  funext i j
  unfold rankRTruncMat rankKMatrix
  by_cases hij : i = j
  · subst hij
    by_cases hir : i.1 < r
    · simp only [true_and, hir, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i.1, hir⟩]
      · simp
      · intro t _ ht
        have hne : i.1 ≠ t.1 := fun h => ht (Fin.ext h.symm)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [true_and, hir, ↓reduceIte]
      refine (Finset.sum_eq_zero fun t _ => ?_).symm
      have hne : i.1 ≠ t.1 := by omega
      simp [hne]
  · simp only [hij, false_and, ↓reduceIte]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    by_cases h1 : i.1 = t.1
    · have h2 : j.1 ≠ t.1 := fun h => hij (Fin.ext (h1.trans h.symm))
      simp [h1, h2]
    · simp [h1]

/-- Ground overlap and Frobenius norm squared of `rankRTruncMat σ r` both equal `1 - δ_r`. -/
theorem rankRTruncMat_overlap_and_norm {M : Nat} (S : SchmidtSpectrum M) (r : Nat) :
    schmidtOverlap S.val (rankRTruncMat S.val r) = 1 - schmidtTail S.val r ∧
    frobNormSq (rankRTruncMat S.val r) = 1 - schmidtTail S.val r := by
  have hprefix : 1 - schmidtTail S.val r = ∑ i : Fin M, if i.1 < r then (S.val i) ^ 2 else 0 := by
    rw [← S.norm_one]
    unfold schmidtTail
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 < r
    · have hnot : ¬ r ≤ i.1 := by omega
      simp [hi, hnot]
    · have hge : r ≤ i.1 := by omega
      simp [hi, hge]
  refine ⟨?_, ?_⟩
  · rw [hprefix]
    unfold schmidtOverlap rankRTruncMat
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 < r <;> simp [hi, sq]
  · rw [hprefix]
    unfold frobNormSq rankRTruncMat
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · by_cases hi : i.1 < r <;> simp [hi]
    · intro j _ hji
      have hne : i ≠ j := Ne.symm hji
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- **Top Schmidt-Value Floor:** under `D * Δ < 1/2`, `σ₀² ≥ (1 - D Δ²) / D > 3 / (4D)`. -/
theorem agsp_top_schmidt_lb {M : Nat} (C : AGSPCertificate M) :
    (1 - (C.op.length : ℝ) * C.delta ^ 2) / (C.op.length : ℝ) ≤
      (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 ∧
    3 / (4 * (C.op.length : ℝ)) < (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 := by
  let D : ℝ := C.op.length
  have hD_pos : 0 < D := by dsimp [D]; exact_mod_cast C.rank_pos
  have hD_ge1 : 1 ≤ D := by dsimp [D]; exact_mod_cast C.rank_pos
  have htail1 : 1 - schmidtTail C.spec.val 1 = (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 := by
    have h1 := (rankRTruncMat_overlap_and_norm C.spec 1).1
    unfold schmidtOverlap rankRTruncMat at h1
    rw [Finset.sum_eq_single ⟨0, C.spec.dim_pos⟩] at h1
    · simpa [sq] using h1.symm
    · intro i _ hi
      have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      have hnot : ¬ i.1 < 1 := by omega
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hs0_pos : 0 < (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 := by
    have hsum : ∑ i : Fin M, (C.spec.val i) ^ 2 = 1 := C.spec.norm_one
    have hall : ∀ i : Fin M, (C.spec.val i) ^ 2 ≤ (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 := by
      intro i
      have hle : C.spec.val i ≤ C.spec.val ⟨0, C.spec.dim_pos⟩ :=
        C.spec.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      nlinarith [C.spec.nonneg i, C.spec.nonneg ⟨0, C.spec.dim_pos⟩]
    by_contra hle0
    push Not at hle0
    have h0 : (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 = 0 := le_antisymm hle0 (sq_nonneg _)
    have hzero : ∑ i : Fin M, (C.spec.val i) ^ 2 ≤ 0 := by
      calc
        ∑ i : Fin M, (C.spec.val i) ^ 2 ≤ ∑ _i : Fin M, (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 :=
          Finset.sum_le_sum fun i _ => hall i
        _ = 0 := by simp [h0]
    linarith
  obtain ⟨u, v, huv⟩ := rankRTruncMat_eq_rankK C.spec.val 1
  obtain ⟨u', v', huv'⟩ := applyBipOp_rankK_eq C.op u v
  have h1 := rank_k_schmidt_overlap_bound C.spec u' v'
  rw [← huv', ← huv] at h1
  have hov := C.ground_overlap_pres (rankRTruncMat C.spec.val 1)
  have hfrob := C.excited_frob_contraction (rankRTruncMat C.spec.val 1)
  have hnorm1 := rankRTruncMat_overlap_and_norm C.spec 1
  simp only [hnorm1.1, hnorm1.2, htail1] at hov hfrob
  have htailD : 1 - schmidtTail C.spec.val (C.op.length * 1) ≤
      (C.op.length : ℝ) * (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 := by
    rw [mul_one, ← C.spec.norm_one]
    have hprefix : ∑ i : Fin M, (C.spec.val i) ^ 2 - schmidtTail C.spec.val C.op.length =
        ∑ i : Fin M, if i.1 < C.op.length then (C.spec.val i) ^ 2 else 0 := by
      unfold schmidtTail
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < C.op.length
      · have hnot : ¬ C.op.length ≤ i.1 := by omega
        simp [hi, hnot]
      · have hge : C.op.length ≤ i.1 := by omega
        simp [hi, hge]
    rw [hprefix]
    have hcount : (∑ i : Fin M, if i.1 < C.op.length then (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 else 0) ≤
        (C.op.length : ℝ) * (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      gcongr
      have hcard : (Finset.univ.filter fun i : Fin M => i.1 < C.op.length).card ≤ C.op.length := by
        calc
          (Finset.univ.filter fun i : Fin M => i.1 < C.op.length).card
            ≤ (Finset.range C.op.length).card := by
              refine Finset.card_le_card_of_injOn Fin.val (fun i hi => by
                simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
                (fun a _ b _ h => Fin.ext h)
          _ = C.op.length := Finset.card_range _
      exact_mod_cast hcard
    have hle_sum : ∑ i : Fin M, (if i.1 < C.op.length then (C.spec.val i) ^ 2 else 0) ≤
        ∑ i : Fin M, if i.1 < C.op.length then (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · have hle : C.spec.val i ≤ C.spec.val ⟨0, C.spec.dim_pos⟩ :=
          C.spec.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        nlinarith [C.spec.nonneg i, C.spec.nonneg ⟨0, C.spec.dim_pos⟩]
      · exact le_rfl
    exact hle_sum.trans hcount
  rw [hov] at h1
  have hfrob_nn : 0 ≤ frobNormSq (applyBipOp C.op (rankRTruncMat C.spec.val 1)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1_mul : (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 ≤
      (D * (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2) *
        ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 +
          C.delta ^ 2 * ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 -
            (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4)) := by
    have h1' : (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 ≤
        (1 - schmidtTail C.spec.val (C.op.length * 1)) *
          frobNormSq (applyBipOp C.op (rankRTruncMat C.spec.val 1)) := by
      calc
        (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 = ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2) ^ 2 := by ring
        _ ≤ (1 - schmidtTail C.spec.val (C.op.length * 1)) *
              frobNormSq (applyBipOp C.op (rankRTruncMat C.spec.val 1)) := h1
    have hprod_le : (1 - schmidtTail C.spec.val (C.op.length * 1)) *
          frobNormSq (applyBipOp C.op (rankRTruncMat C.spec.val 1)) ≤
        (D * (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2) *
          ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 +
            C.delta ^ 2 * ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 -
              (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4)) := by
      have hleft_nn : 0 ≤ 1 - schmidtTail C.spec.val (C.op.length * 1) := by
        linarith [schmidtTail_le_one C.spec (C.op.length * 1)]
      exact mul_le_mul htailD (by
        have heq4 : ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2) ^ 2 =
            (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 := by ring
        linarith [hfrob, heq4]) hfrob_nn (by positivity)
    exact h1'.trans hprod_le
  have hs0_le1 : (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 ≤ 1 := by
    rw [← htail1]
    linarith [schmidtTail_nonneg C.spec.val 1]
  have hcancel : 1 ≤ D * ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 + C.delta ^ 2) := by
    have hs4_pos : 0 < (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 := by
      have hsq2 : ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2) ^ 2 =
          (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 := by ring
      rw [← hsq2]
      exact pow_pos hs0_pos 2
    have hle_rhs : (D * (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2) *
        ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 +
          C.delta ^ 2 * ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 -
            (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4)) ≤
        (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 *
          (D * ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 + C.delta ^ 2)) := by
      have hdiff : (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 *
          ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 - (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4) ≤
          (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 := by nlinarith
      have hr : (D * (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2) *
          ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 +
            C.delta ^ 2 * ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 -
              (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4)) =
          D * (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 * (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 +
            D * C.delta ^ 2 * ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 *
              ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 - (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4)) := by
        ring
      have hr2 : (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 *
          (D * ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 + C.delta ^ 2)) =
          D * (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 * (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 +
            D * C.delta ^ 2 * (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 := by ring
      rw [hr, hr2]
      gcongr
    have hcomb := h1_mul.trans hle_rhs
    have hfac : (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 * 1 ≤
        (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 4 *
          (D * ((C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 + C.delta ^ 2)) := by
      simpa using hcomb
    exact le_of_mul_le_mul_left hfac hs4_pos
  have h1st : (1 - D * C.delta ^ 2) / D ≤ (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 := by
    rw [div_le_iff₀ hD_pos]
    linarith
  refine ⟨h1st, ?_⟩
  have hDΔ : D * C.delta < 1 / 2 := C.product_lt_half
  have hDΔ2 : D * C.delta ^ 2 < 1 / 4 := by
    have hδ_lt : C.delta < 1 / (2 * D) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hsq : C.delta ^ 2 < (1 / (2 * D)) ^ 2 := by
      nlinarith [C.delta_nonneg]
    have hmul : D * C.delta ^ 2 < D * (1 / (2 * D)) ^ 2 := mul_lt_mul_of_pos_left hsq hD_pos
    have hle : D * (1 / (2 * D)) ^ 2 ≤ 1 / 4 := by
      have heq : D * (1 / (2 * D)) ^ 2 = 1 / (4 * D) := by field_simp; ring
      rw [heq]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_lt_of_le hmul hle
  have hnum_lt : 3 / 4 < 1 - D * C.delta ^ 2 := by linarith
  have hdiv_lt : (3 / 4) / D < (1 - D * C.delta ^ 2) / D := div_lt_div_of_pos_right hnum_lt hD_pos
  have heq34 : (3 / 4) / D = 3 / (4 * D) := by ring
  linarith

/-- **One-Step Schmidt-Tail Contraction (`agsp_schmidt_tail_step`):**
under `D * Δ < 1/2`, for every `r ≥ 1`, `schmidtTail S.val (D * r) ≤ (1 / 3) * schmidtTail S.val r`. -/
theorem agsp_schmidt_tail_step {M : Nat} (C : AGSPCertificate M) {r : Nat} (hr : 1 ≤ r) :
    schmidtTail C.spec.val (C.op.length * r) ≤ (1 / 3 : ℝ) * schmidtTail C.spec.val r := by
  let D : ℝ := C.op.length
  have hD_pos : 0 < D := by dsimp [D]; exact_mod_cast C.rank_pos
  have hD_ge1 : 1 ≤ D := by dsimp [D]; exact_mod_cast C.rank_pos
  have htail_pos : 3 / (4 * D) < 1 - schmidtTail C.spec.val r := by
    have h0 := (agsp_top_schmidt_lb C).2
    have hle : (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 ≤ 1 - schmidtTail C.spec.val r := by
      have hprefix : 1 - schmidtTail C.spec.val r =
          ∑ i : Fin M, if i.1 < r then (C.spec.val i) ^ 2 else 0 := by
        rw [← C.spec.norm_one]
        unfold schmidtTail
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 < r
        · have hnot : ¬ r ≤ i.1 := by omega
          simp [hi, hnot]
        · have hge : r ≤ i.1 := by omega
          simp [hi, hge]
      rw [hprefix]
      have h0mem : (⟨0, C.spec.dim_pos⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
      have hsingle := Finset.single_le_sum (f := fun i : Fin M =>
        if i.1 < r then (C.spec.val i) ^ 2 else 0)
        (fun i _ => by split_ifs <;> positivity) h0mem
      have hr0 : 0 < r := hr
      simpa [hr0] using hsingle
    exact lt_of_lt_of_le h0 hle
  obtain ⟨u, v, huv⟩ := rankRTruncMat_eq_rankK C.spec.val r
  obtain ⟨u', v', huv'⟩ := applyBipOp_rankK_eq C.op u v
  have h1 := rank_k_schmidt_overlap_bound C.spec u' v'
  rw [← huv', ← huv] at h1
  have hov := C.ground_overlap_pres (rankRTruncMat C.spec.val r)
  have hfrob := C.excited_frob_contraction (rankRTruncMat C.spec.val r)
  have hnormr := rankRTruncMat_overlap_and_norm C.spec r
  rw [hnormr.1] at hov hfrob
  rw [hnormr.2] at hfrob
  rw [hov] at h1
  let a := 1 - schmidtTail C.spec.val r
  let δr := schmidtTail C.spec.val r
  let δDr := schmidtTail C.spec.val (C.op.length * r)
  have ha_pos : 0 < a := lt_trans (by positivity) htail_pos
  have h1' : a ^ 2 ≤ (1 - δDr) * (a ^ 2 + C.delta ^ 2 * (a - a ^ 2)) := by
    have hleft_nn : 0 ≤ 1 - δDr := by linarith [schmidtTail_le_one C.spec (C.op.length * r)]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hfrob]) hleft_nn)
  have hsub : a - a ^ 2 = a * δr := by dsimp [a, δr]; ring
  rw [hsub] at h1'
  have hdiv : a ≤ (1 - δDr) * (a + C.delta ^ 2 * δr) := by
    have hfac : (1 - δDr) * (a ^ 2 + C.delta ^ 2 * (a * δr)) =
        a * ((1 - δDr) * (a + C.delta ^ 2 * δr)) := by ring
    rw [hfac] at h1'
    exact le_of_mul_le_mul_left (by linarith) ha_pos
  have hΔ_sq : C.delta ^ 2 ≤ 1 / (4 * D ^ 2) := by
    have hDΔ : D * C.delta < 1 / 2 := C.product_lt_half
    have hδ_lt : C.delta < 1 / (2 * D) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hsq : C.delta ^ 2 ≤ (1 / (2 * D)) ^ 2 := by nlinarith [C.delta_nonneg]
    have heq : (1 / (2 * D)) ^ 2 = 1 / (4 * D ^ 2) := by field_simp; ring
    linarith
  have hratio : C.delta ^ 2 ≤ (1 / 3 : ℝ) * a := by
    have h34 : 3 / (4 * D) ≤ a := htail_pos.le
    calc
      C.delta ^ 2 ≤ 1 / (4 * D ^ 2) := hΔ_sq
      _ ≤ 1 / (4 * D) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      _ = (1 / 3 : ℝ) * (3 / (4 * D)) := by ring
      _ ≤ (1 / 3 : ℝ) * a := mul_le_mul_of_nonneg_left h34 (by norm_num)
  have hδDr_mul : δDr * (a + C.delta ^ 2 * δr) ≤ C.delta ^ 2 * δr := by linarith
  have hden_ge : a ≤ a + C.delta ^ 2 * δr := by
    have : 0 ≤ C.delta ^ 2 * δr := mul_nonneg (sq_nonneg _) (schmidtTail_nonneg _ _)
    linarith
  have hδDr_nn : 0 ≤ δDr := schmidtTail_nonneg _ _
  have hstep1 : δDr * a ≤ δDr * (a + C.delta ^ 2 * δr) := mul_le_mul_of_nonneg_left hden_ge hδDr_nn
  have hstep2 : δDr * a ≤ (1 / 3 : ℝ) * a * δr := by
    calc
      δDr * a ≤ C.delta ^ 2 * δr := hstep1.trans hδDr_mul
      _ ≤ ((1 / 3 : ℝ) * a) * δr := mul_le_mul_of_nonneg_right hratio (schmidtTail_nonneg _ _)
      _ = (1 / 3 : ℝ) * a * δr := by ring
  exact le_of_mul_le_mul_left (by linarith) ha_pos

/-- **Geometric Schmidt-Tail Decay (`agsp_schmidt_tail_exp_decay`):**
for all `k : Nat`, `schmidtTail S.val (D ^ k) ≤ (1 / 3)^k`. -/
theorem agsp_schmidt_tail_exp_decay {M : Nat} (C : AGSPCertificate M) (k : Nat) :
    schmidtTail C.spec.val (C.op.length ^ k) ≤ (1 / 3 : ℝ) ^ k := by
  induction k with
  | zero =>
    simpa using schmidtTail_le_one C.spec 1
  | succ k ih =>
    have hr : 1 ≤ C.op.length ^ k := Nat.one_le_pow k C.op.length C.rank_pos
    have hstep := agsp_schmidt_tail_step C hr
    rw [pow_succ', pow_succ']
    calc
      schmidtTail C.spec.val (C.op.length * C.op.length ^ k)
        ≤ (1 / 3 : ℝ) * schmidtTail C.spec.val (C.op.length ^ k) := hstep
      _ ≤ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by gcongr

/-- Von Neumann entanglement entropy `S(ρ_A) = -∑_i σ_i^2 ln(σ_i^2)` (in nats). -/
noncomputable def entanglementEntropy {M : Nat} (σ : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, if 0 < σ i then -((σ i) ^ 2 * Real.log ((σ i) ^ 2)) else 0

/-- Elementary Gibbs / log-sum inequality on any finite set of indices:
if `p_i ≥ 0` on `s : Finset (Fin M)` with total weight `P = ∑_{i ∈ s} p_i` and `0 < P ≤ 1`, then
`∑_{i ∈ s} (if 0 < p_i then -(p_i * log p_i) else 0) ≤ P * log(s.card) + 2 * √P`?
Here we prove the cleaner `-p log p` shell bound using `Real.log x ≤ x - 1` (`log_le_sub_one_of_pos`):
for `0 < q_i ≤ 1`, `-q_i log q_i ≤ q_i log(N / P) + P / N - q_i` on each shell, and
`-P log P ≤ 2 √P` via `log(1/P) = 2 log(1/√P) ≤ 2 (1/√P - 1) ≤ 2 / √P`. -/
private theorem shell_entropy_bound {M : Nat} (s : Finset (Fin M)) (p : Fin M → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (_hp_sum_le1 : ∑ i ∈ s, p i ≤ 1) :
    (∑ i ∈ s, if 0 < p i then -(p i * Real.log (p i)) else 0) ≤
      (∑ i ∈ s, p i) * Real.log (s.card : ℝ) + 2 * Real.sqrt (∑ i ∈ s, p i) := by
  let P := ∑ i ∈ s, p i
  have hP_nn : 0 ≤ P := Finset.sum_nonneg hp_nn
  rcases eq_or_lt_of_le hP_nn with hP0 | hP_pos
  · have hP0' : P = 0 := hP0.symm
    have hall0 : ∀ i ∈ s, p i = 0 := by
      intro i hi
      have hle : p i ≤ P := Finset.single_le_sum hp_nn hi
      rw [hP0'] at hle
      linarith [hp_nn i hi]
    have hsum0 : (∑ i ∈ s, if 0 < p i then -(p i * Real.log (p i)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hall0 i hi]
      simp
    rw [hsum0]
    change 0 ≤ P * Real.log (s.card : ℝ) + 2 * Real.sqrt P
    rw [hP0']
    simp
  · have hs_pos : 0 < s.card := by
      by_contra h0
      have hcard0 : s.card = 0 := by omega
      dsimp [P] at hP_pos
      rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty] at hP_pos
      exact lt_irrefl 0 hP_pos
    let N : ℝ := s.card
    have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast hs_pos
    have hterm : ∀ i ∈ s,
        (if 0 < p i then -(p i * Real.log (p i)) else 0) ≤
          p i * Real.log (N / P) + P / N - p i := by
      intro i hi
      by_cases hpi : 0 < p i
      · simp only [hpi, ↓reduceIte]
        have harg : 0 < P / (N * p i) := by positivity
        have hlog := Real.log_le_sub_one_of_pos harg
        have hmul := mul_le_mul_of_nonneg_left hlog hpi.le
        have hid : p i * Real.log (P / (N * p i)) =
            p i * Real.log P - p i * Real.log N - p i * Real.log (p i) := by
          rw [Real.log_div hP_pos.ne' (by positivity), Real.log_mul hN_pos.ne' hpi.ne']
          ring
        have hNP : p i * Real.log (N / P) = p i * Real.log N - p i * Real.log P := by
          rw [Real.log_div hN_pos.ne' hP_pos.ne']
          ring
        have hcancel : p i * (P / (N * p i) - 1) = P / N - p i := by
          have hne : p i ≠ 0 := hpi.ne'
          field_simp
        linarith
      · have hpi0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp_nn i hi)
        rw [hpi0]
        simp only [lt_irrefl, ↓reduceIte, zero_mul, sub_zero, zero_add]
        exact div_nonneg hP_nn hN_pos.le
    have hsum_le : (∑ i ∈ s, if 0 < p i then -(p i * Real.log (p i)) else 0) ≤
        P * Real.log (N / P) := by
      calc
        (∑ i ∈ s, if 0 < p i then -(p i * Real.log (p i)) else 0)
          ≤ ∑ i ∈ s, (p i * Real.log (N / P) + P / N - p i) := Finset.sum_le_sum hterm
        _ = (∑ i ∈ s, p i) * Real.log (N / P) + (s.card : ℝ) * (P / N) - ∑ i ∈ s, p i := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
              Finset.sum_const, nsmul_eq_mul]
        _ = P * Real.log (N / P) := by
            have hN_ne : N ≠ 0 := hN_pos.ne'
            change P * Real.log (N / P) + N * (P / N) - P = P * Real.log (N / P)
            field_simp
            ring
    have hsplit : P * Real.log (N / P) = P * Real.log N + P * Real.log (1 / P) := by
      rw [Real.log_div hN_pos.ne' hP_pos.ne', Real.log_div one_ne_zero hP_pos.ne', Real.log_one]
      ring
    have hP_sqrt : P * Real.log (1 / P) ≤ 2 * Real.sqrt P := by
      let u := 1 / Real.sqrt P
      have hu_pos : 0 < u := by positivity
      have hu_sq : u ^ 2 = 1 / P := by
        dsimp [u]
        rw [div_pow, one_pow, Real.sq_sqrt hP_pos.le]
      have hlog_u := Real.log_le_sub_one_of_pos hu_pos
      have hlog_1P : Real.log (1 / P) = 2 * Real.log u := by
        rw [← hu_sq, Real.log_pow]
        norm_num
      calc
        P * Real.log (1 / P) = 2 * P * Real.log u := by rw [hlog_1P]; ring
        _ ≤ 2 * P * (u - 1) := by gcongr
        _ ≤ 2 * P * u := by
            have : P * (u - 1) ≤ P * u := mul_le_mul_of_nonneg_left (by linarith) hP_pos.le
            linarith
        _ = 2 * Real.sqrt P := by
            dsimp [u]
            have hne : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP_pos).ne'
            calc
              2 * P * (1 / Real.sqrt P) = 2 * ((Real.sqrt P) ^ 2 / Real.sqrt P) := by
                rw [Real.sq_sqrt hP_pos.le]; ring
              _ = 2 * Real.sqrt P := by
                congr 1
                field_simp
    linarith

/-- **AGSP Entanglement Area Law (`agsp_entanglement_entropy_area_law`):**
for any `AGSPCertificate M` (`D * Δ < 1/2`), the von Neumann entanglement entropy satisfies
`entanglementEntropy S.val ≤ (9 / 4) * Real.log D + 5`. -/
theorem agsp_entanglement_entropy_area_law {M : Nat} (C : AGSPCertificate M) :
    entanglementEntropy C.spec.val ≤ (9 / 4 : ℝ) * Real.log (C.op.length : ℝ) + 5 := by
  let D := C.op.length
  have hD_ge1 : 1 ≤ D := C.rank_pos
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD_ge1)
  by_cases hD1 : D = 1
  · have htail1 : schmidtTail C.spec.val 1 = 0 := by
      have htail_k : ∀ k : Nat, schmidtTail C.spec.val 1 ≤ (1 / 3 : ℝ) ^ k := by
        intro k
        have hd := agsp_schmidt_tail_exp_decay C k
        have hlen1 : C.op.length = 1 := hD1
        rw [hlen1, one_pow] at hd
        exact hd
      have hle0 : schmidtTail C.spec.val 1 ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have harch := exists_pow_lt_of_lt_one hgt (by norm_num : (1 / 3 : ℝ) < 1)
        obtain ⟨k, hk⟩ := harch
        linarith [htail_k k]
      exact le_antisymm hle0 (schmidtTail_nonneg _ _)
    have hall0 : ∀ i : Fin M, i.1 ≠ 0 → C.spec.val i = 0 := by
      intro i hi
      have hle : (C.spec.val i) ^ 2 ≤ schmidtTail C.spec.val 1 := by
        unfold schmidtTail
        have hmem : i ∈ Finset.univ := Finset.mem_univ i
        have hs := Finset.single_le_sum (f := fun j : Fin M =>
          if 1 ≤ j.1 then (C.spec.val j) ^ 2 else 0) (fun j _ => by split_ifs <;> positivity) hmem
        have hge1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr hi
        simpa [hge1] using hs
      have hsq0 : (C.spec.val i) ^ 2 = 0 :=
        le_antisymm (hle.trans htail1.le) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hs0_sq : (C.spec.val ⟨0, C.spec.dim_pos⟩) ^ 2 = 1 := by
      have hn := C.spec.norm_one
      rw [Finset.sum_eq_single ⟨0, C.spec.dim_pos⟩] at hn
      · exact hn
      · intro i _ hi
        have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        simp [hall0 i h0]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hs0 : C.spec.val ⟨0, C.spec.dim_pos⟩ = 1 := by
      have hpos := C.spec.nonneg ⟨0, C.spec.dim_pos⟩
      nlinarith
    have hent0 : entanglementEntropy C.spec.val = 0 := by
      unfold entanglementEntropy
      rw [Finset.sum_eq_single ⟨0, C.spec.dim_pos⟩]
      · simp [hs0]
      · intro i _ hi
        have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        simp [hall0 i h0]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hent0]
    have hlen1 : C.op.length = 1 := hD1
    simp [hlen1]
  · have hD2 : 2 ≤ D := by omega
    let K := M + 1
    have hpow_gt : M < D ^ K := by
      have h2k : M < 2 ^ (M + 1) :=
        lt_of_lt_of_le (@Nat.lt_two_pow_self M) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hpow_mono : 2 ^ K ≤ D ^ K := Nat.pow_le_pow_left hD2 K
      exact lt_of_lt_of_le h2k hpow_mono
    let shell : Nat → Finset (Fin M) := fun k =>
      if k = 0 then Finset.univ.filter fun i => i.1 < D
      else Finset.univ.filter fun i => D ^ k ≤ i.1 ∧ i.1 < D ^ (k + 1)
    have hshell_part : ∀ i : Fin M,
        ∃! k : Nat, k ∈ Finset.range K ∧ i ∈ shell k := by
      intro i
      by_cases hiD : i.1 < D
      · refine ⟨0, ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · simp [shell, hiD]
        · rintro k' ⟨_, hk'⟩
          by_cases hk0 : k' = 0
          · exact hk0
          · simp only [shell, hk0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
            have hle : D ≤ D ^ k' := by
              have h1 : 1 ≤ k' := Nat.one_le_iff_ne_zero.mpr hk0
              calc D = D ^ 1 := (pow_one D).symm
                _ ≤ D ^ k' := Nat.pow_le_pow_right hD_ge1 h1
            have hlt : i.1 < D ^ k' := lt_of_lt_of_le hiD hle
            omega
      · have hex : ∃ k < K, 1 ≤ k ∧ D ^ k ≤ i.1 ∧ i.1 < D ^ (k + 1) := by
          have hset : ∀ m : Nat, D ≤ m → m < D ^ K →
              ∃ k < K, 1 ≤ k ∧ D ^ k ≤ m ∧ m < D ^ (k + 1) := by
            clear hpow_gt i hiD
            induction K with
            | zero => intro m hm hlt; simp at hlt; omega
            | succ n ihn =>
              intro m hm hlt
              by_cases hlt_n : m < D ^ n
              · obtain ⟨k, hk_lt, hk1, hk2, hk3⟩ := ihn m hm hlt_n
                exact ⟨k, Nat.lt_succ_of_lt hk_lt, hk1, hk2, hk3⟩
              · have hn1 : 1 ≤ n := by
                  by_contra hn0
                  have hn0' : n = 0 := by omega
                  subst hn0'
                  simp only [zero_add, pow_one] at hlt
                  omega
                exact ⟨n, Nat.lt_succ_self n, hn1, le_of_not_gt hlt_n, hlt⟩
          exact hset i.1 (le_of_not_gt hiD) (lt_trans i.isLt hpow_gt)
        obtain ⟨k, hk_lt, hk1, hk2, hk3⟩ := hex
        have hk0 : k ≠ 0 := by omega
        refine ⟨k, ⟨Finset.mem_range.mpr hk_lt, ?_⟩, ?_⟩
        · simp [shell, hk0, hk2, hk3]
        · rintro k' ⟨_, hk'⟩
          by_cases hk'0 : k' = 0
          · subst hk'0
            simp only [shell, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
            omega
          · simp only [shell, hk'0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hp : D ^ (k' + 1) ≤ D ^ k := Nat.pow_le_pow_right hD_ge1 hlt
              omega
            · have hp : D ^ (k + 1) ≤ D ^ k' := Nat.pow_le_pow_right hD_ge1 hgt
              omega
    have hsum_shells : entanglementEntropy C.spec.val =
        ∑ k ∈ Finset.range K,
          ∑ i ∈ shell k, if 0 < C.spec.val i then
            -((C.spec.val i) ^ 2 * Real.log ((C.spec.val i) ^ 2)) else 0 := by
      unfold entanglementEntropy
      symm
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
        obtain ⟨k, hk, _⟩ := hshell_part i
        exact ⟨k, Finset.mem_range.mp hk.1, hk.2⟩
      · intro k₁ hk₁ k₂ hk₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i hi1 hi2
        obtain ⟨_, _, hu⟩ := hshell_part i
        exact hne ((hu k₁ ⟨Finset.mem_coe.mp hk₁, hi1⟩).trans
          (hu k₂ ⟨Finset.mem_coe.mp hk₂, hi2⟩).symm)
    have hshell_each : ∀ k ∈ Finset.range K,
        (∑ i ∈ shell k, if 0 < C.spec.val i then
            -((C.spec.val i) ^ 2 * Real.log ((C.spec.val i) ^ 2)) else 0) ≤
          (1 / 3 : ℝ) ^ k * ((k + 1 : ℝ) * Real.log (D : ℝ)) +
            2 * ((1 / Real.sqrt 3) ^ k) := by
      intro k _
      let p : Fin M → ℝ := fun i => (C.spec.val i) ^ 2
      have hif : (∑ i ∈ shell k, if 0 < C.spec.val i then
            -((C.spec.val i) ^ 2 * Real.log ((C.spec.val i) ^ 2)) else 0) =
          (∑ i ∈ shell k, if 0 < p i then -(p i * Real.log (p i)) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : 0 < C.spec.val i ↔ 0 < p i := by
          dsimp [p]
          constructor
          · intro h; positivity
          · intro h
            rcases lt_or_ge 0 (C.spec.val i) with hp | hn
            · exact hp
            · have h0 : C.spec.val i = 0 := le_antisymm hn (C.spec.nonneg i)
              rw [h0] at h
              norm_num at h
        simp [hiff, p]
      rw [hif]
      have hp_sum1 : ∑ i ∈ shell k, p i ≤ 1 := by
        calc
          ∑ i ∈ shell k, p i ≤ ∑ i : Fin M, p i :=
            Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
          _ = 1 := C.spec.norm_one
      have hgb := shell_entropy_bound (shell k) p (fun i _ => sq_nonneg _) hp_sum1
      have hP_le : ∑ i ∈ shell k, p i ≤ (1 / 3 : ℝ) ^ k := by
        by_cases hk0 : k = 0
        · subst hk0
          simpa using hp_sum1
        · have hle_tail : ∑ i ∈ shell k, p i ≤ schmidtTail C.spec.val (D ^ k) := by
            unfold schmidtTail
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
            intro i hi
            simp only [shell, hk0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi.1]
          exact hle_tail.trans (agsp_schmidt_tail_exp_decay C k)
      have hcard_le : (shell k).card ≤ D ^ (k + 1) := by
        calc
          (shell k).card ≤ (Finset.range (D ^ (k + 1))).card := by
            refine Finset.card_le_card_of_injOn Fin.val (fun i hi => ?_)
              (fun a _ b _ h => Fin.ext h)
            simp only [Finset.mem_coe] at hi
            by_cases hk0 : k = 0
            · subst hk0
              simp only [shell, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simpa using hi
            · simp only [shell, hk0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)
          _ = D ^ (k + 1) := Finset.card_range _
      have hlog_card : Real.log ((shell k).card : ℝ) ≤ (k + 1 : ℝ) * Real.log (D : ℝ) := by
        by_cases hc0 : (shell k).card = 0
        · rw [hc0]
          simp only [Nat.cast_zero, Real.log_zero]
          positivity
        · have hc_pos : (0 : ℝ) < (shell k).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
          calc
            Real.log ((shell k).card : ℝ) ≤ Real.log ((D ^ (k + 1) : Nat) : ℝ) :=
              Real.log_le_log hc_pos (by exact_mod_cast hcard_le)
            _ = Real.log ((D : ℝ) ^ (k + 1)) := by push_cast; rfl
            _ = ((k + 1 : Nat) : ℝ) * Real.log (D : ℝ) := Real.log_pow (D : ℝ) (k + 1)
            _ = (k + 1 : ℝ) * Real.log (D : ℝ) := by push_cast; ring
      have hsqrt_le : Real.sqrt (∑ i ∈ shell k, p i) ≤ (1 / Real.sqrt 3) ^ k := by
        have h13 : ((1 / Real.sqrt 3 : ℝ) ^ k) ^ 2 = (1 / 3 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul, div_pow, one_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        calc
          Real.sqrt (∑ i ∈ shell k, p i) ≤ Real.sqrt ((1 / 3 : ℝ) ^ k) := Real.sqrt_le_sqrt hP_le
          _ = Real.sqrt (((1 / Real.sqrt 3 : ℝ) ^ k) ^ 2) := by rw [h13]
          _ = (1 / Real.sqrt 3) ^ k := Real.sqrt_sq (by positivity)
      have hlog_nn : 0 ≤ (k + 1 : ℝ) * Real.log (D : ℝ) := by positivity
      have hP_nn : 0 ≤ ∑ i ∈ shell k, p i := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hmul_le : (∑ i ∈ shell k, p i) * Real.log ((shell k).card : ℝ) ≤
          (1 / 3 : ℝ) ^ k * ((k + 1 : ℝ) * Real.log (D : ℝ)) := by
        rcases le_or_gt 0 (Real.log ((shell k).card : ℝ)) with hl0 | hl0
        · exact mul_le_mul hP_le hlog_card hl0 (by positivity)
        · have hnp : (∑ i ∈ shell k, p i) * Real.log ((shell k).card : ℝ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hP_nn hl0.le
          have hrhs : 0 ≤ (1 / 3 : ℝ) ^ k * ((k + 1 : ℝ) * Real.log (D : ℝ)) := by positivity
          exact hnp.trans hrhs
      linarith
    have hgeom1 : ∀ n : Nat,
        ∑ k ∈ Finset.range n, (1 / 3 : ℝ) ^ k * ((k : ℝ) + 1) ≤ 9 / 4 := by
      intro n
      have hex : ∀ m : Nat,
          4 * (∑ k ∈ Finset.range m, (1 / 3 : ℝ) ^ k * ((k : ℝ) + 1)) +
            (6 * (m : ℝ) + 9) * (1 / 3 : ℝ) ^ m = 9 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, mul_add]
          push_cast
          rw [pow_succ']
          linarith [ihm]
      have hnn : 0 ≤ (6 * (n : ℝ) + 9) * (1 / 3 : ℝ) ^ n := by positivity
      linarith [hex n]
    have hgeom2 : ∀ n : Nat, ∑ k ∈ Finset.range n, (1 / Real.sqrt 3) ^ k ≤ 5 / 2 := by
      intro n
      have hq : 1 / Real.sqrt 3 ≤ 3 / 5 := by
        have h3 : (5 : ℝ) / 3 ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
          exact Real.sqrt_le_sqrt (by norm_num)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hle_35 : ∑ k ∈ Finset.range n, (1 / Real.sqrt 3) ^ k ≤
          ∑ k ∈ Finset.range n, (3 / 5 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact pow_le_pow_left₀ (by positivity) hq k
      have hex : ∀ m : Nat,
          2 * (∑ k ∈ Finset.range m, (3 / 5 : ℝ) ^ k) + 5 * (3 / 5 : ℝ) ^ m = 5 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, mul_add, pow_succ']
          linarith [ihm]
      have hnn : 0 ≤ (5 : ℝ) * (3 / 5 : ℝ) ^ n := by positivity
      linarith [hex n, hle_35]
    rw [hsum_shells]
    calc
      (∑ k ∈ Finset.range K,
          ∑ i ∈ shell k, if 0 < C.spec.val i then
            -((C.spec.val i) ^ 2 * Real.log ((C.spec.val i) ^ 2)) else 0)
        ≤ ∑ k ∈ Finset.range K,
            ((1 / 3 : ℝ) ^ k * ((k + 1 : ℝ) * Real.log (D : ℝ)) +
              2 * ((1 / Real.sqrt 3) ^ k)) := Finset.sum_le_sum hshell_each
      _ = (∑ k ∈ Finset.range K, (1 / 3 : ℝ) ^ k * ((k : ℝ) + 1)) * Real.log (D : ℝ) +
            2 * ∑ k ∈ Finset.range K, (1 / Real.sqrt 3) ^ k := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (9 / 4 : ℝ) * Real.log (D : ℝ) + 2 * (5 / 2) := by
          gcongr
          · exact hgeom1 K
          · exact hgeom2 K
      _ = (9 / 4 : ℝ) * Real.log (D : ℝ) + 5 := by ring

/-! ## Section 3: ALV ('12) `Õ((log d)³ / γ)` Bound & Poly-Bond MPS Theorem -/

/-- **ALV ('12) Frustration-Free 1D Area Law (`Õ((log d)³ / γ)`):**
when a 1D frustration-free gapped chain (`d ≥ 2`, `0 < γ`) admits a block-Chebyshev AGSP
certificate (`D * Δ < 1/2`) whose Schmidt rank obeys `Real.log D ≤ C_log * (Real.log d)³ / γ`,
the entanglement entropy across the cut is bounded by `(9 / 4) * C_log * (Real.log d)³ / γ + 5`. -/
theorem alv12_frustration_free_area_law {M : Nat} (C : AGSPCertificate M)
    (d : Nat) (_hd : 2 ≤ d) (γ C_log : ℝ) (_hγ : 0 < γ)
    (hD_bound : Real.log (C.op.length : ℝ) ≤ C_log * (Real.log (d : ℝ)) ^ 3 / γ) :
    entanglementEntropy C.spec.val ≤
      (9 / 4 : ℝ) * C_log * (Real.log (d : ℝ)) ^ 3 / γ + 5 := by
  have hent := agsp_entanglement_entropy_area_law C
  have hmul : (9 / 4 : ℝ) * Real.log (C.op.length : ℝ) ≤
      (9 / 4 : ℝ) * (C_log * (Real.log (d : ℝ)) ^ 3 / γ) :=
    mul_le_mul_of_nonneg_left hD_bound (by norm_num)
  have heq : (9 / 4 : ℝ) * (C_log * (Real.log (d : ℝ)) ^ 3 / γ) =
      (9 / 4 : ℝ) * C_log * (Real.log (d : ℝ)) ^ 3 / γ := by ring
  linarith

/-- **Chebyshev AGSP Product Condition (`D_AGSP(ℓ) · Δ_ℓ < 1/2`):**
for any local Hamiltonian cut with MPO polynomial rank bound `D_AGSP(r, ℓ) = (ℓ + 1)(r + 2)^ℓ`
and effective spectral ratio satisfying `2 * D_AGSP(r, ℓ) * ((1 - √(γ/normH))/(1 + √(γ/normH)))^ℓ < 1/2`,
Module 1's sharp damping bound establishes `D_AGSP(r, ℓ) * |K_ℓ(E)| < 1/2`. -/
theorem alv12_chebyshev_product_condition (r ℓ : Nat) (normH γ E : ℝ)
    (hγ : 0 < γ) (hlt : γ < normH) (hlo : γ ≤ E) (hhi : E ≤ normH)
    (hprod : (dAGSP r ℓ : ℝ) *
      (2 * ((1 - Real.sqrt (γ / normH)) / (1 + Real.sqrt (γ / normH))) ^ ℓ) < 1 / 2) :
    (dAGSP r ℓ : ℝ) * |(chebAGSPPoly normH γ ℓ).eval E| < 1 / 2 := by
  have hdamp := chebAGSP_sharp_damping hγ hlt hlo hhi ℓ
  have hnn : (0 : ℝ) ≤ dAGSP r ℓ := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hdamp hnn
  exact lt_of_le_of_lt hmul hprod

/-- **General 1D Gapped Poly-Bond MPS Approximation Theorem:**
on an `N`-site 1D gapped chain (`N ≥ 2`) where each cut `c : Fin (N - 1)` admits an
`AGSPCertificate` of Schmidt rank `≤ D_max`, choosing `k : Nat` such that `N ≤ 3 ^ k * ε²`
gives uniform bond dimension `D_bond = D_max ^ k` (polynomial in `N` and `1/ε` whenever `D_max` is
constant or `O(poly(N))`), with cutwise tail `schmidtTail ≤ ε² / N` and total sequential MPS
truncation error `∑ c, schmidtTail_c ≤ ε²`. -/
theorem oneD_gapped_poly_bond_mps_theorem (N M : Nat) (hN : 2 ≤ N)
    (cuts : Fin (N - 1) → AGSPCertificate M) (D_max : Nat)
    (hD_le : ∀ c : Fin (N - 1), (cuts c).op.length ≤ D_max)
    (ε : ℝ) (_hε : 0 < ε) (k : Nat) (hk : (N : ℝ) ≤ (3 : ℝ) ^ k * ε ^ 2) :
    let D_bond := D_max ^ k
    (∀ c : Fin (N - 1), schmidtTail (cuts c).spec.val D_bond ≤ ε ^ 2 / (N : ℝ)) ∧
    (∑ c : Fin (N - 1), schmidtTail (cuts c).spec.val D_bond ≤ ε ^ 2) := by
  intro D_bond
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have h3_le : (1 / 3 : ℝ) ^ k ≤ ε ^ 2 / (N : ℝ) := by
    rw [one_div, inv_pow, le_div_iff₀ hN_pos, inv_mul_le_iff₀ hpow_pos]
    linarith
  have hcut : ∀ c : Fin (N - 1), schmidtTail (cuts c).spec.val D_bond ≤ ε ^ 2 / (N : ℝ) := by
    intro c
    have hpow_mono : (cuts c).op.length ^ k ≤ D_bond := Nat.pow_le_pow_left (hD_le c) k
    have h1 := schmidtTail_antitone (cuts c).spec.val hpow_mono
    have h2 := agsp_schmidt_tail_exp_decay (cuts c) k
    exact h1.trans (h2.trans h3_le)
  refine ⟨hcut, ?_⟩
  calc
    ∑ c : Fin (N - 1), schmidtTail (cuts c).spec.val D_bond
      ≤ ∑ _c : Fin (N - 1), ε ^ 2 / (N : ℝ) := Finset.sum_le_sum fun c _ => hcut c
    _ = ((N - 1 : Nat) : ℝ) * (ε ^ 2 / (N : ℝ)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (ε ^ 2 / (N : ℝ)) := by
        have hle : ((N - 1 : Nat) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        gcongr
    _ = ε ^ 2 := mul_div_cancel₀ _ hN_pos.ne'

/-! ## Section 4: Direct Bridge to `PNP.PaturiMarkovChebyshevDegreeLB` -/

/-- Exact Taylor expansion of a polynomial `p : ℝ[X]` around `1` evaluated at `1 + δ`:
`p.eval (1 + δ) = ∑ k ∈ range (p.natDegree + 1), ((derivative^[k] p).eval 1 / k!) * δ^k`. -/
theorem poly_taylor_eval_one_add (p : ℝ[X]) (δ : ℝ) :
    p.eval (1 + δ) = ∑ k ∈ Finset.range (p.natDegree + 1),
      ((Polynomial.derivative^[k] p).eval 1 / ((Nat.factorial k : Nat) : ℝ)) * δ ^ k := by
  have hte : p.eval (1 + δ) = (Polynomial.taylor 1 p).eval δ := by
    rw [Polynomial.taylor_eval]
    ring_nf
  rw [hte, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (Polynomial.natDegree_taylor p 1).le
    (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.taylor_coeff]
  have hfac : ((Nat.factorial k : Nat) : ℝ) * (Polynomial.hasseDeriv k p).eval 1 =
      (Polynomial.derivative^[k] p).eval 1 := by
    have hsm := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) k) p
    have hev := congrArg (fun q : ℝ[X] => q.eval 1) hsm
    simpa [LinearMap.smul_apply, nsmul_eq_mul, Polynomial.eval_mul] using hev
  have hfac_pos : ((Nat.factorial k : Nat) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos k).ne'
  rw [← hfac]
  field_simp

/-- **Bridge to `PNP.PaturiSymApprox.chebyshev_iterate_deriv_eval_one_le`:**
combines the live Markov–Chebyshev derivative bound `T_ℓ^{(k)}(1) ≤ ℓ^{2k} / k!` with Taylor
expansion at `x = 1` to prove `|(T_ℓ).eval (1 + δ)| ≤ exp(ℓ² δ)` for all `δ ≥ 0`, complementing
Module 1's exponential AGSP damping lower bound. -/
theorem bridge_chebyshev_agsp_to_paturi_markov (ℓ : Nat) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ k : Nat,
      0 ≤ (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ (ℓ : ℤ))).eval 1 ∧
      (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ (ℓ : ℤ))).eval 1 ≤
        (ℓ : ℝ) ^ (2 * k) / ((Nat.factorial k : Nat) : ℝ)) ∧
    |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (1 + δ)| ≤
      Real.exp ((ℓ : ℝ) ^ 2 * δ) := by
  refine ⟨fun k => by
      simpa using PNP.PaturiSymApprox.chebyshev_iterate_deriv_eval_one_le ℓ k, ?_⟩
  let Tℓ := Polynomial.Chebyshev.T ℝ (ℓ : ℤ)
  have htay := poly_taylor_eval_one_add Tℓ δ
  have hterm_nn : ∀ k ∈ Finset.range (Tℓ.natDegree + 1),
      0 ≤ ((Polynomial.derivative^[k] Tℓ).eval 1 / ((Nat.factorial k : Nat) : ℝ)) * δ ^ k := by
    intro k _
    have h0 := (PNP.PaturiSymApprox.chebyshev_iterate_deriv_eval_one_le ℓ k).1
    have h0' : 0 ≤ (Polynomial.derivative^[k] Tℓ).eval 1 := by simpa [Tℓ] using h0
    positivity
  have hval_nn : 0 ≤ Tℓ.eval (1 + δ) := by
    rw [htay]
    exact Finset.sum_nonneg hterm_nn
  rw [abs_of_nonneg hval_nn, htay]
  have hterm_le : ∀ k ∈ Finset.range (Tℓ.natDegree + 1),
      ((Polynomial.derivative^[k] Tℓ).eval 1 / ((Nat.factorial k : Nat) : ℝ)) * δ ^ k ≤
        ((ℓ : ℝ) ^ 2 * δ) ^ k / ((Nat.factorial k : Nat) : ℝ) := by
    intro k _
    have hub := (PNP.PaturiSymApprox.chebyshev_iterate_deriv_eval_one_le ℓ k).2
    have hub' : (Polynomial.derivative^[k] Tℓ).eval 1 ≤
        (ℓ : ℝ) ^ (2 * k) / ((Nat.factorial k : Nat) : ℝ) := by simpa [Tℓ] using hub
    have hfac_ge1 : (1 : ℝ) ≤ ((Nat.factorial k : Nat) : ℝ) := by
      exact_mod_cast Nat.factorial_pos k
    have hfac_pos : (0 : ℝ) < ((Nat.factorial k : Nat) : ℝ) := by positivity
    calc
      ((Polynomial.derivative^[k] Tℓ).eval 1 / ((Nat.factorial k : Nat) : ℝ)) * δ ^ k
        ≤ ((ℓ : ℝ) ^ (2 * k) / ((Nat.factorial k : Nat) : ℝ) /
            ((Nat.factorial k : Nat) : ℝ)) * δ ^ k := by gcongr
      _ ≤ ((ℓ : ℝ) ^ (2 * k) / ((Nat.factorial k : Nat) : ℝ) / 1) * δ ^ k := by gcongr
      _ = ((ℓ : ℝ) ^ 2 * δ) ^ k / ((Nat.factorial k : Nat) : ℝ) := by
          rw [div_one, pow_mul, mul_pow]
          ring
  calc
    ∑ k ∈ Finset.range (Tℓ.natDegree + 1),
        ((Polynomial.derivative^[k] Tℓ).eval 1 / ((Nat.factorial k : Nat) : ℝ)) * δ ^ k
      ≤ ∑ k ∈ Finset.range (Tℓ.natDegree + 1),
          ((ℓ : ℝ) ^ 2 * δ) ^ k / ((Nat.factorial k : Nat) : ℝ) :=
          Finset.sum_le_sum hterm_le
    _ ≤ Real.exp ((ℓ : ℝ) ^ 2 * δ) :=
          Real.sum_le_exp_of_nonneg (by positivity) (Tℓ.natDegree + 1)

end PNP.OneDGappedAreaLawMPSTheorem

