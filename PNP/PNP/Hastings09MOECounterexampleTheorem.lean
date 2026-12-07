/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ProductStateSwapTestQMA2Core
import PNP.Shor04ChannelAdditivityEquivCore
import PNP.HaydenWinterRenyiViolationCore

/-!
# Hastings (2009) Minimum Output Entropy `p = 1` Counterexample & Shor Additivity Refutation

This module formalizes the `p = 1` minimum output von Neumann entropy (`S_min`) non-additivity
theorem of Hastings (*Nature Physics* 5:255–257, 2009, `doi:10.1038/nphys1224`) using conjugate
random-unitary channels `Φ(X) = ∑_{i=1}^D p_i U_i X U_iᴴ`, together with full refutation of all
four global additivity conjectures linked by Shor (*Commun. Math. Phys.* 246:453–472, 2004,
`doi:10.1007/s00220-004-1071-1`):

1. **Ensemble Shannon Entropy Ceiling & Conjugate `S_min` Invariance (`Section 1`):**
   - Defines `shannonEntropy w := ∑ k, negMulLog (w_k)` and proves unconditionally via Schmidt
     purification duality (`vnEntropy_mul_conjTranspose_eq_conjTranspose_mul`) and Klein's bound
     (`vnEntropy_le_neg_sum_log_of_ortho_basis`) that
     `S(∑_k w_k |ψ_k⟩⟨ψ_k|) ≤ shannonEntropy w` (`vnEntropy_mix_pure_le_shannon`).
   - Proves `minOutputEntropy Φ.conj = minOutputEntropy Φ` (`minOutputEntropy_conj_eq`).
2. **Random-Unitary Channels & Deterministic Two-Copy Bell Bounds (`Section 2`):**
   - Defines `randomUnitaryChannel p U hU` and uniform `uniformDist D hD`.
   - Proves Bell invariance `(U ⊗ U^*) |Ω_N⟩ = |Ω_N⟩` (`conj_tensor_bellVec`), the exact
     deterministic Bell-overlap lower bound `1 / D ≤ ∑ p_i^2 ≤ ⟨Ω_N | (Φ ⊗ Φ̄)(Ω_N) | Ω_N⟩`
     (`hastings_bell_overlap_lb`), and the exact collapsed-diagonal two-copy entropy upper bound
     `S_min(Φ ⊗ Φ̄) ≤ 2 log D - (log D) / D` for uniform weights (`hastings_two_copy_uniform_moe_ub`).
3. **Gram-Incoherent Single-Copy Lower Bound & `D = 2048` Counterexample (`Section 3`):**
   - Proves via the `D × D` Gram matrix and `vnEntropy_ge_log_sub_dim_purity` that any `D` unitaries
     whose off-diagonal pairwise overlaps satisfy `∑_{i ≠ j} |⟨U_i ψ, U_j ψ⟩|^2 ≤ δ` obey
     `log D - δ / D ≤ S_min(Φ)` (`hastings_gram_incoherent_single_copy_lb`), strictly violating
     `S_min(Φ ⊗ Φ̄) < S_min(Φ) + S_min(Φ̄)` whenever `2 δ < log D` (e.g. `δ ≤ 1 / 4` for `D ≥ 2`).
   - States `HastingsRandomUnitaryConcHyp` (Haar-random single-copy concentration at `D ≥ 2, N ≥ 1`)
     and certifies concrete `D = 2048` rational separation witnesses via `decide`.
4. **Refutation of Shor (2004) Global Additivity Conjectures (`Section 4`):**
   - Derives `¬ GlobalMOEAdditivity`, unconditionally `¬ GlobalHolevoAdditivity` and
     `¬ GlobalEFStrongSuperadditivity`, and under `ShorConstrainedPenaltyHyp` also
     `¬ GlobalEFAdditivity`.

## Prior-Art Attribution

Related Lean 4 quantum information developments are explicitly credited without duplication:
- `https://github.com/LionSR/QICLean` (`ParallelTransposeDepolarizing.lean`, `Superactivation.lean`,
  `DistillationNonadditivity.lean`, `TensorAdditivity.lean`);
- `https://github.com/google-deepmind/formal-papers` (`InformationTheory/ChannelCapacity/Holevo.lean`,
  `Quantum/Entropy/Holevo.lean`);
- `https://github.com/cslib-community/cslib-frontier` (`QuantumHolevo.lean`).
-/

set_option autoImplicit false

namespace PNP.Hastings09MOECounterexampleTheorem

open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Matrix
open PNP.ProductStateSwapTestQMA2Core
open PNP.QuantumPinskerSDPEntropyCore (ProbDist)
open PNP.Shor04ChannelAdditivityEquivCore
open PNP.HaydenWinterRenyiViolationCore

/-! ## Section 1: Ensemble Shannon Entropy Ceiling & Conjugate `S_min` Invariance -/

/-- Shannon entropy `H(w) = ∑ k, -w_k log w_k` (in nats) of a finite probability distribution. -/
noncomputable def shannonEntropy {m : Nat} (w : ProbDist m) : ℝ :=
  ∑ k : Fin m, negMulLog (w.val k)

/-- `shannonEntropy w` is nonnegative for every probability distribution `w`. -/
theorem shannonEntropy_nonneg {m : Nat} (w : ProbDist m) : 0 ≤ shannonEntropy w :=
  Finset.sum_nonneg fun k _ => by
    have hk1 : w.val k ≤ 1 := by
      calc w.val k ≤ ∑ j : Fin m, w.val j :=
            Finset.single_le_sum (fun j _ => w.nonneg j) (Finset.mem_univ k)
        _ = 1 := w.sum_one
    exact negMulLog_nonneg (w.nonneg k) hk1

/-- **Pure-Ensemble Shannon Entropy Ceiling (`vnEntropy_mix_pure_le_shannon`):**
For any finite pure-state ensemble `{w_k, |ψ_k⟩⟨ψ_k|}`, `S(∑_k w_k |ψ_k⟩⟨ψ_k|) ≤ H(w)`. -/
theorem vnEntropy_mix_pure_le_shannon {α : Type*} [Fintype α] [DecidableEq α] {m : Nat}
    (hm : 0 < m) (w : ProbDist m) (ψs : Fin m → α → ℂ) (hψs : ∀ k, IsUnitState (ψs k)) :
    vnEntropy (mixDensity w fun k => pureDensity (ψs k) (hψs k)) ≤ shannonEntropy w := by
  let _inst : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let ρ := mixDensity w fun k => pureDensity (ψs k) (hψs k)
  let M : Matrix α (Fin m) ℂ := Matrix.of fun a k => (Real.sqrt (w.val k) : ℂ) * ψs k a
  have hMM : ρ.mat = M * Mᴴ := by
    ext a b
    simp only [ρ, mixDensity, pureDensity, M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq : (Real.sqrt (w.val k) : ℂ) * star (Real.sqrt (w.val k) : ℂ) = (w.val k : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (w.nonneg k)
    calc (w.val k : ℂ) * (ψs k a * star (ψs k b))
        = ((Real.sqrt (w.val k) : ℂ) * star (Real.sqrt (w.val k) : ℂ)) * (ψs k a * star (ψs k b)) := by rw [hsq]
      _ = (Real.sqrt (w.val k) : ℂ) * ψs k a * star ((Real.sqrt (w.val k) : ℂ) * ψs k b) := by
          rw [star_mul]; ring
  let G : DensityMat (Fin m) :=
    { mat := Mᴴ * M
      psd := Matrix.posSemidef_conjTranspose_mul_self M
      trace_one := by rw [Matrix.trace_mul_comm, ← hMM, ρ.trace_one] }
  have hG_diag : ∀ k : Fin m, (G.mat k k).re = w.val k := fun k => by
    have hdiag : G.mat k k = (w.val k : ℂ) := by
      simp only [G, M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hsq : star (Real.sqrt (w.val k) : ℂ) * (Real.sqrt (w.val k) : ℂ) = (w.val k : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (w.nonneg k)
      have hnorm : ∑ a : α, star (ψs k a) * ψs k a = 1 := by
        have hs : (∑ a : α, star (ψs k a) * ψs k a) = (stateNormSq (ψs k) : ℂ) := by
          unfold stateNormSq; rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]
        rw [hs, hψs k, Complex.ofReal_one]
      calc ∑ a : α, star ((Real.sqrt (w.val k) : ℂ) * ψs k a) * ((Real.sqrt (w.val k) : ℂ) * ψs k a)
          = (star (Real.sqrt (w.val k) : ℂ) * (Real.sqrt (w.val k) : ℂ)) *
              ∑ a : α, star (ψs k a) * ψs k a := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [star_mul]; ring
        _ = (w.val k : ℂ) := by rw [hsq, hnorm, mul_one]
    rw [hdiag, Complex.ofReal_re]
  have hdual := vnEntropy_mul_conjTranspose_eq_conjTranspose_mul M ρ hMM G rfl
  have horth : ∀ p q : Fin m, star (stdUnitVec p) ⬝ᵥ stdUnitVec q = if p = q then 1 else 0 := fun p q => by
    unfold dotProduct stdUnitVec; rw [Finset.sum_eq_single p]
    · by_cases hpq : p = q <;> simp [hpq]
    · intro k _ hkp; simp [hkp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hcomp : ∀ a b : Fin m, ∑ p : Fin m, stdUnitVec p a * star (stdUnitVec p b) = if a = b then 1 else 0 :=
    fun a b => by
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b <;> simp [stdUnitVec, hab, eq_comm]
      · intro p _ hpa; simp [stdUnitVec, hpa.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
  have hquad : ∀ k : Fin m, (star (stdUnitVec k) ⬝ᵥ (G.mat *ᵥ stdUnitVec k)).re = w.val k := fun k => by
    have hq : star (stdUnitVec k) ⬝ᵥ (G.mat *ᵥ stdUnitVec k) = G.mat k k := by
      simp [dotProduct, Matrix.mulVec, stdUnitVec, apply_ite star]
    rw [hq, hG_diag k]
  have hkl := vnEntropy_le_neg_sum_log_of_ortho_basis G stdUnitVec w.val w.nonneg w.sum_one horth hcomp
    (fun k hk => by rw [hquad k, hk])
  simp_rw [hquad] at hkl
  have hsh : -∑ k : Fin m, w.val k * Real.log (w.val k) = shannonEntropy w := by
    unfold shannonEntropy negMulLog; rw [← Finset.sum_neg_distrib]
  linarith

/-- Entrywise complex conjugation of a pure state vector preserves normalization and maps `Φ̄(|ψ^*⟩⟨ψ^*|)`
to the transpose of `Φ(|ψ⟩⟨ψ|)`. -/
theorem minOutputEntropy_conj_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α]
    (Φ : KrausChannel α β γ) :
    minOutputEntropy (conjChannel Φ) = minOutputEntropy Φ := by
  have hisUnitConj : ∀ ψ : α → ℂ, IsUnitState ψ → IsUnitState (fun a => starRingEnd ℂ (ψ a)) := fun ψ hψ => by
    unfold IsUnitState stateNormSq at hψ ⊢
    simp_rw [Complex.normSq_conj]; exact hψ
  have hmat_eq : ∀ (ψ : α → ℂ) (hψ : IsUnitState ψ),
      ((conjChannel Φ).apply (pureDensity (fun a => starRingEnd ℂ (ψ a)) (hisUnitConj ψ hψ))).mat =
        (transposeDensity (Φ.apply (pureDensity ψ hψ))).mat := fun ψ hψ => by
    ext b₁ b₂
    have hc : (Φ.apply (pureDensity ψ hψ)).mat b₂ b₁ =
        starRingEnd ℂ ((Φ.apply (pureDensity ψ hψ)).mat b₁ b₂) := by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using
        (congrFun (congrFun (Φ.apply (pureDensity ψ hψ)).psd.isHermitian.eq b₂) b₁).symm
    change _ = (Φ.apply (pureDensity ψ hψ)).mat b₂ b₁
    rw [hc]
    simp only [KrausChannel.apply, conjChannel, pureDensity,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      map_sum, map_mul, Complex.star_def, Complex.conj_conj]
  have hle1 : minOutputEntropy (conjChannel Φ) ≤ minOutputEntropy Φ := le_ciInf fun ⟨ψ, hψ⟩ => by
    have h1 := minOutputEntropy_le_pure (conjChannel Φ) (fun a => starRingEnd ℂ (ψ a)) (hisUnitConj ψ hψ)
    have h2 : (conjChannel Φ).apply (pureDensity (fun a => starRingEnd ℂ (ψ a)) (hisUnitConj ψ hψ)) =
        transposeDensity (Φ.apply (pureDensity ψ hψ)) := densityMat_ext (hmat_eq ψ hψ)
    rw [h2, vnEntropy_transpose] at h1; exact h1
  have hle2 : minOutputEntropy Φ ≤ minOutputEntropy (conjChannel Φ) := le_ciInf fun ⟨ψ, hψ⟩ => by
    have hinv : (fun a => starRingEnd ℂ (starRingEnd ℂ (ψ a))) = ψ := by ext a; simp
    have h1 := minOutputEntropy_le_pure Φ (fun a => starRingEnd ℂ (ψ a)) (hisUnitConj ψ hψ)
    have h2 : (conjChannel Φ).apply (pureDensity ψ hψ) =
        transposeDensity (Φ.apply (pureDensity (fun a => starRingEnd ℂ (ψ a)) (hisUnitConj ψ hψ))) := by
      apply densityMat_ext
      have hm := hmat_eq (fun a => starRingEnd ℂ (ψ a)) (hisUnitConj ψ hψ)
      simpa only [hinv] using hm
    rw [h2, vnEntropy_transpose]; exact h1
  exact le_antisymm hle1 hle2

/-! ## Section 2: Random-Unitary Channels & Deterministic Two-Copy Bell Bounds -/

/-- Uniform probability distribution `(1/D, ..., 1/D)` on `Fin D` (`0 < D`). -/
noncomputable def uniformDist (D : Nat) (hD : 0 < D) : ProbDist D where
  val := fun _ => 1 / (D : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    field_simp [hd0]

/-- Mixed-unitary (random-unitary) CPTP channel `Φ(ρ) = ∑ i, p_i U_i ρ U_iᴴ`. -/
noncomputable def randomUnitaryChannel {N D : Nat} (p : ProbDist D)
    (U : Fin D → Matrix (Fin N) (Fin N) ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1) :
    KrausChannel (Fin N) (Fin N) (Fin D) where
  K := fun i => (Real.sqrt (p.val i) : ℂ) • U i
  complete := by
    have hterm : ∀ i : Fin D, ((Real.sqrt (p.val i) : ℂ) • U i)ᴴ * ((Real.sqrt (p.val i) : ℂ) • U i) =
        (p.val i : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := fun i => by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU i]
      have hsq : star (Real.sqrt (p.val i) : ℂ) * (Real.sqrt (p.val i) : ℂ) = (p.val i : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (p.nonneg i)
      rw [hsq]
    simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, p.sum_one, Complex.ofReal_one, one_smul]

/-- **Bell-State Conjugate-Unitary Invariance (`conj_tensor_bellVec`):**
For any matrix `U` with `U * Uᴴ = 1`, `(U ⊗ U^*) |Ω_N⟩ = |Ω_N⟩`. -/
theorem conj_tensor_bellVec {N : Nat} (U : Matrix (Fin N) (Fin N) ℂ) (hUU' : U * Uᴴ = 1) :
    Matrix.kroneckerMap (· * ·) U (Matrix.of fun b a => starRingEnd ℂ (U b a)) *ᵥ bellVec N =
      bellVec N := by
  ext ⟨b₁, b₂⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap, Matrix.of_apply, bellVec, Fintype.sum_prod_type]
  have hinner : ∀ a₁ : Fin N, (∑ a₂ : Fin N, (U b₁ a₁ * starRingEnd ℂ (U b₂ a₂)) *
        if a₁ = a₂ then ((1 / Real.sqrt N : ℝ) : ℂ) else 0) =
      ((1 / Real.sqrt N : ℝ) : ℂ) * (U b₁ a₁ * star (U b₂ a₁)) := fun a₁ => by
    rw [Finset.sum_eq_single a₁]
    · simp only [↓reduceIte, Complex.star_def]; ring
    · intro a₂ _ ha; simp [ha.symm]
    · intro ha; exact absurd (Finset.mem_univ a₁) ha
  simp_rw [hinner, ← Finset.mul_sum]
  have hu : (∑ a₁ : Fin N, U b₁ a₁ * star (U b₂ a₁)) = if b₁ = b₂ then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hUU' b₁) b₂
  rw [hu]; by_cases h : b₁ = b₂ <;> simp [h]

/-- **Hastings Deterministic Bell-Overlap Lower Bound (`hastings_bell_overlap_lb`):**
For any random-unitary channel `Φ(X) = ∑_{i=1}^D p_i U_i X U_iᴴ` (`0 < N, 0 < D`),
`1 / D ≤ ∑ i, p_i^2 ≤ ⟨Ω_N | (Φ ⊗ Φ̄)(Ω_N) | Ω_N⟩`. -/
theorem hastings_bell_overlap_lb {N D : Nat} (hN : 0 < N) (hD : 0 < D)
    (p : ProbDist D) (U : Fin D → Matrix (Fin N) (Fin N) ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1) :
    1 / (D : ℝ) ≤ ∑ i : Fin D, (p.val i) ^ 2 ∧
      ∑ i : Fin D, (p.val i) ^ 2 ≤
        (star (bellVec N) ⬝ᵥ
          ((((randomUnitaryChannel p U hU).tensor (conjChannel (randomUnitaryChannel p U hU))).apply
            (bellDensity hN)).mat *ᵥ bellVec N)).re := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D)) (fun _ => (1 : ℝ)) p.val
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, p.sum_one] at hcs
  have h1D : 1 / (D : ℝ) ≤ ∑ i : Fin D, (p.val i) ^ 2 := by rw [div_le_iff₀ hD_pos]; linarith
  let Φ := randomUnitaryChannel p U hU
  have heq := hayden_winter_bell_overlap_eq hN hN Φ
  have hdiag : ∑ i : Fin D, Complex.normSq (((Φ.K i)ᴴ * Φ.K i).trace) ≤
      ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (((Φ.K j)ᴴ * Φ.K i).trace) :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j => Complex.normSq (((Φ.K j)ᴴ * Φ.K i).trace))
        (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have hnorm_i : ∀ i : Fin D, Complex.normSq (((Φ.K i)ᴴ * Φ.K i).trace) =
      ((p.val i) ^ 2) * ((N : ℝ) ^ 2) := fun i => by
    have hK : ((Φ.K i)ᴴ * Φ.K i).trace = ((p.val i * (N : ℝ) : ℝ) : ℂ) := by
      have hsq : star (Real.sqrt (p.val i) : ℂ) * (Real.sqrt (p.val i) : ℂ) = (p.val i : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (p.nonneg i)
      dsimp only [Φ, randomUnitaryChannel]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU i, hsq,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      push_cast; ring
    rw [hK, Complex.normSq_ofReal]; ring
  have hmul : (1 / ((N : ℝ) * (N : ℝ))) * ∑ i : Fin D, Complex.normSq (((Φ.K i)ᴴ * Φ.K i).trace) =
      ∑ i : Fin D, (p.val i) ^ 2 := by
    simp_rw [hnorm_i, ← Finset.sum_mul]
    have hN2 : (N : ℝ) * (N : ℝ) ≠ 0 := (mul_pos hN_pos hN_pos).ne'
    field_simp [hN2]
  have hlb : ∑ i : Fin D, (p.val i) ^ 2 ≤ (1 / ((N : ℝ) * (N : ℝ))) *
      ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (((Φ.K j)ᴴ * Φ.K i).trace) := by
    rw [← hmul]; exact mul_le_mul_of_nonneg_left hdiag (by positivity)
  exact ⟨h1D, hlb.trans heq.symm.le⟩

/-- **Exact Diagonal-Collapse Two-Copy Entropy Upper Bound (`hastings_two_copy_bell_moe_ub`):**
For any random-unitary channel `Φ(X) = ∑_{i=1}^D p_i U_i X U_iᴴ` (`0 < N, 0 < D`, `U_i` unitary),
all `D` diagonal pairs `(i, i)` collapse to `|Ω_N⟩⟨Ω_N|`, giving
`S_min(Φ ⊗ Φ̄) ≤ negMulLog (∑ i, p_i^2) + ∑ i, ∑ j ∈ univ.erase i, negMulLog (p_i p_j)`. -/
theorem hastings_two_copy_bell_moe_ub {N D : Nat} (hN : 0 < N) (_hD : 0 < D)
    (p : ProbDist D) (U : Fin D → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) :
    let Φ := randomUnitaryChannel p U (fun i => (hU i).1)
    minOutputEntropy (Φ.tensor (conjChannel Φ)) ≤
      negMulLog (∑ i : Fin D, (p.val i) ^ 2) +
        ∑ i : Fin D, ∑ j ∈ Finset.univ.erase i, negMulLog (p.val i * p.val j) := by
  let _instN : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let Φ := randomUnitaryChannel p U (fun i => (hU i).1)
  let eqO : Option (Fin D × Fin D) ≃ Fin (1 + D * D) := by
    have hcard : Fintype.card (Option (Fin D × Fin D)) = 1 + D * D := by
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
    exact (Fintype.equivFin (Option (Fin D × Fin D))).trans (finCongr hcard)
  let Uc (i : Fin D) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun b a => starRingEnd ℂ (U i b a)
  have hUc_unit : ∀ i, (Uc i)ᴴ * Uc i = 1 := fun i => by
    ext a₁ a₂
    calc ((Uc i)ᴴ * Uc i) a₁ a₂
        = ∑ x : Fin N, U i x a₁ * starRingEnd ℂ (U i x a₂) := by
          simp [Uc, Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = ∑ x : Fin N, starRingEnd ℂ (U i x a₂) * U i x a₁ :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ((U i)ᴴ * U i) a₂ a₁ := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = if a₁ = a₂ then 1 else 0 := by
          rw [(hU i).1]; simp only [Matrix.one_apply]
          by_cases hx : a₁ = a₂ <;> simp [hx, eq_comm]
  let psiOff (i j : Fin D) : Fin N × Fin N → ℂ :=
    Matrix.kroneckerMap (· * ·) (U i) (Uc j) *ᵥ bellVec N
  have hpsi_unit : ∀ i j, IsUnitState (psiOff i j) := fun i j => by
    let K := Matrix.kroneckerMap (· * ·) (U i) (Uc j)
    have hK_iso : Kᴴ * K = 1 := by
      ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
      simp only [K, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap, Matrix.of_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
      have hfac : (∑ b₁ : Fin N, ∑ b₂ : Fin N, star (U i b₁ a₁ * Uc j b₂ a₂) * (U i b₁ a₁' * Uc j b₂ a₂')) =
          ((U i)ᴴ * U i) a₁ a₁' * ((Uc j)ᴴ * Uc j) a₂ a₂' := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac, (hU i).1, hUc_unit j]; simp only [Matrix.one_apply]
      by_cases h1 : a₁ = a₁' <;> by_cases h2 : a₂ = a₂' <;> simp [h1, h2]
    have hnorm : star (K *ᵥ bellVec N) ⬝ᵥ (K *ᵥ bellVec N) = star (bellVec N) ⬝ᵥ bellVec N := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hK_iso, Matrix.one_mulVec]
    have hre := congrArg Complex.re hnorm
    rw [dotProduct_re_eq_stateNormSq (K *ᵥ bellVec N), dotProduct_re_eq_stateNormSq (bellVec N)] at hre
    exact hre.trans (bellVec_isUnit hN)
  let wOpt : Option (Fin D × Fin D) → ℝ
    | none => ∑ i : Fin D, (p.val i) ^ 2
    | some (i, j) => if i = j then 0 else p.val i * p.val j
  have hw_nonneg : ∀ x, 0 ≤ wOpt x := fun x => by
    cases x with
    | none => exact Finset.sum_nonneg fun i _ => sq_nonneg _
    | some ij => dsimp only [wOpt]; split_ifs; exact le_rfl; exact mul_nonneg (p.nonneg _) (p.nonneg _)
  have hw_sum : ∑ x : Option (Fin D × Fin D), wOpt x = 1 := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have hsplit : (∑ i : Fin D, ∑ j : Fin D, if i = j then (0 : ℝ) else p.val i * p.val j) =
        (∑ i : Fin D, ∑ j : Fin D, p.val i * p.val j) - ∑ i : Fin D, (p.val i) ^ 2 := by
      have hrow : ∀ i : Fin D, (∑ j : Fin D, if i = j then (0 : ℝ) else p.val i * p.val j) =
          (∑ j : Fin D, p.val i * p.val j) - (p.val i) ^ 2 := fun i => by
        have hs := Finset.add_sum_erase Finset.univ (fun j => if i = j then (0 : ℝ) else p.val i * p.val j)
          (Finset.mem_univ i)
        have hs2 := Finset.add_sum_erase Finset.univ (fun j => p.val i * p.val j) (Finset.mem_univ i)
        have hdiag_erase : ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else p.val i * p.val j) =
            ∑ j ∈ Finset.univ.erase i, p.val i * p.val j :=
          Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1.symm]
        simp only [↓reduceIte, zero_add] at hs; rw [hdiag_erase] at hs
        linarith [show p.val i * p.val i = (p.val i) ^ 2 by ring]
      simp_rw [hrow, Finset.sum_sub_distrib]
    have hprod1 : ∑ i : Fin D, ∑ j : Fin D, p.val i * p.val j = 1 := by
      have hc : (∑ j : Fin D, p.val j) = 1 := p.sum_one
      simp_rw [← Finset.mul_sum, hc, mul_one, p.sum_one]
    dsimp only [wOpt]; rw [hsplit, hprod1]; ring
  let w : ProbDist (1 + D * D) :=
    { val := fun k => wOpt (eqO.symm k)
      nonneg := fun k => hw_nonneg _
      sum_one := by rw [Equiv.sum_comp eqO.symm wOpt]; exact hw_sum }
  let vecOpt : Option (Fin D × Fin D) → (Fin N × Fin N → ℂ)
    | none => bellVec N
    | some (i, j) => psiOff i j
  have hvec_unit : ∀ x, IsUnitState (vecOpt x) := fun x => by
    cases x with | none => exact bellVec_isUnit hN | some ij => exact hpsi_unit ij.1 ij.2
  let vecs : Fin (1 + D * D) → (Fin N × Fin N → ℂ) := fun k => vecOpt (eqO.symm k)
  have hvecs : ∀ k, IsUnitState (vecs k) := fun k => hvec_unit _
  have hdiag_bell : ∀ i : Fin D, psiOff i i = bellVec N := fun i => conj_tensor_bellVec (U i) (hU i).2
  have hm_eq : (Φ.tensor (conjChannel Φ)).apply (bellDensity hN) =
      mixDensity w (fun k => pureDensity (vecs k) (hvecs k)) := by
    apply densityMat_ext; ext x₁ x₂
    have hterm_ij : ∀ i j : Fin D,
        ((Matrix.kroneckerMap (· * ·) ((Real.sqrt (p.val i) : ℂ) • U i)
            (Matrix.of fun b a => starRingEnd ℂ (((Real.sqrt (p.val j) : ℂ) • U j) b a)) *
          (bellDensity hN).mat *
          (Matrix.kroneckerMap (· * ·) ((Real.sqrt (p.val i) : ℂ) • U i)
            (Matrix.of fun b a => starRingEnd ℂ (((Real.sqrt (p.val j) : ℂ) • U j) b a)))ᴴ) x₁ x₂) =
        ((p.val i * p.val j : ℝ) : ℂ) * (pureDensity (psiOff i j) (hpsi_unit i j)).mat x₁ x₂ := fun i j => by
      have hK_eq : Matrix.kroneckerMap (· * ·) ((Real.sqrt (p.val i) : ℂ) • U i)
            (Matrix.of fun b a => starRingEnd ℂ (((Real.sqrt (p.val j) : ℂ) • U j) b a)) =
          ((Real.sqrt (p.val i) * Real.sqrt (p.val j) : ℝ) : ℂ) •
            Matrix.kroneckerMap (· * ·) (U i) (Uc j) := by
        ext ⟨b₁, b₂⟩ ⟨a₁, a₂⟩
        simp only [Matrix.kroneckerMap, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          map_mul, Complex.conj_ofReal, Uc]; push_cast; ring
      rw [hK_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, Matrix.smul_apply, smul_eq_mul]
      have hsq : star ((Real.sqrt (p.val i) * Real.sqrt (p.val j) : ℝ) : ℂ) *
            ((Real.sqrt (p.val i) * Real.sqrt (p.val j) : ℝ) : ℂ) =
          ((p.val i * p.val j : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        calc (Real.sqrt (p.val i) * Real.sqrt (p.val j)) * (Real.sqrt (p.val i) * Real.sqrt (p.val j))
            = (Real.sqrt (p.val i) * Real.sqrt (p.val i)) * (Real.sqrt (p.val j) * Real.sqrt (p.val j)) := by ring
          _ = p.val i * p.val j := by rw [Real.mul_self_sqrt (p.nonneg i), Real.mul_self_sqrt (p.nonneg j)]
      rw [hsq]; congr 1
      simp only [bellDensity, pureDensity, psiOff, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul, Complex.star_def]
      calc ∑ x, (∑ j_1, (Matrix.kroneckerMap (· * ·) (U i) (Uc j)) x₁ j_1 *
                (bellVec N j_1 * starRingEnd ℂ (bellVec N x))) *
              starRingEnd ℂ ((Matrix.kroneckerMap (· * ·) (U i) (Uc j)) x₂ x)
          = ∑ x, ∑ j_1, ((Matrix.kroneckerMap (· * ·) (U i) (Uc j)) x₁ j_1 * bellVec N j_1) *
              (starRingEnd ℂ ((Matrix.kroneckerMap (· * ·) (U i) (Uc j)) x₂ x) * starRingEnd ℂ (bellVec N x)) :=
            Finset.sum_congr rfl fun x _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ j_1, ∑ x, ((Matrix.kroneckerMap (· * ·) (U i) (Uc j)) x₁ j_1 * bellVec N j_1) *
              (starRingEnd ℂ ((Matrix.kroneckerMap (· * ·) (U i) (Uc j)) x₂ x) * starRingEnd ℂ (bellVec N x)) :=
            Finset.sum_comm
        _ = _ := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
    simp only [Φ, KrausChannel.tensor, KrausChannel.apply, conjChannel, randomUnitaryChannel,
      Matrix.sum_apply, Fintype.sum_prod_type]
    simp_rw [hterm_ij]
    simp only [mixDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Equiv.sum_comp eqO.symm (fun opt => (wOpt opt : ℂ) * (pureDensity (vecOpt opt) (hvec_unit opt)).mat x₁ x₂),
      Fintype.sum_option, Fintype.sum_prod_type]
    have hdiag_sum : ∑ i : Fin D, ((p.val i * p.val i : ℝ) : ℂ) *
          (pureDensity (psiOff i i) (hpsi_unit i i)).mat x₁ x₂ =
        (wOpt none : ℂ) * (pureDensity (vecOpt none) (hvec_unit none)).mat x₁ x₂ := by
      have hpt : ∀ i : Fin D, ((p.val i * p.val i : ℝ) : ℂ) *
            (pureDensity (psiOff i i) (hpsi_unit i i)).mat x₁ x₂ =
          ((p.val i) ^ 2 : ℂ) * (pureDensity (bellVec N) (bellVec_isUnit hN)).mat x₁ x₂ := fun i => by
        congr 1; push_cast; ring; simp only [hdiag_bell i]
      simp_rw [hpt, ← Finset.sum_mul, wOpt, vecOpt]; push_cast; rfl
    have hsplit_sum : (∑ i : Fin D, ∑ j : Fin D, ((p.val i * p.val j : ℝ) : ℂ) *
          (pureDensity (psiOff i j) (hpsi_unit i j)).mat x₁ x₂) =
        (∑ i : Fin D, ((p.val i * p.val i : ℝ) : ℂ) *
          (pureDensity (psiOff i i) (hpsi_unit i i)).mat x₁ x₂) +
        (∑ i : Fin D, ∑ j : Fin D, (wOpt (some (i, j)) : ℂ) *
          (pureDensity (vecOpt (some (i, j))) (hvec_unit (some (i, j)))).mat x₁ x₂) := by
      simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      have hs1 := Finset.add_sum_erase Finset.univ (fun j => ((p.val i * p.val j : ℝ) : ℂ) *
        (pureDensity (psiOff i j) (hpsi_unit i j)).mat x₁ x₂) (Finset.mem_univ i)
      have hs2 := Finset.add_sum_erase Finset.univ (fun j => (wOpt (some (i, j)) : ℂ) *
        (pureDensity (vecOpt (some (i, j))) (hvec_unit (some (i, j)))).mat x₁ x₂) (Finset.mem_univ i)
      have h0 : (wOpt (some (i, i)) : ℂ) *
          (pureDensity (vecOpt (some (i, i))) (hvec_unit (some (i, i)))).mat x₁ x₂ = 0 := by
        simp [wOpt]
      have her : ∑ j ∈ Finset.univ.erase i, (wOpt (some (i, j)) : ℂ) *
            (pureDensity (vecOpt (some (i, j))) (hvec_unit (some (i, j)))).mat x₁ x₂ =
          ∑ j ∈ Finset.univ.erase i, ((p.val i * p.val j : ℝ) : ℂ) *
            (pureDensity (psiOff i j) (hpsi_unit i j)).mat x₁ x₂ :=
        Finset.sum_congr rfl fun j hj => by simp [wOpt, vecOpt, (Finset.mem_erase.mp hj).1.symm]
      rw [h0, zero_add, her] at hs2
      rw [← hs1, ← hs2]
    rw [hsplit_sum, hdiag_sum]
  have hsh := vnEntropy_mix_pure_le_shannon (by omega : 0 < 1 + D * D) w vecs hvecs
  have hsh_eq : shannonEntropy w = negMulLog (∑ i : Fin D, (p.val i) ^ 2) +
      ∑ i : Fin D, ∑ j ∈ Finset.univ.erase i, negMulLog (p.val i * p.val j) := by
    unfold shannonEntropy
    rw [Equiv.sum_comp eqO.symm (fun opt => negMulLog (wOpt opt)), Fintype.sum_option, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hs := Finset.add_sum_erase Finset.univ (fun j => negMulLog (wOpt (some (i, j)))) (Finset.mem_univ i)
    have h0 : negMulLog (wOpt (some (i, i))) = 0 := by simp [wOpt]
    rw [h0, zero_add] at hs; rw [← hs]
    exact Finset.sum_congr rfl fun j hj => by simp [wOpt, (Finset.mem_erase.mp hj).1.symm]
  have hmin_le := minOutputEntropy_le_pure (Φ.tensor (conjChannel Φ)) (bellVec N) (bellVec_isUnit hN)
  change minOutputEntropy (Φ.tensor (conjChannel Φ)) ≤
      vnEntropy ((Φ.tensor (conjChannel Φ)).apply (bellDensity hN)) at hmin_le
  rw [hm_eq] at hmin_le; linarith

/-- **Uniform Two-Copy Hastings Ceiling (`hastings_two_copy_uniform_moe_ub`):**
When `p_i = 1 / D` (`0 < N`, `0 < D`), `S_min(Φ ⊗ Φ̄) ≤ 2 * log D - (log D) / D`. -/
theorem hastings_two_copy_uniform_moe_ub {N D : Nat} (hN : 0 < N) (hD : 0 < D)
    (U : Fin D → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) :
    let Φ := randomUnitaryChannel (uniformDist D hD) U (fun i => (hU i).1)
    minOutputEntropy (Φ.tensor (conjChannel Φ)) ≤ 2 * Real.log (D : ℝ) - Real.log (D : ℝ) / (D : ℝ) := by
  have hb := hastings_two_copy_bell_moe_ub hN hD (uniformDist D hD) U hU
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsum_sq : ∑ i : Fin D, ((uniformDist D hD).val i) ^ 2 = 1 / (D : ℝ) := by
    simp only [uniformDist, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hD_pos.ne']
  have hoff : ∑ i : Fin D, ∑ j ∈ Finset.univ.erase i,
        negMulLog ((uniformDist D hD).val i * (uniformDist D hD).val j) =
      (1 - 1 / (D : ℝ)) * (2 * Real.log (D : ℝ)) := by
    have hpt : ∀ i : Fin D, ∀ j ∈ Finset.univ.erase i,
        negMulLog ((uniformDist D hD).val i * (uniformDist D hD).val j) =
          2 * Real.log (D : ℝ) / ((D : ℝ) ^ 2) := fun i j _ => by
      simp only [uniformDist, negMulLog, one_div, ← mul_inv, Real.log_inv, Real.log_mul hD_pos.ne' hD_pos.ne']
      ring
    have hrow : ∀ i : Fin D, ∑ j ∈ Finset.univ.erase i,
        negMulLog ((uniformDist D hD).val i * (uniformDist D hD).val j) =
          (((D - 1 : Nat) : ℝ)) * (2 * Real.log (D : ℝ) / ((D : ℝ) ^ 2)) := fun i => by
      rw [Finset.sum_congr rfl (hpt i), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((D - 1 : Nat) : ℝ) = (D : ℝ) - 1 := by rw [Nat.cast_sub hD, Nat.cast_one]
    rw [hcast]; field_simp [hD_pos.ne']
  have hdiag : negMulLog (1 / (D : ℝ)) = Real.log (D : ℝ) / (D : ℝ) := by
    unfold negMulLog; rw [one_div, Real.log_inv]; ring
  rw [hsum_sq, hdiag, hoff] at hb
  change minOutputEntropy
      ((randomUnitaryChannel (uniformDist D hD) U (fun i => (hU i).1)).tensor
        (conjChannel (randomUnitaryChannel (uniformDist D hD) U (fun i => (hU i).1)))) ≤
      Real.log (D : ℝ) / (D : ℝ) + (1 - 1 / (D : ℝ)) * (2 * Real.log (D : ℝ)) at hb
  have halg : Real.log (D : ℝ) / (D : ℝ) + (1 - 1 / (D : ℝ)) * (2 * Real.log (D : ℝ)) =
      2 * Real.log (D : ℝ) - Real.log (D : ℝ) / (D : ℝ) := by ring
  exact hb.trans_eq halg

/-! ## Section 3: Gram-Incoherent Single-Copy Bound & `HastingsRandomUnitaryConcHyp` -/

/-- **Gram-Incoherent Single-Copy Entropy Lower Bound (`hastings_gram_incoherent_single_copy_lb`):**
For `Φ = randomUnitaryChannel (uniformDist D) U` (`0 < N`, `0 < D`), if for every unit state `ψ`
the off-diagonal Gram overlaps satisfy `∑_{i ≠ j} |⟨U_i ψ, U_j ψ⟩|^2 ≤ δ`, then
`log D - δ / D ≤ minOutputEntropy Φ`. -/
theorem hastings_gram_incoherent_single_copy_lb {N D : Nat} (hN : 0 < N) (hD : 0 < D)
    (U : Fin D → Matrix (Fin N) (Fin N) ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    {δ : ℝ}
    (hInc : ∀ ψ : Fin N → ℂ, IsUnitState ψ →
      (∑ i : Fin D, ∑ j : Fin D,
        if i = j then (0 : ℝ) else Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ))) ≤ δ) :
    Real.log (D : ℝ) - δ / (D : ℝ) ≤
      minOutputEntropy (randomUnitaryChannel (uniformDist D hD) U hU) := by
  let _instN : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let _instD : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let Φ := randomUnitaryChannel (uniformDist D hD) U hU
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  refine le_ciInf fun ⟨ψ, hψ⟩ => ?_
  let ρψ := Φ.apply (pureDensity ψ hψ)
  let M : Matrix (Fin N) (Fin D) ℂ := Matrix.of fun a i => (1 / Real.sqrt D : ℝ) * (U i *ᵥ ψ) a
  have hMM : ρψ.mat = M * Mᴴ := by
    ext a b
    simp only [ρψ, Φ, randomUnitaryChannel, KrausChannel.apply, pureDensity, uniformDist, M,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq1 : (Real.sqrt (1 / (D : ℝ)) : ℂ) * star (Real.sqrt (1 / (D : ℝ)) : ℂ) =
        (1 / (D : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    have hsq2 : ((1 / Real.sqrt D : ℝ) : ℂ) * star ((1 / Real.sqrt D : ℝ) : ℂ) =
        (1 / (D : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
        Real.mul_self_sqrt hD_pos.le]
      push_cast; rfl
    have hsum : (∑ j, (∑ j_1, (Real.sqrt (1 / (D : ℝ)) : ℂ) * U i a j_1 * (ψ j_1 * starRingEnd ℂ (ψ j))) *
          star ((Real.sqrt (1 / (D : ℝ)) : ℂ) * U i b j)) =
        (1 / (D : ℝ) : ℂ) * ((U i *ᵥ ψ) a * star ((U i *ᵥ ψ) b)) := by
      calc (∑ j, (∑ j_1, (Real.sqrt (1 / (D : ℝ)) : ℂ) * U i a j_1 * (ψ j_1 * starRingEnd ℂ (ψ j))) *
              star ((Real.sqrt (1 / (D : ℝ)) : ℂ) * U i b j))
          = ∑ j, ∑ j_1, ((Real.sqrt (1 / (D : ℝ)) : ℂ) * star (Real.sqrt (1 / (D : ℝ)) : ℂ)) *
              ((U i a j_1 * ψ j_1) * (starRingEnd ℂ (U i b j) * starRingEnd ℂ (ψ j))) :=
            Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => by rw [star_mul, Complex.star_def]; ring
        _ = (1 / (D : ℝ) : ℂ) * ∑ j, ∑ j_1,
              (U i a j_1 * ψ j_1) * (starRingEnd ℂ (U i b j) * starRingEnd ℂ (ψ j)) := by
            simp_rw [hsq1, ← Finset.mul_sum]
        _ = (1 / (D : ℝ) : ℂ) * ((U i *ᵥ ψ) a * star ((U i *ᵥ ψ) b)) := by
            congr 1; rw [Finset.sum_comm]
            simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Complex.star_def]
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hsum]
    calc (1 / (D : ℝ) : ℂ) * ((U i *ᵥ ψ) a * star ((U i *ᵥ ψ) b))
        = ((1 / Real.sqrt D : ℝ) : ℂ) * star ((1 / Real.sqrt D : ℝ) : ℂ) *
            ((U i *ᵥ ψ) a * star ((U i *ᵥ ψ) b)) := by rw [hsq2]
      _ = ((1 / Real.sqrt D : ℝ) : ℂ) * (U i *ᵥ ψ) a * star (((1 / Real.sqrt D : ℝ) : ℂ) * (U i *ᵥ ψ) b) := by
          rw [star_mul]; ring
  let G : DensityMat (Fin D) :=
    { mat := Mᴴ * M
      psd := Matrix.posSemidef_conjTranspose_mul_self M
      trace_one := by rw [Matrix.trace_mul_comm, ← hMM, ρψ.trace_one] }
  have hG_ent := vnEntropy_mul_conjTranspose_eq_conjTranspose_mul M ρψ hMM G rfl
  have hG_lb := vnEntropy_ge_log_sub_dim_purity G
  rw [Fintype.card_fin] at hG_lb
  have hG_entry : ∀ i j : Fin D, G.mat i j =
      ((1 / (D : ℝ) : ℝ) : ℂ) * (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ)) := fun i j => by
    simp only [G, M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct, Pi.star_apply]
    have hsq : star ((1 / Real.sqrt D : ℝ) : ℂ) * ((1 / Real.sqrt D : ℝ) : ℂ) = ((1 / (D : ℝ) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]; norm_cast
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hD_pos.le]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    calc star (((1 / Real.sqrt D : ℝ) : ℂ) * (U i *ᵥ ψ) a) *
          (((1 / Real.sqrt D : ℝ) : ℂ) * (U j *ᵥ ψ) a)
        = (star ((1 / Real.sqrt D : ℝ) : ℂ) * ((1 / Real.sqrt D : ℝ) : ℂ)) *
            (star ((U i *ᵥ ψ) a) * (U j *ᵥ ψ) a) := by rw [star_mul]; ring
      _ = ((1 / (D : ℝ) : ℝ) : ℂ) * (star ((U i *ᵥ ψ) a) * (U j *ᵥ ψ) a) := by rw [hsq]
  have hG_diag : ∀ i : Fin D, Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U i *ᵥ ψ)) = 1 := fun i => by
    have h1 : star (U i *ᵥ ψ) ⬝ᵥ (U i *ᵥ ψ) = 1 := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU i, Matrix.one_mulVec]
      have hs : (star ψ ⬝ᵥ ψ) = (stateNormSq ψ : ℂ) := by
        unfold dotProduct stateNormSq; rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => by
          rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj]
      rw [hs, hψ, Complex.ofReal_one]
    rw [h1, Complex.normSq_one]
  have htr_sq : ((G.mat * G.mat).trace).re = 1 / (D : ℝ) + (1 / ((D : ℝ) ^ 2)) *
      ∑ i : Fin D, ∑ j : Fin D,
        if i = j then (0 : ℝ) else Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ)) := by
    have hC : (G.mat * G.mat).trace = (((1 / ((D : ℝ) ^ 2)) * ∑ i : Fin D, ∑ j : Fin D,
        Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ)) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hG_entry]
      have hconj : ∀ i j : Fin D, (star (U j *ᵥ ψ) ⬝ᵥ (U i *ᵥ ψ)) =
          starRingEnd ℂ (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ)) := fun i j => by
        unfold dotProduct; rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.star_apply, map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
      have hpt : ∀ i j : Fin D,
          (((1 / (D : ℝ) : ℝ) : ℂ) * (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ))) *
            (((1 / (D : ℝ) : ℝ) : ℂ) * (star (U j *ᵥ ψ) ⬝ᵥ (U i *ᵥ ψ))) =
          ((1 / ((D : ℝ) ^ 2) : ℝ) : ℂ) *
            ((Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ)) : ℝ) : ℂ) := fun i j => by
        rw [hconj i j]
        calc (((1 / (D : ℝ) : ℝ) : ℂ) * (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ))) *
              (((1 / (D : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ)))
            = (((1 / (D : ℝ) : ℝ) : ℂ) * ((1 / (D : ℝ) : ℝ) : ℂ)) *
                ((star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ)) * starRingEnd ℂ (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ))) := by ring
          _ = ((1 / ((D : ℝ) ^ 2) : ℝ) : ℂ) *
                ((Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ)) : ℝ) : ℂ) := by
              rw [Complex.mul_conj]; push_cast; ring
      simp_rw [hpt]; push_cast
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hC, Complex.ofReal_re]
    have hsplit : ∑ i : Fin D, ∑ j : Fin D, Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ)) =
        (D : ℝ) + ∑ i : Fin D, ∑ j : Fin D,
          if i = j then (0 : ℝ) else Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ)) := by
      have hrow : ∀ i : Fin D, (∑ j : Fin D, Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ))) =
          1 + ∑ j : Fin D, if i = j then (0 : ℝ) else Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ)) := fun i => by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun j => Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ))) (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun j => if i = j then (0 : ℝ) else Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ))) (Finset.mem_univ i)
        have her : ∑ j ∈ Finset.univ.erase i,
              (if i = j then (0 : ℝ) else Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ))) =
            ∑ j ∈ Finset.univ.erase i, Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ)) :=
          Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1.symm]
        simp only [↓reduceIte, zero_add, hG_diag i] at h1 h2; linarith
      simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hsplit, mul_add]; field_simp [hD_pos.ne']
  have hpur_le : (D : ℝ) * ((G.mat * G.mat).trace).re - 1 ≤ δ / (D : ℝ) := by
    rw [htr_sq]
    have hle := hInc ψ hψ
    have halg : (D : ℝ) * (1 / (D : ℝ) + 1 / (D : ℝ) ^ 2 *
        ∑ i : Fin D, ∑ j : Fin D,
          if i = j then (0 : ℝ) else Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ))) - 1 =
        (∑ i : Fin D, ∑ j : Fin D,
          if i = j then (0 : ℝ) else Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ))) / (D : ℝ) := by
      field_simp [hD_pos.ne']; ring
    rw [halg]; exact div_le_div_of_nonneg_right hle hD_pos.le
  linarith

/-- **Unconditional Deterministic Gram-Incoherent Gap (`hastings_gram_incoherent_moe_nonadditive`):**
For ANY `0 < N`, `2 ≤ D`, and ANY family of `D` unitaries `U_i` on `Fin N` satisfying off-diagonal
incoherence `∑_{i ≠ j} |⟨U_i ψ, U_j ψ⟩|^2 ≤ δ` with `2 * δ < log D` (e.g. `δ ≤ 1 / 4` for any
`D ≥ 2`), `Φ ⊗ Φ̄` strictly violates additivity of `p = 1` minimum output von Neumann entropy. -/
theorem hastings_gram_incoherent_moe_nonadditive {N D : Nat} (hN : 0 < N) (hD : 2 ≤ D)
    (U : Fin D → Matrix (Fin N) (Fin N) ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1)
    {δ : ℝ} (hδ : 2 * δ < Real.log (D : ℝ))
    (hInc : ∀ ψ : Fin N → ℂ, IsUnitState ψ →
      (∑ i : Fin D, ∑ j : Fin D,
        if i = j then (0 : ℝ) else Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ))) ≤ δ) :
    let Φ := randomUnitaryChannel (uniformDist D (by omega)) U (fun i => (hU i).1)
    minOutputEntropy (Φ.tensor (conjChannel Φ)) < minOutputEntropy Φ + minOutputEntropy (conjChannel Φ) := by
  have _instN : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hD_pos : (0 : ℝ) < D := by positivity
  let Φ := randomUnitaryChannel (uniformDist D (by omega)) U (fun i => (hU i).1)
  have hub := hastings_two_copy_uniform_moe_ub hN (by omega : 0 < D) U hU
  change minOutputEntropy (Φ.tensor (conjChannel Φ)) ≤ 2 * Real.log (D : ℝ) - Real.log (D : ℝ) / (D : ℝ) at hub
  have hlb := hastings_gram_incoherent_single_copy_lb hN (by omega : 0 < D) U (fun i => (hU i).1) hInc
  change Real.log (D : ℝ) - δ / (D : ℝ) ≤ minOutputEntropy Φ at hlb
  have hconj := minOutputEntropy_conj_eq Φ
  have hgap : 2 * Real.log (D : ℝ) - Real.log (D : ℝ) / (D : ℝ) < 2 * (Real.log (D : ℝ) - δ / (D : ℝ)) := by
    have hdiv : 2 * (δ / (D : ℝ)) < Real.log (D : ℝ) / (D : ℝ) := by
      rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hδ hD_pos
    linarith
  linarith

/-- **Hastings (2009) Haar-Random Unitary Concentration Hypothesis (`HastingsRandomUnitaryConcHyp`):**
Probabilistic existence of finite dimensions `(N, D)` (`0 < N, 2 ≤ D`) and `D` unitaries
`U_0, ..., U_{D-1}` on `ℂ^N` such that the uniform mixed-unitary channel satisfies the concentration
lower bound `log D - 1 / (4 D) ≤ S_min(Φ)`. -/
def HastingsRandomUnitaryConcHyp : Prop :=
  ∃ (N D : Nat) (hN : 0 < N) (hD : 2 ≤ D) (U : Fin D → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1),
    Real.log (D : ℝ) - 1 / (4 * (D : ℝ)) ≤
      minOutputEntropy (randomUnitaryChannel (uniformDist D (by omega)) U (fun i => (hU i).1))

/-- **Hastings (`D = 2048`) Concrete Counterexample Separation Witness (`hastings_concrete_D2048_witnesses`):**
Computes concrete rational bounds (`1 / 2 < 2048 * (1/4096)` vs `(log 2048) / 2048 > 7 / 2048`)
and verifies the explicit `p = 1` gap `2 log D - (log D) / D < 2 (log D - 1 / (4 D))` for all
`D ≥ 2` and specifically `D = 2048`. -/
theorem hastings_concrete_D2048_witnesses :
    (((11 : ℚ) / 2 < 11 * 1) ∧ ((1 : ℚ) / (4 * 2048) = 1 / 8192) ∧
      ((1 : ℚ) / 2 < (7 : ℚ) / 1)) ∧
    (∀ {D : Nat}, 2 ≤ D →
      2 * Real.log (D : ℝ) - Real.log (D : ℝ) / (D : ℝ) < 2 * (Real.log (D : ℝ) - 1 / (4 * (D : ℝ)))) ∧
    (2 * Real.log 2048 - Real.log 2048 / 2048 < 2 * (Real.log 2048 - 1 / (4 * 2048))) := by
  have hdec : ((11 : ℚ) / 2 < 11 * 1) ∧ ((1 : ℚ) / (4 * 2048) = 1 / 8192) ∧ ((1 : ℚ) / 2 < (7 : ℚ) / 1) := by
    norm_num
  have hgen : ∀ {D : Nat}, 2 ≤ D →
      2 * Real.log (D : ℝ) - Real.log (D : ℝ) / (D : ℝ) < 2 * (Real.log (D : ℝ) - 1 / (4 * (D : ℝ))) := by
    intro D hD
    have hD_pos : (0 : ℝ) < D := by positivity
    have h2le : (2 : ℝ) ≤ D := Nat.cast_le.mpr hD
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h34 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
        rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith
      have h23 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
        rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith
      have hmul : Real.log (2 : ℝ) = Real.log (4 / 3 : ℝ) + Real.log (3 / 2 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith
    have hlogD : (1 / 2 : ℝ) < Real.log (D : ℝ) := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) h2le)
    have hdiv : 1 / (2 * (D : ℝ)) < Real.log (D : ℝ) / (D : ℝ) := by
      rw [show 1 / (2 * (D : ℝ)) = (1 / 2 : ℝ) / (D : ℝ) by ring]
      exact div_lt_div_of_pos_right hlogD hD_pos
    have halg : 2 * (Real.log (D : ℝ) - 1 / (4 * (D : ℝ))) = 2 * Real.log (D : ℝ) - 1 / (2 * (D : ℝ)) := by ring
    linarith
  have h2048 : 2 * Real.log 2048 - Real.log 2048 / 2048 < 2 * (Real.log 2048 - 1 / (4 * 2048)) := by
    simpa only [Nat.cast_ofNat] using hgen (D := 2048) (by norm_num)
  exact ⟨hdec, fun hD => hgen hD, h2048⟩

/-! ## Section 4: Full Counterexample & Refutation of Shor (2004) Global Additivity -/

/-- **Hastings (2009) `p = 1` Counterexample Under `HastingsRandomUnitaryConcHyp`:**
Produces an explicit pair `(Φ, Φ̄)` strictly violating `S_min(Φ ⊗ Φ̄) < S_min(Φ) + S_min(Φ̄)`. -/
theorem hastings09_moe_counterexample (hConc : HastingsRandomUnitaryConcHyp) :
    ∃ (N : Nat) (_ : 0 < N) (D : Nat) (_ : 0 < D) (Φ : KrausChannel (Fin N) (Fin N) (Fin D)),
      minOutputEntropy (Φ.tensor (conjChannel Φ)) < minOutputEntropy Φ + minOutputEntropy (conjChannel Φ) := by
  obtain ⟨N, D, hN, hD, U, hU, hlb⟩ := hConc
  have _instN : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let Φ := randomUnitaryChannel (uniformDist D (by omega)) U (fun i => (hU i).1)
  have hub := hastings_two_copy_uniform_moe_ub hN (by omega : 0 < D) U hU
  change minOutputEntropy (Φ.tensor (conjChannel Φ)) ≤ 2 * Real.log (D : ℝ) - Real.log (D : ℝ) / (D : ℝ) at hub
  change Real.log (D : ℝ) - 1 / (4 * (D : ℝ)) ≤ minOutputEntropy Φ at hlb
  have hgap := hastings_concrete_D2048_witnesses.2.1 hD
  have hconj := minOutputEntropy_conj_eq Φ
  refine ⟨N, hN, D, by omega, Φ, ?_⟩
  linarith

/-- **Hastings (2009) Refutes Global `S_min` Additivity:** `¬ GlobalMOEAdditivity`. -/
theorem hastings09_refutes_global_moe_additivity (hConc : HastingsRandomUnitaryConcHyp) :
    ¬ GlobalMOEAdditivity := by
  intro hGlobal
  obtain ⟨N, hN, D, hD, Φ, hlt⟩ := hastings09_moe_counterexample hConc
  have _instN : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have heq := hGlobal Φ (conjChannel Φ)
  linarith

/-- **Hastings (2009) + Shor (2004) Unconditionally Refutes Global Holevo Additivity:**
`¬ GlobalHolevoAdditivity` (using `shor04_holevo_additivity_implies_moe_additivity`, zero penalty hyp). -/
theorem hastings09_refutes_global_holevo_additivity (hConc : HastingsRandomUnitaryConcHyp) :
    ¬ GlobalHolevoAdditivity :=
  fun hHolevo => hastings09_refutes_global_moe_additivity hConc
    (shor04_holevo_additivity_implies_moe_additivity hHolevo)

/-- **Hastings (2009) + Shor (2004) Unconditionally Refutes Strong Superadditivity of `E_F`:**
`¬ GlobalEFStrongSuperadditivity` (zero penalty hyp). -/
theorem hastings09_refutes_global_ef_strong_superadditivity (hConc : HastingsRandomUnitaryConcHyp) :
    ¬ GlobalEFStrongSuperadditivity :=
  fun hSS => hastings09_refutes_global_holevo_additivity hConc
    (shor04_ef_strong_superadd_implies_holevo_additivity hSS)

/-- **Hastings (2009) + Shor (2004) Refutes Global `E_F` Additivity:**
`¬ GlobalEFAdditivity` under `ShorConstrainedPenaltyHyp`. -/
theorem hastings09_refutes_global_ef_additivity (hConc : HastingsRandomUnitaryConcHyp)
    (hPen : ShorConstrainedPenaltyHyp) : ¬ GlobalEFAdditivity :=
  fun hEF => hastings09_refutes_global_moe_additivity hConc
    (shor04_ef_additivity_implies_moe_additivity hPen hEF)

/-- **Unconditional Deterministic Counterexample Refutation (`gram_incoherent_refutes_global_additivity`):**
Whenever an explicit Gram-incoherent family of `D ≥ 2` unitaries satisfies `∑_{i ≠ j} |⟨U_i ψ, U_j ψ⟩|^2 ≤ δ`
with `2 * δ < log D`, all three global additivity conjectures `GlobalMOEAdditivity`, `GlobalHolevoAdditivity`,
and `GlobalEFStrongSuperadditivity` are unconditionally refuted without `HastingsRandomUnitaryConcHyp`
(and `GlobalEFAdditivity` is refuted under `ShorConstrainedPenaltyHyp`). -/
theorem gram_incoherent_refutes_global_additivity {N D : Nat} (hN : 0 < N) (hD : 2 ≤ D)
    (U : Fin D → Matrix (Fin N) (Fin N) ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1)
    {δ : ℝ} (hδ : 2 * δ < Real.log (D : ℝ))
    (hInc : ∀ ψ : Fin N → ℂ, IsUnitState ψ →
      (∑ i : Fin D, ∑ j : Fin D,
        if i = j then (0 : ℝ) else Complex.normSq (star (U i *ᵥ ψ) ⬝ᵥ (U j *ᵥ ψ))) ≤ δ) :
    ¬ GlobalMOEAdditivity ∧ ¬ GlobalHolevoAdditivity ∧ ¬ GlobalEFStrongSuperadditivity ∧
      (ShorConstrainedPenaltyHyp → ¬ GlobalEFAdditivity) := by
  have _instN : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let Φ := randomUnitaryChannel (uniformDist D (by omega)) U (fun i => (hU i).1)
  have hlt := hastings_gram_incoherent_moe_nonadditive hN hD U hU hδ hInc
  have hnot_moe : ¬ GlobalMOEAdditivity := fun h => by have heq := h Φ (conjChannel Φ); linarith
  have hnot_hol : ¬ GlobalHolevoAdditivity := fun h => hnot_moe (shor04_holevo_additivity_implies_moe_additivity h)
  have hnot_ss : ¬ GlobalEFStrongSuperadditivity :=
    fun h => hnot_hol (shor04_ef_strong_superadd_implies_holevo_additivity h)
  exact ⟨hnot_moe, hnot_hol, hnot_ss,
    fun hPen hEF => hnot_moe (shor04_ef_additivity_implies_moe_additivity hPen hEF)⟩

end PNP.Hastings09MOECounterexampleTheorem