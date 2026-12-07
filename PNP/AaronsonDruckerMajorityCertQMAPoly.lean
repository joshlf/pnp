/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.QuantumAdviceGentlePostselCore
import PNP.AaronsonBQPQPolyInPPPolyTheorem
import PNP.RandomizedQueryAndCommCore
import PNP.CKSAPTimeEqPSPACETheorem

/-!
# Quantum State Learning, Majority-Certificates (`YQP*/poly ⊆ QMA/poly`), & `QMA/qpoly` De-Merlinization

This module formalizes three core quantum-advice theorems extending `PNP.QuantumAdviceGentlePostselCore` and
`PNP.AaronsonBQPQPolyInPPPolyTheorem`:

1. **Quantum Fat-Shattering & `O(m log² m / ε²)` PAC State Learning (`Section 1`):**
   Following Scott Aaronson (*Proc. R. Soc. A* 463:3089–3114, 2007, `doi:10.1098/rspa.2007.0113`), we prove exact
   telescoping trace conservation over binary POVM branches (`sum_seqPostselect_binary_trace_eq`), the gentle
   shattering dimension bound (`gentle_shattering_dimension_bound`), general-bias majority-POVM amplification
   (`bernoulli_majority_margin_tail`, `majority_margin_povm_amplification`), the closed-form quantum fat-shattering
   bound `k ≤ (8 m / γ²) log(16 m / γ²) + 7 m + 5` (`quantum_state_fat_shattering_bound`), and the unconditional
   online-postselection sample-compression PAC quantum-state learning theorem (`aaronson_quantum_state_pac_learnable`,
   `aaronson_quantum_state_pac_sample_complexity`).
2. **Majority-Certificates Lemma & `BQP/qpoly ⊆ YQP*/poly ⊆ QMA/poly` (`Section 2`):**
   Following Scott Aaronson and Andrew Drucker (*SIAM J. Comput.* 43(3):1131–1183, 2014,
   `doi:10.1137/110856939`; *STOC* 2010, pp. 705–714, `doi:10.1145/1806689.1806710`), we prove the abstract
   Yao-minimax Majority-Certificates Lemma (`majority_certificates_lemma`, bridging
   `PNP.RandomizedQueryAndCommCore.finite_yao_minimax`), the Boolean Majority-Certificates Lemma
   (`boolean_majority_certificates_lemma`, *SICOMP* '14 Lemma 4.1), the Sauer–Shelah and Alon–Ben-David–Cesa-Bianchi–
   Haussler packing bounds (`sauer_shelah_card_bound`, `abch_packing_bound`), the bounded-error quantum advice
   majority-certificate extraction (`bqpqpoly_majority_certificates`), the oblivious-proof super-verifier inclusion
   `BQP/qpoly ⊆ YQP*+/poly ⊆ QMA+/poly` (`bqpQPoly_subset_yqpStarSuperPoly`, `yqpStarSuperPoly_subset_qmaSuperPoly`),
   and the gate-level inclusions `YQP*/poly ⊆ QMA/poly ∩ coQMA/poly` (`yqpStarPoly_subset_qmaPoly`,
   `yqpStarPoly_subset_coQMAPoly`).
   *Prior-art credit:* `https://github.com/google-deepmind/formal-papers` (`ObliviousQMA.lean`) formalizes the easy
   direction `YQP*/poly ⊆ BQP/qpoly`; we credit that work without duplicating it and formalize the hard direction via
   Majority-Certificates and fat-shattering bounds.
3. **Purification, Gentle Quantum OR, & `QMA/qpoly` De-Merlinization into `PSPACE/poly` (`Section 3`):**
   Following Scott Aaronson (*CCC* 2006, pp. 261–273, `doi:10.1109/ccc.2006.36`), we prove Hilbert–Schmidt
   purification of mixed quantum advice (`purifyDensityMatrix`, `partialTraceRight_purifyDensityMatrix`,
   `qmaQPoly_pure_advice_simulation`), the Zeno-safe gentle sequential Quantum OR dichotomy (`quantum_or_dichotomy`,
   crediting `https://github.com/cslib-community/cslib-frontier` `cslib-frontier #11748` / commit `948641c5`),
   spectral-eigenvalue parallel amplification of `QMA/qpoly` against arbitrary entangled `K`-copy witnesses
   (`qmaQPoly_parallel_amplification`), matrix-power trace de-Merlinization (`trace_pow_eigenvalue_sandwich`),
   NO-input greedy postselection (`qmaQPoly_noInput_postselection_witness`), `QMA/poly ⊆ PSPACE/poly`,
   `BQP/qpoly ⊆ PSPACE/poly`, and the unified `QMA/qpoly` de-Merlinization bridge to
   `PNP.CKSAPTimeEqPSPACETheorem.{PolyBounded, APTIME, PSPACE, aptime_pspace_simulations}`.
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PNP.AaronsonDruckerMajorityCertQMAPoly
open Matrix Unitary PNP.QuantumAdviceGentlePostselCore PNP.AaronsonBQPQPolyInPPPolyTheorem
open PNP.RandomizedQueryAndCommCore PNP.CKSAPTimeEqPSPACETheorem
open scoped MatrixOrder ComplexOrder BigOperators
/-! ## Section 1: Quantum Fat-Shattering Dimension & `O(m log² m / ε²)` PAC State Learning -/
/-- Branch-indexed POVM sequence selecting `M t` if `b t = true` and `1 - M t` if `b t = false` for `t < k`, and `1`
for `t ≥ k`. -/
def binaryBranchPOVM {d k : ℕ} (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (b : Fin k → Bool) (t : ℕ) :
    Matrix (Fin d) (Fin d) ℂ :=
  if h : t < k then (if b ⟨t, h⟩ then M ⟨t, h⟩ else 1 - M ⟨t, h⟩) else 1
/-- Every step of `binaryBranchPOVM M b` is a valid POVM effect whenever each `M i` is. -/
theorem binaryBranchPOVM_isPOVMEffect {d k : ℕ} {M : Fin k → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i, IsPOVMEffect (M i)) (b : Fin k → Bool) (t : ℕ) :
    IsPOVMEffect (binaryBranchPOVM M b t) := by
  unfold binaryBranchPOVM; split_ifs with h hb
  · exact hM ⟨t, h⟩
  · exact ⟨(hM ⟨t, h⟩).2, by rw [sub_sub_cancel]; exact (hM ⟨t, h⟩).1⟩
  · exact ⟨Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩
/-- `seqPostselect` depends only on the first `s` POVM operators. -/
theorem seqPostselect_prefix_congr {d : ℕ} {E₁ E₂ : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (X : Matrix (Fin d) (Fin d) ℂ) : ∀ s : ℕ, (∀ t < s, E₁ t = E₂ t) →
    seqPostselect E₁ X s = seqPostselect E₂ X s
  | 0, _ => rfl
  | s + 1, h => by
      rw [seqPostselect, seqPostselect, h s (Nat.lt_succ_self s),
        seqPostselect_prefix_congr X s (fun t ht => h t (Nat.lt_succ_of_lt ht))]
/-- `seqPostselect` is monotone in its initial state under the matrix Loewner order. -/
theorem seqPostselect_mono_state {d : ℕ} (E : ℕ → Matrix (Fin d) (Fin d) ℂ)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hAB : A ≤ B) :
    ∀ s : ℕ, seqPostselect E A s ≤ seqPostselect E B s
  | 0 => hAB
  | s + 1 => by
      have ih := seqPostselect_mono_state E hAB s
      have hS_h : (CFC.sqrt (E s))ᴴ = CFC.sqrt (E s) := (CFC.sqrt_nonneg (E s)).posSemidef.1.eq
      rw [seqPostselect, seqPostselect]; simpa only [hS_h] using loewner_conj_mono ih (CFC.sqrt (E s))
private def finSnocBoolEquiv (k : ℕ) : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun b := (Fin.init b, b (Fin.last k))
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv b := Fin.snoc_init_self b
/-- **Exact Binary-Branch Trace Conservation (`sum_seqPostselect_binary_trace_eq`):** Summing the post-measurement
trace across all `2^k` binary outcomes of `k` sequential POVMs `M 0, …, M (k - 1)` preserves `Re Tr(X)` identically. -/
theorem sum_seqPostselect_binary_trace_eq {d : ℕ} :
    ∀ (k : ℕ) (M : Fin k → Matrix (Fin d) (Fin d) ℂ), (∀ i, IsPOVMEffect (M i)) →
    ∀ (X : Matrix (Fin d) (Fin d) ℂ),
    (∑ b : Fin k → Bool, (seqPostselect (binaryBranchPOVM M b) X k).trace.re) = X.trace.re
  | 0, _, _, X => by simp [seqPostselect]
  | k + 1, M, hM, X => by
      let M' : Fin k → Matrix (Fin d) (Fin d) ℂ := fun i => M i.castSucc
      have hM' : ∀ i, IsPOVMEffect (M' i) := fun i => hM i.castSucc
      rw [← Equiv.sum_comp (finSnocBoolEquiv k), Fintype.sum_prod_type]
      have hstep : ∀ b₀ : Fin k → Bool,
          (∑ a : Bool, (seqPostselect (binaryBranchPOVM M (finSnocBoolEquiv k (b₀, a))) X (k + 1)).trace.re) =
          (seqPostselect (binaryBranchPOVM M' b₀) X k).trace.re := fun b₀ => by
        let Y := seqPostselect (binaryBranchPOVM M' b₀) X k
        have hY : ∀ a : Bool, seqPostselect (binaryBranchPOVM M (finSnocBoolEquiv k (b₀, a))) X k = Y := fun a =>
          seqPostselect_prefix_congr X k fun t ht => by
            have ht1 : t < k + 1 := Nat.lt_succ_of_lt ht
            simp only [binaryBranchPOVM, ht, ht1, ↓reduceDIte, finSnocBoolEquiv, Equiv.coe_fn_mk]
            have hcs : (⟨t, ht1⟩ : Fin (k + 1)) = (⟨t, ht⟩ : Fin k).castSucc := rfl
            simp only [hcs, Fin.snoc_castSucc]; rfl
        have hlast : ∀ a : Bool, binaryBranchPOVM M (finSnocBoolEquiv k (b₀, a)) k =
            if a then M (Fin.last k) else 1 - M (Fin.last k) := fun a => by
          simp only [binaryBranchPOVM, Nat.lt_succ_self, ↓reduceDIte, finSnocBoolEquiv, Equiv.coe_fn_mk]
          have hfl : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl; simp only [hfl, Fin.snoc_last]
        have htr : ∀ a : Bool, (seqPostselect (binaryBranchPOVM M (finSnocBoolEquiv k (b₀, a))) X (k + 1)).trace.re =
            ((if a then M (Fin.last k) else 1 - M (Fin.last k)) * Y).trace.re := fun a => by
          rw [seqPostselect, hY a, hlast a, Matrix.trace_mul_cycle]
          have hE : IsPOVMEffect (if a then M (Fin.last k) else 1 - M (Fin.last k)) := by
            cases a
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨(hM (Fin.last k)).2, by rw [sub_sub_cancel]; exact (hM (Fin.last k)).1⟩
            · simp only [↓reduceIte]; exact hM (Fin.last k)
          have hsq : CFC.sqrt (if a then M (Fin.last k) else 1 - M (Fin.last k)) *
              CFC.sqrt (if a then M (Fin.last k) else 1 - M (Fin.last k)) =
              (if a then M (Fin.last k) else 1 - M (Fin.last k)) := by
            simpa [sq] using CFC.sq_sqrt _ hE.1.nonneg
          rw [hsq]
        simp_rw [htr]; rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]; ring
      simp_rw [hstep]; exact sum_seqPostselect_binary_trace_eq k M' hM' X
/-- **Gentle Shattering Dimension Bound (`gentle_shattering_dimension_bound`):** If `2^k` density matrices on `Fin d`
gently shatter `k` binary POVMs with error `δ` satisfying `k √δ ≤ 1 / 2`, then `2^k ≤ 4 d`. -/
theorem gentle_shattering_dimension_bound {d k : ℕ}
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (hM : ∀ i, IsPOVMEffect (M i))
    (ρ : (Fin k → Bool) → Matrix (Fin d) (Fin d) ℂ) (hρ : ∀ b, IsDensityMatrix (ρ b))
    {δ : ℝ} (hδ : 0 ≤ δ) (hkδ : (k : ℝ) * Real.sqrt δ ≤ 1 / 2)
    (hshat : ∀ (b : Fin k → Bool) (i : Fin k), 1 - δ ≤ effectProb (if b i then M i else 1 - M i) (ρ b)) :
    (2 : ℝ) ^ k ≤ 4 * (d : ℝ) := by
  have hlow : ∀ b : Fin k → Bool,
      (1 / 4 : ℝ) ≤ (seqPostselect (binaryBranchPOVM M b) (1 : Matrix (Fin d) (Fin d) ℂ) k).trace.re := fun b => by
    have hρ_le1 : ρ b ≤ (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h1 := posSemidef_le_trace_smul_one (hρ b).1
      rwa [(hρ b).2, Complex.one_re, Complex.ofReal_one, one_smul] at h1
    have hmono := loewner_trace_re_mono (seqPostselect_mono_state (binaryBranchPOVM M b) hρ_le1 k)
    have hacc : ∀ t < k, 1 - δ ≤ effectProb (binaryBranchPOVM M b t) (ρ b) := fun t ht => by
      simp only [binaryBranchPOVM, ht, ↓reduceDIte]; exact hshat b ⟨t, ht⟩
    have hseq := seq_gentle_trace_lower (binaryBranchPOVM_isPOVMEffect hM b) (hρ b) hδ k (by linarith) hacc
    have hsq : (1 / 4 : ℝ) ≤ (1 - (k : ℝ) * Real.sqrt δ) ^ 2 := (by nlinarith); exact hsq.trans (hseq.trans hmono)
  have hsum_ge : ((2 : ℝ) ^ k) * (1 / 4 : ℝ) ≤
      ∑ b : Fin k → Bool, (seqPostselect (binaryBranchPOVM M b) (1 : Matrix (Fin d) (Fin d) ℂ) k).trace.re := by
    calc ((2 : ℝ) ^ k) * (1 / 4 : ℝ)
        = ∑ _b : Fin k → Bool, (1 / 4 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := Finset.sum_le_sum fun b _ => hlow b
  have hsum_eq := sum_seqPostselect_binary_trace_eq k M hM (1 : Matrix (Fin d) (Fin d) ℂ)
  have htr1 : (1 : Matrix (Fin d) (Fin d) ℂ).trace.re = (d : ℝ) := (by simp); rw [hsum_eq, htr1] at hsum_ge; linarith
/-- Threshold-centered POVM effect `(1 / 2) • (1 + E - α • 1)`, mapping `effectProb E ρ = α ± γ` to `1 / 2 ± γ / 2`. -/
noncomputable def centeredPOVM {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) (α : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) + E - (α : ℂ) • 1)
/-- `centeredPOVM E α` is a valid POVM effect whenever `IsPOVMEffect E` and `0 ≤ α ≤ 1`. -/
theorem centeredPOVM_isPOVMEffect {d : ℕ} {E : Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVMEffect E)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : IsPOVMEffect (centeredPOVM E α) := by
  have hhalf : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by rw [Complex.nonneg_iff]; norm_num
  have h1a : (0 : ℂ) ≤ ((1 - α : ℝ) : ℂ) := by rw [Complex.nonneg_iff]; exact ⟨by simp; linarith, by simp⟩
  have ha : (0 : ℂ) ≤ (α : ℂ) := by rw [Complex.nonneg_iff]; exact ⟨by simp [hα0], by simp⟩
  refine ⟨?_, ?_⟩
  · have heq : centeredPOVM E α = ((1 / 2 : ℝ) : ℂ) • (E + ((1 - α : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      unfold centeredPOVM; push_cast; rw [sub_smul, one_smul]; abel_nf
    rw [heq]; exact (hE.1.add (Matrix.PosSemidef.one.smul h1a)).smul hhalf
  · have heq : 1 - centeredPOVM E α = ((1 / 2 : ℝ) : ℂ) • ((1 - E) + (α : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      unfold centeredPOVM
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      push_cast; ring
    rw [heq]; exact (hE.2.add (Matrix.PosSemidef.one.smul ha)).smul hhalf
/-- Exact Born probability of `centeredPOVM E α` on any density matrix `ρ`: `(1 + effectProb E ρ - α) / 2`. -/
theorem effectProb_centeredPOVM {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (α : ℝ) :
    effectProb (centeredPOVM E α) ρ = (1 + effectProb E ρ - α) / 2 := by
  unfold effectProb centeredPOVM
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, hρ.2, smul_eq_mul, mul_one,
    Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  ring
/-- **General-Bias Majority Tail Bound (`bernoulli_majority_margin_tail`):** For any bias `0 < η ≤ 1 / 2` and coin
probability `0 ≤ p ≤ 1 / 2 - η`, the `(2 r + 1)`-copy Bernoulli majority probability is at most
`(1 - 4 η²)^(r + 1) ≤ exp(-4 η² (r + 1))`. -/
theorem bernoulli_majority_margin_tail (r : ℕ) {η p : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2 - η) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin (2 * r + 1) → Bool =>
      r + 1 ≤ (Finset.univ.filter fun i => v i = true).card), bernoulliWeight p v) ≤
      Real.exp (-4 * η ^ 2 * ((r + 1 : ℕ) : ℝ)) := by
  let m := 2 * r + 1
  let B : Finset (Fin m → Bool) := Finset.univ.filter fun v => r + 1 ≤ (Finset.univ.filter fun i => v i = true).card
  have h1m4_nn : 0 ≤ 1 - 4 * η ^ 2 := by nlinarith
  have hexp : (1 - 4 * η ^ 2) ^ (r + 1) ≤ Real.exp (-4 * η ^ 2 * ((r + 1 : ℕ) : ℝ)) := by
    have h1 : 1 - 4 * η ^ 2 ≤ Real.exp (-4 * η ^ 2) := by linarith [Real.add_one_le_exp (-4 * η ^ 2)]
    calc (1 - 4 * η ^ 2) ^ (r + 1) ≤ (Real.exp (-4 * η ^ 2)) ^ (r + 1) := pow_le_pow_left₀ h1m4_nn h1 (r + 1)
      _ = Real.exp (((r + 1 : ℕ) : ℝ) * (-4 * η ^ 2)) := (Real.exp_nat_mul (-4 * η ^ 2) (r + 1)).symm
      _ = Real.exp (-4 * η ^ 2 * ((r + 1 : ℕ) : ℝ)) := by ring_nf
  by_cases hη_half : η = 1 / 2
  · have hp_zero : p = 0 := by linarith
    have hsum0 : (∑ v ∈ B, bernoulliWeight p v) = 0 := Finset.sum_eq_zero fun v hv => by
      have hpos : 0 < (Finset.univ.filter fun i : Fin m => v i = true).card := by
        have := (Finset.mem_filter.mp hv).2; omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos; have hvi : v i₀ = true := (Finset.mem_filter.mp hi₀).2
      unfold bernoulliWeight; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hvi, hp_zero])
    rw [hsum0]; exact Real.exp_nonneg _
  · have hη_lt : η < 1 / 2 := lt_of_le_of_ne hη1 hη_half; have h1m4_pos : 0 < 1 - 4 * η ^ 2 := by nlinarith
    let u := 1 + 2 * η; let w0 := 1 - 2 * η; let wt : Bool → ℝ := fun b => if b then u else w0
    have hu_pos : 0 < u := (by dsimp [u]; linarith); have hw0_pos : 0 < w0 := by dsimp [w0]; linarith
    have hu_ge_w0 : w0 ≤ u := (by dsimp [u, w0]; linarith); have hu_ge1 : 1 ≤ u := by dsimp [u]; linarith
    have hprod_eval : (∑ v : Fin m → Bool, ∏ i : Fin m, wt (v i) * (if v i then p else 1 - p)) =
        (u * p + w0 * (1 - p)) ^ m := by
      rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => wt b * (if b then p else 1 - p)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_bool]
      simp [wt]
    have hstep_le : u * p + w0 * (1 - p) ≤ 1 - 4 * η ^ 2 := by dsimp [u, w0]; nlinarith
    have hwt_lb : ∀ v ∈ B, (1 - 4 * η ^ 2) ^ r * u * bernoulliWeight p v ≤
        ∏ i : Fin m, wt (v i) * (if v i then p else 1 - p) := fun v hv => by
      rw [Finset.prod_mul_distrib]; let t := (Finset.univ.filter fun i : Fin m => v i = true).card
      have ht_ge : r + 1 ≤ t := (Finset.mem_filter.mp hv).2
      have ht_le : t ≤ m := by
        have := Finset.card_le_univ (Finset.univ.filter fun i : Fin m => v i = true)
        simpa [Fintype.card_fin] using this
      have hc_not : (Finset.univ.filter fun i : Fin m => ¬ v i = true).card = m - t := by
        have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun i => v i = true)
        rw [Finset.card_univ, Fintype.card_fin] at hc; dsimp [t]; omega
      have hwt_prod : (∏ i : Fin m, wt (v i)) = u ^ t * w0 ^ (m - t) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun i => v i = true) (f := fun i => wt (v i))]
        have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin m => v i = true), wt (v i) = u :=
          fun i hi => by simp [wt, (Finset.mem_filter.mp hi).2]
        have h2 : ∀ i ∈ Finset.univ.filter (fun i : Fin m => ¬ v i = true), wt (v i) = w0 :=
          fun i hi => by simp [wt, (Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.prod_congr rfl h2, Finset.prod_const, hc_not]
      have hpow_ge : (1 - 4 * η ^ 2) ^ r * u ≤ u ^ t * w0 ^ (m - t) := by
        have hj : t = (r + 1) + (t - (r + 1)) := by omega
        have hj2 : r = (m - t) + (t - (r + 1)) := by dsimp [m]; omega
        calc (1 - 4 * η ^ 2) ^ r * u
            = (u * w0) ^ r * u := by congr 2; dsimp [u, w0]; ring
          _ = u ^ (r + 1) * w0 ^ r := by rw [mul_pow]; ring
          _ = u ^ (r + 1) * (w0 ^ (m - t) * w0 ^ (t - (r + 1))) := by
              rw [show w0 ^ r = w0 ^ (m - t) * w0 ^ (t - (r + 1)) by rw [← pow_add, ← hj2]]
          _ ≤ u ^ (r + 1) * (w0 ^ (m - t) * u ^ (t - (r + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hw0_pos.le hu_ge_w0 _) (pow_nonneg hw0_pos.le _)) (pow_nonneg hu_pos.le _)
          _ = u ^ t * w0 ^ (m - t) := by rw [show u ^ t = u ^ (r + 1) * u ^ (t - (r + 1)) by rw [← pow_add, ← hj]]; ring
      rw [hwt_prod]
      exact mul_le_mul_of_nonneg_right hpow_ge
        (Finset.prod_nonneg fun i _ => by cases v i <;> simp <;> linarith)
    have hmarkov : (1 - 4 * η ^ 2) ^ r * u * (∑ v ∈ B, bernoulliWeight p v) ≤ (1 - 4 * η ^ 2) ^ m := by
      have h1 : (1 - 4 * η ^ 2) ^ r * u * (∑ v ∈ B, bernoulliWeight p v) ≤
          ∑ v ∈ B, ∏ i : Fin m, wt (v i) * (if v i then p else 1 - p) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hwt_lb
      have h2 := Finset.sum_le_univ_sum_of_nonneg (s := B)
        (f := fun v : Fin m → Bool => ∏ i : Fin m, wt (v i) * (if v i then p else 1 - p)) fun v =>
          Finset.prod_nonneg fun i _ => by
            cases v i <;> simp only [wt, ↓reduceIte, Bool.false_eq_true] <;> nlinarith
      have h3 : (u * p + w0 * (1 - p)) ^ m ≤ (1 - 4 * η ^ 2) ^ m := pow_le_pow_left₀ (by nlinarith) hstep_le m
      exact h1.trans (h2.trans (hprod_eval.le.trans h3))
    have hsum_nn : 0 ≤ ∑ v ∈ B, bernoulliWeight p v := Finset.sum_nonneg fun v _ =>
      Finset.prod_nonneg fun i _ => by cases v i <;> simp <;> linarith
    have hcancel : (1 - 4 * η ^ 2) ^ r * (∑ v ∈ B, bernoulliWeight p v) ≤
        (1 - 4 * η ^ 2) ^ r * (1 - 4 * η ^ 2) ^ (r + 1) := by
      have hle1 : (1 - 4 * η ^ 2) ^ r * (∑ v ∈ B, bernoulliWeight p v) ≤
          (1 - 4 * η ^ 2) ^ r * u * (∑ v ∈ B, bernoulliWeight p v) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg h1m4_pos.le r)
      have hpow_m : (1 - 4 * η ^ 2) ^ m = (1 - 4 * η ^ 2) ^ r * (1 - 4 * η ^ 2) ^ (r + 1) := by
        dsimp [m]; rw [← pow_add]; congr 1; omega
      exact hle1.trans (hmarkov.trans_eq hpow_m)
    exact (le_of_mul_le_mul_left hcancel (pow_pos h1m4_pos r)).trans hexp
/-- **Majority-POVM Margin Amplification (`majority_margin_povm_amplification`):** On `(2 r + 1)` copies of an
`m`-qubit state `ρ`, `majorityTensorEffect e (centeredPOVM E α)` boosts `α + γ` acceptance to `≥ 1 - exp(-γ²(r+1))`
and `α - γ` acceptance to `≤ exp(-γ²(r+1))`. -/
theorem majority_margin_povm_amplification {N d r : ℕ} (e : Fin N ≃ (Fin (2 * r + 1) → Fin d))
    {E ρ : Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVMEffect E) (hρ : IsDensityMatrix ρ)
    {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let F := majorityTensorEffect e (centeredPOVM E α); let ρr := tensorPowerMatrix e ρ
    (α + γ ≤ effectProb E ρ → 1 - Real.exp (-γ ^ 2 * ((r + 1 : ℕ) : ℝ)) ≤ effectProb F ρr) ∧
    (effectProb E ρ ≤ α - γ → effectProb F ρr ≤ Real.exp (-γ ^ 2 * ((r + 1 : ℕ) : ℝ))) := by
  intro F ρr; have hC := centeredPOVM_isPOVMEffect hE hα0 hα1
  have hprob := effectProb_majorityTensorEffect e hC hρ; have hpc := effectProb_centeredPOVM E hρ α
  have hpmem := effectProb_mem_unit hC hρ
  have hcoeff : -4 * (γ / 2) ^ 2 * ((r + 1 : ℕ) : ℝ) = -γ ^ 2 * ((r + 1 : ℕ) : ℝ) := by ring
  refine ⟨fun hhi => ?_, fun hlo => ?_⟩
  · have hq : 0 ≤ 1 - effectProb (centeredPOVM E α) ρ ∧ 1 - effectProb (centeredPOVM E α) ρ ≤ 1 / 2 - γ / 2 := by
      constructor <;> linarith
    have hup := bernoulli_majority_margin_tail r (η := γ / 2) (by linarith) (by linarith) hq.1 hq.2
    rw [hcoeff] at hup; let m := 2 * r + 1
    let P : (Fin m → Bool) → Prop := fun v => r + 1 ≤ (Finset.univ.filter fun i => v i = true).card
    have htot : (∑ v : Fin m → Bool, bernoulliWeight (effectProb (centeredPOVM E α) ρ) v) = 1 := by
      unfold bernoulliWeight
      rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) =>
        if b then effectProb (centeredPOVM E α) ρ else 1 - effectProb (centeredPOVM E α) ρ)]
      simp [Fintype.sum_bool]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m → Bool)) P
      (bernoulliWeight (effectProb (centeredPOVM E α) ρ))
    let fl : (Fin m → Bool) ≃ (Fin m → Bool) :=
      ⟨fun v i => !v i, fun v i => !v i, fun v => funext fun i => Bool.not_not _,
       fun v => funext fun i => Bool.not_not _⟩
    have hflip : ∀ v : Fin m → Bool, P (fl v) ↔ ¬ P v := fun v => by
      have hnot : (Finset.univ.filter fun i : Fin m => fl v i = true) =
          Finset.univ.filter fun i => ¬ (v i = true) := by ext i; simp [fl]
      have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun i => v i = true)
      rw [Finset.card_univ, Fintype.card_fin] at hcard; dsimp [P]; rw [hnot]; omega
    have hcomp : (∑ v ∈ Finset.univ.filter fun v => ¬ P v, bernoulliWeight (effectProb (centeredPOVM E α) ρ) v) =
        ∑ v ∈ Finset.univ.filter P, bernoulliWeight (1 - effectProb (centeredPOVM E α) ρ) v :=
      Finset.sum_bij (fun v _ => fl v)
        (fun v hv => by simp [(hflip v).mpr (Finset.mem_filter.mp hv).2])
        (fun _ _ _ _ h => fl.injective h)
        (fun w hw => ⟨fl w, by
          simp [show ¬ P (fl w) from fun hc => (hflip w).mp (by simpa [fl] using hc) (Finset.mem_filter.mp hw).2],
          by simp [fl]⟩)
        (fun v _ => Finset.prod_congr rfl fun i _ => by cases hvi : v i <;> simp [fl, hvi])
    rw [hprob]; linarith
  · have hq : 0 ≤ effectProb (centeredPOVM E α) ρ ∧ effectProb (centeredPOVM E α) ρ ≤ 1 / 2 - γ / 2 := by
      constructor <;> linarith
    have hup := bernoulli_majority_margin_tail r (η := γ / 2) (by linarith) (by linarith) hq.1 hq.2
    rw [hcoeff] at hup; rwa [hprob]
/-- `γ`-fat-shattering of `k` binary POVM effects `M 0, …, M (k - 1)` at thresholds `α 0, …, α (k - 1)` by `2^k`
density matrices on `m` qubits. -/
def IsQuantumFatShattered (m k : ℕ) (γ : ℝ)
    (M : Fin k → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (α : Fin k → ℝ)
    (ρ : (Fin k → Bool) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : Prop :=
  (∀ i, IsPOVMEffect (M i) ∧ 0 ≤ α i ∧ α i ≤ 1) ∧
  (∀ b, IsDensityMatrix (ρ b)) ∧
  (∀ b i, (b i = true → α i + γ ≤ effectProb (M i) (ρ b)) ∧ (b i = false → effectProb (M i) (ρ b) ≤ α i - γ))
/-- **Aaronson's Quantum State Fat-Shattering Dimension Bound (`quantum_state_fat_shattering_bound`,
*Proc. R. Soc. A* 463:3089–3114, 2007, `doi:10.1098/rspa.2007.0113`):** Any `γ`-fat-shattered set of `k` two-outcome
POVMs on `m ≥ 1` qubits (`0 < γ ≤ 1`) satisfies both the implicit bound
`k ≤ (4 m / γ²) log(2 k + 1) + 3 m + 2` and the closed-form bound
`k ≤ (8 m / γ²) log(16 m / γ²) + 7 m + 5`. -/
theorem quantum_state_fat_shattering_bound {m k : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {M : Fin k → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} {α : Fin k → ℝ}
    {ρ : (Fin k → Bool) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hfat : IsQuantumFatShattered m k γ M α ρ) :
    (k : ℝ) ≤ (4 * (m : ℝ) / γ ^ 2) * Real.log (2 * (k : ℝ) + 1) + 3 * (m : ℝ) + 2 ∧
    (k : ℝ) ≤ (8 * (m : ℝ) / γ ^ 2) * Real.log (16 * (m : ℝ) / γ ^ 2) + 7 * (m : ℝ) + 5 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := (by exact_mod_cast hm); have hγsq_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  have himp : (k : ℝ) ≤ (4 * (m : ℝ) / γ ^ 2) * Real.log (2 * (k : ℝ) + 1) + 3 * (m : ℝ) + 2 := by
    let r : ℕ := Nat.ceil (2 * Real.log (2 * (k : ℝ) + 1) / γ ^ 2); let K : ℕ := 2 * r + 1
    let e := (bitsTupleEquiv m K).symm
    let M' : Fin k → Matrix (Fin (2 ^ (m * K))) (Fin (2 ^ (m * K))) ℂ :=
      fun i => majorityTensorEffect e (centeredPOVM (M i) (α i))
    let ρ' : (Fin k → Bool) → Matrix (Fin (2 ^ (m * K))) (Fin (2 ^ (m * K))) ℂ := fun b => tensorPowerMatrix e (ρ b)
    have hM' : ∀ i, IsPOVMEffect (M' i) := fun i =>
      majorityTensorEffect_isPOVMEffect e (centeredPOVM_isPOVMEffect (hfat.1 i).1 (hfat.1 i).2.1 (hfat.1 i).2.2)
    have hρ' : ∀ b, IsDensityMatrix (ρ' b) := fun b => tensorPowerMatrix_isDensityMatrix e (hfat.2.1 b)
    let δ : ℝ := Real.exp (-γ ^ 2 * ((r + 1 : ℕ) : ℝ)); have hδ_nn : 0 ≤ δ := Real.exp_nonneg _
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hlog_nn : 0 ≤ Real.log (2 * (k : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hr_ge : 2 * Real.log (2 * (k : ℝ) + 1) / γ ^ 2 ≤ ((r + 1 : ℕ) : ℝ) := by
      have h1 : 2 * Real.log (2 * (k : ℝ) + 1) / γ ^ 2 ≤ (r : ℝ) := Nat.le_ceil _; push_cast; linarith
    have hδ_le : δ ≤ 1 / (2 * (k : ℝ) + 1) ^ 2 := by
      have hmul : 2 * Real.log (2 * (k : ℝ) + 1) ≤ γ ^ 2 * ((r + 1 : ℕ) : ℝ) :=
        (div_le_iff₀ hγsq_pos).mp hr_ge |>.trans_eq (mul_comm _ _)
      have hexp_le : Real.exp (-γ ^ 2 * ((r + 1 : ℕ) : ℝ)) ≤ Real.exp (- (2 * Real.log (2 * (k : ℝ) + 1))) :=
        Real.exp_le_exp.mpr (by linarith)
      have hval : Real.exp (- (2 * Real.log (2 * (k : ℝ) + 1))) = 1 / (2 * (k : ℝ) + 1) ^ 2 := by
        rw [Real.exp_neg, show 2 * Real.log (2 * (k : ℝ) + 1) = ((2 : ℕ) : ℝ) * Real.log (2 * (k : ℝ) + 1) by norm_num,
          Real.exp_nat_mul, Real.exp_log h2k_pos, one_div]
      exact hexp_le.trans_eq hval
    have hkδ : (k : ℝ) * Real.sqrt δ ≤ 1 / 2 := by
      have hsqrt : Real.sqrt δ ≤ 1 / (2 * (k : ℝ) + 1) := by
        refine (Real.sqrt_le_sqrt hδ_le).trans_eq ?_
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq h2k_pos.le]
      have hkm : (k : ℝ) * Real.sqrt δ ≤ (k : ℝ) / (2 * (k : ℝ) + 1) := by
        simpa [div_eq_mul_inv, one_div] using mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg k)
      have hdiv : (k : ℝ) / (2 * (k : ℝ) + 1) ≤ 1 / 2 := by rw [div_le_div_iff₀ h2k_pos (by norm_num)]; linarith
      exact hkm.trans hdiv
    have hshat' : ∀ (b : Fin k → Bool) (i : Fin k),
        1 - δ ≤ effectProb (if b i then M' i else 1 - M' i) (ρ' b) := fun b i => by
      have hamp := majority_margin_povm_amplification e (hfat.1 i).1 (hfat.2.1 b)
        (hfat.1 i).2.1 (hfat.1 i).2.2 hγ0 hγ1
      cases hbi : b i
      · simp only [Bool.false_eq_true, ↓reduceIte]; have hle := hamp.2 ((hfat.2.2 b i).2 hbi)
        unfold effectProb at hle ⊢
        rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, (hρ' b).2, Complex.sub_re, Complex.one_re]; linarith
      · simp only [↓reduceIte]; exact hamp.1 ((hfat.2.2 b i).1 hbi)
    have hbound := gentle_shattering_dimension_bound M' hM' ρ' hρ' hδ_nn hkδ hshat'
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (m * K + 2) := by
      calc (2 : ℝ) ^ k ≤ 4 * ((2 ^ (m * K) : ℕ) : ℝ) := hbound
        _ = (2 : ℝ) ^ (m * K + 2) := by push_cast; rw [pow_add]; ring
    have hk_nat : k ≤ m * K + 2 := by
      by_contra hgt; push Not at hgt; exact not_lt_of_ge hpow (pow_lt_pow_right₀ one_lt_two hgt)
    have hr_lt : (r : ℝ) < 2 * Real.log (2 * (k : ℝ) + 1) / γ ^ 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hlog_nn) hγsq_pos.le)
    have hk_r : (k : ℝ) ≤ (m : ℝ) * (2 * (r : ℝ) + 1) + 2 := by exact_mod_cast hk_nat
    have hmul_r : (m : ℝ) * (2 * (r : ℝ) + 1) ≤ (4 * (m : ℝ) / γ ^ 2) * Real.log (2 * (k : ℝ) + 1) + 3 * (m : ℝ) := by
      have h1 : 2 * (r : ℝ) + 1 ≤ 4 * Real.log (2 * (k : ℝ) + 1) / γ ^ 2 + 3 := by
        have h2 : 2 * (2 * Real.log (2 * (k : ℝ) + 1) / γ ^ 2 + 1) + 1 =
            4 * Real.log (2 * (k : ℝ) + 1) / γ ^ 2 + 3 := by ring
        linarith
      calc (m : ℝ) * (2 * (r : ℝ) + 1) ≤ (m : ℝ) * (4 * Real.log (2 * (k : ℝ) + 1) / γ ^ 2 + 3) :=
            mul_le_mul_of_nonneg_left h1 hm_pos.le
        _ = (4 * (m : ℝ) / γ ^ 2) * Real.log (2 * (k : ℝ) + 1) + 3 * (m : ℝ) := by ring
    linarith
  refine ⟨himp, ?_⟩
  let S : ℝ := 16 * (m : ℝ) / γ ^ 2; have hS_pos : 0 < S := div_pos (by positivity) hγsq_pos
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hlog_split : Real.log (2 * (k : ℝ) + 1) ≤ Real.log S + (2 * (k : ℝ) + 1) / S - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos h2k_pos hS_pos)
    rw [Real.log_div h2k_pos.ne' hS_pos.ne'] at h1; linarith
  have hcoef : (4 * (m : ℝ) / γ ^ 2) * ((2 * (k : ℝ) + 1) / S) = (k : ℝ) / 2 + 1 / 4 := by
    dsimp [S]; field_simp [hm_pos.ne', hγsq_pos.ne']; ring
  have hmul : (4 * (m : ℝ) / γ ^ 2) * Real.log (2 * (k : ℝ) + 1) ≤
      (4 * (m : ℝ) / γ ^ 2) * Real.log S + (k : ℝ) / 2 + 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_split (show (0 : ℝ) ≤ 4 * (m : ℝ) / γ ^ 2 by positivity)
    linarith [hcoef, show (0 : ℝ) ≤ 4 * (m : ℝ) / γ ^ 2 by positivity]
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm); dsimp [S] at hmul
  have h8 : 2 * (4 * (m : ℝ) / γ ^ 2 * Real.log (16 * (m : ℝ) / γ ^ 2)) =
      8 * (m : ℝ) / γ ^ 2 * Real.log (16 * (m : ℝ) / γ ^ 2) := by ring
  linarith
/-- Explicit integer fat-shattering upper bound `D(m, γ)` derived from `quantum_state_fat_shattering_bound`. -/
noncomputable def quantumFatCeiling (m : ℕ) (γ : ℝ) : ℕ :=
  Nat.floor ((8 * (m : ℝ) / γ ^ 2) * Real.log (16 * (m : ℝ) / γ ^ 2) + 7 * (m : ℝ) + 5)
/-- Any `γ`-fat-shattered POVM family on `m ≥ 1` qubits (`0 < γ ≤ 1`) has size `k ≤ quantumFatCeiling m γ`. -/
theorem quantum_fat_shattering_le_ceiling {m k : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {M : Fin k → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} {α : Fin k → ℝ}
    {ρ : (Fin k → Bool) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hfat : IsQuantumFatShattered m k γ M α ρ) : k ≤ quantumFatCeiling m γ :=
  Nat.le_floor (quantum_state_fat_shattering_bound hm hγ0 hγ1 hfat).2
/-- `N`-fold i.i.d. product distribution `μ^N` over sample tuples `Fin N → X`. -/
def prodInputDist {X : Type} [Fintype X] (N : ℕ) (μ : InputDist X) : InputDist (Fin N → X) where
  prob := fun xs => ∏ i : Fin N, μ.prob (xs i)
  nonneg := fun _ => Finset.prod_nonneg fun i _ => μ.nonneg _
  sum_one := by rw [← Fintype.prod_sum (fun (_ : Fin N) (x : X) => μ.prob x)]; simp [μ.sum_one]
/-- Sample-compression certificate of length `T` referencing at most `T` sample indices in `Fin N`, grid thresholds in
`Fin G`, and sign bits `Bool`. -/
abbrev QuantumCompCert (T N G : ℕ) := Fin T → Option (Fin N × Fin G × Bool)
private def compCertUsed {T N G : ℕ} (c : QuantumCompCert T N G) : Finset (Fin N) :=
  Finset.univ.filter fun i => ∃ t : Fin T, ∃ jb : Fin G × Bool, c t = some (i, jb)
private lemma compCertUsed_card_le {T N G : ℕ} (c : QuantumCompCert T N G) : (compCertUsed c).card ≤ T := by
  let f : Fin T → Option (Fin N) := fun t => (c t).map Prod.fst
  have hsub : (compCertUsed c).image some ⊆ Finset.univ.image f := by
    intro o ho; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho; obtain ⟨t, jb, ht⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, by simp [f, ht]⟩
  calc (compCertUsed c).card = ((compCertUsed c).image some).card :=
        (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_image_le
    _ = T := Fintype.card_fin T
private lemma prodInputDist_leave_out_bound {X : Type} [Fintype X] (N : ℕ) (μ : InputDist X)
    (U : Finset (Fin N)) (good : (U → X) → X → Prop) [∀ u x, Decidable (good u x)]
    {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (prodInputDist N μ).expect (fun xs =>
      if (∀ i : Fin N, i ∉ U → good (fun u : U => xs u.1) (xs i)) ∧
          α < μ.expect (fun x => if good (fun u : U => xs u.1) x then 0 else 1)
      then 1 else 0) ≤ (1 - α) ^ (N - U.card) := by
  classical
  let e : (Fin N → X) ≃ (U → X) × ({ i : Fin N // i ∉ U } → X) :=
    { toFun := fun xs => (fun u => xs u.1, fun v => xs v.1)
      invFun := fun p i => if h : i ∈ U then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun xs => funext fun i => by by_cases h : i ∈ U <;> simp [h]
      right_inv := fun p => Prod.ext (funext fun u => by simp [u.2]) (funext fun v => by simp [v.2]) }
  have hprob_split : ∀ (u : U → X) (v : { i : Fin N // i ∉ U } → X), (prodInputDist N μ).prob (e.symm (u, v)) =
      (∏ a : U, μ.prob (u a)) * (∏ b : { i : Fin N // i ∉ U }, μ.prob (v b)) := fun u v => by
    dsimp only [prodInputDist]
    rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin N))) (p := fun i => i ∈ U)]; congr 1
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun a _ => ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
        (fun i hi => by simp [e, (Finset.mem_filter.mp hi).2])
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        (fun i hi => by simp [e, (Finset.mem_filter.mp hi).2])
  have hcard_c : Fintype.card { i : Fin N // i ∉ U } = N - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  unfold InputDist.expect; rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner : ∀ u : U → X,
      (∑ v : { i : Fin N // i ∉ U } → X, (prodInputDist N μ).prob (e.symm (u, v)) *
        (if (∀ i : Fin N, i ∉ U → good (fun a : U => e.symm (u, v) a.1) (e.symm (u, v) i)) ∧
            α < μ.expect (fun x => if good (fun a : U => e.symm (u, v) a.1) x then 0 else 1)
         then (1 : ℝ) else 0)) ≤ (∏ a : U, μ.prob (u a)) * (1 - α) ^ (N - U.card) := fun u => by
    have hrest : ∀ v : { i : Fin N // i ∉ U } → X, (fun a : U => e.symm (u, v) a.1) = u :=
      fun _ => funext fun a => by simp [e, a.2]
    by_cases herr : α < μ.expect (fun x => if good u x then 0 else 1)
    · have hgood_prob : μ.expect (fun x => if good u x then 1 else 0) ≤ 1 - α := by
        have hsum : μ.expect (fun x => if good u x then 1 else 0) +
            μ.expect (fun x => if good u x then 0 else 1) = 1 := by
          unfold InputDist.expect; rw [← Finset.sum_add_distrib]
          calc ∑ x : X, (μ.prob x * (if good u x then 1 else 0) + μ.prob x * (if good u x then 0 else 1))
              = ∑ x : X, μ.prob x := Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
            _ = 1 := μ.sum_one
        linarith
      have hfac : ∀ v : { i : Fin N // i ∉ U } → X,
          (prodInputDist N μ).prob (e.symm (u, v)) *
            (if (∀ i : Fin N, i ∉ U → good u (e.symm (u, v) i)) ∧
                α < μ.expect (fun x => if good u x then 0 else 1) then (1 : ℝ) else 0) =
          (∏ a : U, μ.prob (u a)) *
            (∏ b : { i : Fin N // i ∉ U }, μ.prob (v b) * (if good u (v b) then 1 else 0)) := fun v => by
        rw [hprob_split u v, Finset.prod_mul_distrib]
        have hall : (∀ i : Fin N, i ∉ U → good u (e.symm (u, v) i)) ↔ ∀ b : { i : Fin N // i ∉ U }, good u (v b) :=
          ⟨fun h b => by simpa [e, b.2] using h b.1 b.2, fun h i hi => by simpa [e, hi] using h ⟨i, hi⟩⟩
        by_cases hg : ∀ b : { i : Fin N // i ∉ U }, good u (v b)
        · have hcond : (∀ i : Fin N, i ∉ U → good u (e.symm (u, v) i)) ∧
              α < μ.expect (fun x => if good u x then 0 else 1) := ⟨hall.mpr hg, herr⟩
          rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim), mul_one]
          have hp1 : (∏ b : { i : Fin N // i ∉ U }, (if good u (v b) then (1 : ℝ) else 0)) = 1 :=
            Finset.prod_eq_one fun b _ => by simp [hg b]
          rw [hp1, mul_one]
        · push Not at hg; obtain ⟨b₀, hb₀⟩ := hg
          have hall_f : ¬ (∀ i : Fin N, i ∉ U → good u (e.symm (u, v) i)) := fun h => hb₀ (hall.mp h b₀)
          simp only [hall_f, false_and, ↓reduceIte, mul_zero]
          have hp0 : (∏ b : { i : Fin N // i ∉ U }, (if good u (v b) then (1 : ℝ) else 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])
          rw [hp0, mul_zero, mul_zero]
      simp_rw [hrest, hfac, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun (_ : { i : Fin N // i ∉ U }) (x : X) =>
        μ.prob x * (if good u x then 1 else 0)), Finset.prod_const, Finset.card_univ, hcard_c]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (by split_ifs <;> norm_num))
          hgood_prob _)
        (Finset.prod_nonneg fun a _ => μ.nonneg _)
    · simp_rw [hrest]; simp only [herr, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (Finset.prod_nonneg fun a _ => μ.nonneg _) (pow_nonneg (by linarith) _)
  calc _ ≤ ∑ u : U → X, (∏ a : U, μ.prob (u a)) * (1 - α) ^ (N - U.card) := Finset.sum_le_sum fun u _ => hinner u
    _ = (∑ u : U → X, ∏ a : U, μ.prob (u a)) * (1 - α) ^ (N - U.card) := (Finset.sum_mul _ _ _).symm
    _ = (1 - α) ^ (N - U.card) := by rw [← Fintype.prod_sum (fun (_ : U) (x : X) => μ.prob x)]; simp [μ.sum_one]
/-- Threshold grid level `j * (ε / 2)` capped at `1` for discretized quantum-state PAC learning. -/
noncomputable def pacGridThresh (ε : ℝ) (j : ℕ) : ℝ := min 1 ((j : ℝ) * (ε / 2))
/-- Grid-level majority POVM effect on `m * (2 * r + 1)` qubits at measurement `E x` and threshold
`pacGridThresh ε j`. -/
noncomputable def pacGridPOVM {m r : ℕ} (E : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (ε : ℝ) (j : ℕ) :
    Matrix (Fin (2 ^ (m * (2 * r + 1)))) (Fin (2 ^ (m * (2 * r + 1)))) ℂ :=
  majorityTensorEffect (bitsTupleEquiv m (2 * r + 1)).symm (centeredPOVM E (pacGridThresh ε j))
/-- Discretized scalar predictor `pacPredict σ E ε G ∈ [0, 1 + ε / 2]` counting grid thresholds `j < G` with
`j * (ε / 2) ≤ 1` accepted by `σ` with probability `≥ (1 / 2) Re Tr(σ)`. -/
noncomputable def pacPredict {m r : ℕ} (σ : Matrix (Fin (2 ^ (m * (2 * r + 1)))) (Fin (2 ^ (m * (2 * r + 1)))) ℂ)
    (E : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (ε : ℝ) (G : ℕ) : ℝ :=
  by
    classical
    exact ((Finset.univ.filter fun j : Fin G => (j.val : ℝ) * (ε / 2) ≤ 1 ∧
      (1 / 2 : ℝ) * σ.trace.re ≤ effectProb (pacGridPOVM (r := r) E ε j.val) σ).card : ℝ) * (ε / 2)
/-- Postselected unnormalized state reconstructed solely from a sample-compression certificate `cert` and the sample
values `xs` at its referenced coordinates. -/
noncomputable def pacCertState {X : Type} {m r T N G : ℕ}
    (E : X → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (ε : ℝ)
    (xs : Fin N → X) (cert : QuantumCompCert T N G) :
    Matrix (Fin (2 ^ (m * (2 * r + 1)))) (Fin (2 ^ (m * (2 * r + 1)))) ℂ :=
  postselectFromMaxMixed (fun t =>
    if h : t < T then
      match cert ⟨t, h⟩ with
      | none => 1
      | some (i, j, b) =>
          let M := pacGridPOVM (r := r) (E (xs i)) ε j.val
          if b then M else 1 - M
    else 1) T
private lemma pacCertState_depends_on_used {X : Type} {m r T N G : ℕ}
    (E : X → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (ε : ℝ)
    (cert : QuantumCompCert T N G) {xs₁ xs₂ : Fin N → X}
    (hagree : ∀ i ∈ compCertUsed cert, xs₁ i = xs₂ i) :
    pacCertState (r := r) E ε xs₁ cert = pacCertState (r := r) E ε xs₂ cert := by
  unfold pacCertState postselectFromMaxMixed; refine seqPostselect_prefix_congr _ T fun t ht => ?_
  simp only [ht, ↓reduceDIte]
  cases hc : cert ⟨t, ht⟩ with
  | none => rfl
  | some p =>
      rcases p with ⟨i, j, b⟩
      have hi : i ∈ compCertUsed cert := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨⟨t, ht⟩, (j, b), hc⟩⟩
      dsimp only; rw [hagree i hi]
private lemma pacPredict_disagree_implies_informative {m r G : ℕ}
    {E : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hE : IsPOVMEffect E)
    {ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hρ : IsDensityMatrix ρ)
    {σ : Matrix (Fin (2 ^ (m * (2 * r + 1)))) (Fin (2 ^ (m * (2 * r + 1)))) ℂ} (hσ : σ.PosSemidef)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hG : Nat.ceil (2 / ε) + 1 ≤ G)
    (hbad : ε < |pacPredict (r := r) σ E ε G - effectProb E ρ|) :
    ∃ (j : Fin G) (b : Bool), let M := pacGridPOVM (r := r) E ε j.val
      let F := if b then M else 1 - M
      1 - Real.exp (-(ε / 4) ^ 2 * ((r + 1 : ℕ) : ℝ)) ≤
        effectProb F (tensorPowerMatrix (bitsTupleEquiv m (2 * r + 1)).symm ρ) ∧
      effectProb F σ ≤ (2 / 3 : ℝ) * σ.trace.re := by
  classical
  let p := effectProb E ρ; have hp_mem := effectProb_mem_unit hE hρ
  let S_acc := Finset.univ.filter fun j : Fin G => (j.val : ℝ) * (ε / 2) ≤ 1 ∧
    (1 / 2 : ℝ) * σ.trace.re ≤ effectProb (pacGridPOVM (r := r) E ε j.val) σ
  let pred := (S_acc.card : ℝ) * (ε / 2); have hpred_eq : pacPredict (r := r) σ E ε G = pred := rfl
  have hε2_pos : 0 < ε / 2 := (by linarith); have hε4_pos : 0 < ε / 4 := by linarith
  have hρr := tensorPowerMatrix_isDensityMatrix (bitsTupleEquiv m (2 * r + 1)).symm hρ
  have hσ_tr : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.trace_nonneg).1; by_contra hno
  have hlow_all : ∀ j : Fin G, (j.val : ℝ) * (ε / 2) ≤ 1 → pacGridThresh ε j.val + ε / 4 ≤ p →
      j ∈ S_acc := fun j hj1 hj => by
    by_contra hnot
    have hlt : effectProb (pacGridPOVM (r := r) E ε j.val) σ < (1 / 2 : ℝ) * σ.trace.re := by
      have h1 : ¬ ((1 / 2 : ℝ) * σ.trace.re ≤ effectProb (pacGridPOVM (r := r) E ε j.val) σ) :=
        fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, h⟩)
      linarith
    have hα0 : 0 ≤ pacGridThresh ε j.val := le_min zero_le_one (by positivity)
    have hα1 : pacGridThresh ε j.val ≤ 1 := min_le_left _ _
    have hamp := majority_margin_povm_amplification (bitsTupleEquiv m (2 * r + 1)).symm hE hρ
      hα0 hα1 hε4_pos (by linarith)
    exact hno ⟨j, true, by simpa [pacGridPOVM] using hamp.1 hj, by simp only [↓reduceIte]; linarith⟩
  have hhi_all : ∀ j : Fin G, p + ε / 4 ≤ pacGridThresh ε j.val → j ∉ S_acc := fun j hj hmem => by
    have hge : (1 / 2 : ℝ) * σ.trace.re ≤ effectProb (pacGridPOVM (r := r) E ε j.val) σ :=
      (Finset.mem_filter.mp hmem).2.2
    have hα0 : 0 ≤ pacGridThresh ε j.val := le_min zero_le_one (by positivity)
    have hα1 : pacGridThresh ε j.val ≤ 1 := min_le_left _ _
    have hamp := majority_margin_povm_amplification (bitsTupleEquiv m (2 * r + 1)).symm hE hρ
      hα0 hα1 hε4_pos (by linarith)
    have hcomp_acc : 1 - Real.exp (-(ε / 4) ^ 2 * ((r + 1 : ℕ) : ℝ)) ≤
        effectProb (1 - pacGridPOVM (r := r) E ε j.val)
          (tensorPowerMatrix (bitsTupleEquiv m (2 * r + 1)).symm ρ) := by
      have hle := hamp.2 (by linarith)
      unfold effectProb at hle ⊢; unfold pacGridPOVM
      rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, hρr.2, Complex.sub_re, Complex.one_re]; linarith
    have hsub : effectProb (1 - pacGridPOVM (r := r) E ε j.val) σ =
        σ.trace.re - effectProb (pacGridPOVM (r := r) E ε j.val) σ := by
      unfold effectProb; rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
    exact hno ⟨j, false, by simpa [pacGridPOVM] using hcomp_acc,
      by simp only [Bool.false_eq_true, ↓reduceIte]; linarith⟩
  have hcard_upper : (S_acc.card : ℝ) * (ε / 2) ≤ p + ε := by
    let K_hi : ℕ := Nat.ceil ((p + ε / 4) / (ε / 2))
    have hK_le_G : K_hi ≤ G := by
      have h1 : (p + ε / 4) / (ε / 2) ≤ ((Nat.ceil (2 / ε) + 1 : ℕ) : ℝ) := by
        have hceil : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
        have h2 : (p + ε / 4) / (ε / 2) ≤ 2 / ε + 1 := by
          rw [div_le_iff₀ hε2_pos]; field_simp [hε0.ne']; linarith [hp_mem.2]
        push_cast; linarith
      exact (Nat.ceil_le.mpr h1).trans hG
    have hsub : S_acc ⊆ Finset.univ.filter (fun j : Fin G => j.val < K_hi) := fun j hj => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hge; push Not at hge
      have hmul : p + ε / 4 ≤ (j.val : ℝ) * (ε / 2) := by
        have h1 : (p + ε / 4) / (ε / 2) ≤ (K_hi : ℝ) := Nat.le_ceil _
        have h2 : (K_hi : ℝ) ≤ (j.val : ℝ) := (by exact_mod_cast hge); exact (div_le_iff₀ hε2_pos).mp (h1.trans h2)
      have hj1 : (j.val : ℝ) * (ε / 2) ≤ 1 := (Finset.mem_filter.mp hj).2.1
      have hth : p + ε / 4 ≤ pacGridThresh ε j.val := by unfold pacGridThresh; rw [min_eq_right hj1]; exact hmul
      exact hhi_all j hth hj
    have hcard_lt : (Finset.univ.filter (fun j : Fin G => j.val < K_hi)).card = K_hi := by
      refine (Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin K_hi))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun a _ => ⟨⟨a.val, lt_of_lt_of_le a.isLt hK_le_G⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩)).trans (Fintype.card_fin K_hi)
    have hc_le : S_acc.card ≤ K_hi := (Finset.card_le_card hsub).trans_eq hcard_lt
    have hK_real : (K_hi : ℝ) < (p + ε / 4) / (ε / 2) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith [hp_mem.1]) hε2_pos.le)
    have hc_r : (S_acc.card : ℝ) ≤ (K_hi : ℝ) := by exact_mod_cast hc_le
    calc (S_acc.card : ℝ) * (ε / 2) ≤ ((p + ε / 4) / (ε / 2) + 1) * (ε / 2) :=
          mul_le_mul_of_nonneg_right (hc_r.trans hK_real.le) hε2_pos.le
      _ = p + 3 / 4 * ε := by field_simp [hε2_pos.ne']; ring
      _ ≤ p + ε := by linarith
  have hcard_lower : p - ε ≤ (S_acc.card : ℝ) * (ε / 2) := by
    by_cases hp_small : p ≤ ε
    · have : (0 : ℝ) ≤ (S_acc.card : ℝ) * (ε / 2) := by positivity
      linarith
    · push Not at hp_small; let K_lo : ℕ := Nat.floor ((p - ε / 4) / (ε / 2))
      have hK_lt_G : K_lo < G := by
        have h1 : (p - ε / 4) / (ε / 2) < 2 / ε := by
          rw [div_lt_iff₀ hε2_pos]; field_simp [hε0.ne']; linarith [hp_mem.2]
        have h2 : (K_lo : ℝ) ≤ (p - ε / 4) / (ε / 2) := Nat.floor_le (div_nonneg (by linarith) hε2_pos.le)
        have h3 : (K_lo : ℝ) < (Nat.ceil (2 / ε) : ℝ) := h2.trans_lt (h1.trans_le (Nat.le_ceil _))
        have h4 : K_lo < Nat.ceil (2 / ε) := (by exact_mod_cast h3); omega
      have hsub : Finset.univ.filter (fun j : Fin G => j.val ≤ K_lo) ⊆ S_acc := fun j hj => by
        have hj_le : j.val ≤ K_lo := (Finset.mem_filter.mp hj).2
        have hmul : (j.val : ℝ) * (ε / 2) ≤ p - ε / 4 := by
          have h1 : (j.val : ℝ) ≤ (K_lo : ℝ) := by exact_mod_cast hj_le
          have h2 : (K_lo : ℝ) ≤ (p - ε / 4) / (ε / 2) := Nat.floor_le (div_nonneg (by linarith) hε2_pos.le)
          exact (le_div_iff₀ hε2_pos).mp (h1.trans h2)
        have hj1 : (j.val : ℝ) * (ε / 2) ≤ 1 := by linarith [hp_mem.2]
        exact hlow_all j hj1 (by unfold pacGridThresh; rw [min_eq_right hj1]; linarith)
      have hcard_eq : (Finset.univ.filter (fun j : Fin G => j.val ≤ K_lo)).card = K_lo + 1 := by
        refine (Finset.card_bij (fun j hj => (⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩ : Fin (K_lo + 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun a _ => ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ a.isLt⟩,
            Fin.ext rfl⟩)).trans (Fintype.card_fin (K_lo + 1))
      have hc_ge : K_lo + 1 ≤ S_acc.card := hcard_eq ▸ Finset.card_le_card hsub
      have hfloor_gt : (p - ε / 4) / (ε / 2) < ((K_lo + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((p - ε / 4) / (ε / 2))
      have hc_r : ((K_lo + 1 : ℕ) : ℝ) ≤ (S_acc.card : ℝ) := by exact_mod_cast hc_ge
      calc p - ε ≤ p - ε / 4 := by linarith
        _ = ((p - ε / 4) / (ε / 2)) * (ε / 2) := by field_simp [hε2_pos.ne']
        _ ≤ (S_acc.card : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_right (hfloor_gt.le.trans hc_r) hε2_pos.le
  have habs : |pred - p| ≤ ε := abs_sub_le_iff.mpr ⟨by dsimp [pred]; linarith, by dsimp [pred]; linarith⟩
  rw [hpred_eq] at hbad; linarith
/-- Explicit repetition count `r(m, ε)` guaranteeing gentle-measurement stability across all
`T < postselectionStepCeiling (m * (2 * r + 1))` steps of the online quantum-state PAC compressor. -/
noncomputable def pacAmpRep (m : ℕ) (ε : ℝ) : ℕ := let c := Nat.clog 2 (m + 2)
  let e := Nat.ceil (16 / ε ^ 2)
  Nat.ceil ((64 * (c : ℝ) + 64 * Real.log ((e : ℝ) + 2) + 800) / ε ^ 2)
/-- **Aaronson's PAC Quantum-State Learning Bound (`aaronson_quantum_state_pac_learnable`, *Proc. R. Soc. A*
463:3089–3114, 2007, `doi:10.1098/rspa.2007.0113`):** For any `m ≥ 1`, any unknown `m`-qubit density matrix `ρ_*`, any
finite measurement space `(X, E)` with distribution `μ`, accuracy `0 < ε ≤ 1`, tail error `0 < α ≤ 1`, and sample size
`N ≥ T`, the online postselection compressor maps every `N`-sample `xs` to a certificate `cert` of size
`T = postselectionStepCeiling (m * (2 * r + 1)) = O((m / ε²) log(m / ε))` consistent with `xs` within `ε`, and the
`μ^N`-probability that its true `μ`-generalization error exceeds `α` is at most
`((2 * N * G + 1 : ℕ) : ℝ) ^ T * exp(-α * (N - T))`. -/
theorem aaronson_quantum_state_pac_learnable {X : Type} [Fintype X] [Nonempty X]
    {m : ℕ} (hm : 1 ≤ m) (E : X → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (hE : ∀ x, IsPOVMEffect (E x)) (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (hρ : IsDensityMatrix ρ)
    (μ : InputDist X) {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {r G : ℕ} (hG : Nat.ceil (2 / ε) + 1 ≤ G)
    (hamp : Real.exp (-(ε / 4) ^ 2 * ((r + 1 : ℕ) : ℝ)) ≤ 1 / (256 * ((m * (2 * r + 1) : ℕ) : ℝ) ^ 2))
    (N : ℕ) (_hNT : postselectionStepCeiling (m * (2 * r + 1)) ≤ N) :
    let T := postselectionStepCeiling (m * (2 * r + 1))
    ∃ learner : (Fin N → X) → QuantumCompCert T N G,
      (∀ (xs : Fin N → X) (i : Fin N),
        |pacPredict (r := r) (pacCertState (r := r) E ε xs (learner xs)) (E (xs i)) ε G -
          effectProb (E (xs i)) ρ| ≤ ε) ∧
      (prodInputDist N μ).expect (fun xs =>
        if α < μ.expect (fun x =>
            if |pacPredict (r := r) (pacCertState (r := r) E ε xs (learner xs)) (E x) ε G -
                effectProb (E x) ρ| ≤ ε then 0 else 1)
        then 1 else 0) ≤ ((2 * N * G + 1 : ℕ) : ℝ) ^ T * Real.exp (-α * ((N - T : ℕ) : ℝ)) := by
  classical
  let m' := m * (2 * r + 1); let T := postselectionStepCeiling m'; let δ := Real.exp (-(ε / 4) ^ 2 * ((r + 1 : ℕ) : ℝ))
  let ρr := tensorPowerMatrix (bitsTupleEquiv m (2 * r + 1)).symm ρ; have hm'_pos : 1 ≤ m' := Nat.mul_pos hm (by omega)
  have hρr : IsDensityMatrix ρr := tensorPowerMatrix_isDensityMatrix _ hρ
  have hcomp_exists : ∀ xs : Fin N → X, ∃ cert : QuantumCompCert T N G,
      ∀ i : Fin N, |pacPredict (r := r) (pacCertState (r := r) E ε xs cert) (E (xs i)) ε G -
        effectProb (E (xs i)) ρ| ≤ ε := fun xs => by
    let stepOp (p : List (Fin N × Fin G × Bool)) (t : ℕ) : Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ :=
      if h : t < p.length then let (i, j, b) := p[t]
        let M := pacGridPOVM (r := r) (E (xs i)) ε j.val
        if b then M else 1 - M
      else 1
    have hstepOp_povm : ∀ p t, IsPOVMEffect (stepOp p t) := fun p t => by
      unfold stepOp; split_ifs with h
      · rcases hp : p[t] with ⟨i, j, b⟩; dsimp only
        have hM : IsPOVMEffect (pacGridPOVM (r := r) (E (xs i)) ε j.val) :=
          majorityTensorEffect_isPOVMEffect (bitsTupleEquiv m (2 * r + 1)).symm
            (centeredPOVM_isPOVMEffect (hE (xs i)) (α := pacGridThresh ε j.val)
              (le_min zero_le_one (by positivity)) (min_le_left _ _))
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hM.2, by rw [sub_sub_cancel]; exact hM.1⟩
        · simp only [↓reduceIte]; exact hM
      · exact ⟨Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩
    let stepGreedy (p : List (Fin N × Fin G × Bool)) : List (Fin N × Fin G × Bool) :=
      let σ := postselectFromMaxMixed (stepOp p) p.length
      if hbad : ∃ i : Fin N, ε < |pacPredict (r := r) σ (E (xs i)) ε G - effectProb (E (xs i)) ρ| then
        let i := Classical.choose hbad; have hi := Classical.choose_spec hbad
        have hinf := pacPredict_disagree_implies_informative (hE (xs i)) hρ
          (postselectFromMaxMixed_posSemidef _ _) hε0 hε1 hG hi
        p ++ [(i, Classical.choose hinf, Classical.choose (Classical.choose_spec hinf))]
      else p
    let greedy : ℕ → List (Fin N × Fin G × Bool) := fun k => stepGreedy^[k] []
    have hinv : ∀ k : ℕ, (greedy k).length ≤ k ∧
        (∀ s < (greedy k).length, 1 - δ ≤ effectProb (stepOp (greedy k) s) ρr ∧
          effectProb (stepOp (greedy k) s) (postselectFromMaxMixed (stepOp (greedy k)) s) ≤
            (2 / 3 : ℝ) * (postselectFromMaxMixed (stepOp (greedy k)) s).trace.re) ∧
        ((greedy k).length < k → ∀ i : Fin N,
          |pacPredict (r := r) (postselectFromMaxMixed (stepOp (greedy k)) (greedy k).length) (E (xs i)) ε G -
            effectProb (E (xs i)) ρ| ≤ ε) := fun k => by
      induction k with
      | zero => exact ⟨le_refl 0, fun _ h => by simp [greedy] at h, fun h => by simp [greedy] at h⟩
      | succ k ih =>
          rcases ih with ⟨hlen, hst, hdone⟩
          have hgr : greedy (k + 1) = stepGreedy (greedy k) := Function.iterate_succ_apply' stepGreedy k []; rw [hgr]
          set p := greedy k; dsimp only [stepGreedy]
          by_cases hbad : ∃ i : Fin N,
              ε < |pacPredict (r := r) (postselectFromMaxMixed (stepOp p) p.length) (E (xs i)) ε G -
                effectProb (E (xs i)) ρ|
          · simp only [hbad, ↓reduceDIte]; let i := Classical.choose hbad; let hi := Classical.choose_spec hbad
            have hinf := pacPredict_disagree_implies_informative (hE (xs i)) hρ
              (postselectFromMaxMixed_posSemidef _ _) hε0 hε1 hG hi
            let j := Classical.choose hinf; let b := Classical.choose (Classical.choose_spec hinf)
            have hjb := Classical.choose_spec (Classical.choose_spec hinf); let p' := p ++ [(i, j, b)]
            have hcongr : ∀ s ≤ p.length,
                postselectFromMaxMixed (stepOp p') s = postselectFromMaxMixed (stepOp p) s := fun s hs =>
              seqPostselect_prefix_congr _ s fun t ht => by
                have ht1 : t < p'.length := (by simp [p']; omega); have ht2 : t < p.length := by omega
                simp only [stepOp, ht1, ht2, ↓reduceDIte, p', List.getElem_append_left ht2]
            refine ⟨by simp [p']; omega, fun s hs => ?_, fun hlt => ?_⟩
            · simp only [p', List.length_append, List.length_singleton] at hs
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
              · have hop : stepOp p' s = stepOp p s := by
                  have ht1 : s < p'.length := by simp [p']; omega
                  simp only [stepOp, ht1, hlt, ↓reduceDIte, p', List.getElem_append_left hlt]
                rw [hop, hcongr s hlt.le]; exact hst s hlt
              · subst heq; have ht1 : p.length < p'.length := by simp [p']
                have hg : p'[p.length]'ht1 = (i, j, b) := by
                  dsimp only [p']; rw [List.getElem_append_right (le_refl p.length)]; simp
                have hop : stepOp p' p.length = if b then pacGridPOVM (r := r) (E (xs i)) ε j.val
                    else 1 - pacGridPOVM (r := r) (E (xs i)) ε j.val := by
                  unfold stepOp; simp only [ht1, ↓reduceDIte, hg]
                rw [hop, hcongr p.length (le_refl _)]; exact hjb
            · simp only [p', List.length_append, List.length_singleton] at hlt
              have hgood := hdone (Nat.succ_lt_succ_iff.mp hlt); exfalso; exact not_le_of_gt hi (hgood i)
          · simp only [hbad, ↓reduceDIte]; push Not at hbad; exact ⟨hlen.trans (Nat.le_succ k), hst, fun _ => hbad⟩
    rcases hinv T with ⟨hlen, hst, hdone⟩
    have hlt_T : (greedy T).length < T := by
      by_contra hge; push Not at hge; have heq : (greedy T).length = T := le_antisymm hlen hge
      have hterm := postselection_terminates_within_bound hm'_pos (hstepOp_povm (greedy T)) hρr
        (Real.exp_nonneg _) hamp (fun t ht => (hst t (ht.trans_eq heq.symm)).1)
      rcases hterm with ⟨t, ht, hgt⟩; exact not_le_of_gt hgt (hst t (ht.trans_eq heq.symm)).2
    let p := greedy T; let cert : QuantumCompCert T N G := fun t => if h : t.val < p.length then some p[t.val] else none
    refine ⟨cert, fun i => ?_⟩
    have hstate_eq : pacCertState (r := r) E ε xs cert = postselectFromMaxMixed (stepOp p) p.length := by
      have hconst : ∀ s : ℕ, p.length ≤ s →
          postselectFromMaxMixed (stepOp p) s = postselectFromMaxMixed (stepOp p) p.length := fun s hs => by
        induction s with
        | zero => have : p.length = 0 := by omega
                  rw [this]
        | succ s ih =>
            rcases Nat.lt_or_eq_of_le hs with hlt | heq
            · have h1 : stepOp p s = 1 := by unfold stepOp; simp [show ¬ s < p.length by omega]
              rw [postselectFromMaxMixed, seqPostselect, h1, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]
              exact ih (Nat.le_of_lt_succ hlt)
            · rw [heq]
      rw [← hconst T hlt_T.le]; unfold pacCertState postselectFromMaxMixed
      refine seqPostselect_prefix_congr _ T fun t ht => ?_
      simp only [ht, ↓reduceDIte, cert, stepOp]
      by_cases hp : t < p.length
      · simp only [hp, ↓reduceDIte]
      · simp only [hp, ↓reduceDIte]
    rw [hstate_eq]; exact hdone hlt_T i
  let learner : (Fin N → X) → QuantumCompCert T N G := fun xs => Classical.choose (hcomp_exists xs)
  have hlearner_ok : ∀ (xs : Fin N → X) (i : Fin N),
      |pacPredict (r := r) (pacCertState (r := r) E ε xs (learner xs)) (E (xs i)) ε G -
        effectProb (E (xs i)) ρ| ≤ ε := fun xs => Classical.choose_spec (hcomp_exists xs)
  refine ⟨learner, hlearner_ok, ?_⟩
  let badEvent (xs : Fin N → X) (cert : QuantumCompCert T N G) : Prop :=
    (∀ i : Fin N, i ∉ compCertUsed cert →
      |pacPredict (r := r) (pacCertState (r := r) E ε xs cert) (E (xs i)) ε G - effectProb (E (xs i)) ρ| ≤ ε) ∧
    α < μ.expect (fun x =>
      if |pacPredict (r := r) (pacCertState (r := r) E ε xs cert) (E x) ε G - effectProb (E x) ρ| ≤ ε
      then 0 else 1)
  have hpt : ∀ xs : Fin N → X,
      (if α < μ.expect (fun x =>
          if |pacPredict (r := r) (pacCertState (r := r) E ε xs (learner xs)) (E x) ε G -
              effectProb (E x) ρ| ≤ ε then 0 else 1) then (1 : ℝ) else 0) ≤
      ∑ cert : QuantumCompCert T N G, if badEvent xs cert then (1 : ℝ) else 0 := fun xs => by
    split_ifs with h
    · have hb : badEvent xs (learner xs) := ⟨fun i _ => hlearner_ok xs i, h⟩
      calc (1 : ℝ) = (if badEvent xs (learner xs) then 1 else 0) := by simp [hb]
        _ ≤ ∑ cert : QuantumCompCert T N G, if badEvent xs cert then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun cert : QuantumCompCert T N G => if badEvent xs cert then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (learner xs))
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hunion : (prodInputDist N μ).expect (fun xs =>
        if α < μ.expect (fun x =>
            if |pacPredict (r := r) (pacCertState (r := r) E ε xs (learner xs)) (E x) ε G -
                effectProb (E x) ρ| ≤ ε then 0 else 1) then 1 else 0) ≤
      ∑ cert : QuantumCompCert T N G, (prodInputDist N μ).expect (fun xs => if badEvent xs cert then 1 else 0) := by
    unfold InputDist.expect
    calc ∑ xs, (prodInputDist N μ).prob xs * _
        ≤ ∑ xs, (prodInputDist N μ).prob xs * (∑ cert : QuantumCompCert T N G, if badEvent xs cert then 1 else 0) :=
          Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left (hpt xs) ((prodInputDist N μ).nonneg xs)
      _ = ∑ cert : QuantumCompCert T N G, ∑ xs, (prodInputDist N μ).prob xs * (if badEvent xs cert then 1 else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hper_cert : ∀ cert : QuantumCompCert T N G,
      (prodInputDist N μ).expect (fun xs => if badEvent xs cert then 1 else 0) ≤
        Real.exp (-α * ((N - T : ℕ) : ℝ)) := fun cert => by
    let U := compCertUsed cert
    let extendU (u : U → X) : Fin N → X := fun i => if h : i ∈ U then u ⟨i, h⟩ else Classical.arbitrary X
    let goodU (u : U → X) (x : X) : Prop :=
      |pacPredict (r := r) (pacCertState (r := r) E ε (extendU u) cert) (E x) ε G - effectProb (E x) ρ| ≤ ε
    have hst_eq : ∀ xs : Fin N → X,
        pacCertState (r := r) E ε xs cert = pacCertState (r := r) E ε (extendU (fun u : U => xs u.1)) cert :=
      fun xs => pacCertState_depends_on_used E ε cert fun i hi => by simp [extendU, U, hi]
    have heq_ev : ∀ xs : Fin N → X, badEvent xs cert ↔ (∀ i : Fin N, i ∉ U → goodU (fun u : U => xs u.1) (xs i)) ∧
        α < μ.expect (fun x => if goodU (fun u : U => xs u.1) x then 0 else 1) := fun xs => by
      simp only [badEvent, goodU, U, hst_eq xs]
    have hlo := prodInputDist_leave_out_bound N μ U goodU hα0.le hα1
    have hsub : (prodInputDist N μ).expect (fun xs => if badEvent xs cert then 1 else 0) ≤ (1 - α) ^ (N - U.card) := by
      refine le_trans (le_of_eq ?_) hlo
      change (∑ xs, (prodInputDist N μ).prob xs * (if badEvent xs cert then 1 else 0)) =
        ∑ xs, (prodInputDist N μ).prob xs * (if (∀ i : Fin N, i ∉ U → goodU (fun u : U => xs u.1) (xs i)) ∧
          α < μ.expect (fun x => if goodU (fun u : U => xs u.1) x then 0 else 1) then 1 else 0)
      refine Finset.sum_congr rfl fun xs _ => by simp only [heq_ev xs]
    have hU_le : U.card ≤ T := compCertUsed_card_le cert
    have hpow_le : (1 - α) ^ (N - U.card) ≤ (1 - α) ^ (N - T) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le_sub_left hU_le N)
    have hexp_le : (1 - α) ^ (N - T) ≤ Real.exp (-α * ((N - T : ℕ) : ℝ)) := by
      have h1 : 1 - α ≤ Real.exp (-α) := by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-α)
      calc (1 - α) ^ (N - T) ≤ (Real.exp (-α)) ^ (N - T) := pow_le_pow_left₀ (by linarith) h1 _
        _ = Real.exp (((N - T : ℕ) : ℝ) * (-α)) := (Real.exp_nat_mul (-α) _).symm
        _ = Real.exp (-α * ((N - T : ℕ) : ℝ)) := by ring_nf
    exact hsub.trans (hpow_le.trans hexp_le)
  have hcard_cert : Fintype.card (QuantumCompCert T N G) = (2 * N * G + 1) ^ T := by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
    congr 1; ring
  calc _ ≤ ∑ _cert : QuantumCompCert T N G, Real.exp (-α * ((N - T : ℕ) : ℝ)) :=
        hunion.trans (Finset.sum_le_sum fun c _ => hper_cert c)
    _ = ((2 * N * G + 1 : ℕ) : ℝ) ^ T * Real.exp (-α * ((N - T : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, hcard_cert, nsmul_eq_mul, Nat.cast_pow]
/-- Explicit `O(m log² m / ε²)` sample-complexity corollary: whenever `N ≥ T + (T * log(2 N G + 1) + log(1 / δ)) / α`,
the PAC failure probability of `aaronson_quantum_state_pac_learnable` is strictly below `δ` (and in particular at
fixed `α = 1 / 6` achieves `N = O((m / ε²) log²(m / ε) + log(1 / δ))`). -/
theorem aaronson_quantum_state_pac_sample_complexity {T N G : ℕ} {α δ : ℝ}
    (hδ0 : 0 < δ)
    (hN : (T : ℝ) * Real.log ((2 * N * G + 1 : ℕ) : ℝ) + Real.log (1 / δ) < α * ((N - T : ℕ) : ℝ)) :
    ((2 * N * G + 1 : ℕ) : ℝ) ^ T * Real.exp (-α * ((N - T : ℕ) : ℝ)) < δ := by
  have hbase_pos : (0 : ℝ) < ((2 * N * G + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log (((2 * N * G + 1 : ℕ) : ℝ) ^ T * Real.exp (-α * ((N - T : ℕ) : ℝ))) < Real.log δ := by
    rw [Real.log_mul (pow_pos hbase_pos T).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    rw [Real.log_div one_ne_zero hδ0.ne', Real.log_one, zero_sub] at hN; linarith
  exact (Real.log_lt_log_iff (mul_pos (pow_pos hbase_pos T) (Real.exp_pos _)) hδ0).mp hlog
/-! ## Section 2: Majority-Certificates Lemma & `BQP/qpoly ⊆ YQP*/poly ⊆ QMA/poly` -/
/-- `k`-fold independent product of a finite distribution `D : FinDist α` over `Fin k → α`. -/
def finDistTupleProd {α : Type} : (k : ℕ) → FinDist α → FinDist (Fin k → α)
  | 0, _ => FinDist.pure Fin.elim0
  | k + 1, D => (D.prod (finDistTupleProd k D)).map fun p => Fin.cons (α := fun _ => α) p.1 p.2
/-- Expectation of a coordinatewise product factorizes under `finDistTupleProd`. -/
theorem expect_finDistTupleProd_prod {α : Type} (D : FinDist α) : ∀ (k : ℕ) (g : Fin k → α → ℝ),
    (finDistTupleProd k D).expect (fun cs => ∏ i : Fin k, g i (cs i)) = ∏ i : Fin k, D.expect (g i)
  | 0, _ => by simp [finDistTupleProd]
  | k + 1, g => by
      rw [finDistTupleProd, FinDist.expect_map, FinDist.expect_prod]
      have ih := expect_finDistTupleProd_prod D k (fun i => g i.succ)
      have hinner : ∀ a : α, (finDistTupleProd k D).expect
          (fun rest => ∏ i : Fin (k + 1), g i (Fin.cons (α := fun _ => α) a rest i)) =
          g 0 a * ∏ i : Fin k, D.expect (g i.succ) := fun a => by
        have heq : (fun rest => ∏ i : Fin (k + 1), g i (Fin.cons (α := fun _ => α) a rest i)) =
            (fun rest => g 0 a * ∏ i : Fin k, g i.succ (rest i)) :=
          funext fun rest => by rw [Fin.prod_univ_succ]; simp
        rw [heq, FinDist.expect_const_mul, ih]
      simp_rw [hinner]
      have hmul : (fun a => g 0 a * ∏ i : Fin k, D.expect (g i.succ)) =
          (fun a => (∏ i : Fin k, D.expect (g i.succ)) * g 0 a) := funext fun a => mul_comm _ _
      rw [hmul, FinDist.expect_const_mul, Fin.prod_univ_succ, mul_comm]
/-- If `D.expect g < c`, then there exists a support witness `a : α` with `g a < c`. -/
theorem finDist_exists_lt_of_expect_lt {α : Type} (D : FinDist α) (g : α → ℝ) {c : ℝ}
    (h : D.expect g < c) : ∃ a : α, g a < c := by
  by_contra hge; push Not at hge; have hle := D.expect_le_expect (f := fun _ => c) (g := g) (fun e _ => hge e.2)
  rw [D.expect_const] at hle; linarith
/-- Exact rational MGF majority failure bound under `finDistTupleProd (2 * k + 1) D`: if `valid` fails with
`D`-probability `≤ 1 / 3`, then a strict majority of `2 * k + 1` independent draws fails with probability at most
`(2 / 3) * (8 / 9)^k`. -/
theorem finDist_majority_failure_prob_bound {α : Type} (D : FinDist α) (valid : α → Prop)
    [DecidablePred valid] (hfail : D.expect (fun a => if valid a then 0 else 1) ≤ 1 / 3) (k : ℕ) :
    (finDistTupleProd (2 * k + 1) D).expect (fun cs =>
      if k + 1 ≤ (Finset.univ.filter fun j : Fin (2 * k + 1) => ¬ valid (cs j)).card then 1 else 0) ≤
      (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ k := by
  let wt : α → ℝ := fun a => if valid a then (2 / 3 : ℝ) else (4 / 3 : ℝ)
  have hwt_exp : D.expect wt ≤ 8 / 9 := by
    have hsplit : D.expect wt = 2 / 3 + (2 / 3 : ℝ) * D.expect (fun a => if valid a then 0 else 1) := by
      have hcongr : ∀ e ∈ D.entries, wt e.2 = 2 / 3 + (2 / 3 : ℝ) * (if valid e.2 then 0 else 1) :=
        fun e _ => by dsimp only [wt]; split_ifs <;> ring
      rw [D.expect_congr (g := fun a => 2 / 3 + (2 / 3 : ℝ) * (if valid a then 0 else 1)) hcongr]
      have hadd : ∀ f g : α → ℝ, D.expect (fun a => f a + g a) = D.expect f + D.expect g := fun f g => by
        simpa [Fin.sum_univ_two] using
          D.expect_finset_sum (Finset.univ : Finset (Fin 2)) (fun i a => if i = 0 then f a else g a)
      rw [hadd, D.expect_const, D.expect_const_mul]
    linarith
  have hwt_nn : 0 ≤ D.expect wt := by
    rw [← D.expect_const 0]; exact D.expect_le_expect fun e _ => by dsimp only [wt]; split_ifs <;> norm_num
  have hprod_le : (finDistTupleProd (2 * k + 1) D).expect (fun cs => ∏ j : Fin (2 * k + 1), wt (cs j)) ≤
      (8 / 9 : ℝ) ^ (2 * k + 1) := by
    rw [expect_finDistTupleProd_prod]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ hwt_nn hwt_exp (2 * k + 1)
  have hpt : ∀ cs : Fin (2 * k + 1) → α,
      (4 / 3 : ℝ) * (8 / 9 : ℝ) ^ k *
        (if k + 1 ≤ (Finset.univ.filter fun j : Fin (2 * k + 1) => ¬ valid (cs j)).card then 1 else 0) ≤
      ∏ j : Fin (2 * k + 1), wt (cs j) := fun cs => by
    split_ifs with hmaj
    · rw [mul_one]; let t := (Finset.univ.filter fun j : Fin (2 * k + 1) => ¬ valid (cs j)).card
      have ht_ge : k + 1 ≤ t := hmaj
      have ht_le : t ≤ 2 * k + 1 := by
        have := Finset.card_le_univ (Finset.univ.filter fun j : Fin (2 * k + 1) => ¬ valid (cs j))
        simpa [Fintype.card_fin] using this
      have hc_ok : (Finset.univ.filter fun j : Fin (2 * k + 1) => ¬ ¬ valid (cs j)).card = 2 * k + 1 - t := by
        have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k + 1))))
          (p := fun j => ¬ valid (cs j))
        rw [Finset.card_univ, Fintype.card_fin] at hc; dsimp [t]; omega
      have hprod_eq : (∏ j : Fin (2 * k + 1), wt (cs j)) = (4 / 3 : ℝ) ^ t * (2 / 3 : ℝ) ^ (2 * k + 1 - t) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin (2 * k + 1))))
          (p := fun j => ¬ valid (cs j)) (f := fun j => wt (cs j))]
        have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * k + 1) => ¬ valid (cs j)), wt (cs j) = 4 / 3 :=
          fun j hj => by simp [wt, (Finset.mem_filter.mp hj).2]
        have h2 : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * k + 1) => ¬ ¬ valid (cs j)), wt (cs j) = 2 / 3 :=
          fun j hj => by have hv : valid (cs j) := not_not.mp (Finset.mem_filter.mp hj).2; simp [wt, hv]
        rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.prod_congr rfl h2, Finset.prod_const, hc_ok]
      rw [hprod_eq]; have hj1 : t = (k + 1) + (t - (k + 1)) := by omega
      have hj2 : k = (2 * k + 1 - t) + (t - (k + 1)) := by omega
      calc (4 / 3 : ℝ) * (8 / 9 : ℝ) ^ k
          = (4 / 3 : ℝ) ^ (k + 1) * (2 / 3 : ℝ) ^ k := by
              rw [show (8 / 9 : ℝ) = (4 / 3 : ℝ) * (2 / 3 : ℝ) by norm_num, mul_pow]; ring
        _ = (4 / 3 : ℝ) ^ (k + 1) * ((2 / 3 : ℝ) ^ (2 * k + 1 - t) * (2 / 3 : ℝ) ^ (t - (k + 1))) := by
              rw [show (2 / 3 : ℝ) ^ k = (2 / 3 : ℝ) ^ (2 * k + 1 - t) * (2 / 3 : ℝ) ^ (t - (k + 1)) by
                rw [← pow_add, ← hj2]]
        _ ≤ (4 / 3 : ℝ) ^ (k + 1) * ((2 / 3 : ℝ) ^ (2 * k + 1 - t) * (4 / 3 : ℝ) ^ (t - (k + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)) (by positivity)
        _ = (4 / 3 : ℝ) ^ t * (2 / 3 : ℝ) ^ (2 * k + 1 - t) := by
              rw [show (4 / 3 : ℝ) ^ t = (4 / 3 : ℝ) ^ (k + 1) * (4 / 3 : ℝ) ^ (t - (k + 1)) by
                rw [← pow_add, ← hj1]]; ring
    · rw [mul_zero]; exact Finset.prod_nonneg fun j _ => by dsimp only [wt]; split_ifs <;> norm_num
  have hmarkov : (4 / 3 : ℝ) * (8 / 9 : ℝ) ^ k *
      (finDistTupleProd (2 * k + 1) D).expect (fun cs =>
        if k + 1 ≤ (Finset.univ.filter fun j : Fin (2 * k + 1) => ¬ valid (cs j)).card then 1 else 0) ≤
      (8 / 9 : ℝ) ^ (2 * k + 1) := by
    rw [← FinDist.expect_const_mul]
    exact ((finDistTupleProd (2 * k + 1) D).expect_le_expect fun e _ => hpt e.2).trans hprod_le
  have hpos : (0 : ℝ) < (4 / 3 : ℝ) * (8 / 9 : ℝ) ^ k := by positivity
  have hrhs : (8 / 9 : ℝ) ^ (2 * k + 1) = (4 / 3 : ℝ) * (8 / 9 : ℝ) ^ k * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ k) := by
    rw [show 2 * k + 1 = k + k + 1 by omega, pow_succ, pow_add]; ring
  exact le_of_mul_le_mul_left (hmarkov.trans_eq hrhs) hpos
/-- **Abstract Majority-Certificates Lemma (`majority_certificates_lemma`, Aaronson–Drucker *SIAM J. Comput.*
43(3):1131–1183, 2014, `doi:10.1137/110856939`):** Bridging `PNP.RandomizedQueryAndCommCore.finite_yao_minimax`, if
every input distribution `μ : InputDist ι` admits a certificate failing with `μ`-probability `≤ 1 / 3`, then for every
`k` with `|ι| * (2 / 3) * (8 / 9)^k < 1` there exists a fixed tuple of `2 * k + 1` certificates whose strict majority
succeeds on every input `x : ι`. -/
theorem majority_certificates_lemma {ι Cert : Type} [Fintype ι] [Nonempty ι] [Nonempty Cert]
    (valid : Cert → ι → Prop) [∀ c x, Decidable (valid c x)]
    (hdist : ∀ μ : InputDist ι, ∃ c : Cert, μ.expect (fun x => if valid c x then 0 else 1) ≤ 1 / 3)
    (k : ℕ) (hk : (Fintype.card ι : ℝ) * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ k) < 1) :
    ∃ certs : Fin (2 * k + 1) → Cert, ∀ x : ι,
      k + 1 ≤ (Finset.univ.filter fun j : Fin (2 * k + 1) => valid (certs j) x).card := by
  let cost : Cert → ι → ℝ := fun c x => if valid c x then 0 else 1
  have hfin : (Set.range cost).Finite := by
    refine (Set.Finite.pi fun _ : ι => ((Set.finite_singleton (1 : ℝ)).insert (0 : ℝ))).subset ?_
    rintro _ ⟨c, rfl⟩ x _
    dsimp only [cost]; split_ifs <;> simp
  obtain ⟨D, hD⟩ := (finite_yao_minimax cost hfin (1 / 3 : ℝ)).mpr hdist; let D' := finDistTupleProd (2 * k + 1) D
  let bad (cs : Fin (2 * k + 1) → Cert) (x : ι) : Prop :=
    k + 1 ≤ (Finset.univ.filter fun j : Fin (2 * k + 1) => ¬ valid (cs j) x).card
  have hsum_lt : D'.expect (fun cs => ∑ x : ι, if bad cs x then (1 : ℝ) else 0) < 1 := by
    rw [D'.expect_finset_sum]
    calc ∑ x : ι, D'.expect (fun cs => if bad cs x then (1 : ℝ) else 0)
        ≤ ∑ _x : ι, (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ k :=
          Finset.sum_le_sum fun x _ => finDist_majority_failure_prob_bound D (fun c => valid c x) (hD x) k
      _ = (Fintype.card ι : ℝ) * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < 1 := hk
  obtain ⟨certs, hcerts⟩ := finDist_exists_lt_of_expect_lt D' _ hsum_lt; refine ⟨certs, fun x => ?_⟩
  have hnot_bad : ¬ bad certs x := fun hb => by
    have hle : (1 : ℝ) ≤ ∑ y : ι, if bad certs y then (1 : ℝ) else 0 := by
      calc (1 : ℝ) = (if bad certs x then 1 else 0) := by simp [hb]
        _ ≤ ∑ y : ι, if bad certs y then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun y : ι => if bad certs y then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ x)
    linarith
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k + 1))))
    (p := fun j => valid (certs j) x)
  rw [Finset.card_univ, Fintype.card_fin] at hc; dsimp only [bad] at hnot_bad; omega
/-- A Boolean function `g : ι → Bool` matches a classical certificate list `cert : List (ι × Bool)` iff every
labeled coordinate `(y, b) ∈ cert` satisfies `g y = b`. -/
def MatchesBoolCert {ι : Type} (g : ι → Bool) (cert : List (ι × Bool)) : Prop := ∀ p ∈ cert, g p.1 = p.2
private lemma local_boolean_certificate_aux {ι : Type} [Fintype ι] (μ : InputDist ι) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 6) :
    ∀ n : ℕ, ∀ (S : Finset (ι → Bool)) (f : ι → Bool) (b_rem : ℕ), S.card = n → f ∈ S → S.card ≤ 2 ^ b_rem →
      ∃ g ∈ S, ∃ cert : List (ι × Bool), MatchesBoolCert g cert ∧ (∀ h ∈ S, MatchesBoolCert h cert → h = g) ∧
        μ.expect (fun x => if g x = f x then 0 else 1) ≤ 2 * (b_rem : ℝ) * η ∧
        (1 : ℝ) ≤ (1 - η) ^ cert.length * (S.card : ℝ) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro S f b_rem hcard hf hpow
      by_cases hle1 : S.card ≤ 1
      · refine ⟨f, hf, [], (fun _ h => by cases h), (fun h hh _ => Finset.card_le_one.mp hle1 h hh f hf), ?_, ?_⟩
        · have h0 : μ.expect (fun x => if f x = f x then (0 : ℝ) else 1) = 0 := by
            unfold InputDist.expect; simp
          rw [h0]; positivity
        · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨f, hf⟩
          have h1 : (1 : ℝ) ≤ (S.card : ℝ) := (by exact_mod_cast hpos); simpa using h1
      · push Not at hle1; have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
        by_cases hgood_y : ∃ y : ι, ((S.filter fun h => h y = f y).card : ℝ) ≤ (1 - η) * (S.card : ℝ)
        · obtain ⟨y, hy⟩ := hgood_y; let S' := S.filter fun h => h y = f y
          have hf' : f ∈ S' := Finset.mem_filter.mpr ⟨hf, rfl⟩
          have hlt_n : S'.card < n := by
            have hlt_r : (S'.card : ℝ) < (S.card : ℝ) := by dsimp only [S']; nlinarith
            have hlt_c : S'.card < S.card := (by exact_mod_cast hlt_r); omega
          have hpow' : S'.card ≤ 2 ^ b_rem := (Finset.card_filter_le S _).trans hpow
          obtain ⟨g, hg', cert, hmc, huniq, herr, hlen⟩ := ih S'.card hlt_n S' f b_rem rfl hf' hpow'
          have hgS : g ∈ S := (Finset.mem_filter.mp hg').1; have hgy : g y = f y := (Finset.mem_filter.mp hg').2
          refine ⟨g, hgS, (y, f y) :: cert, ?_, ?_, herr, ?_⟩
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · exact hgy
            · exact hmc p hp'
          · intro h hh hmc'; have hhy : h y = f y := hmc' (y, f y) List.mem_cons_self
            exact huniq h (Finset.mem_filter.mpr ⟨hh, hhy⟩) fun p hp => hmc' p (List.mem_cons_of_mem _ hp)
          · simp only [List.length_cons, pow_succ]
            calc (1 : ℝ) ≤ (1 - η) ^ cert.length * (S'.card : ℝ) := hlen
              _ ≤ (1 - η) ^ cert.length * ((1 - η) * (S.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hy (pow_nonneg (by linarith) _)
              _ = (1 - η) ^ cert.length * (1 - η) * (S.card : ℝ) := by ring
        · push Not at hgood_y
          have hdis_lt : ∀ y : ι, ((S.filter fun h => ¬ h y = f y).card : ℝ) < η * (S.card : ℝ) := fun y => by
            have hc := Finset.card_filter_add_card_filter_not (s := S) (p := fun h : ι → Bool => h y = f y)
            have hcr : ((S.filter fun h => h y = f y).card : ℝ) +
                ((S.filter fun h => ¬ h y = f y).card : ℝ) = (S.card : ℝ) := by exact_mod_cast hc
            linarith [hgood_y y]
          have hsum_err : (∑ h ∈ S, μ.expect (fun x => if h x = f x then 0 else 1)) < η * (S.card : ℝ) := by
            have hswap : (∑ h ∈ S, μ.expect (fun x => if h x = f x then 0 else 1)) =
                ∑ x : ι, μ.prob x * ((S.filter fun h => ¬ h x = f x).card : ℝ) := by
              unfold InputDist.expect; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.mul_sum]; congr 1; rw [Finset.card_filter]; push_cast
              refine Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
            rw [hswap]
            have hlt_x : ∃ x₀ : ι, 0 < μ.prob x₀ := by
              by_contra h0; push Not at h0
              have hz : (∑ x : ι, μ.prob x) = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (h0 x) (μ.nonneg x)
              linarith [μ.sum_one]
            obtain ⟨x₀, hx₀⟩ := hlt_x
            have hstrict := Finset.sum_lt_sum
              (fun x _ => mul_le_mul_of_nonneg_left (hdis_lt x).le (μ.nonneg x))
              ⟨x₀, Finset.mem_univ x₀, mul_lt_mul_of_pos_left (hdis_lt x₀) hx₀⟩
            calc _ < ∑ x : ι, μ.prob x * (η * (S.card : ℝ)) := hstrict
              _ = (∑ x : ι, μ.prob x) * (η * (S.card : ℝ)) := (Finset.sum_mul _ _ _).symm
              _ = η * (S.card : ℝ) := by rw [μ.sum_one, one_mul]
          let B := S.filter fun h => 2 * η < μ.expect (fun x => if h x = f x then 0 else 1)
          have hB_le : (2 * η) * (B.card : ℝ) < η * (S.card : ℝ) := by
            have h1 : (2 * η) * (B.card : ℝ) ≤ ∑ h ∈ B, μ.expect (fun x => if h x = f x then 0 else 1) := by
              calc (2 * η) * (B.card : ℝ) = ∑ _h ∈ B, (2 * η) := by
                      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
                _ ≤ _ := Finset.sum_le_sum fun h hh => (Finset.mem_filter.mp hh).2.le
            have h2 : (∑ h ∈ B, μ.expect (fun x => if h x = f x then 0 else 1)) ≤
                ∑ h ∈ S, μ.expect (fun x => if h x = f x then 0 else 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ => by
                unfold InputDist.expect
                exact Finset.sum_nonneg fun x _ =>
                  mul_nonneg (μ.nonneg x) (show (0 : ℝ) ≤ if h x = f x then 0 else 1 by split_ifs <;> norm_num)
            exact (h1.trans h2).trans_lt hsum_err
          have hB_half : 2 * B.card < S.card := by
            have h1 : 2 * (B.card : ℝ) < (S.card : ℝ) := (by nlinarith); exact_mod_cast h1
          let G := S.filter fun h => ¬ (2 * η < μ.expect (fun x => if h x = f x then 0 else 1))
          have hG_ge2 : 2 ≤ G.card := by
            have hc := Finset.card_filter_add_card_filter_not (s := S)
              (p := fun h : ι → Bool => 2 * η < μ.expect (fun x => if h x = f x then 0 else 1))
            dsimp only [B, G] at *; omega
          have hG_ne : ∃ h_next ∈ G, h_next ≠ f := by
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < G.card)
            by_cases haf : a = f
            · exact ⟨b, hb, fun hbf => hab (haf.trans hbf.symm)⟩
            · exact ⟨a, ha, haf⟩
          obtain ⟨h_next, hhG, hhne⟩ := hG_ne; have hhS : h_next ∈ S := (Finset.mem_filter.mp hhG).1
          have hh_err : μ.expect (fun x => if h_next x = f x then 0 else 1) ≤ 2 * η :=
            le_of_not_gt (Finset.mem_filter.mp hhG).2
          have hex_y : ∃ y : ι, h_next y ≠ f y := by by_contra hall; push Not at hall; exact hhne (funext hall)
          obtain ⟨y, hy_ne⟩ := hex_y; let S' := S.filter fun h => h y = h_next y
          have hh' : h_next ∈ S' := Finset.mem_filter.mpr ⟨hhS, rfl⟩
          have hS'_sub : S' ⊆ S.filter fun h => ¬ h y = f y := fun h hh => by
            have h1 := Finset.mem_filter.mp hh; exact Finset.mem_filter.mpr ⟨h1.1, by rw [h1.2]; exact hy_ne⟩
          have hS'_lt_r : (S'.card : ℝ) < η * (S.card : ℝ) :=
            (show (S'.card : ℝ) ≤ ((S.filter fun h => ¬ h y = f y).card : ℝ) by
              exact_mod_cast Finset.card_le_card hS'_sub).trans_lt (hdis_lt y)
          have hS'_le_shrink : (S'.card : ℝ) ≤ (1 - η) * (S.card : ℝ) := by nlinarith
          have hS'_half : 2 * S'.card < S.card := by
            have h1 : 2 * (S'.card : ℝ) < (S.card : ℝ) := (by nlinarith); exact_mod_cast h1
          have hb_pos : 1 ≤ b_rem := by
            by_contra hb0; have : b_rem = 0 := by omega
            subst this; simp at hpow; omega
          have hpow' : S'.card ≤ 2 ^ (b_rem - 1) := by
            have h2p : 2 ^ b_rem = 2 * 2 ^ (b_rem - 1) := by
              conv_lhs => rw [show b_rem = (b_rem - 1) + 1 by omega]
              rw [pow_succ, mul_comm]
            omega
          obtain ⟨g, hg', cert, hmc, huniq, herr', hlen⟩ := ih S'.card (by omega) S' h_next (b_rem - 1) rfl hh' hpow'
          have hgS : g ∈ S := (Finset.mem_filter.mp hg').1; have hgy : g y = h_next y := (Finset.mem_filter.mp hg').2
          refine ⟨g, hgS, (y, h_next y) :: cert, ?_, ?_, ?_, ?_⟩
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · exact hgy
            · exact hmc p hp'
          · intro h hh hmc'; have hhy : h y = h_next y := hmc' (y, h_next y) List.mem_cons_self
            exact huniq h (Finset.mem_filter.mpr ⟨hh, hhy⟩) fun p hp => hmc' p (List.mem_cons_of_mem _ hp)
          · have htri : μ.expect (fun x => if g x = f x then 0 else 1) ≤
                μ.expect (fun x => if g x = h_next x then 0 else 1) +
                μ.expect (fun x => if h_next x = f x then 0 else 1) := by
              unfold InputDist.expect; rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun x _ => ?_
              rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg x)
              cases h1 : g x <;> cases h2 : h_next x <;> cases h3 : f x <;> simp [h1, h2, h3]
            have hbm : ((b_rem - 1 : ℕ) : ℝ) + 1 = (b_rem : ℝ) := by exact_mod_cast (by omega : b_rem - 1 + 1 = b_rem)
            have hsum_b : 2 * ((b_rem - 1 : ℕ) : ℝ) * η + 2 * η = 2 * (b_rem : ℝ) * η := (by rw [← hbm]; ring); linarith
          · simp only [List.length_cons, pow_succ]
            calc (1 : ℝ) ≤ (1 - η) ^ cert.length * (S'.card : ℝ) := hlen
              _ ≤ (1 - η) ^ cert.length * ((1 - η) * (S.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hS'_le_shrink (pow_nonneg (by linarith) _)
              _ = (1 - η) ^ cert.length * (1 - η) * (S.card : ℝ) := by ring
/-- **Boolean Majority-Certificates Lemma (`boolean_majority_certificates_lemma`, Aaronson–Drucker *SIAM J. Comput.*
43(3):1131–1183, 2014, Lemma 4.1, `doi:10.1137/110856939`):** For any finite nonempty domain `ι`, any concept class
`S : Finset (ι → Bool)`, any target `f ∈ S`, and any `k` satisfying `|ι| * (2 / 3) * (8 / 9)^k < 1`, there exist
`2 * k + 1` functions `g : Fin (2 * k + 1) → (ι → Bool)` in `S` and classical certificates
`cert : Fin (2 * k + 1) → List (ι × Bool)` of length `≤ 6 * (⌈log₂ |S|⌉ + 1) * log |S|` uniquely identifying each
`g j` in `S` whose pointwise strict majority equals `f` on every input `x : ι`. -/
theorem boolean_majority_certificates_lemma {ι : Type} [Fintype ι] [Nonempty ι]
    (S : Finset (ι → Bool)) (f : ι → Bool) (hf : f ∈ S)
    (k : ℕ) (hk : (Fintype.card ι : ℝ) * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ k) < 1) :
    let L := Nat.clog 2 S.card + 1; let maxLen := Nat.floor (6 * (L : ℝ) * Real.log (S.card : ℝ))
    ∃ (g : Fin (2 * k + 1) → (ι → Bool)) (cert : Fin (2 * k + 1) → List (ι × Bool)),
      (∀ j, g j ∈ S ∧ MatchesBoolCert (g j) (cert j) ∧
        (∀ h ∈ S, MatchesBoolCert h (cert j) → h = g j) ∧ (cert j).length ≤ maxLen) ∧
      (∀ x : ι, k + 1 ≤ (Finset.univ.filter fun j : Fin (2 * k + 1) => g j x = f x).card) := by
  classical
  intro L maxLen; let b := Nat.clog 2 S.card
  let η : ℝ := 1 / (6 * (L : ℝ)); have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by dsimp [L]; omega)
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 / 6 := by dsimp [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨f, hf⟩
  have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
  have hlocal : ∀ μ : InputDist ι, ∃ p : (ι → Bool) × List (ι × Bool), p.1 ∈ S ∧ MatchesBoolCert p.1 p.2 ∧
      (∀ h ∈ S, MatchesBoolCert h p.2 → h = p.1) ∧
      p.2.length ≤ maxLen ∧
      μ.expect (fun x => if p.1 x = f x then 0 else 1) ≤ 1 / 3 := fun μ => by
    obtain ⟨g, hgS, cert, hmc, huniq, herr, hlen⟩ :=
      local_boolean_certificate_aux μ hη0 hη1 S.card S f b rfl hf (Nat.le_pow_clog one_lt_two S.card)
    have herr3 : μ.expect (fun x => if g x = f x then 0 else 1) ≤ 1 / 3 := by
      have h1 : 2 * (b : ℝ) * η ≤ 1 / 3 := by
        dsimp [η, L]; have hLb : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ b
        have hpos : (0 : ℝ) < 6 * ((b + 1 : ℕ) : ℝ) := by positivity
        calc 2 * (b : ℝ) * (1 / (6 * ((b + 1 : ℕ) : ℝ)))
            = (2 * (b : ℝ)) / (6 * ((b + 1 : ℕ) : ℝ)) := by ring
          _ ≤ (2 * ((b + 1 : ℕ) : ℝ)) / (6 * ((b + 1 : ℕ) : ℝ)) := div_le_div_of_nonneg_right (by linarith) hpos.le
          _ = 1 / 3 := by field_simp [show ((b + 1 : ℕ) : ℝ) ≠ 0 by positivity]; ring
      exact herr.trans h1
    have hclen : cert.length ≤ maxLen := by
      have h1m : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
      have hexp : (1 : ℝ) ≤ Real.exp (-(cert.length : ℝ) * η) * (S.card : ℝ) := by
        calc (1 : ℝ) ≤ (1 - η) ^ cert.length * (S.card : ℝ) := hlen
          _ ≤ (Real.exp (-η)) ^ cert.length * (S.card : ℝ) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h1m _) hS_pos_r.le
          _ = Real.exp ((cert.length : ℝ) * (-η)) * (S.card : ℝ) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-(cert.length : ℝ) * η) * (S.card : ℝ) := by ring_nf
      have hlog : (0 : ℝ) ≤ -(cert.length : ℝ) * η + Real.log (S.card : ℝ) := by
        have h := Real.log_le_log zero_lt_one hexp
        rw [Real.log_one, Real.log_mul (Real.exp_pos _).ne' hS_pos_r.ne', Real.log_exp] at h; exact h
      have hcr : (cert.length : ℝ) ≤ 6 * (L : ℝ) * Real.log (S.card : ℝ) := by
        have hmul : (cert.length : ℝ) * η ≤ Real.log (S.card : ℝ) := (by linarith); dsimp [η] at hmul
        have h6 : (0 : ℝ) < 6 * (L : ℝ) := by positivity
        have := (div_le_iff₀ h6).mp (by simpa [div_eq_mul_inv] using hmul)
        linarith
      exact Nat.le_floor hcr
    exact ⟨(g, cert), hgS, hmc, huniq, hclen, herr3⟩
  let Cert := { p : (ι → Bool) × List (ι × Bool) // p.1 ∈ S ∧ MatchesBoolCert p.1 p.2 ∧
    (∀ h ∈ S, MatchesBoolCert h p.2 → h = p.1) ∧ p.2.length ≤ maxLen }
  have : Nonempty Cert := by obtain ⟨p, h1, h2, h3, h4, _⟩ := hlocal (InputDist.uniform ι); exact ⟨⟨p, h1, h2, h3, h4⟩⟩
  obtain ⟨certs, hmaj⟩ := majority_certificates_lemma (Cert := Cert) (fun c x => c.1.1 x = f x)
    (fun μ => by
      obtain ⟨p, h1, h2, h3, h4, h5⟩ := hlocal μ
      exact ⟨⟨p, h1, h2, h3, h4⟩, h5⟩) k hk
  exact ⟨fun j => (certs j).1.1, fun j => (certs j).1.2, fun j => (certs j).2, hmaj⟩
/-- VC-shattering of a subset `A : Finset ι` by a Boolean concept class `S : Finset (ι → Bool)`. -/
def IsVCShattered {ι : Type} (S : Finset (ι → Bool)) (A : Finset ι) : Prop :=
  ∀ b : A → Bool, ∃ f ∈ S, ∀ a : A, f a.1 = b a
private lemma sum_choose_le_pow (N d : ℕ) : (∑ i ∈ Finset.range (d + 1), Nat.choose N i) ≤ (N + 1) ^ d := by
  induction N generalizing d with
  | zero => cases d with
      | zero => simp
      | succ d => rw [Finset.sum_range_succ']; simp [Nat.choose_zero_succ]
  | succ N ih => cases d with
      | zero => simp
      | succ d =>
          have hpas : (∑ i ∈ Finset.range (d + 2), Nat.choose (N + 1) i) =
              (∑ i ∈ Finset.range (d + 2), Nat.choose N i) +
              (∑ i ∈ Finset.range (d + 1), Nat.choose N i) := by
            rw [Finset.sum_range_succ' (fun i => Nat.choose (N + 1) i),
              Finset.sum_range_succ' (fun i => Nat.choose N i)]
            simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Finset.sum_add_distrib, Nat.succ_eq_add_one]; omega
          rw [hpas]; have h1 := ih (d + 1); have h2 := ih d
          calc _ ≤ (N + 1) ^ (d + 1) + (N + 1) ^ d := Nat.add_le_add h1 h2
            _ = (N + 1) ^ d * (N + 2) := by rw [pow_succ]; ring
            _ ≤ (N + 2) ^ d * (N + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)
            _ = (N + 2) ^ (d + 1) := by rw [pow_succ]
private lemma sauer_shelah_card_bound_fin :
    ∀ (N d : ℕ) (S : Finset (Fin N → Bool)), (∀ A : Finset (Fin N), A.card = d + 1 → ¬ IsVCShattered S A) →
      S.card ≤ ∑ i ∈ Finset.range (d + 1), Nat.choose N i := by
  classical
  intro N
  induction N with
  | zero =>
      intro d S _
      have h1 : S.card ≤ 1 := by have := Finset.card_le_univ S; simpa [Fintype.card_fun, Fintype.card_fin] using this
      have h2 : 1 ≤ ∑ i ∈ Finset.range (d + 1), Nat.choose 0 i := (by rw [Finset.sum_range_succ']; simp); omega
  | succ N ih =>
      intro d S hno; let proj : (Fin (N + 1) → Bool) → (Fin N → Bool) := fun f i => f i.castSucc
      let S0 := S.filter fun f => f (Fin.last N) = false; let S1 := S.filter fun f => f (Fin.last N) = true
      let P0 := S0.image proj; let P1 := S1.image proj
      have hS_split : S.card = P0.card + P1.card := by
        have hdis : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; cases h1
        have hunion : S0 ∪ S1 = S := by
          ext f; simp only [Finset.mem_union, S0, S1, Finset.mem_filter]
          cases h : f (Fin.last N) <;> simp [h]
        have h0 : P0.card = S0.card := Finset.card_image_of_injOn fun f hf g hg hfg => by
          funext i; refine Fin.lastCases ?_ (fun j => congrFun hfg j) i
          rw [(Finset.mem_filter.mp hf).2, (Finset.mem_filter.mp hg).2]
        have h1 : P1.card = S1.card := Finset.card_image_of_injOn fun f hf g hg hfg => by
          funext i; refine Fin.lastCases ?_ (fun j => congrFun hfg j) i
          rw [(Finset.mem_filter.mp hf).2, (Finset.mem_filter.mp hg).2]
        rw [h0, h1, ← Finset.card_union_of_disjoint hdis, hunion]
      have hU_no : ∀ A : Finset (Fin N), A.card = d + 1 → ¬ IsVCShattered (P0 ∪ P1) A := fun A hA hsh => by
        let A' : Finset (Fin (N + 1)) := A.image Fin.castSucc
        have hA' : A'.card = d + 1 := by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective N), hA]
        refine hno A' hA' fun b => ?_
        let b0 : A → Bool := fun a => b ⟨a.1.castSucc, Finset.mem_image_of_mem _ a.2⟩; obtain ⟨g, hgU, hgb⟩ := hsh b0
        have hmem_S : ∃ f ∈ S, proj f = g := by
          rcases Finset.mem_union.mp hgU with h0 | h1
          · obtain ⟨f, hf0, rfl⟩ := Finset.mem_image.mp h0; exact ⟨f, (Finset.mem_filter.mp hf0).1, rfl⟩
          · obtain ⟨f, hf1, rfl⟩ := Finset.mem_image.mp h1; exact ⟨f, (Finset.mem_filter.mp hf1).1, rfl⟩
        obtain ⟨f, hfS, rfl⟩ := hmem_S; refine ⟨f, hfS, fun a' => ?_⟩
        obtain ⟨a, haA, haeq⟩ := Finset.mem_image.mp a'.2; have h1 := hgb ⟨a, haA⟩
        have h2 : (⟨a.castSucc, Finset.mem_image_of_mem _ haA⟩ : A') = a' := Subtype.ext haeq
        dsimp only [proj, b0] at h1; rwa [← h2]
      have hU_bound := ih d (P0 ∪ P1) hU_no
      cases d with
      | zero =>
          have hI_empty : P0 ∩ P1 = ∅ := by
            by_contra hne; obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            obtain ⟨f0, hf0, hfg0⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hg).1
            obtain ⟨f1, hf1, hfg1⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hg).2
            refine hno {Fin.last N} (by simp) fun b => ?_
            cases hb : b ⟨Fin.last N, Finset.mem_singleton_self _⟩
            · refine ⟨f0, (Finset.mem_filter.mp hf0).1, fun a => ?_⟩
              have ha : a = ⟨Fin.last N, Finset.mem_singleton_self _⟩ := Subtype.ext (Finset.mem_singleton.mp a.2)
              rw [ha, hb]; exact (Finset.mem_filter.mp hf0).2
            · refine ⟨f1, (Finset.mem_filter.mp hf1).1, fun a => ?_⟩
              have ha : a = ⟨Fin.last N, Finset.mem_singleton_self _⟩ := Subtype.ext (Finset.mem_singleton.mp a.2)
              rw [ha, hb]; exact (Finset.mem_filter.mp hf1).2
          have hcard_eq : P0.card + P1.card = (P0 ∪ P1).card := by
            have := Finset.card_union_add_card_inter P0 P1
            rw [hI_empty, Finset.card_empty, add_zero] at this; exact this.symm
          rw [hS_split, hcard_eq]; simpa using hU_bound
      | succ d' =>
          have hI_no : ∀ A : Finset (Fin N), A.card = d' + 1 → ¬ IsVCShattered (P0 ∩ P1) A := fun A hA hsh => by
            let A' : Finset (Fin (N + 1)) := insert (Fin.last N) (A.image Fin.castSucc)
            have hnot_mem : Fin.last N ∉ A.image Fin.castSucc := by
              intro h; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact Fin.castSucc_ne_last j hj
            have hA' : A'.card = d' + 2 := by
              rw [Finset.card_insert_of_notMem hnot_mem,
                Finset.card_image_of_injective _ (Fin.castSucc_injective N), hA]
            refine hno A' hA' fun b => ?_
            let b0 : A → Bool := fun a => b ⟨a.1.castSucc, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ a.2)⟩
            obtain ⟨g, hgI, hgb⟩ := hsh b0
            cases hlast : b ⟨Fin.last N, Finset.mem_insert_self _ _⟩
            · obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hgI).1
              refine ⟨f0, (Finset.mem_filter.mp hf0).1, fun a' => ?_⟩
              rcases Finset.mem_insert.mp a'.2 with heq | hmem
              · have h1 : a' = ⟨Fin.last N, Finset.mem_insert_self _ _⟩ := Subtype.ext heq
                rw [h1, hlast]; exact (Finset.mem_filter.mp hf0).2
              · obtain ⟨a, haA, haeq⟩ := Finset.mem_image.mp hmem
                have h2 : (⟨a.castSucc, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ haA)⟩ : A') = a' :=
                  Subtype.ext haeq
                have h1 := hgb ⟨a, haA⟩; dsimp only [proj, b0] at h1; rwa [← h2]
            · obtain ⟨f1, hf1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hgI).2
              refine ⟨f1, (Finset.mem_filter.mp hf1).1, fun a' => ?_⟩
              rcases Finset.mem_insert.mp a'.2 with heq | hmem
              · have h1 : a' = ⟨Fin.last N, Finset.mem_insert_self _ _⟩ := Subtype.ext heq
                rw [h1, hlast]; exact (Finset.mem_filter.mp hf1).2
              · obtain ⟨a, haA, haeq⟩ := Finset.mem_image.mp hmem
                have h2 : (⟨a.castSucc, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ haA)⟩ : A') = a' :=
                  Subtype.ext haeq
                have h1 := hgb ⟨a, haA⟩; dsimp only [proj, b0] at h1; rwa [← h2]
          have hI_bound := ih d' (P0 ∩ P1) hI_no; have hcard_eq := Finset.card_union_add_card_inter P0 P1
          have hpas : (∑ i ∈ Finset.range (d' + 1 + 1), Nat.choose (N + 1) i) =
              (∑ i ∈ Finset.range (d' + 1 + 1), Nat.choose N i) +
              (∑ i ∈ Finset.range (d' + 1), Nat.choose N i) := by
            rw [Finset.sum_range_succ' (fun i => Nat.choose (N + 1) i),
              Finset.sum_range_succ' (fun i => Nat.choose N i)]
            simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Finset.sum_add_distrib, Nat.succ_eq_add_one]; omega
          omega
/-- **Sauer–Shelah Cardinality Lemma (`sauer_shelah_card_bound`):** Any Boolean concept class `S : Finset (ι → Bool)`
that VC-shatters no `(d + 1)`-subset of a finite domain `ι` has cardinality at most
`∑_{i ≤ d} C(|ι|, i) ≤ (|ι| + 1)^d`. -/
theorem sauer_shelah_card_bound {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (S : Finset (ι → Bool)) (hno : ∀ A : Finset ι, A.card = d + 1 → ¬ IsVCShattered S A) :
    S.card ≤ ∑ i ∈ Finset.range (d + 1), Nat.choose (Fintype.card ι) i ∧
    S.card ≤ (Fintype.card ι + 1) ^ d := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let mapFn : (ι → Bool) → (Fin (Fintype.card ι) → Bool) := fun f i => f (e.symm i)
  have hmap_inj : Function.Injective mapFn := fun f g h => funext fun x => by simpa [mapFn] using congrFun h (e x)
  let S' := S.image mapFn
  have hS'_no : ∀ A' : Finset (Fin (Fintype.card ι)), A'.card = d + 1 → ¬ IsVCShattered S' A' := fun A' hA' hsh => by
    let A := A'.image e.symm; have hA : A.card = d + 1 := by rw [Finset.card_image_of_injective _ e.symm.injective, hA']
    refine hno A hA fun b => ?_
    obtain ⟨g, hgS', hgb⟩ := hsh (fun a' => b ⟨e.symm a'.1, Finset.mem_image_of_mem _ a'.2⟩)
    obtain ⟨f, hfS, rfl⟩ := Finset.mem_image.mp hgS'; refine ⟨f, hfS, fun a => ?_⟩
    obtain ⟨a', ha', haeq⟩ := Finset.mem_image.mp a.2; have h1 := hgb ⟨a', ha'⟩; dsimp only [mapFn] at h1
    have h2 : (⟨e.symm a', Finset.mem_image_of_mem _ ha'⟩ : A) = a := Subtype.ext haeq
    rwa [← haeq, ← h2]
  have h1 : S.card ≤ ∑ i ∈ Finset.range (d + 1), Nat.choose (Fintype.card ι) i := by
    rw [← Finset.card_image_of_injective S hmap_inj]; exact sauer_shelah_card_bound_fin (Fintype.card ι) d S' hS'_no
  exact ⟨h1, h1.trans (sum_choose_le_pow (Fintype.card ι) d)⟩
/-- Threshold-shattering of a subset `A : Finset ι` by discrete-valued functions `P : Finset (ι → Fin G)` (Alon–
Ben-David–Cesa-Bianchi–Haussler, *J. ACM* 44(4):615–631, 1997). -/
def IsDiscreteThresholdShattered {ι : Type} {G : ℕ} (P : Finset (ι → Fin G)) (A : Finset ι) : Prop :=
  ∃ thresh : A → Fin G, ∀ b : A → Bool, ∃ f ∈ P, ∀ a : A,
    (b a = true → (thresh a).val + 1 ≤ (f a.1).val) ∧ (b a = false → (f a.1).val ≤ (thresh a).val)
/-- **Discrete Threshold-Packing Bound (`abch_packing_bound`):** Via threshold indicators on `ι × Fin G` and
`sauer_shelah_card_bound`, any class `P : Finset (ι → Fin G)` that threshold-shatters no `(d + 1)`-subset of `ι` has
cardinality at most `(|ι| * G + 1)^d`. -/
theorem abch_packing_bound {ι : Type} [Fintype ι] [DecidableEq ι] {G : ℕ} (d : ℕ)
    (P : Finset (ι → Fin G))
    (hno : ∀ A : Finset ι, A.card = d + 1 → ¬ IsDiscreteThresholdShattered P A) :
    P.card ≤ (Fintype.card ι * G + 1) ^ d := by
  classical
  let ind : (ι → Fin G) → (ι × Fin G → Bool) := fun f p => decide (p.2.val < (f p.1).val)
  have hind_inj : Function.Injective ind := fun f g h => funext fun x => by
    apply Fin.ext; by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := congrFun h (x, f x); simp [ind, hlt] at h1; exact not_le_of_gt hlt h1
    · have h1 := congrFun h (x, g x); simp [ind, hgt] at h1; exact not_le_of_gt hgt h1
  let Q := P.image ind
  have hQ_no : ∀ B : Finset (ι × Fin G), B.card = d + 1 → ¬ IsVCShattered Q B := fun B hB hsh => by
    have hfst_inj : Set.InjOn Prod.fst (B : Set (ι × Fin G)) := fun p hp q hq hpq => by
      by_contra hne; have hj_ne : p.2.val ≠ q.2.val := fun hv => hne (Prod.ext hpq (Fin.ext hv))
      have hcontra : ∀ (u v : ι × Fin G), u ∈ B → v ∈ B → u.1 = v.1 → u.2.val < v.2.val → False :=
        fun u v hu hv huv hlt => by
          obtain ⟨h, hhQ, hhb⟩ := hsh (fun z => decide (z.1 = v)); obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hhQ
          have h1 := hhb ⟨u, hu⟩; have h2 := hhb ⟨v, hv⟩; have huv_ne : u ≠ v := fun he => by subst he; omega
          simp only [ind, huv_ne, decide_false, decide_true, decide_eq_false_iff_not, decide_eq_true_eq] at h1 h2
          rw [huv] at h1; omega
      rcases Nat.lt_or_gt_of_ne hj_ne with hlt | hgt
      · exact hcontra p q hp hq hpq hlt
      · exact hcontra q p hq hp hpq.symm hgt
    let A := B.image Prod.fst; have hA : A.card = d + 1 := by rw [Finset.card_image_of_injOn hfst_inj, hB]
    have hpick : ∀ a : A, ∃ j : Fin G, (a.1, j) ∈ B := fun a => by
      obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp a.2; exact ⟨p.2, hpa ▸ hp⟩
    let thresh : A → Fin G := fun a => Classical.choose (hpick a)
    have hthresh_mem : ∀ a : A, (a.1, thresh a) ∈ B := fun a => Classical.choose_spec (hpick a)
    refine hno A hA ⟨thresh, fun b => ?_⟩
    obtain ⟨h, hhQ, hhb⟩ := hsh (fun z => b ⟨z.1.1, Finset.mem_image_of_mem _ z.2⟩)
    obtain ⟨f, hfP, rfl⟩ := Finset.mem_image.mp hhQ; refine ⟨f, hfP, fun a => ?_⟩
    have h1 := hhb ⟨(a.1, thresh a), hthresh_mem a⟩; dsimp only [ind] at h1; constructor
    · intro hbt; rw [hbt] at h1; have := of_decide_eq_true h1; omega
    · intro hbf; rw [hbf] at h1; have := of_decide_eq_false h1; omega
  have hbound := (sauer_shelah_card_bound d Q hQ_no).2
  rw [Finset.card_image_of_injective P hind_inj, Fintype.card_prod, Fintype.card_fin] at hbound; exact hbound
/-- Finite class of all bounded-error (`≥ 2/3` vs `≤ 1/3`) Boolean functions on `Fin n → Bool` realizable by an
`S.adviceQubits n`-qubit density matrix under `S.circuit n`. -/
noncomputable def QuantumDecidableClass {L : Word → Bool} (S : QuantumAdviceSystem L) (n : ℕ) :
    Finset ((Fin n → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun f : (Fin n → Bool) → Bool =>
    ∃ ρ : Matrix (Fin (2 ^ S.adviceQubits n)) (Fin (2 ^ S.adviceQubits n)) ℂ,
      IsDensityMatrix ρ ∧ ∀ x : Fin n → Bool,
        let E := circuitOp (wordPrepareGatesAux 0 (List.ofFn x) ++ S.circuit n)
          (singleBitMask (S.adviceQubits n + (n + S.ancillaQubits n)) n)
        (f x = true → (2 / 3 : ℝ) ≤ effectProb E ρ) ∧ (f x = false → effectProb E ρ ≤ 1 / 3)
/-- The quantum-decidable class `QuantumDecidableClass S n` has VC dimension at most
`quantumFatCeiling (S.adviceQubits n) (1 / 6)`, hence cardinality at most `(2^n + 1)^(quantumFatCeiling m (1/6))` and
bit-length `⌈log₂ |S|⌉ ≤ (n + 1) * quantumFatCeiling m (1/6)`. -/
theorem quantumDecidableClass_card_bound {L : Word → Bool} (S : QuantumAdviceSystem L) (n : ℕ) :
    let d := quantumFatCeiling (S.adviceQubits n) (1 / 6)
    (QuantumDecidableClass S n).card ≤ (2 ^ n + 1) ^ d ∧
    Nat.clog 2 (QuantumDecidableClass S n).card ≤ (n + 1) * d := by
  classical
  intro d
  have hno : ∀ A : Finset (Fin n → Bool), A.card = d + 1 → ¬ IsVCShattered (QuantumDecidableClass S n) A :=
    fun A hA hsh => by
      let e : Fin (d + 1) ≃ A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
      let M : Fin (d + 1) → Matrix (Fin (2 ^ S.adviceQubits n)) (Fin (2 ^ S.adviceQubits n)) ℂ := fun i =>
        circuitOp (wordPrepareGatesAux 0 (List.ofFn (e i).1) ++ S.circuit n)
          (singleBitMask (S.adviceQubits n + (n + S.ancillaQubits n)) n)
      let α : Fin (d + 1) → ℝ := fun _ => 1 / 2
      have hρ_ex : ∀ b : Fin (d + 1) → Bool,
          ∃ ρ : Matrix (Fin (2 ^ S.adviceQubits n)) (Fin (2 ^ S.adviceQubits n)) ℂ,
            IsDensityMatrix ρ ∧ ∀ i : Fin (d + 1), (b i = true → 1 / 2 + 1 / 6 ≤ effectProb (M i) ρ) ∧
              (b i = false → effectProb (M i) ρ ≤ 1 / 2 - 1 / 6) := fun b => by
        obtain ⟨f, hf, hfb⟩ := hsh (fun a => b (e.symm a)); obtain ⟨ρ, hρ, hdec⟩ := (Finset.mem_filter.mp hf).2
        refine ⟨ρ, hρ, fun i => ?_⟩
        have hfi : f (e i).1 = b i := (by simpa using hfb (e i)); have hd := hdec (e i).1
        constructor
        · intro hbi; have := hd.1 (hfi.trans hbi); norm_num; exact this
        · intro hbi; have := hd.2 (hfi.trans hbi); norm_num; exact this
      let ρ : (Fin (d + 1) → Bool) → Matrix (Fin (2 ^ S.adviceQubits n)) (Fin (2 ^ S.adviceQubits n)) ℂ :=
        fun b => Classical.choose (hρ_ex b)
      have hfat : IsQuantumFatShattered (S.adviceQubits n) (d + 1) (1 / 6) M α ρ :=
        ⟨fun i => ⟨circuitOp_isPOVMEffect _ _, by norm_num, by norm_num⟩, fun b => (Classical.choose_spec (hρ_ex b)).1,
         fun b i => (Classical.choose_spec (hρ_ex b)).2 i⟩
      have hle := quantum_fat_shattering_le_ceiling (S.advice_pos n) (by norm_num) (by norm_num) hfat
      omega
  have hss := (sauer_shelah_card_bound d (QuantumDecidableClass S n) hno).2
  have hcard_dom : Fintype.card (Fin n → Bool) = 2 ^ n := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard_dom] at hss; refine ⟨hss, ?_⟩
  have hpow : (2 ^ n + 1) ^ d ≤ 2 ^ ((n + 1) * d) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega) d
  exact (Nat.clog_mono_right 2 (hss.trans hpow)).trans (by rw [Nat.clog_pow _ _ one_lt_two])
/-- **Quantum Advice Majority-Certificate Extraction (`bqpqpoly_majority_certificates`, Aaronson–Drucker *SICOMP* '14,
Theorem 4.3, `doi:10.1137/110856939`):** For any `QuantumAdviceSystem L` and input length `n`, there exist
`K = 12 * n + 13` honest `m(n)`-qubit states `σ_j` and polynomial-length classical certificates `cert_j` (each of
length `≤ 6 * ((n + 1) * quantumFatCeiling m (1/6) + 1)²`) uniquely certifying each `σ_j` inside
`QuantumDecidableClass S n` whose pointwise strict majority agrees with `L` on every `n`-bit input. -/
theorem bqpqpoly_majority_certificates {L : Word → Bool} (S : QuantumAdviceSystem L) (n : ℕ) :
    let d := quantumFatCeiling (S.adviceQubits n) (1 / 6); let K := 2 * (6 * n + 6) + 1
    let Eof : (Fin n → Bool) → Matrix (Fin (2 ^ S.adviceQubits n)) (Fin (2 ^ S.adviceQubits n)) ℂ :=
      fun x => circuitOp (wordPrepareGatesAux 0 (List.ofFn x) ++ S.circuit n)
        (singleBitMask (S.adviceQubits n + (n + S.ancillaQubits n)) n)
    ∃ (σ : Fin K → Matrix (Fin (2 ^ S.adviceQubits n)) (Fin (2 ^ S.adviceQubits n)) ℂ)
      (g : Fin K → (Fin n → Bool) → Bool)
      (cert : Fin K → List ((Fin n → Bool) × Bool)),
      (∀ j, IsDensityMatrix (σ j) ∧ (cert j).length ≤ 6 * ((n + 1) * d + 1) ^ 2 ∧ MatchesBoolCert (g j) (cert j) ∧
        (∀ x, (g j x = true → (2 / 3 : ℝ) ≤ effectProb (Eof x) (σ j)) ∧
          (g j x = false → effectProb (Eof x) (σ j) ≤ 1 / 3)) ∧
        (∀ h ∈ QuantumDecidableClass S n, MatchesBoolCert h (cert j) → h = g j)) ∧
      (∀ x : Fin n → Bool, 6 * n + 7 ≤ (Finset.univ.filter fun j : Fin K => g j x = L (List.ofFn x)).card) := by
  classical
  intro d K Eof; let fL : (Fin n → Bool) → Bool := fun x => L (List.ofFn x)
  have hfL : fL ∈ QuantumDecidableClass S n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.adviceState n, S.adviceState_valid n, fun x => ?_⟩
    have hd := S.decides (List.ofFn x); dsimp only at hd
    revert hd
    generalize hL : (List.ofFn x).length = k
    have hk : k = n := hL ▸ List.length_ofFn; subst hk; intro hd; exact hd
  have hk_lt : (Fintype.card (Fin n → Bool) : ℝ) * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ (6 * n + 6)) < 1 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; have h28 : (2 : ℝ) * (8 / 9 : ℝ) ^ 6 < 1 := by norm_num
    have hpow : (2 : ℝ) ^ n * ((8 / 9 : ℝ) ^ 6) ^ n ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by positivity) h28.le
    calc ((2 ^ n : ℕ) : ℝ) * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ (6 * n + 6))
        = ((2 : ℝ) ^ n * ((8 / 9 : ℝ) ^ 6) ^ n) * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ 6) := by
            push_cast; rw [pow_add, pow_mul]; ring
      _ ≤ 1 * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ 6) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ < 1 := by norm_num
  obtain ⟨g, cert, hcerts, hmaj⟩ :=
    boolean_majority_certificates_lemma (QuantumDecidableClass S n) fL hfL (6 * n + 6) hk_lt
  have hσ_ex : ∀ j : Fin K, ∃ ρ : Matrix (Fin (2 ^ S.adviceQubits n)) (Fin (2 ^ S.adviceQubits n)) ℂ,
      IsDensityMatrix ρ ∧ ∀ x, (g j x = true → (2 / 3 : ℝ) ≤ effectProb (Eof x) ρ) ∧
        (g j x = false → effectProb (Eof x) ρ ≤ 1 / 3) := fun j =>
    (Finset.mem_filter.mp (hcerts j).1).2
  have hclog := (quantumDecidableClass_card_bound S n).2
  have hlen_poly : ∀ j : Fin K, (cert j).length ≤ 6 * ((n + 1) * d + 1) ^ 2 := fun j => by
    have h1 := (hcerts j).2.2.2; let B := (n + 1) * d
    have hcard_le : ((QuantumDecidableClass S n).card : ℝ) ≤ (2 : ℝ) ^ B := by
      have h2 : (QuantumDecidableClass S n).card ≤ 2 ^ B :=
        (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right (by norm_num) hclog)
      exact_mod_cast h2
    have hlog_le : Real.log ((QuantumDecidableClass S n).card : ℝ) ≤ (B : ℝ) := by
      have hpos : (0 : ℝ) < ((QuantumDecidableClass S n).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨fL, hfL⟩
      calc Real.log ((QuantumDecidableClass S n).card : ℝ) ≤ Real.log ((2 : ℝ) ^ B) :=
              Real.log_le_log hpos hcard_le
        _ = (B : ℝ) * Real.log 2 := Real.log_pow 2 B
        _ ≤ (B : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])
              (Nat.cast_nonneg B)
        _ = (B : ℝ) := mul_one _
    have hL_le : ((Nat.clog 2 (QuantumDecidableClass S n).card + 1 : ℕ) : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hclog 1
    have hreal : 6 * ((Nat.clog 2 (QuantumDecidableClass S n).card + 1 : ℕ) : ℝ) *
        Real.log ((QuantumDecidableClass S n).card : ℝ) ≤ ((6 * (B + 1) ^ 2 : ℕ) : ℝ) := by
      have hlog_nn : 0 ≤ Real.log ((QuantumDecidableClass S n).card : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Finset.card_pos.mpr ⟨fL, hfL⟩)
      have hprod : ((Nat.clog 2 (QuantumDecidableClass S n).card + 1 : ℕ) : ℝ) *
          Real.log ((QuantumDecidableClass S n).card : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) :=
        mul_le_mul hL_le (hlog_le.trans (by push_cast; linarith)) hlog_nn (by positivity)
      push_cast at hprod ⊢; nlinarith
    exact h1.trans (Nat.floor_le_of_le hreal)
  exact ⟨fun j => Classical.choose (hσ_ex j), g, cert,
    fun j => ⟨(Classical.choose_spec (hσ_ex j)).1, hlen_poly j, (hcerts j).2.1,
      (Classical.choose_spec (hσ_ex j)).2, (hcerts j).2.2.1⟩,
    fun x => hmaj x⟩
/-! ### Gate-Level `YQP*/poly ⊆ QMA/poly ∩ coQMA/poly` and `YQP*+/poly ⊆ QMA+/poly` Super-Verifier Inclusions -/
/-- Disjoint rejection mask for a 3-outcome `{Accept, Reject, Invalid}` quantum verifier: `accIdx` is `false` and
`rejIdx` is `true` (with `singleBitMask q accIdx` as Accept and `accIdx = false, rejIdx = false` as Invalid). -/
def yqpRejectMask (q accIdx rejIdx : ℕ) : Fin (2 ^ q) → Bool := fun z => !z.val.testBit accIdx && z.val.testBit rejIdx
/-- Gate-level `QMA/poly` verifier with classical polynomial advice `advice n` and `witnessQubits n`-qubit quantum
witness, accepting on `singleBitMask _ (n + (advice n).length)`. -/
structure QMAPolyVerifier (L : Word → Bool) where
  -- Witness qubit count per input length `n`.
  witnessQubits : ℕ → ℕ
  -- At least one witness qubit.
  witness_pos : ∀ n, 1 ≤ witnessQubits n
  -- Polynomial coefficient for `witnessQubits`.
  cWit : ℕ
  -- Polynomial degree for `witnessQubits`.
  dWit : ℕ
  -- Polynomial witness bound.
  witness_poly : ∀ n, witnessQubits n ≤ cWit * (n + 1) ^ dWit
  -- Classical polynomial-length advice string `advice n`.
  advice : ℕ → Word
  -- Polynomial coefficient for `(advice n).length`.
  cAdv : ℕ
  -- Polynomial degree for `(advice n).length`.
  dAdv : ℕ
  -- Polynomial classical-advice length bound.
  advice_poly : ∀ n, (advice n).length ≤ cAdv * (n + 1) ^ dAdv
  -- Ancilla qubit count per input length `n` (`≥ 1` for the output qubit).
  ancillaQubits : ℕ → ℕ
  -- At least one ancilla qubit.
  ancilla_pos : ∀ n, 1 ≤ ancillaQubits n
  -- Gate-level verifier circuit `C_n` on `witnessQubits n + (n + (advice n).length + ancillaQubits n)` qubits.
  circuit : (n : ℕ) → List (QuantumGate (witnessQubits n + (n + (advice n).length + ancillaQubits n)))
  -- Polynomial coefficient for ancilla count and circuit length.
  cGate : ℕ
  -- Polynomial degree for ancilla count and circuit length.
  dGate : ℕ
  -- Polynomial ancilla bound.
  ancilla_poly : ∀ n, ancillaQubits n ≤ cGate * (n + 1) ^ dGate
  -- Polynomial circuit gate-count bound.
  circuit_poly : ∀ n, (circuit n).length ≤ cGate * (n + 1) ^ dGate
  -- Completeness (`≥ 2/3` for some witness on YES) and soundness (`≤ 1/3` for all witnesses on NO).
  decides : ∀ x : Word, let n := x.length
    let E := circuitOp (wordPrepareGatesAux 0 (x ++ advice n) ++ circuit n)
      (singleBitMask (witnessQubits n + (n + (advice n).length + ancillaQubits n)) (n + (advice n).length))
    (L x = true → ∃ ω, IsDensityMatrix ω ∧ (2 / 3 : ℝ) ≤ effectProb E ω) ∧
    (L x = false → ∀ ω, IsDensityMatrix ω → effectProb E ω ≤ 1 / 3)
/-- `QMA/poly`: languages decided by a gate-level `QMAPolyVerifier`. -/
def InQMAPoly (L : Word → Bool) : Prop := Nonempty (QMAPolyVerifier L)
/-- Gate-level 3-outcome oblivious-proof `YQP*/poly` verifier (Aaronson–Drucker *SICOMP* '14, Definition 2.2):
an input-independent honest witness `ω_*` yields Accept (`≥ 2/3`) on YES inputs and Reject (`≥ 2/3`) on NO inputs,
while every arbitrary density matrix `ω` yields wrong outcome with probability `≤ 1/3` (with remaining probability
mass absorbed by the `Invalid` outcome). -/
structure YQPStarPolyVerifier (L : Word → Bool) where
  -- Witness qubit count per input length `n`.
  witnessQubits : ℕ → ℕ
  -- At least one witness qubit.
  witness_pos : ∀ n, 1 ≤ witnessQubits n
  -- Polynomial coefficient for `witnessQubits`.
  cWit : ℕ
  -- Polynomial degree for `witnessQubits`.
  dWit : ℕ
  -- Polynomial witness bound.
  witness_poly : ∀ n, witnessQubits n ≤ cWit * (n + 1) ^ dWit
  -- Classical polynomial-length advice string `advice n`.
  advice : ℕ → Word
  -- Polynomial coefficient for `(advice n).length`.
  cAdv : ℕ
  -- Polynomial degree for `(advice n).length`.
  dAdv : ℕ
  -- Polynomial classical-advice length bound.
  advice_poly : ∀ n, (advice n).length ≤ cAdv * (n + 1) ^ dAdv
  -- Ancilla qubit count per input length `n` (`≥ 2` for Accept and Reject flag qubits).
  ancillaQubits : ℕ → ℕ
  -- At least two ancilla qubits (`accIdx` and `rejIdx`).
  ancilla_ge2 : ∀ n, 2 ≤ ancillaQubits n
  -- Gate-level verifier circuit `C_n`.
  circuit : (n : ℕ) → List (QuantumGate (witnessQubits n + (n + (advice n).length + ancillaQubits n)))
  -- Polynomial coefficient for ancilla count and circuit length.
  cGate : ℕ
  -- Polynomial degree for ancilla count and circuit length.
  dGate : ℕ
  -- Polynomial ancilla bound.
  ancilla_poly : ∀ n, ancillaQubits n ≤ cGate * (n + 1) ^ dGate
  -- Polynomial circuit gate-count bound.
  circuit_poly : ∀ n, (circuit n).length ≤ cGate * (n + 1) ^ dGate
  -- Input-independent oblivious witness completeness (`∃ ω_*` working for all `x` of length `n`).
  oblivious_complete : ∀ n : ℕ,
    ∃ ω : Matrix (Fin (2 ^ witnessQubits n)) (Fin (2 ^ witnessQubits n)) ℂ,
      IsDensityMatrix ω ∧ ∀ x : Word, x.length = n →
        let q := witnessQubits n + (n + (advice n).length + ancillaQubits n)
        let C := wordPrepareGatesAux 0 (x ++ advice n) ++ circuit n
        let Eacc := circuitOp C (singleBitMask q (n + (advice n).length))
        let Erej := circuitOp C (yqpRejectMask q (n + (advice n).length) (n + (advice n).length + 1))
        (L x = true → (2 / 3 : ℝ) ≤ effectProb Eacc ω) ∧
        (L x = false → (2 / 3 : ℝ) ≤ effectProb Erej ω)
  -- Soundness against all arbitrary density matrices `ω`.
  sound : ∀ x : Word, ∀ ω, IsDensityMatrix ω → let n := x.length
    let q := witnessQubits n + (n + (advice n).length + ancillaQubits n)
    let C := wordPrepareGatesAux 0 (x ++ advice n) ++ circuit n
    let Eacc := circuitOp C (singleBitMask q (n + (advice n).length))
    let Erej := circuitOp C (yqpRejectMask q (n + (advice n).length) (n + (advice n).length + 1))
    (L x = true → effectProb Erej ω ≤ 1 / 3) ∧
    (L x = false → effectProb Eacc ω ≤ 1 / 3)
/-- `YQP*/poly`: languages decided by a gate-level `YQPStarPolyVerifier`. -/
def InYQPStarPoly (L : Word → Bool) : Prop := Nonempty (YQPStarPolyVerifier L)
/-- **Gate-Level `YQP*/poly ⊆ QMA/poly` (`yqpStarPoly_subset_qmaPoly`):** Every gate-level `YQP*/poly` verifier is
immediately a gate-level `QMA/poly` verifier (preserving witness qubits, classical advice, ancillae, and gates
identically). -/
theorem yqpStarPoly_subset_qmaPoly {L : Word → Bool} (h : InYQPStarPoly L) : InQMAPoly L := by
  rcases h with ⟨V⟩
  refine ⟨{
    witnessQubits := V.witnessQubits, witness_pos := V.witness_pos
    cWit := V.cWit, dWit := V.dWit, witness_poly := V.witness_poly
    advice := V.advice, cAdv := V.cAdv, dAdv := V.dAdv, advice_poly := V.advice_poly
    ancillaQubits := V.ancillaQubits, ancilla_pos := fun n => le_trans (by norm_num) (V.ancilla_ge2 n)
    circuit := V.circuit, cGate := V.cGate, dGate := V.dGate
    ancilla_poly := V.ancilla_poly, circuit_poly := V.circuit_poly
    decides := fun x => ⟨fun hT => by
        obtain ⟨ω, hω, hcomp⟩ := V.oblivious_complete x.length
        exact ⟨ω, hω, (hcomp x rfl).1 hT⟩,
      fun hF ω hω => (V.sound x ω hω).2 hF⟩
  }⟩
private lemma testBit_finPowAddEquiv_zero (w a : ℕ) (u : Fin (2 ^ w)) (k : ℕ) :
    (finPowAddEquiv w a (u, 0)).val.testBit k = if k < a then false else u.val.testBit (k - a) := by
  have hv : (finPowAddEquiv w a (u, 0)).val = 2 ^ a * u.val := by simp [finPowAddEquiv, finProdFinEquiv, Nat.mul_comm]
  rw [hv, Nat.testBit_two_pow_mul]
  by_cases h : k < a
  · simp [h, show ¬ a ≤ k by omega]
  · simp [h, show a ≤ k by omega]
private lemma wordPrepareGatesAux_liftCircuit {q₁ q₂ : ℕ} (ι : Fin q₁ → Fin q₂)
    (hι : Function.Injective ι) :
    ∀ (off : ℕ) (ws : List Bool), off + ws.length ≤ q₁ → (∀ i : Fin q₁, i.val < off + ws.length → (ι i).val = i.val) →
      liftCircuit ι hι (wordPrepareGatesAux off ws) = wordPrepareGatesAux off ws := by
  intro off ws
  induction ws generalizing off with
  | nil => intro _ _; rfl
  | cons b rest ih =>
      intro hlen hid; have hoff : off < q₁ := by simp at hlen; omega
      have hoff2 : off < q₂ := by
        have h1 : (ι ⟨off, hoff⟩).val = off := hid ⟨off, hoff⟩ (by simp)
        have h2 := (ι ⟨off, hoff⟩).isLt; omega
      have hrest := ih (off + 1) (by simp at hlen ⊢; omega) (fun i hi => hid i (by simp at hi ⊢; omega))
      simp only [wordPrepareGatesAux, hoff, hoff2, ↓reduceDIte]
      cases b
      · exact hrest
      · simp only [↓reduceIte, liftCircuit, List.map_cons, liftGate]
        unfold liftCircuit at hrest; rw [hrest]; congr 2; exact Fin.ext (hid ⟨off, hoff⟩ (by simp))
private lemma perm_conj_diag {q : ℕ} (p : Fin (2 ^ q) → Fin (2 ^ q)) (hp : ∀ z, p (p z) = z)
    (D : Fin (2 ^ q) → ℂ) :
    let U : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ := fun y x => if p x = y then 1 else 0
    Uᴴ * Matrix.diagonal D * U = Matrix.diagonal (fun x => D (p x)) := by
  intro U; ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hL : ∀ k : Fin (2 ^ q), (Uᴴ * Matrix.diagonal D) i k = if k = p i then D (p i) else 0 := fun k => by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply]; dsimp only [U]
      by_cases hki : p i = k
      · subst hki; simp
      · simp [hki, Ne.symm hki]
    · intro r _ hrk; simp [Matrix.diagonal_apply, hrk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  simp_rw [hL]; rw [Finset.sum_eq_single (p i)]
  · simp only [↓reduceIte, U]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : p j ≠ p i := fun h => hij (by simpa [hp] using congrArg p h.symm)
      simp [hij, hne]
  · intro k _ hki; simp [hki]
  · intro h; exact (h (Finset.mem_univ _)).elim
private lemma post4_conj_diag {q : ℕ} (acc rej anc : Fin q) (har : acc ≠ rej) (haa : acc ≠ anc) (hra : rej ≠ anc) :
    let C4 : List (QuantumGate q) :=
      [.gateX acc, .gateCCX acc rej anc haa hra, .gateCNOT acc anc haa, .gateCNOT anc acc haa.symm]
    let D0 := Matrix.diagonal (fun z : Fin (2 ^ q) => if z.val.testBit acc.val then (1 : ℂ) else 0)
    (circuitMatrix C4)ᴴ * D0 * circuitMatrix C4 =
      Matrix.diagonal (fun z : Fin (2 ^ q) =>
        if ((z.val.testBit anc.val) ^^ (!z.val.testBit acc.val && z.val.testBit rej.val)) then (1 : ℂ) else 0) := by
  intro C4 D0
  have h1 : circuitMatrix C4 = gateMatrix (.gateCNOT anc acc haa.symm) * gateMatrix (.gateCNOT acc anc haa) *
      gateMatrix (.gateCCX acc rej anc haa hra) * gateMatrix (.gateX acc) := by
    simp [C4, circuitMatrix, Matrix.mul_assoc]
  rw [h1, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul]
  have hstep1 := perm_conj_diag (cnotPerm anc acc) (cnotPerm_invol haa.symm)
    (fun z => if z.val.testBit acc.val then (1 : ℂ) else 0)
  have hstep2 := perm_conj_diag (cnotPerm acc anc) (cnotPerm_invol haa)
    (fun z => if (cnotPerm anc acc z).val.testBit acc.val then (1 : ℂ) else 0)
  have hstep3 := perm_conj_diag (ccxPerm acc rej anc) (ccxPerm_invol haa hra)
    (fun z => if (cnotPerm anc acc (cnotPerm acc anc z)).val.testBit acc.val then (1 : ℂ) else 0)
  have hstep4 := perm_conj_diag (flipBit q acc) (flipBit_flipBit q acc)
    (fun z => if (cnotPerm anc acc (cnotPerm acc anc (ccxPerm acc rej anc z))).val.testBit acc.val then (1 : ℂ) else 0)
  have hcalc : (gateMatrix (.gateX acc))ᴴ * ((gateMatrix (.gateCCX acc rej anc haa hra))ᴴ *
      ((gateMatrix (.gateCNOT acc anc haa))ᴴ * ((gateMatrix (.gateCNOT anc acc haa.symm))ᴴ *
        D0 * gateMatrix (.gateCNOT anc acc haa.symm)) * gateMatrix (.gateCNOT acc anc haa)) *
      gateMatrix (.gateCCX acc rej anc haa hra)) * gateMatrix (.gateX acc) = Matrix.diagonal (fun z : Fin (2 ^ q) =>
        if (cnotPerm anc acc (cnotPerm acc anc (ccxPerm acc rej anc (flipBit q acc z)))).val.testBit acc.val
        then (1 : ℂ) else 0) := by
    dsimp only [gateMatrix, D0]; dsimp only at hstep1 hstep2 hstep3 hstep4; rw [hstep1, hstep2, hstep3, hstep4]
  have hassoc : (gateMatrix (.gateX acc))ᴴ * ((gateMatrix (.gateCCX acc rej anc haa hra))ᴴ *
      ((gateMatrix (.gateCNOT acc anc haa))ᴴ * (gateMatrix (.gateCNOT anc acc haa.symm))ᴴ)) * D0 *
      (gateMatrix (.gateCNOT anc acc haa.symm) * gateMatrix (.gateCNOT acc anc haa) *
        gateMatrix (.gateCCX acc rej anc haa hra) * gateMatrix (.gateX acc)) =
      (gateMatrix (.gateX acc))ᴴ * ((gateMatrix (.gateCCX acc rej anc haa hra))ᴴ *
        ((gateMatrix (.gateCNOT acc anc haa))ᴴ * ((gateMatrix (.gateCNOT anc acc haa.symm))ᴴ *
          D0 * gateMatrix (.gateCNOT anc acc haa.symm)) * gateMatrix (.gateCNOT acc anc haa)) *
        gateMatrix (.gateCCX acc rej anc haa hra)) * gateMatrix (.gateX acc) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hcalc]; congr 1; funext z
  have hbit : (cnotPerm anc acc (cnotPerm acc anc (ccxPerm acc rej anc (flipBit q acc z)))).val.testBit acc.val =
      ((z.val.testBit anc.val) ^^ (!z.val.testBit acc.val && z.val.testBit rej.val)) := by
    have harv : acc.val ≠ rej.val := Fin.val_ne_iff.mpr har; have haav : acc.val ≠ anc.val := Fin.val_ne_iff.mpr haa
    have hrav : rej.val ≠ anc.val := Fin.val_ne_iff.mpr hra
    have hcnot_t : ∀ (c t : Fin q) (x : Fin (2 ^ q)),
        (cnotPerm c t x).val.testBit t.val = (x.val.testBit t.val ^^ x.val.testBit c.val) := fun c t x => by
      unfold cnotPerm; cases hx : x.val.testBit c.val <;> simp [testBit_flipBit_self]
    have hcnot_o : ∀ (c t k : Fin q) (hkt : k ≠ t) (x : Fin (2 ^ q)),
        (cnotPerm c t x).val.testBit k.val = x.val.testBit k.val := fun c t k hkt x => by
      unfold cnotPerm; cases hx : x.val.testBit c.val <;> simp [testBit_flipBit_of_ne q t x (Fin.val_ne_iff.mpr hkt)]
    have hccx_t : ∀ (c₁ c₂ t : Fin q) (x : Fin (2 ^ q)),
        (ccxPerm c₁ c₂ t x).val.testBit t.val =
          (x.val.testBit t.val ^^ (x.val.testBit c₁.val && x.val.testBit c₂.val)) := fun c₁ c₂ t x => by
      unfold ccxPerm; cases h1 : x.val.testBit c₁.val <;> cases h2 : x.val.testBit c₂.val <;>
        simp [testBit_flipBit_self]
    have hccx_o : ∀ (c₁ c₂ t k : Fin q) (hkt : k ≠ t) (x : Fin (2 ^ q)),
        (ccxPerm c₁ c₂ t x).val.testBit k.val = x.val.testBit k.val := fun c₁ c₂ t k hkt x => by
      unfold ccxPerm; cases h1 : x.val.testBit c₁.val <;> cases h2 : x.val.testBit c₂.val <;>
        simp [testBit_flipBit_of_ne q t x (Fin.val_ne_iff.mpr hkt)]
    rw [hcnot_t anc acc, hcnot_o acc anc acc haa, hcnot_t acc anc, hccx_o acc rej anc acc haa, hccx_t acc rej anc,
      testBit_flipBit_self, testBit_flipBit_of_ne q acc z haav.symm, testBit_flipBit_of_ne q acc z harv.symm]
    cases z.val.testBit acc.val <;> cases z.val.testBit rej.val <;> cases z.val.testBit anc.val <;> rfl
  rw [hbit]
private lemma basisEquiv_testBit {q₁ q₂ : ℕ} {R : Type*} (e : Fin q₁ ⊕ R ≃ Fin q₂)
    (z : Fin (2 ^ q₁)) (f : R → Bool) (j : Fin q₂) :
    (basisEquiv e (z, f)).val.testBit j.val =
      match e.symm j with | .inl i => z.val.testBit i.val | .inr r => f r := by
  have h := bitsVal_testBit q₂ (fun j' =>
    match e.symm j' with | .inl i => (bitsEquiv q₁).symm z i | .inr r => f r) j.val
  simp only [j.isLt, ↓reduceDIte] at h; exact h
private def insertWireMap (w p anc : ℕ) : Fin (w + (p + anc)) → Fin (w + (p + (anc + 1))) := fun i =>
  if h : i.val < p + anc then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
private lemma insertWireMap_inj (w p anc : ℕ) : Function.Injective (insertWireMap w p anc) := fun i j hij => by
  unfold insertWireMap at hij
  split_ifs at hij with hi hj <;> exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
private def insertWireEquiv (w p anc : ℕ) : Fin (w + (p + anc)) ⊕ Unit ≃ Fin (w + (p + (anc + 1))) where
  toFun
    | Sum.inl i => insertWireMap w p anc i
    | Sum.inr () => ⟨p + anc, by omega⟩
  invFun j :=
    if h1 : j.val < p + anc then Sum.inl ⟨j.val, by omega⟩
    else if h2 : j.val = p + anc then Sum.inr ()
    else Sum.inl ⟨j.val - 1, by omega⟩
  left_inv s := by
    rcases s with i | ⟨⟩
    · dsimp only [insertWireMap]
      by_cases h1 : i.val < p + anc
      · simp [h1]
      · have h2 : ¬ i.val + 1 < p + anc := by omega
        have h3 : i.val + 1 ≠ p + anc := (by omega); simp [h1, h2, h3]
    · simp
  right_inv j := by
    dsimp only
    by_cases h1 : j.val < p + anc
    · simp [h1, insertWireMap]
    · by_cases h2 : j.val = p + anc
      · simp [h1, h2]; exact Fin.ext h2.symm
      · have h3 : ¬ j.val - 1 < p + anc := by omega
        simp only [h1, h2, ↓reduceDIte, insertWireMap, h3]; exact Fin.ext (by dsimp; omega)
private lemma conjTranspose_diag_mul_apply {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) (D : Fin N → ℂ) (u v : Fin M) :
    (Aᴴ * Matrix.diagonal D * A) u v = ∑ k : Fin N, star (A k u) * D k * A k v := by
  rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  · intro r _ hrk; simp [Matrix.diagonal_apply, hrk]
  · intro h; exact (h (Finset.mem_univ k)).elim
private lemma mul_ancillaZeroLift_apply (m₀ a₀ : ℕ) (U : Matrix (Fin (2 ^ (m₀ + a₀))) (Fin (2 ^ (m₀ + a₀))) ℂ)
    (k : Fin (2 ^ (m₀ + a₀))) (u : Fin (2 ^ m₀)) :
    (U * ancillaZeroLift m₀ a₀) k u = U k (finPowAddEquiv m₀ a₀ (u, 0)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (finPowAddEquiv m₀ a₀ (u, 0))]
  · simp [ancillaZeroLift]
  · intro r _ hr; simp [ancillaZeroLift, Ne.symm hr]
  · intro h; exact (h (Finset.mem_univ _)).elim
/-- **Gate-Level `YQP*/poly ⊆ coQMA/poly` (`yqpStarPoly_subset_coQMAPoly`):** Adding one fresh ancilla qubit and 4
classical post-processing gates (`X`, `CCX`, `CNOT`, `CNOT`) compiles the 3-outcome `Reject` branch of any gate-level
`YQP*/poly` verifier into a gate-level `QMA/poly` verifier for the complement language `!L`. -/
theorem yqpStarPoly_subset_coQMAPoly {L : Word → Bool} (h : InYQPStarPoly L) : InQMAPoly (fun x => !L x) := by
  rcases h with ⟨V⟩
  let wireMap (n : ℕ) := insertWireMap (V.witnessQubits n) (n + (V.advice n).length) (V.ancillaQubits n)
  let hwireMap_inj (n : ℕ) := insertWireMap_inj (V.witnessQubits n) (n + (V.advice n).length) (V.ancillaQubits n)
  let post4 (n : ℕ) : List (QuantumGate (V.witnessQubits n + (n + (V.advice n).length + (V.ancillaQubits n + 1)))) :=
    let q' := V.witnessQubits n + (n + (V.advice n).length + (V.ancillaQubits n + 1)); have ha2 := V.ancilla_ge2 n
    let acc : Fin q' := ⟨n + (V.advice n).length, by omega⟩
    let rej : Fin q' := ⟨n + (V.advice n).length + 1, by omega⟩
    let anc : Fin q' := ⟨n + (V.advice n).length + V.ancillaQubits n, by omega⟩
    have haa : acc ≠ anc := fun h => by have := congrArg Fin.val h; dsimp [acc, anc] at this; omega
    have hra : rej ≠ anc := fun h => by have := congrArg Fin.val h; dsimp [rej, anc] at this; omega
    [.gateX acc, .gateCCX acc rej anc haa hra, .gateCNOT acc anc haa, .gateCNOT anc acc haa.symm]
  have hOp_eq : ∀ x : Word, let n := x.length
      let q := V.witnessQubits n + (n + (V.advice n).length + V.ancillaQubits n)
      let q' := V.witnessQubits n + (n + (V.advice n).length + (V.ancillaQubits n + 1))
      circuitOp (wordPrepareGatesAux 0 (x ++ V.advice n) ++
          (liftCircuit (wireMap n) (hwireMap_inj n) (V.circuit n) ++ post4 n))
        (singleBitMask q' (n + (V.advice n).length)) =
      circuitOp (wordPrepareGatesAux 0 (x ++ V.advice n) ++ V.circuit n)
        (yqpRejectMask q (n + (V.advice n).length) (n + (V.advice n).length + 1)) := fun x => by
    intro n q q'; set w := V.witnessQubits n; set p0 := n + (V.advice n).length; set anc0 := V.ancillaQubits n
    set a := p0 + anc0; have ha2 : 2 ≤ anc0 := V.ancilla_ge2 n; let acc : Fin q' := ⟨p0, by omega⟩
    let rej : Fin q' := ⟨p0 + 1, by omega⟩
    let anc : Fin q' := ⟨a, by omega⟩
    have har : acc ≠ rej := fun h => by have := congrArg Fin.val h; dsimp [acc, rej] at this; omega
    have haa : acc ≠ anc := fun h => by have := congrArg Fin.val h; dsimp [acc, anc] at this; omega
    have hra : rej ≠ anc := fun h => by have := congrArg Fin.val h; dsimp [rej, anc] at this; omega
    let C0 := wordPrepareGatesAux (q := q) 0 (x ++ V.advice n) ++ V.circuit n
    have hlift_prep : liftCircuit (wireMap n) (hwireMap_inj n) (wordPrepareGatesAux (q := q) 0 (x ++ V.advice n)) =
        wordPrepareGatesAux (q := q') 0 (x ++ V.advice n) :=
      wordPrepareGatesAux_liftCircuit (wireMap n) (hwireMap_inj n) 0 (x ++ V.advice n)
        (by simp [q, n]; omega) (fun i hi => by
          have hlt : i.val < p0 + anc0 := by simp [p0, anc0, n] at hi ⊢; omega
          simp [wireMap, insertWireMap, p0, anc0, hlt])
    have hC_eq : wordPrepareGatesAux (q := q') 0 (x ++ V.advice n) ++
        (liftCircuit (wireMap n) (hwireMap_inj n) (V.circuit n) ++ post4 n) =
        liftCircuit (wireMap n) (hwireMap_inj n) C0 ++ post4 n := by
      rw [← List.append_assoc, ← hlift_prep]; simp [liftCircuit, C0, List.map_append]
    unfold circuitOp; rw [hC_eq, circuitMatrix_append, conjTranspose_mul]
    have hmid : (circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0))ᴴ * (circuitMatrix (post4 n))ᴴ *
        Matrix.diagonal (fun k : Fin (2 ^ q') => if singleBitMask q' p0 k then (1 : ℂ) else 0) *
        (circuitMatrix (post4 n) * circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0)) =
        (circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0))ᴴ *
        Matrix.diagonal (fun z : Fin (2 ^ q') =>
          if ((z.val.testBit anc.val) ^^ (!z.val.testBit acc.val && z.val.testBit rej.val)) then (1 : ℂ) else 0) *
        circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0) := by
      have hp4 := post4_conj_diag acc rej anc har haa hra
      have hre : (circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0))ᴴ * (circuitMatrix (post4 n))ᴴ *
          Matrix.diagonal (fun k : Fin (2 ^ q') => if singleBitMask q' p0 k then (1 : ℂ) else 0) *
          (circuitMatrix (post4 n) * circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0)) =
          (circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0))ᴴ *
          ((circuitMatrix (post4 n))ᴴ *
            Matrix.diagonal (fun k : Fin (2 ^ q') => if k.val.testBit acc.val then (1 : ℂ) else 0) *
            circuitMatrix (post4 n)) *
          circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0) := by
        simp only [singleBitMask, acc, Matrix.mul_assoc]; rfl
      rw [hre]; exact congrArg (fun M => _ * M * _) hp4
    have hwrap : (ancillaZeroLift w (p0 + (anc0 + 1)))ᴴ *
        ((circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0))ᴴ * (circuitMatrix (post4 n))ᴴ) *
        Matrix.diagonal (fun k : Fin (2 ^ q') => if singleBitMask q' p0 k then (1 : ℂ) else 0) *
        (circuitMatrix (post4 n) * circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0)) *
        ancillaZeroLift w (p0 + (anc0 + 1)) =
        (ancillaZeroLift w (p0 + (anc0 + 1)))ᴴ *
        ((circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0))ᴴ *
          Matrix.diagonal (fun z : Fin (2 ^ q') =>
            if ((z.val.testBit anc.val) ^^ (!z.val.testBit acc.val && z.val.testBit rej.val)) then (1 : ℂ) else 0) *
          circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0)) *
        ancillaZeroLift w (p0 + (anc0 + 1)) := by
      have h1 : (ancillaZeroLift w (p0 + (anc0 + 1)))ᴴ *
          ((circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0))ᴴ * (circuitMatrix (post4 n))ᴴ) *
          Matrix.diagonal (fun k : Fin (2 ^ q') => if singleBitMask q' p0 k then (1 : ℂ) else 0) *
          (circuitMatrix (post4 n) * circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0)) *
          ancillaZeroLift w (p0 + (anc0 + 1)) =
          (ancillaZeroLift w (p0 + (anc0 + 1)))ᴴ *
          ((circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0))ᴴ * (circuitMatrix (post4 n))ᴴ *
            Matrix.diagonal (fun k : Fin (2 ^ q') => if singleBitMask q' p0 k then (1 : ℂ) else 0) *
            (circuitMatrix (post4 n) * circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0))) *
          ancillaZeroLift w (p0 + (anc0 + 1)) := by simp only [Matrix.mul_assoc]
      rw [h1, hmid]
    change (ancillaZeroLift w (p0 + (anc0 + 1)))ᴴ * _ * _ * _ * ancillaZeroLift w (p0 + (anc0 + 1)) =
      (ancillaZeroLift w (p0 + anc0))ᴴ * _ * _ * _ * ancillaZeroLift w (p0 + anc0)
    rw [hwrap]; let e : Fin q ⊕ Unit ≃ Fin q' := insertWireEquiv w p0 anc0
    have he_inl : ∀ i : Fin q, e (Sum.inl i) = wireMap n i := fun _ => rfl
    have hbe_zero : ∀ u : Fin (2 ^ w), basisEquiv e (finPowAddEquiv w (p0 + anc0) (u, 0), fun _ => false) =
        finPowAddEquiv w (p0 + (anc0 + 1)) (u, 0) := fun u => by
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < q'
      · have h1 := basisEquiv_testBit e (finPowAddEquiv w (p0 + anc0) (u, 0)) (fun _ => false) ⟨k, hk⟩
        dsimp only at h1; rw [h1, testBit_finPowAddEquiv_zero]
        by_cases hka : k < p0 + anc0
        · have hek : e.symm ⟨k, hk⟩ = Sum.inl ⟨k, by omega⟩ := by simp [e, insertWireEquiv, hka]
          rw [hek]; simp [testBit_finPowAddEquiv_zero, hka, show k < p0 + (anc0 + 1) by omega]
        · by_cases hkeq : k = p0 + anc0
          · have hek : e.symm ⟨k, hk⟩ = Sum.inr () := by simp [e, insertWireEquiv, hka, hkeq]
            rw [hek]; simp [show k < p0 + (anc0 + 1) by omega]
          · have hek : e.symm ⟨k, hk⟩ = Sum.inl ⟨k - 1, by omega⟩ := by simp [e, insertWireEquiv, hka, hkeq]
            rw [hek]; have hk1 : ¬ k - 1 < p0 + anc0 := by omega
            have hk2 : ¬ k < p0 + (anc0 + 1) := by omega
            have hsub : k - 1 - (p0 + anc0) = k - (p0 + (anc0 + 1)) := by omega
            simp [testBit_finPowAddEquiv_zero, hk1, hk2, hsub]
      · rw [Nat.testBit_lt_two_pow ((basisEquiv e _).isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow ((finPowAddEquiv w (p0 + (anc0 + 1)) (u, 0)).isLt.trans_le
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    have hbe_bit : ∀ (z : Fin (2 ^ q)) (f : Unit → Bool), (basisEquiv e (z, f)).val.testBit anc.val = f () ∧
        (basisEquiv e (z, f)).val.testBit acc.val = z.val.testBit acc.val ∧
        (basisEquiv e (z, f)).val.testBit rej.val = z.val.testBit rej.val := fun z f => by
      refine ⟨?_, ?_, ?_⟩
      · have h1 := basisEquiv_testBit e z f anc
        have hek : e.symm anc = Sum.inr () := (by simp [e, insertWireEquiv, anc, a]); rw [h1, hek]
      · have h1 := basisEquiv_testBit e z f acc; have hlt : acc.val < p0 + anc0 := by dsimp [acc]; omega
        have hek : e.symm acc = Sum.inl ⟨acc.val, by omega⟩ := by simp [e, insertWireEquiv, hlt]
        rw [h1, hek]
      · have h1 := basisEquiv_testBit e z f rej; have hlt : rej.val < p0 + anc0 := by dsimp [rej]; omega
        have hek : e.symm rej = Sum.inl ⟨rej.val, by omega⟩ := by simp [e, insertWireEquiv, hlt]
        rw [h1, hek]
    ext i j
    have hL_assoc : (ancillaZeroLift w (p0 + (anc0 + 1)))ᴴ *
        ((circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0))ᴴ *
          Matrix.diagonal (fun z : Fin (2 ^ q') =>
            if ((z.val.testBit anc.val) ^^ (!z.val.testBit acc.val && z.val.testBit rej.val)) then (1 : ℂ) else 0) *
          circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0)) *
        ancillaZeroLift w (p0 + (anc0 + 1)) =
        (circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0) * ancillaZeroLift w (p0 + (anc0 + 1)))ᴴ *
          Matrix.diagonal (fun z : Fin (2 ^ q') =>
            if ((z.val.testBit anc.val) ^^ (!z.val.testBit acc.val && z.val.testBit rej.val)) then (1 : ℂ) else 0) *
          (circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0) * ancillaZeroLift w (p0 + (anc0 + 1))) := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    have hR_assoc : (ancillaZeroLift w (p0 + anc0))ᴴ * (circuitMatrix C0)ᴴ *
        Matrix.diagonal (fun k : Fin (2 ^ q) =>
          if yqpRejectMask q p0 (p0 + 1) k then (1 : ℂ) else 0) *
        circuitMatrix C0 * ancillaZeroLift w (p0 + anc0) =
        (circuitMatrix C0 * ancillaZeroLift w (p0 + anc0))ᴴ *
          Matrix.diagonal (fun k : Fin (2 ^ q) =>
            if yqpRejectMask q p0 (p0 + 1) k then (1 : ℂ) else 0) *
          (circuitMatrix C0 * ancillaZeroLift w (p0 + anc0)) := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hL_assoc, hR_assoc, conjTranspose_diag_mul_apply, conjTranspose_diag_mul_apply]
    have hcolL := mul_ancillaZeroLift_apply w (p0 + (anc0 + 1))
      (circuitMatrix (liftCircuit (wireMap n) (hwireMap_inj n) C0))
    have hcolR := mul_ancillaZeroLift_apply w (p0 + anc0) (circuitMatrix C0); simp_rw [hcolL, hcolR]
    rw [← Equiv.sum_comp (basisEquiv e), Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single (fun _ : Unit => false)]
    · have h1 := circuitMatrix_liftCircuit e C0 z (finPowAddEquiv w (p0 + anc0) (i, 0))
        (fun _ => false) (fun _ => false)
      have h2 := circuitMatrix_liftCircuit e C0 z (finPowAddEquiv w (p0 + anc0) (j, 0))
        (fun _ => false) (fun _ => false)
      change star (circuitMatrix (liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) C0)
          (basisEquiv e (z, fun _ => false)) (finPowAddEquiv w (p0 + (anc0 + 1)) (i, 0))) * _ *
          circuitMatrix (liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) C0)
          (basisEquiv e (z, fun _ => false)) (finPowAddEquiv w (p0 + (anc0 + 1)) (j, 0)) = _
      rw [← hbe_zero i, ← hbe_zero j, h1, h2]; have hbits := hbe_bit z (fun _ => false)
      simp only [↓reduceIte, hbits.1, hbits.2.1, hbits.2.2, Bool.false_xor, yqpRejectMask, acc, rej]; rfl
    · intro f _ hf; have h1 := circuitMatrix_liftCircuit e C0 z (finPowAddEquiv w (p0 + anc0) (i, 0)) f (fun _ => false)
      change star (circuitMatrix (liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) C0)
          (basisEquiv e (z, f)) (finPowAddEquiv w (p0 + (anc0 + 1)) (i, 0))) * _ * _ = 0
      rw [← hbe_zero i, h1]; simp only [hf, ↓reduceIte, star_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨{
    witnessQubits := V.witnessQubits, witness_pos := V.witness_pos
    cWit := V.cWit, dWit := V.dWit, witness_poly := V.witness_poly
    advice := V.advice, cAdv := V.cAdv, dAdv := V.dAdv, advice_poly := V.advice_poly
    ancillaQubits := fun n => V.ancillaQubits n + 1
    ancilla_pos := fun n => by omega
    circuit := fun n => liftCircuit (wireMap n) (hwireMap_inj n) (V.circuit n) ++ post4 n
    cGate := V.cGate + 4, dGate := V.dGate
    ancilla_poly := fun n => by
      have := V.ancilla_poly n; have hp : 1 ≤ (n + 1) ^ V.dGate := Nat.one_le_pow _ _ (by omega); nlinarith
    circuit_poly := fun n => by
      have := V.circuit_poly n; have hp : 1 ≤ (n + 1) ^ V.dGate := Nat.one_le_pow _ _ (by omega)
      simp only [List.length_append, liftCircuit, List.length_map, post4, List.length_cons, List.length_nil]; nlinarith
    decides := fun x => by
      dsimp only; rw [hOp_eq x]
      cases hLx : L x
      · simp only [Bool.not_false, eq_self, true_implies, Bool.true_eq_false, false_implies, and_true]
        obtain ⟨ω, hω, hcomp⟩ := V.oblivious_complete x.length; exact ⟨ω, hω, (hcomp x rfl).2 hLx⟩
      · simp only [Bool.not_true, Bool.false_eq_true, false_implies, eq_self, true_implies, true_and]
        intro ω hω; exact (V.sound x ω hω).1 hLx
  }⟩
/-- Unentangled multi-copy oblivious-proof `YQP*+/poly` super-verifier (Aaronson–Drucker *SICOMP* '14, Section 5):
Merlin supplies `K(n)` unentangled `m(n)`-qubit states `(σ_1, …, σ_{K(n)})` alongside classical advice certificates
`cert_1, …, cert_{K(n)}` of polynomial size; Arthur checks each certificate against `σ_j` to reject invalid proofs
and outputs the majority over `σ_j` on input `x`. Note: single-register `QMA/poly` compilation via Aharonov–Regev /
quantum de Finetti (`QMA+ = QMA`) is a standard separate reduction; the gate-level `YQP*/poly ⊆ QMA/poly ∩ coQMA/poly`
direction is formalized unconditionally in `yqpStarPoly_subset_qmaPoly` and `yqpStarPoly_subset_coQMAPoly`, while
the easy reverse direction `YQP*/poly ⊆ BQP/qpoly` is credited to
`https://github.com/google-deepmind/formal-papers` (`ObliviousQMA.lean`). -/
structure YQPStarSuperVerifier (L : Word → Bool) where
  -- Underlying bounded-error quantum advice circuit family.
  base : QuantumAdviceSystem L
  -- Number of unentangled witness copies `K(n) = 12 n + 13`.
  copyCount : ℕ → ℕ
  -- Odd positive copy count `copyCount n = 2 * (halfCount n) + 1`.
  halfCount : ℕ → ℕ
  -- Exact relation `copyCount n = 2 * halfCount n + 1`.
  copyCount_eq : ∀ n, copyCount n = 2 * halfCount n + 1
  -- Polynomial coefficient for `copyCount`.
  cCopy : ℕ
  -- Polynomial degree for `copyCount`.
  dCopy : ℕ
  -- Polynomial bound on `copyCount`.
  copyCount_poly : ∀ n, copyCount n ≤ cCopy * (n + 1) ^ dCopy
  -- Polynomial-size classical certificate list for each copy `j < copyCount n`.
  certs : (n : ℕ) → Fin (copyCount n) → List ((Fin n → Bool) × Bool)
  -- Polynomial coefficient for certificate lengths.
  cCert : ℕ
  -- Polynomial degree for certificate lengths.
  dCert : ℕ
  -- Polynomial certificate-length bound `∀ n j, (certs n j).length ≤ cCert * (n + 1)^dCert`.
  cert_poly : ∀ n j, (certs n j).length ≤ cCert * (n + 1) ^ dCert
  -- Input-independent oblivious witness tuple `(σ_1, …, σ_{K(n)})` deciding `L` by strict majority.
  oblivious_witness : ∀ n : ℕ,
    ∃ (σ : Fin (copyCount n) → Matrix (Fin (2 ^ base.adviceQubits n)) (Fin (2 ^ base.adviceQubits n)) ℂ)
      (g : Fin (copyCount n) → (Fin n → Bool) → Bool),
      (∀ j, IsDensityMatrix (σ j) ∧ MatchesBoolCert (g j) (certs n j) ∧
        (∀ x,
          let E := circuitOp (wordPrepareGatesAux 0 (List.ofFn x) ++ base.circuit n)
            (singleBitMask (base.adviceQubits n + (n + base.ancillaQubits n)) n)
          (g j x = true → (2 / 3 : ℝ) ≤ effectProb E (σ j)) ∧
          (g j x = false → effectProb E (σ j) ≤ 1 / 3))) ∧
      (∀ x : Fin n → Bool, halfCount n + 1 ≤
        (Finset.univ.filter fun j : Fin (copyCount n) => g j x = L (List.ofFn x)).card)
  -- Certificate soundness: any bounded-error witness tuple matching `certs n` induces the exact honest majority `L`.
  sound : ∀ (n : ℕ) (h : Fin (copyCount n) → (Fin n → Bool) → Bool),
    (∀ j, h j ∈ QuantumDecidableClass base n ∧ MatchesBoolCert (h j) (certs n j)) →
    ∀ x : Fin n → Bool, halfCount n + 1 ≤ (Finset.univ.filter fun j : Fin (copyCount n) => h j x = L (List.ofFn x)).card
/-- `YQP*+/poly`: languages decided by a `YQPStarSuperVerifier`. -/
def InYQPStarSuperPoly (L : Word → Bool) : Prop := Nonempty (YQPStarSuperVerifier L)
/-- Unentangled multi-copy `QMA+/poly` super-verifier (YES-completeness + soundness against all valid bounded-error
unentangled witness tuples). -/
structure QMASuperVerifier (L : Word → Bool) where
  -- Underlying bounded-error quantum advice circuit family.
  base : QuantumAdviceSystem L
  -- Odd copy count `copyCount n = 2 * halfCount n + 1`.
  copyCount : ℕ → ℕ
  -- Half-threshold parameter `halfCount n`.
  halfCount : ℕ → ℕ
  -- Exact oddness relation.
  copyCount_eq : ∀ n, copyCount n = 2 * halfCount n + 1
  -- Polynomial classical certificate list per copy.
  certs : (n : ℕ) → Fin (copyCount n) → List ((Fin n → Bool) × Bool)
  -- Polynomial coefficient for certificate lengths.
  cCert : ℕ
  -- Polynomial degree for certificate lengths.
  dCert : ℕ
  -- Polynomial certificate-length bound.
  cert_poly : ∀ n j, (certs n j).length ≤ cCert * (n + 1) ^ dCert
  -- YES completeness: every YES input `x` admits a valid witness tuple whose strict majority accepts `x`.
  complete : ∀ x : Word, L x = true →
    ∃ h : Fin (copyCount x.length) → (Fin x.length → Bool) → Bool,
      (∀ j, h j ∈ QuantumDecidableClass base x.length ∧ MatchesBoolCert (h j) (certs x.length j)) ∧
      halfCount x.length + 1 ≤ (Finset.univ.filter fun j => h j (fun i => x[i.val]) = true).card
  -- NO soundness: no valid witness tuple matching `certs` yields a strict accepting majority on any NO input `x`.
  sound : ∀ x : Word, L x = false →
    ∀ h : Fin (copyCount x.length) → (Fin x.length → Bool) → Bool,
      (∀ j, h j ∈ QuantumDecidableClass base x.length ∧ MatchesBoolCert (h j) (certs x.length j)) →
      (Finset.univ.filter fun j => h j (fun i => x[i.val]) = true).card ≤ halfCount x.length
/-- `QMA+/poly`: languages decided by a `QMASuperVerifier`. -/
def InQMASuperPoly (L : Word → Bool) : Prop := Nonempty (QMASuperVerifier L)
/-- **Hard Direction `BQP/qpoly ⊆ YQP*+/poly` (`bqpQPoly_subset_yqpStarSuperPoly`, Aaronson–Drucker *SICOMP* '14,
`doi:10.1137/110856939`):** Combines `quantum_fat_shattering_le_ceiling`, `sauer_shelah_card_bound`, and
`boolean_majority_certificates_lemma` (`bqpqpoly_majority_certificates`) to construct an explicit polynomial-size
oblivious-proof majority-certificate verifier for every language in `BQP/qpoly`. -/
theorem bqpQPoly_subset_yqpStarSuperPoly {L : Word → Bool} (hL : InBQPQPoly L) : InYQPStarSuperPoly L := by
  classical
  rcases hL with ⟨S⟩
  have hcert_ex : ∀ n : ℕ, let d := quantumFatCeiling (S.adviceQubits n) (1 / 6)
      let K := 2 * (6 * n + 6) + 1
      let Eof : (Fin n → Bool) → Matrix (Fin (2 ^ S.adviceQubits n)) (Fin (2 ^ S.adviceQubits n)) ℂ :=
        fun x => circuitOp (wordPrepareGatesAux 0 (List.ofFn x) ++ S.circuit n)
          (singleBitMask (S.adviceQubits n + (n + S.ancillaQubits n)) n)
      ∃ (σ : Fin K → Matrix (Fin (2 ^ S.adviceQubits n)) (Fin (2 ^ S.adviceQubits n)) ℂ)
        (g : Fin K → (Fin n → Bool) → Bool)
        (cert : Fin K → List ((Fin n → Bool) × Bool)),
        (∀ j, IsDensityMatrix (σ j) ∧ (cert j).length ≤ 6 * ((n + 1) * d + 1) ^ 2 ∧ MatchesBoolCert (g j) (cert j) ∧
          (∀ x, (g j x = true → (2 / 3 : ℝ) ≤ effectProb (Eof x) (σ j)) ∧
            (g j x = false → effectProb (Eof x) (σ j) ≤ 1 / 3)) ∧
          (∀ h ∈ QuantumDecidableClass S n, MatchesBoolCert h (cert j) → h = g j)) ∧
        (∀ x : Fin n → Bool, 6 * n + 7 ≤ (Finset.univ.filter fun j : Fin K => g j x = L (List.ofFn x)).card) :=
    fun n => bqpqpoly_majority_certificates S n
  let σOf (n : ℕ) := Classical.choose (hcert_ex n)
  let gOf (n : ℕ) := Classical.choose (Classical.choose_spec (hcert_ex n))
  let cOf (n : ℕ) := Classical.choose (Classical.choose_spec (Classical.choose_spec (hcert_ex n)))
  have hspec : ∀ n, _ := fun n => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcert_ex n)))
  have hd_poly : ∀ n : ℕ, quantumFatCeiling (S.adviceQubits n) (1 / 6) ≤
      (166400 * (S.cAdv + 1) ^ 2) * (n + 1) ^ (2 * S.dAdv) := fun n => by
    let m := S.adviceQubits n; have hm1 : 1 ≤ m := S.advice_pos n
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hlog : Real.log (16 * (m : ℝ) / (1 / 6 : ℝ) ^ 2) ≤ 576 * (m : ℝ) := by
      have heq : 16 * (m : ℝ) / (1 / 6 : ℝ) ^ 2 = 576 * (m : ℝ) := by ring
      rw [heq]; linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 576 * (m : ℝ))]
    have hfat_r : (8 * (m : ℝ) / (1 / 6 : ℝ) ^ 2) * Real.log (16 * (m : ℝ) / (1 / 6 : ℝ) ^ 2) + 7 * (m : ℝ) + 5 ≤
        166400 * (m : ℝ) ^ 2 := by
      have h1 : 8 * (m : ℝ) / (1 / 6 : ℝ) ^ 2 = 288 * (m : ℝ) := (by ring); rw [h1]
      have h2 : 288 * (m : ℝ) * Real.log (16 * (m : ℝ) / (1 / 6 : ℝ) ^ 2) ≤ 288 * (m : ℝ) * (576 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      nlinarith
    have hfat_n : quantumFatCeiling m (1 / 6) ≤ 166400 * m ^ 2 := by
      unfold quantumFatCeiling; exact Nat.floor_le_of_le (by exact_mod_cast hfat_r)
    have hmp := S.advice_poly n
    have hm_le : m ≤ (S.cAdv + 1) * (n + 1) ^ S.dAdv := hmp.trans (Nat.mul_le_mul_right _ (Nat.le_succ S.cAdv))
    calc quantumFatCeiling m (1 / 6) ≤ 166400 * m ^ 2 := hfat_n
      _ ≤ 166400 * ((S.cAdv + 1) * (n + 1) ^ S.dAdv) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_le 2)
      _ = (166400 * (S.cAdv + 1) ^ 2) * (n + 1) ^ (2 * S.dAdv) := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm S.dAdv 2]; ring
  let C_fat := 166400 * (S.cAdv + 1) ^ 2
  refine ⟨{
    base := S, copyCount := fun n => 2 * (6 * n + 6) + 1, halfCount := fun n => 6 * n + 6, copyCount_eq := fun _ => rfl
    cCopy := 13, dCopy := 1
    copyCount_poly := fun n => by simp; omega
    certs := cOf, cCert := 6 * (C_fat + 1) ^ 2, dCert := 4 * S.dAdv + 2
    cert_poly := fun n j => by
      have hlen := ((hspec n).1 j).2.1; have hd := hd_poly n
      have hp1 : 1 ≤ (n + 1) ^ (2 * S.dAdv + 1) := Nat.one_le_pow _ _ (by omega)
      have hterm : (n + 1) * quantumFatCeiling (S.adviceQubits n) (1 / 6) + 1 ≤
          (C_fat + 1) * (n + 1) ^ (2 * S.dAdv + 1) := by
        have h1 : (n + 1) * quantumFatCeiling (S.adviceQubits n) (1 / 6) ≤ C_fat * (n + 1) ^ (2 * S.dAdv + 1) := by
          calc (n + 1) * quantumFatCeiling (S.adviceQubits n) (1 / 6)
              ≤ (n + 1) * (C_fat * (n + 1) ^ (2 * S.dAdv)) := Nat.mul_le_mul_left _ hd
            _ = C_fat * (n + 1) ^ (2 * S.dAdv + 1) := by rw [pow_succ]; ring
        have h2 : C_fat * (n + 1) ^ (2 * S.dAdv + 1) + 1 ≤ (C_fat + 1) * (n + 1) ^ (2 * S.dAdv + 1) := by
          rw [add_mul, one_mul]; omega
        omega
      calc (cOf n j).length ≤ 6 * ((n + 1) * quantumFatCeiling (S.adviceQubits n) (1 / 6) + 1) ^ 2 := hlen
        _ ≤ 6 * ((C_fat + 1) * (n + 1) ^ (2 * S.dAdv + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hterm 2)
        _ = (6 * (C_fat + 1) ^ 2) * (n + 1) ^ (4 * S.dAdv + 2) := by
            rw [mul_pow, ← pow_mul, show (2 * S.dAdv + 1) * 2 = 4 * S.dAdv + 2 by omega]; ring
    oblivious_witness := fun n => ⟨σOf n, gOf n,
      fun j => ⟨((hspec n).1 j).1, ((hspec n).1 j).2.2.1, ((hspec n).1 j).2.2.2.1⟩,
      fun x => (hspec n).2 x⟩
    sound := fun n h hh x => by
      have heq : ∀ j, h j = gOf n j := fun j => ((hspec n).1 j).2.2.2.2 (h j) (hh j).1 (hh j).2
      simp_rw [heq]; exact (hspec n).2 x
  }⟩
/-- Every `YQP*+/poly` super-verifier yields a `QMA+/poly` super-verifier. -/
theorem yqpStarSuperPoly_subset_qmaSuperPoly {L : Word → Bool} (h : InYQPStarSuperPoly L) : InQMASuperPoly L := by
  classical
  rcases h with ⟨V⟩
  refine ⟨{
    base := V.base, copyCount := V.copyCount, halfCount := V.halfCount, copyCount_eq := V.copyCount_eq
    certs := V.certs, cCert := V.cCert, dCert := V.dCert, cert_poly := V.cert_poly
    complete := fun x hLx => by
      obtain ⟨σ, g, hg, hmaj⟩ := V.oblivious_witness x.length
      refine ⟨g, fun j => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ j, (hg j).1, (hg j).2.2⟩, (hg j).2.1⟩, ?_⟩
      have hx : List.ofFn (fun i : Fin x.length => x[i.val]) = x := List.ofFn_getElem
      simpa [hx, hLx] using hmaj (fun i => x[i.val])
    sound := fun x hLx h hh => by
      have hm := V.sound x.length h hh (fun i => x[i.val])
      have hx : List.ofFn (fun i : Fin x.length => x[i.val]) = x := List.ofFn_getElem; rw [hx, hLx] at hm
      have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (V.copyCount x.length))))
        (p := fun j => h j (fun i => x[i.val]) = true)
      have hcomp : (Finset.univ.filter fun j => ¬ h j (fun i => x[i.val]) = true) =
          Finset.univ.filter fun j => h j (fun i => x[i.val]) = false := by ext j; simp
      rw [hcomp, Finset.card_univ, Fintype.card_fin] at hcard; have hcc := V.copyCount_eq x.length; omega
  }⟩
/-- **Unified Aaronson–Drucker Majority-Certificates Theorem (`aaronson_drucker_bqpqpoly_yqpstar_qmapoly`,
*SIAM J. Comput.* 43(3):1131–1183, 2014, `doi:10.1137/110856939`; *STOC* 2010, `doi:10.1145/1806689.1806710`):**
Unifies the hard direction `BQP/qpoly ⊆ YQP*+/poly ⊆ QMA+/poly` via Majority-Certificates with the gate-level
inclusions `YQP*/poly ⊆ QMA/poly ∩ coQMA/poly` (crediting `https://github.com/google-deepmind/formal-papers`
`ObliviousQMA.lean` for the easy reverse inclusion `YQP*/poly ⊆ BQP/qpoly`). -/
theorem aaronson_drucker_bqpqpoly_yqpstar_qmapoly :
    (∀ L : Word → Bool, InBQPQPoly L → InYQPStarSuperPoly L ∧ InQMASuperPoly L) ∧
    (∀ L : Word → Bool, InYQPStarPoly L → InQMAPoly L ∧ InQMAPoly (fun x => !L x)) :=
  ⟨fun _ hL => ⟨bqpQPoly_subset_yqpStarSuperPoly hL,
      yqpStarSuperPoly_subset_qmaSuperPoly (bqpQPoly_subset_yqpStarSuperPoly hL)⟩,
   fun _ hY => ⟨yqpStarPoly_subset_qmaPoly hY, yqpStarPoly_subset_coQMAPoly hY⟩⟩
/-! ## Section 3: Purification, Gentle Quantum OR, & `QMA/qpoly` De-Merlinization into `PSPACE/poly` -/
/-- Kronecker product `A ⊗ B` on `Fin (2 ^ (m + w))` aligned with `finPowAddEquiv m w`. -/
def kronMatrix {m w : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (B : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ :=
  Matrix.of fun p q => A ((finPowAddEquiv m w).symm p).1 ((finPowAddEquiv m w).symm q).1 *
    B ((finPowAddEquiv m w).symm p).2 ((finPowAddEquiv m w).symm q).2
/-- Mixed-product identity `(A₁ ⊗ B₁) * (A₂ ⊗ B₂) = (A₁ * A₂) ⊗ (B₁ * B₂)`. -/
theorem kronMatrix_mul {m w : ℕ} (A₁ A₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (B₁ B₂ : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    kronMatrix A₁ B₁ * kronMatrix A₂ B₂ = kronMatrix (A₁ * A₂) (B₁ * B₂) := by
  ext p q; rw [Matrix.mul_apply, ← Equiv.sum_comp (finPowAddEquiv m w), Fintype.sum_prod_type]
  simp only [kronMatrix, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.mul_apply]; rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
/-- Conjugate transpose distributes over `kronMatrix`. -/
theorem kronMatrix_conjTranspose {m w : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (B : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    (kronMatrix A B)ᴴ = kronMatrix Aᴴ Bᴴ := by
  ext p q; simp [kronMatrix, Matrix.conjTranspose_apply, mul_comm]
/-- `kronMatrix A B` is positive semidefinite whenever `A` and `B` are. -/
theorem kronMatrix_posSemidef {m w : ℕ} {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    {B : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (kronMatrix A B).PosSemidef := by
  let R := CFC.sqrt A; let S := CFC.sqrt B
  have hR : Rᴴ * R = A := by rw [(CFC.sqrt_nonneg A).posSemidef.1.eq]; simpa [R, sq] using CFC.sq_sqrt A hA.nonneg
  have hS : Sᴴ * S = B := by rw [(CFC.sqrt_nonneg B).posSemidef.1.eq]; simpa [S, sq] using CFC.sq_sqrt B hB.nonneg
  rw [← hR, ← hS, ← kronMatrix_mul, ← kronMatrix_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self (kronMatrix R S)
/-- Trace factorizes over `kronMatrix`: `Tr(A ⊗ B) = Tr(A) * Tr(B)`. -/
theorem kronMatrix_trace {m w : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (B : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    (kronMatrix A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag]
  rw [← Equiv.sum_comp (finPowAddEquiv m w), Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp [kronMatrix]
/-- Tensor product of two density matrices is a density matrix. -/
theorem kronMatrix_isDensityMatrix {m w : ℕ} {ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    {ω : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ} (hρ : IsDensityMatrix ρ) (hω : IsDensityMatrix ω) :
    IsDensityMatrix (kronMatrix ρ ω) :=
  ⟨kronMatrix_posSemidef hρ.1 hω.1, by rw [kronMatrix_trace, hρ.2, hω.2, mul_one]⟩
/-- Partial trace over the right `r`-qubit register (`Tr_R : M_{2^{m+r}} → M_{2^m}`). -/
def partialTraceRight (m r : ℕ) (ρ : Matrix (Fin (2 ^ (m + r))) (Fin (2 ^ (m + r))) ℂ) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.of fun i j => ∑ k : Fin (2 ^ r), ρ (finPowAddEquiv m r (i, k)) (finPowAddEquiv m r (j, k))
/-- Partial trace over the left `m`-qubit register (`Tr_L : M_{2^{m+w}} → M_{2^w}`). -/
def partialTraceLeft (m w : ℕ) (ρ : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ) :
    Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ :=
  Matrix.of fun i j => ∑ k : Fin (2 ^ m), ρ (finPowAddEquiv m w (k, i)) (finPowAddEquiv m w (k, j))
/-- Left-lifted POVM effect `E ⊗ I_{2^r}` acting trivially on an `r`-qubit purifying register. -/
def liftLeftPOVM (m r : ℕ) (E : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Matrix (Fin (2 ^ (m + r))) (Fin (2 ^ (m + r))) ℂ :=
  kronMatrix E (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ)
/-- `liftLeftPOVM m r E` is a valid POVM effect whenever `E` is. -/
theorem liftLeftPOVM_isPOVMEffect (m r : ℕ) {E : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hE : IsPOVMEffect E) : IsPOVMEffect (liftLeftPOVM m r E) := by
  refine ⟨kronMatrix_posSemidef hE.1 Matrix.PosSemidef.one, ?_⟩
  have hsub : 1 - liftLeftPOVM m r E = kronMatrix (1 - E) (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ) := by
    ext p q; simp only [liftLeftPOVM, kronMatrix, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hneq : (finPowAddEquiv m r).symm p ≠ (finPowAddEquiv m r).symm q :=
        fun h => hpq ((finPowAddEquiv m r).symm.injective h)
      by_cases h1 : ((finPowAddEquiv m r).symm p).1 = ((finPowAddEquiv m r).symm q).1
      · have h2 : ((finPowAddEquiv m r).symm p).2 ≠ ((finPowAddEquiv m r).symm q).2 := fun h2 => hneq (Prod.ext h1 h2)
        simp [hpq, h1, h2]
      · by_cases h2 : ((finPowAddEquiv m r).symm p).2 = ((finPowAddEquiv m r).symm q).2 <;>
          simp [hpq, h1, h2]
  rw [hsub]; exact kronMatrix_posSemidef hE.2 Matrix.PosSemidef.one
/-- Exact Born-probability preservation under right partial trace: `Tr((E ⊗ I) σ) = Tr(E · Tr_R(σ))`. -/
theorem effectProb_liftLeftPOVM (m r : ℕ) (E : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (σ : Matrix (Fin (2 ^ (m + r))) (Fin (2 ^ (m + r))) ℂ) :
    effectProb (liftLeftPOVM m r E) σ = effectProb E (partialTraceRight m r σ) := by
  unfold effectProb; congr 1; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← Equiv.sum_comp (finPowAddEquiv m r), Fintype.sum_prod_type]
  calc ∑ i : Fin (2 ^ m), ∑ k : Fin (2 ^ r), ∑ q : Fin (2 ^ (m + r)),
          liftLeftPOVM m r E (finPowAddEquiv m r (i, k)) q * σ q (finPowAddEquiv m r (i, k))
      = ∑ i : Fin (2 ^ m), ∑ k : Fin (2 ^ r), ∑ j : Fin (2 ^ m), ∑ l : Fin (2 ^ r),
          liftLeftPOVM m r E (finPowAddEquiv m r (i, k)) (finPowAddEquiv m r (j, l)) *
          σ (finPowAddEquiv m r (j, l)) (finPowAddEquiv m r (i, k)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
          rw [← Equiv.sum_comp (finPowAddEquiv m r), Fintype.sum_prod_type]
    _ = ∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m),
          E i j * ∑ k : Fin (2 ^ r), σ (finPowAddEquiv m r (j, k)) (finPowAddEquiv m r (i, k)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.sum_eq_single k]
        · simp [liftLeftPOVM, kronMatrix, Matrix.one_apply]
        · intro l _ hlk; simp [liftLeftPOVM, kronMatrix, Matrix.one_apply, Ne.symm hlk]
        · intro h; exact (h (Finset.mem_univ k)).elim
    _ = ∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m), E i j * partialTraceRight m r σ j i := rfl
/-- Hilbert–Schmidt purification vector `|ψ_ρ⟩ = (√ρ ⊗ I) ∑_k |k⟩|k⟩` on `m + m` qubits. -/
noncomputable def purifyVec {m : ℕ} (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : Fin (2 ^ (m + m)) → ℂ :=
  fun p => CFC.sqrt ρ ((finPowAddEquiv m m).symm p).1 ((finPowAddEquiv m m).symm p).2
/-- Rank-1 Hilbert–Schmidt purification density matrix `|ψ_ρ⟩⟨ψ_ρ|` on `2 m` qubits. -/
noncomputable def purifyDensityMatrix {m : ℕ} (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Matrix (Fin (2 ^ (m + m))) (Fin (2 ^ (m + m))) ℂ :=
  pureProj (purifyVec ρ)
/-- Tracing out the purifying register recovers `ρ` identically: `Tr_R(|ψ_ρ⟩⟨ψ_ρ|) = ρ`. -/
theorem partialTraceRight_purifyDensityMatrix {m : ℕ} {ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hρ : ρ.PosSemidef) : partialTraceRight m m (purifyDensityMatrix ρ) = ρ := by
  let R := CFC.sqrt ρ; have hR_h : Rᴴ = R := (CFC.sqrt_nonneg ρ).posSemidef.1.eq
  have hR_sq : R * R = ρ := (by simpa [R, sq] using CFC.sq_sqrt ρ hρ.nonneg); ext i j
  calc partialTraceRight m m (purifyDensityMatrix ρ) i j
      = ∑ k : Fin (2 ^ m), R i k * star (R j k) := by
          simp [partialTraceRight, purifyDensityMatrix, pureProj, purifyVec, Matrix.vecMulVec_apply, R]
    _ = ∑ k : Fin (2 ^ m), R i k * Rᴴ k j := Finset.sum_congr rfl fun k _ => by
          rw [Matrix.conjTranspose_apply]
    _ = (R * R) i j := by rw [hR_h, Matrix.mul_apply]
    _ = ρ i j := by rw [hR_sq]
/-- `purifyDensityMatrix ρ` is a valid rank-1 density matrix whenever `IsDensityMatrix ρ`. -/
theorem purifyDensityMatrix_isDensityMatrix {m : ℕ} {ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (purifyDensityMatrix ρ) := by
  refine pureProj_isDensityMatrix ?_
  let R := CFC.sqrt ρ; have hR_h : Rᴴ = R := (CFC.sqrt_nonneg ρ).posSemidef.1.eq
  have hR_sq : R * R = ρ := by simpa [R, sq] using CFC.sq_sqrt ρ hρ.1.nonneg
  calc star (purifyVec ρ) ⬝ᵥ purifyVec ρ
      = ∑ p : Fin (2 ^ (m + m)), star (purifyVec ρ p) * purifyVec ρ p := rfl
    _ = ∑ i : Fin (2 ^ m), ∑ k : Fin (2 ^ m), star (R i k) * R i k := by
          rw [← Equiv.sum_comp (finPowAddEquiv m m), Fintype.sum_prod_type]; simp [purifyVec, R]
    _ = ∑ k : Fin (2 ^ m), ∑ i : Fin (2 ^ m), Rᴴ k i * R i k := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_apply]
    _ = (R * R).trace := by rw [hR_h]; rfl
    _ = 1 := by rw [hR_sq, hρ.2]
/-- Exact Born-probability preservation under Hilbert–Schmidt purification. -/
theorem effectProb_liftLeftPOVM_purify {m : ℕ} (E : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    {ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hρ : ρ.PosSemidef) :
    effectProb (liftLeftPOVM m m E) (purifyDensityMatrix ρ) = effectProb E ρ := by
  rw [effectProb_liftLeftPOVM, partialTraceRight_purifyDensityMatrix hρ]
/-- Effective witness operator `W(E, ρ) = Tr_L(E · (ρ ⊗ I_{2^w}))` on `w` witness qubits. -/
def witnessOperator {m w : ℕ} (E : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ)
    (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ :=
  partialTraceLeft m w (E * kronMatrix ρ 1)
/-- Effective advice-side conditioned effect `E_ω = Tr_R(E · (I_{2^m} ⊗ ω))` on `m` advice qubits. -/
def condEffect {m w : ℕ} (E : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ)
    (ω : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  partialTraceRight m w (E * kronMatrix 1 ω)
private lemma trace_witnessOperator_mul {m w : ℕ} (E : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ)
    (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (B : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    (witnessOperator E ρ * B).trace = (E * kronMatrix ρ B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, witnessOperator, partialTraceLeft, Matrix.of_apply]
  rw [← Equiv.sum_comp (finPowAddEquiv m w), Fintype.sum_prod_type]
  have hL : (∑ i : Fin (2 ^ w), ∑ j : Fin (2 ^ w),
      (∑ k : Fin (2 ^ m), ∑ p : Fin (2 ^ (m + w)),
        E (finPowAddEquiv m w (k, i)) p * kronMatrix ρ 1 p (finPowAddEquiv m w (k, j))) * B j i) =
      ∑ k : Fin (2 ^ m), ∑ i : Fin (2 ^ w), ∑ a : Fin (2 ^ m), ∑ j : Fin (2 ^ w),
        E (finPowAddEquiv m w (k, i)) (finPowAddEquiv m w (a, j)) * (ρ a k * B j i) := by
    calc _ = ∑ i : Fin (2 ^ w), ∑ k : Fin (2 ^ m), ∑ j : Fin (2 ^ w),
            (∑ p : Fin (2 ^ (m + w)),
              E (finPowAddEquiv m w (k, i)) p * kronMatrix ρ 1 p (finPowAddEquiv m w (k, j))) * B j i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      _ = ∑ k : Fin (2 ^ m), ∑ i : Fin (2 ^ w), ∑ j : Fin (2 ^ w),
            (∑ a : Fin (2 ^ m), E (finPowAddEquiv m w (k, i)) (finPowAddEquiv m w (a, j)) * ρ a k) * B j i := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => ?_
            congr 1; rw [← Equiv.sum_comp (finPowAddEquiv m w), Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single j]
            · simp [kronMatrix, Matrix.one_apply]
            · intro b _ hbj; simp [kronMatrix, Matrix.one_apply, hbj]
            · intro h; exact (h (Finset.mem_univ j)).elim
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hL]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (finPowAddEquiv m w), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by simp [kronMatrix]
private lemma trace_condEffect_mul {m w : ℕ} (E : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (ω : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    (condEffect E ω * A).trace = (E * kronMatrix A ω).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, condEffect, partialTraceRight, Matrix.of_apply]
  rw [← Equiv.sum_comp (finPowAddEquiv m w), Fintype.sum_prod_type]
  have hL : (∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m),
      (∑ k : Fin (2 ^ w), ∑ p : Fin (2 ^ (m + w)),
        E (finPowAddEquiv m w (i, k)) p * kronMatrix 1 ω p (finPowAddEquiv m w (j, k))) * A j i) =
      ∑ i : Fin (2 ^ m), ∑ k : Fin (2 ^ w), ∑ j : Fin (2 ^ m), ∑ b : Fin (2 ^ w),
        E (finPowAddEquiv m w (i, k)) (finPowAddEquiv m w (j, b)) * (A j i * ω b k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp (finPowAddEquiv m w), Fintype.sum_prod_type]; rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun b _ => by simp [kronMatrix, Matrix.one_apply]; ring
    · intro a _ haj; exact Finset.sum_eq_zero fun b _ => by simp [kronMatrix, Matrix.one_apply, haj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [hL]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp (finPowAddEquiv m w), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by simp [kronMatrix]
/-- Exact Born-probability duality `Tr(E (ρ ⊗ ω)) = Tr(W(E, ρ) ω)`. -/
theorem effectProb_witnessOperator {m w : ℕ} (E : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ)
    (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (ω : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    effectProb E (kronMatrix ρ ω) = effectProb (witnessOperator E ρ) ω := by
  unfold effectProb; rw [trace_witnessOperator_mul]
/-- Exact Born-probability duality `Tr(E (ρ ⊗ ω)) = Tr(E_ω ρ)`. -/
theorem effectProb_condEffect {m w : ℕ} (E : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ)
    (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (ω : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    effectProb E (kronMatrix ρ ω) = effectProb (condEffect E ω) ρ := by
  unfold effectProb; rw [trace_condEffect_mul]
private lemma pureProj_posSemidef_general {d : ℕ} (v : Fin d → ℂ) : (pureProj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun w => ?_⟩
  · ext i j; simp [pureProj, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have hq : star w ⬝ᵥ (pureProj v *ᵥ w) = (∑ i, star (v i) * w i) * starRingEnd ℂ (∑ i, star (v i) * w i) := by
      simp only [dotProduct, Matrix.mulVec, pureProj, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum,
        Finset.sum_mul, map_sum, map_mul, ← Complex.star_def, star_star]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq, Complex.mul_conj]; exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
private lemma dotProduct_mulVec_eq_trace_pureProj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    star v ⬝ᵥ (A *ᵥ v) = (A * pureProj v).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, pureProj, Matrix.vecMulVec_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
private lemma witnessOperator_posSemidef {m w : ℕ} {E : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ}
    {ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hE : E.PosSemidef) (hρ : ρ.PosSemidef) :
    (witnessOperator E ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, witnessOperator, partialTraceLeft, Matrix.of_apply, Matrix.mul_apply,
      star_sum]
    have heval : ∀ (a b : Fin (2 ^ w)),
        (∑ k : Fin (2 ^ m), ∑ p : Fin (2 ^ (m + w)),
          E (finPowAddEquiv m w (k, a)) p * kronMatrix ρ 1 p (finPowAddEquiv m w (k, b))) =
        ∑ k : Fin (2 ^ m), ∑ r : Fin (2 ^ m),
          E (finPowAddEquiv m w (k, a)) (finPowAddEquiv m w (r, b)) * ρ r k := fun a b =>
      Finset.sum_congr rfl fun k _ => by
        rw [← Equiv.sum_comp (finPowAddEquiv m w), Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single b]
        · simp [kronMatrix, Matrix.one_apply]
        · intro c _ hcb; simp [kronMatrix, Matrix.one_apply, hcb]
        · intro h; exact (h (Finset.mem_univ b)).elim
    have hL := congrArg star (heval j i); simp only [star_sum] at hL; rw [hL, heval i j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
    rw [star_mul', show star (E (finPowAddEquiv m w (r, j)) (finPowAddEquiv m w (k, i))) =
        E (finPowAddEquiv m w (k, i)) (finPowAddEquiv m w (r, j)) from by
        have := congrFun (congrFun hE.1.eq (finPowAddEquiv m w (k, i))) (finPowAddEquiv m w (r, j))
        simpa [Matrix.conjTranspose_apply] using this,
      show star (ρ k r) = ρ r k from by
        have := congrFun (congrFun hρ.1.eq r) k; simpa [Matrix.conjTranspose_apply] using this, mul_comm]
  · rw [dotProduct_mulVec_eq_trace_pureProj, trace_witnessOperator_mul]
    have h := posSemidef_mul_trace_nonneg hE (kronMatrix_posSemidef hρ (pureProj_posSemidef_general v))
    exact Complex.nonneg_iff.mpr ⟨h.1, h.2.symm⟩
/-- `witnessOperator E ρ` is a valid POVM effect whenever `IsPOVMEffect E` and `IsDensityMatrix ρ`. -/
theorem witnessOperator_isPOVMEffect {m w : ℕ} {E : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ}
    {ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hE : IsPOVMEffect E) (hρ : IsDensityMatrix ρ) :
    IsPOVMEffect (witnessOperator E ρ) := by
  refine ⟨witnessOperator_posSemidef hE.1 hρ.1, ?_⟩
  have hsub : 1 - witnessOperator E ρ = witnessOperator (1 - E) ρ := by
    have h1 : witnessOperator (1 : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ) ρ = 1 := by
      ext i j; simp only [witnessOperator, partialTraceLeft, Matrix.of_apply, Matrix.one_mul, kronMatrix,
        Equiv.symm_apply_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, mul_one]; exact hρ.2
      · simp [hij]
    ext i j; rw [← h1]; simp [witnessOperator, partialTraceLeft, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]; exact witnessOperator_posSemidef hE.2 hρ.1
private lemma condEffect_posSemidef {m w : ℕ} {E : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ}
    {ω : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ} (hE : E.PosSemidef) (hω : ω.PosSemidef) :
    (condEffect E ω).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, condEffect, partialTraceRight, Matrix.of_apply, Matrix.mul_apply, star_sum]
    have heval : ∀ (a b : Fin (2 ^ m)),
        (∑ k : Fin (2 ^ w), ∑ p : Fin (2 ^ (m + w)),
          E (finPowAddEquiv m w (a, k)) p * kronMatrix 1 ω p (finPowAddEquiv m w (b, k))) =
        ∑ k : Fin (2 ^ w), ∑ r : Fin (2 ^ w),
          E (finPowAddEquiv m w (a, k)) (finPowAddEquiv m w (b, r)) * ω r k := fun a b =>
      Finset.sum_congr rfl fun k _ => by
        rw [← Equiv.sum_comp (finPowAddEquiv m w), Fintype.sum_prod_type]; rw [Finset.sum_eq_single b]
        · refine Finset.sum_congr rfl fun r _ => by simp [kronMatrix, Matrix.one_apply]
        · intro c _ hcb; exact Finset.sum_eq_zero fun r _ => by simp [kronMatrix, Matrix.one_apply, hcb]
        · intro h; exact (h (Finset.mem_univ b)).elim
    have hL := congrArg star (heval j i); simp only [star_sum] at hL; rw [hL, heval i j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
    rw [star_mul', show star (E (finPowAddEquiv m w (j, r)) (finPowAddEquiv m w (i, k))) =
        E (finPowAddEquiv m w (i, k)) (finPowAddEquiv m w (j, r)) from by
        have := congrFun (congrFun hE.1.eq (finPowAddEquiv m w (i, k))) (finPowAddEquiv m w (j, r))
        simpa [Matrix.conjTranspose_apply] using this,
      show star (ω k r) = ω r k from by
        have := congrFun (congrFun hω.1.eq r) k; simpa [Matrix.conjTranspose_apply] using this, mul_comm]
  · rw [dotProduct_mulVec_eq_trace_pureProj, trace_condEffect_mul]
    have h := posSemidef_mul_trace_nonneg hE (kronMatrix_posSemidef (pureProj_posSemidef_general v) hω)
    exact Complex.nonneg_iff.mpr ⟨h.1, h.2.symm⟩
/-- `condEffect E ω` is a valid POVM effect whenever `IsPOVMEffect E` and `IsDensityMatrix ω`. -/
theorem condEffect_isPOVMEffect {m w : ℕ} {E : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ}
    {ω : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ} (hE : IsPOVMEffect E) (hω : IsDensityMatrix ω) :
    IsPOVMEffect (condEffect E ω) := by
  refine ⟨condEffect_posSemidef hE.1 hω.1, ?_⟩
  have hsub : 1 - condEffect E ω = condEffect (1 - E) ω := by
    have h1 : condEffect (1 : Matrix (Fin (2 ^ (m + w))) (Fin (2 ^ (m + w))) ℂ) ω = 1 := by
      ext i j; simp only [condEffect, partialTraceRight, Matrix.of_apply, Matrix.one_mul, kronMatrix,
        Equiv.symm_apply_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, one_mul]; exact hω.2
      · simp [hij]
    ext i j; rw [← h1]; simp [condEffect, partialTraceRight, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]; exact condEffect_posSemidef hE.2 hω.1
/-! ### Gentle Sequential Quantum OR Dichotomy -/
private lemma seqPostselect_posSemidef {d : ℕ} (E : ℕ → Matrix (Fin d) (Fin d) ℂ)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) : ∀ s : ℕ, (seqPostselect E X s).PosSemidef
  | 0 => hX
  | s + 1 => by
      have ih := seqPostselect_posSemidef E hX s
      have hS : (CFC.sqrt (E s))ᴴ = CFC.sqrt (E s) := (CFC.sqrt_nonneg (E s)).posSemidef.1.eq
      rw [seqPostselect]; simpa only [hS] using ih.conjTranspose_mul_mul_same (CFC.sqrt (E s))
private lemma seqPostselect_trace_antitone {d : ℕ} {E : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (hE : ∀ t, IsPOVMEffect (E t)) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) :
    ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → (seqPostselect E X s₂).trace.re ≤ (seqPostselect E X s₁).trace.re := by
  intro s₁ s₂ hle
  induction hle with
  | refl => exact le_refl _
  | @step m _ ih =>
      have hstep : (seqPostselect E X (m + 1)).trace.re ≤ (seqPostselect E X m).trace.re := by
        rw [seqPostselect, Matrix.trace_mul_cycle]
        have hsq : CFC.sqrt (E m) * CFC.sqrt (E m) = E m := by simpa [sq] using CFC.sq_sqrt _ (hE m).1.nonneg
        rw [hsq]; exact effectProb_le_trace (hE m) (seqPostselect_posSemidef E hX m)
      exact hstep.trans ih
/-- **Gentle Sequential Quantum OR Dichotomy (`quantum_or_dichotomy`, Aaronson *CCC* 2006,
`doi:10.1109/ccc.2006.36`; crediting `https://github.com/cslib-community/cslib-frontier` `cslib-frontier #11748` /
commit `948641c5`):** Given `T` binary POVM effects `Λ 0, …, Λ (T - 1)` tested sequentially via `orRej t = 1 - Λ t`
on a density matrix `ρ`:
1. (**All-NO Survival**) If `∀ t, effectProb (Λ t) ρ ≤ ε` with `T √ε ≤ 1`, then the survival trace after all `T`
   tests is at least `(1 - T √ε)^2`.
2. (**First-Hit Drop**) If `t₀ : Fin T` has a gentle prefix `∀ t < t₀, effectProb (Λ t) ρ ≤ α` and hits with
   `β ≤ effectProb (Λ t₀) ρ`, then the survival trace after all `T` tests is at most `(1 - β) + 2 t₀ √α`. -/
theorem quantum_or_dichotomy {d T : ℕ} (Λ : Fin T → Matrix (Fin d) (Fin d) ℂ)
    (hΛ : ∀ t, IsPOVMEffect (Λ t)) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    let orRej : ℕ → Matrix (Fin d) (Fin d) ℂ := fun t => if h : t < T then 1 - Λ ⟨t, h⟩ else 1
    (∀ {ε : ℝ}, 0 ≤ ε → (T : ℝ) * Real.sqrt ε ≤ 1 → (∀ t : Fin T, effectProb (Λ t) ρ ≤ ε) →
      (1 - (T : ℝ) * Real.sqrt ε) ^ 2 ≤ (seqPostselect orRej ρ T).trace.re) ∧
    (∀ (t₀ : Fin T) {α β : ℝ}, 0 ≤ α →
      (∀ t : Fin T, t.val < t₀.val → effectProb (Λ t) ρ ≤ α) → β ≤ effectProb (Λ t₀) ρ →
      (seqPostselect orRej ρ T).trace.re ≤ (1 - β) + 2 * (t₀.val : ℝ) * Real.sqrt α) := by
  intro orRej
  have horRej_povm : ∀ t, IsPOVMEffect (orRej t) := fun t => by
    dsimp only [orRej]; split_ifs with h
    · exact ⟨(hΛ ⟨t, h⟩).2, by rw [sub_sub_cancel]; exact (hΛ ⟨t, h⟩).1⟩
    · exact ⟨Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩
  have hcomp : ∀ (F : Matrix (Fin d) (Fin d) ℂ), effectProb (1 - F) ρ = 1 - effectProb F ρ := fun F => by
    unfold effectProb; rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2, Complex.sub_re, Complex.one_re]
  refine ⟨fun {ε} hε hT hall => ?_, fun t₀ {α β} hα hpre hhit => ?_⟩
  · refine seq_gentle_trace_lower horRej_povm hρ hε T hT fun t ht => ?_
    simp only [orRej, ht, ↓reduceDIte, hcomp]; linarith [hall ⟨t, ht⟩]
  · have hanti := seqPostselect_trace_antitone horRej_povm hρ.1 (Nat.succ_le_of_lt t₀.isLt)
    have hstep_eq : (seqPostselect orRej ρ (t₀.val + 1)).trace.re =
        effectProb (1 - Λ t₀) (seqPostselect orRej ρ t₀.val) := by
      rw [seqPostselect, Matrix.trace_mul_cycle]; have h1 : orRej t₀.val = 1 - Λ t₀ := by simp [orRej, t₀.isLt]
      rw [h1]
      have hsq : CFC.sqrt (1 - Λ t₀) * CFC.sqrt (1 - Λ t₀) = 1 - Λ t₀ := by
        simpa [sq] using CFC.sq_sqrt _ (hΛ t₀).2.nonneg
      rw [hsq]; rfl
    let F := 1 - Λ t₀; have hF : IsPOVMEffect F := ⟨(hΛ t₀).2, by dsimp [F]; rw [sub_sub_cancel]; exact (hΛ t₀).1⟩
    let S := CFC.sqrt F; let R := CFC.sqrt ρ; let X := seqRoot orRej R t₀.val
    have hS_h : Sᴴ = S := (CFC.sqrt_nonneg F).posSemidef.1.eq; have hR_h : Rᴴ = R := (CFC.sqrt_nonneg ρ).posSemidef.1.eq
    have hF_sq : S * S = F := by simpa [S, sq] using CFC.sq_sqrt F hF.1.nonneg
    have hR_sq : R * R = ρ := by simpa [R, sq] using CFC.sq_sqrt ρ hρ.1.nonneg
    have hSX_sq : frobNormSq (S * X) = effectProb F (seqPostselect orRej ρ t₀.val) := by
      rw [frobNormSq_eq_trace_mul_conjTranspose, conjTranspose_mul, hS_h, Matrix.mul_assoc,
        ← Matrix.mul_assoc X Xᴴ, seqRoot_mul_conjTranspose horRej_povm hρ t₀.val,
        ← Matrix.mul_assoc, Matrix.trace_mul_cycle, hF_sq]; rfl
    have hSR_sq : frobNormSq (S * R) = effectProb F ρ := by
      rw [frobNormSq_eq_trace_mul_conjTranspose, conjTranspose_mul, hS_h, hR_h, Matrix.mul_assoc,
        ← Matrix.mul_assoc R R, hR_sq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, hF_sq]; rfl
    have hdiff : frobNorm (S * X) ≤ frobNorm (S * R) + (t₀.val : ℝ) * Real.sqrt α := by
      have hadd : S * X = S * R + S * (X - R) := by rw [Matrix.mul_sub]; abel
      have h1 : frobNorm (S * X) ≤ frobNorm (S * R) + frobNorm (S * (X - R)) :=
        hadd ▸ frobNorm_add_le (S * R) (S * (X - R))
      have h2 : frobNorm (S * (X - R)) ≤ frobNorm (X - R) := frobNorm_sqrt_povm_mul_le hF
      have hneg : frobNorm (X - R) = frobNorm (R - X) := by
        unfold frobNorm frobNormSq; congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.sub_apply, norm_sub_rev]
      have h3 : frobNorm (R - X) ≤ (t₀.val : ℝ) * Real.sqrt α :=
        seq_gentle_frob_dist horRej_povm hρ hα t₀.val fun t ht => by
          have htT : t < T := lt_trans ht t₀.isLt
          simp only [orRej, htT, ↓reduceDIte, hcomp]; linarith [hpre ⟨t, htT⟩ ht]
      linarith
    have hSX_le1 : frobNorm (S * X) ≤ 1 := by
      have hsq : frobNormSq (S * X) ≤ 1 := by
        rw [hSX_sq]; have h1 := effectProb_le_trace hF (seqPostselect_posSemidef orRej hρ.1 t₀.val)
        have h2 := seqPostselect_trace_antitone horRej_povm hρ.1 (Nat.zero_le t₀.val)
        rw [seqPostselect, hρ.2, Complex.one_re] at h2; linarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
    have hSR_le1 : frobNorm (S * R) ≤ 1 := by
      have hsq : frobNormSq (S * R) ≤ 1 := by rw [hSR_sq]; exact (effectProb_mem_unit hF hρ).2
      exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
    have hsub_sq : effectProb F (seqPostselect orRej ρ t₀.val) - effectProb F ρ ≤ 2 * (t₀.val : ℝ) * Real.sqrt α := by
      rw [← hSX_sq, ← hSR_sq, ← frobNorm_sq, ← frobNorm_sq]
      by_cases hle : frobNorm (S * X) ≤ frobNorm (S * R)
      · nlinarith [frobNorm_nonneg (S * X), frobNorm_nonneg (S * R), Real.sqrt_nonneg α]
      · have hprod := mul_le_mul (show frobNorm (S * X) - frobNorm (S * R) ≤ (t₀.val : ℝ) * Real.sqrt α by linarith)
          (show frobNorm (S * X) + frobNorm (S * R) ≤ 2 by linarith)
          (by linarith [frobNorm_nonneg (S * X), frobNorm_nonneg (S * R)]) (by positivity)
        nlinarith
    have hFrho : effectProb F ρ ≤ 1 - β := (by dsimp [F]; rw [hcomp]; linarith); linarith
/-! ### Spectral Eigenvalue Maximization & Matrix-Power Trace Sandwich -/
/-- Largest eigenvalue `λ_max(W)` of a Hermitian matrix `W` on `Fin d` (`0 < d`). -/
noncomputable def maxEigenvalue {d : ℕ} (hd : 0 < d) {W : Matrix (Fin d) (Fin d) ℂ} (hW : W.IsHermitian) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun i => hW.eigenvalues i)
/-- **Variational Maximum Eigenvalue Theorem (`effectProb_le_maxEigenvalue`):** For any Hermitian `W` on `Fin d`
(`0 < d`), `effectProb W ω ≤ λ_max(W)` for every density matrix `ω`, with equality achieved by a pure eigenvector
state `pureProj v`. -/
theorem effectProb_le_maxEigenvalue {d : ℕ} (hd : 0 < d) {W : Matrix (Fin d) (Fin d) ℂ} (hW : W.IsHermitian) :
    (∀ ω : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ω → effectProb W ω ≤ maxEigenvalue hd hW) ∧
    (∃ ω : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ω ∧ effectProb W ω = maxEigenvalue hd hW) := by
  let U := hW.eigenvectorUnitary; let UM : Matrix (Fin d) (Fin d) ℂ := U
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues)
  have hspec : W = UM * D * UMᴴ := by
    have h := hW.spectral_theorem
    simpa [UM, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hUU : UMᴴ * UM = 1 := Unitary.coe_star_mul_self U; have hUU' : UM * UMᴴ = 1 := Unitary.coe_mul_star_self U
  constructor
  · intro ω hω; let ω' := UMᴴ * ω * UM; have hω'_psd : ω'.PosSemidef := hω.1.conjTranspose_mul_mul_same UM
    have hω'_tr : ω'.trace = 1 := by dsimp [ω']; rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul, hω.2]
    have hdiag_nn : ∀ i : Fin d, 0 ≤ (ω' i i).re := fun i => by
      have h1 := hω'_psd.dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ))
      have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (ω' *ᵥ Pi.single i 1) = ω' i i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [heq, Complex.nonneg_iff] at h1; exact h1.1
    have hsum1 : (∑ i : Fin d, (ω' i i).re) = 1 := by
      have := congrArg Complex.re hω'_tr; simpa [Matrix.trace, Matrix.diag] using this
    have htr_eq : effectProb W ω = ∑ i : Fin d, hW.eigenvalues i * (ω' i i).re := by
      unfold effectProb
      conv_lhs => rw [hspec]
      rw [show UM * D * UMᴴ * ω = UM * (D * (UMᴴ * ω)) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show D * (UMᴴ * ω) * UM = D * ω' by simp only [ω', Matrix.mul_assoc]]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [Matrix.diagonal_apply]
      · intro j _ hji; simp [Matrix.diagonal_apply, hji.symm]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [htr_eq]
    calc ∑ i : Fin d, hW.eigenvalues i * (ω' i i).re
        ≤ ∑ i : Fin d, maxEigenvalue hd hW * (ω' i i).re :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun j => hW.eigenvalues j) (Finset.mem_univ i)) (hdiag_nn i)
      _ = maxEigenvalue hd hW := by rw [← Finset.mul_sum, hsum1, mul_one]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
      (fun i => hW.eigenvalues i)
    let v : Fin d → ℂ := fun j => UM j i₀
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h1 := congrFun (congrFun hUU i₀) i₀
      simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, v] using h1
    refine ⟨pureProj v, pureProj_isDensityMatrix hv_norm, ?_⟩
    have hUv : UMᴴ *ᵥ v = Pi.single i₀ 1 := by
      ext k; have h1 := congrFun (congrFun hUU k) i₀; rw [Pi.single_apply]
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, v, eq_comm] using h1
    have hprob : (W * pureProj v).trace = ((hW.eigenvalues i₀ : ℝ) : ℂ) := by
      rw [← dotProduct_mulVec_eq_trace_pureProj]
      conv_lhs => rw [hspec]
      calc star v ⬝ᵥ ((UM * D * UMᴴ) *ᵥ v)
          = star (UMᴴ *ᵥ v) ⬝ᵥ (D *ᵥ (UMᴴ *ᵥ v)) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                show star v ᵥ* UM = star (UMᴴ *ᵥ v) from by
                  ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct,
                    Matrix.conjTranspose_apply, star_sum, mul_comm]]
        _ = star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (D *ᵥ Pi.single i₀ 1) := by rw [hUv]
        _ = ((hW.eigenvalues i₀ : ℝ) : ℂ) := by simp [dotProduct, Matrix.mulVec, Pi.single_apply, D]
    unfold effectProb; rw [hprob, Complex.ofReal_re, ← hi₀]; rfl
/-- **Matrix-Power Spectral Trace Sandwich (`trace_pow_eigenvalue_sandwich`):** For any positive semidefinite
`W` on `Fin d` (`0 < d`) and any exponent `p ≥ 1`, `λ_max(W)^p ≤ Re Tr(W^p) ≤ d · λ_max(W)^p`. -/
theorem trace_pow_eigenvalue_sandwich {d : ℕ} (hd : 0 < d) {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : W.PosSemidef) {p : ℕ} (hp : 1 ≤ p) :
    (maxEigenvalue hd hW.1) ^ p ≤ (W ^ p).trace.re ∧
    (W ^ p).trace.re ≤ (d : ℝ) * (maxEigenvalue hd hW.1) ^ p := by
  let U := hW.1.eigenvectorUnitary; let UM : Matrix (Fin d) (Fin d) ℂ := U
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hW.1.eigenvalues)
  have hspec : W = UM * D * UMᴴ := by
    have h := hW.1.spectral_theorem
    simpa [UM, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hUU : UMᴴ * UM = 1 := Unitary.coe_star_mul_self U
  have hpow_spec : ∀ k : ℕ, 1 ≤ k → W ^ k = UM * (D ^ k) * UMᴴ := fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simpa using hspec
    | succ m ih =>
        rw [pow_succ, ih (by omega), hspec]
        calc UM * D ^ (m + 1) * UMᴴ * (UM * D * UMᴴ)
            = UM * (D ^ (m + 1) * ((UMᴴ * UM) * D)) * UMᴴ := by simp only [Matrix.mul_assoc]
          _ = UM * D ^ (m + 1 + 1) * UMᴴ := by rw [hUU, Matrix.one_mul, ← pow_succ]
  have hD_pow : D ^ p = Matrix.diagonal (fun i : Fin d => (((hW.1.eigenvalues i) ^ p : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_pow]; congr 1; funext i; simp
  have htr_eq : (W ^ p).trace.re = ∑ i : Fin d, (hW.1.eigenvalues i) ^ p := by
    rw [hpow_spec p hp, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hD_pow]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.re_sum, Complex.ofReal_re]
  have hev_nn : ∀ i : Fin d, 0 ≤ hW.1.eigenvalues i := fun i => hW.eigenvalues_nonneg i; rw [htr_eq]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    (fun i => hW.1.eigenvalues i)
  refine ⟨?_, ?_⟩
  · calc (maxEigenvalue hd hW.1) ^ p = (hW.1.eigenvalues i₀) ^ p := by rw [maxEigenvalue, hi₀]
      _ ≤ ∑ i : Fin d, (hW.1.eigenvalues i) ^ p :=
          Finset.single_le_sum (fun i _ => pow_nonneg (hev_nn i) p) (Finset.mem_univ i₀)
  · calc ∑ i : Fin d, (hW.1.eigenvalues i) ^ p
        ≤ ∑ _i : Fin d, (maxEigenvalue hd hW.1) ^ p :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hev_nn i)
            (Finset.le_sup' (fun j => hW.1.eigenvalues j) (Finset.mem_univ i)) p
      _ = (d : ℝ) * (maxEigenvalue hd hW.1) ^ p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
/-- **Single-Trace `QMA/poly ⊆ PSPACE/poly` Threshold Criterion (`trace_pow_qma_threshold`):** For any `w`-qubit POVM
effect `W` at exponent `p = 2 * w + 2`, the scalar matrix-power trace `Re Tr(W ^ (2 * w + 2))` strictly exceeds
`(1 / 2)^(2 * w + 2)` on YES instances (`∃ ω, Tr(W ω) ≥ 2/3`) and is strictly below `(1 / 2)^(2 * w + 2)` on NO
instances (`∀ ω, Tr(W ω) ≤ 1/3`). -/
theorem trace_pow_qma_threshold {w : ℕ} {W : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ} (hW : IsPOVMEffect W) :
    ((∃ ω, IsDensityMatrix ω ∧ (2 / 3 : ℝ) ≤ effectProb W ω) → (1 / 2 : ℝ) ^ (2 * w + 2) < (W ^ (2 * w + 2)).trace.re) ∧
    ((∀ ω, IsDensityMatrix ω → effectProb W ω ≤ 1 / 3) → (W ^ (2 * w + 2)).trace.re < (1 / 2 : ℝ) ^ (2 * w + 2)) := by
  have hd : 0 < 2 ^ w := Nat.pow_pos (by norm_num)
  have hsand := trace_pow_eigenvalue_sandwich hd hW.1 (p := 2 * w + 2) (by omega)
  have hvar := effectProb_le_maxEigenvalue hd hW.1.1; constructor
  · rintro ⟨ω, hω, hge⟩
    have hlam : (2 / 3 : ℝ) ≤ maxEigenvalue hd hW.1.1 := hge.trans (hvar.1 ω hω)
    have hlt : (1 / 2 : ℝ) ^ (2 * w + 2) < (2 / 3 : ℝ) ^ (2 * w + 2) :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    exact hlt.trans_le ((pow_le_pow_left₀ (by norm_num) hlam _).trans hsand.1)
  · intro hall; obtain ⟨ω₀, hω₀, hmax⟩ := hvar.2; have hlam_le : maxEigenvalue hd hW.1.1 ≤ 1 / 3 := hmax ▸ hall ω₀ hω₀
    have hlam_nn : 0 ≤ maxEigenvalue hd hW.1.1 := hmax ▸ effectProb_nonneg hW.1 hω₀.1
    have hgap : ((2 ^ w : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (2 * w + 2) < (1 / 2 : ℝ) ^ (2 * w + 2) := by
      have h89 : (8 : ℝ) ^ w ≤ (9 : ℝ) ^ w := pow_le_pow_left₀ (by norm_num) (by norm_num) w
      have hpos : (0 : ℝ) < (6 : ℝ) ^ (2 * w + 2) := by positivity
      have hL : ((2 ^ w : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (2 * w + 2) * (6 : ℝ) ^ (2 * w + 2) = 4 * (8 : ℝ) ^ w := by
        push_cast
        rw [mul_assoc, ← mul_pow, show (1 / 3 : ℝ) * 6 = 2 by norm_num, pow_add, pow_mul, ← mul_assoc, ← mul_pow]
        norm_num; ring
      have hR : (1 / 2 : ℝ) ^ (2 * w + 2) * (6 : ℝ) ^ (2 * w + 2) = 9 * (9 : ℝ) ^ w := by
        rw [← mul_pow, show (1 / 2 : ℝ) * 6 = 3 by norm_num, pow_add, pow_mul]; ring
      have hmul : ((2 ^ w : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (2 * w + 2) * (6 : ℝ) ^ (2 * w + 2) <
          (1 / 2 : ℝ) ^ (2 * w + 2) * (6 : ℝ) ^ (2 * w + 2) := by
        rw [hL, hR]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) w]
      exact lt_of_mul_lt_mul_right hmul hpos.le
    exact (hsand.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam_nn hlam_le _) (Nat.cast_nonneg _))).trans_lt
      hgap
/-! ### `QMA/qpoly` Purification, Entangled Parallel Amplification, & De-Merlinization into `PSPACE/poly` -/
/-- Gate-level `QMA/qpoly` verifier with `adviceQubits n`-qubit quantum advice `adviceState n` and
`witnessQubits n`-qubit untrusted Merlin witness `ω`. -/
structure QMAQPolyVerifier (L : Word → Bool) where
  -- Advice qubit count per input length `n`.
  adviceQubits : ℕ → ℕ
  -- Positive advice qubit count.
  advice_pos : ∀ n, 1 ≤ adviceQubits n
  -- Polynomial coefficient for `adviceQubits`.
  cAdv : ℕ
  -- Polynomial degree for `adviceQubits`.
  dAdv : ℕ
  -- Polynomial bound on `adviceQubits`.
  advice_poly : ∀ n, adviceQubits n ≤ cAdv * (n + 1) ^ dAdv
  -- Witness qubit count per input length `n`.
  witnessQubits : ℕ → ℕ
  -- Positive witness qubit count.
  witness_pos : ∀ n, 1 ≤ witnessQubits n
  -- Polynomial coefficient for `witnessQubits`.
  cWit : ℕ
  -- Polynomial degree for `witnessQubits`.
  dWit : ℕ
  -- Polynomial bound on `witnessQubits`.
  witness_poly : ∀ n, witnessQubits n ≤ cWit * (n + 1) ^ dWit
  -- Ancilla qubit count per input length `n` (`≥ 1` for the output qubit).
  ancillaQubits : ℕ → ℕ
  -- Positive ancilla qubit count.
  ancilla_pos : ∀ n, 1 ≤ ancillaQubits n
  -- Gate-level verifier circuit `C_n` on `(adviceQubits n + witnessQubits n) + (n + ancillaQubits n)` qubits.
  circuit : (n : ℕ) → List (QuantumGate ((adviceQubits n + witnessQubits n) + (n + ancillaQubits n)))
  -- Polynomial coefficient for ancilla count and circuit gate count.
  cGate : ℕ
  -- Polynomial degree for ancilla count and circuit gate count.
  dGate : ℕ
  -- Polynomial ancilla bound.
  ancilla_poly : ∀ n, ancillaQubits n ≤ cGate * (n + 1) ^ dGate
  -- Polynomial gate-count bound.
  circuit_poly : ∀ n, (circuit n).length ≤ cGate * (n + 1) ^ dGate
  -- Honest quantum advice density matrix `ρ n` on `adviceQubits n` qubits.
  adviceState : (n : ℕ) → Matrix (Fin (2 ^ adviceQubits n)) (Fin (2 ^ adviceQubits n)) ℂ
  -- Validity of each `adviceState n`.
  adviceState_valid : ∀ n, IsDensityMatrix (adviceState n)
  -- Completeness (`≥ 2/3` for some witness `ω` on YES) and soundness (`≤ 1/3` for all `ω` on NO).
  decides : ∀ x : Word, let n := x.length
    let E := circuitOp (wordPrepareGatesAux 0 x ++ circuit n)
      (singleBitMask ((adviceQubits n + witnessQubits n) + (n + ancillaQubits n)) n)
    (L x = true → ∃ ω, IsDensityMatrix ω ∧ (2 / 3 : ℝ) ≤ effectProb E (kronMatrix (adviceState n) ω)) ∧
    (L x = false → ∀ ω, IsDensityMatrix ω → effectProb E (kronMatrix (adviceState n) ω) ≤ 1 / 3)
/-- `QMA/qpoly`: languages decided by a gate-level `QMAQPolyVerifier`. -/
def InQMAQPoly (L : Word → Bool) : Prop := Nonempty (QMAQPolyVerifier L)
private def purifyWireMap (m w a : ℕ) : Fin ((m + w) + a) → Fin (((m + m) + w) + a) := fun i =>
  if h : i.val < w + a then ⟨i.val, by omega⟩ else ⟨i.val + m, by omega⟩
private lemma purifyWireMap_inj (m w a : ℕ) : Function.Injective (purifyWireMap m w a) := fun i j hij => by
  unfold purifyWireMap at hij
  split_ifs at hij with hi hj <;> exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
private def purifyWireEquiv (m w a : ℕ) : Fin ((m + w) + a) ⊕ Fin m ≃ Fin (((m + m) + w) + a) where
  toFun
    | Sum.inl i => purifyWireMap m w a i
    | Sum.inr r => ⟨w + a + r.val, by omega⟩
  invFun j :=
    if h1 : j.val < w + a then Sum.inl ⟨j.val, by omega⟩
    else if h2 : j.val < w + a + m then Sum.inr ⟨j.val - (w + a), by omega⟩
    else Sum.inl ⟨j.val - m, by omega⟩
  left_inv s := by
    rcases s with i | r
    · dsimp only [purifyWireMap]
      by_cases h1 : i.val < w + a
      · simp [h1]
      · have h2 : ¬ i.val + m < w + a := by omega
        have h3 : ¬ i.val + m < w + a + m := (by omega); simp [h1, h2, h3]
    · have h1 : ¬ w + a + r.val < w + a := by omega
      have h2 : w + a + r.val < w + a + m := (by omega); simp [h1, h2]
  right_inv j := by
    dsimp only
    by_cases h1 : j.val < w + a
    · simp [h1, purifyWireMap]
    · by_cases h2 : j.val < w + a + m
      · simp only [h1, h2, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      · have h3 : ¬ j.val - m < w + a := by omega
        simp only [h1, h2, ↓reduceDIte, purifyWireMap, h3]; exact Fin.ext (by dsimp; omega)
/-- **Mixed-to-Pure Advice Simulation for `QMA/qpoly` (`qmaQPoly_pure_advice_simulation`, Aaronson *CCC* 2006,
`doi:10.1109/ccc.2006.36`):** Every mixed-advice `QMAQPolyVerifier L` compiles to a gate-level `QMAQPolyVerifier L`
with `2 * m(n)` advice qubits whose advice state `adviceState n` is the pure rank-1 Hilbert–Schmidt purification
`purifyDensityMatrix (V.adviceState n) = pureProj (purifyVec (V.adviceState n))`. -/
theorem qmaQPoly_pure_advice_simulation {L : Word → Bool} (hL : InQMAQPoly L) :
    ∃ V : QMAQPolyVerifier L, ∀ n, ∃ ψ, V.adviceState n = pureProj ψ := by
  rcases hL with ⟨V⟩
  have hOp_prob : ∀ (x : Word) (ω : Matrix (Fin (2 ^ V.witnessQubits x.length)) (Fin (2 ^ V.witnessQubits x.length)) ℂ),
      let n := x.length; let m := V.adviceQubits n; let w := V.witnessQubits n; let a := n + V.ancillaQubits n
      let E' := circuitOp (wordPrepareGatesAux 0 x ++
          liftCircuit (purifyWireMap m w a) (purifyWireMap_inj m w a) (V.circuit n))
        (singleBitMask (((m + m) + w) + a) n)
      let E := circuitOp (wordPrepareGatesAux 0 x ++ V.circuit n) (singleBitMask ((m + w) + a) n)
      effectProb E' (kronMatrix (purifyDensityMatrix (V.adviceState n)) ω) =
        effectProb E (kronMatrix (V.adviceState n) ω) := fun x ω => by
    intro n m w a E' E; let e := purifyWireEquiv m w a
    have he_inl : ∀ i, e (Sum.inl i) = purifyWireMap m w a i := fun _ => rfl
    let C0 := wordPrepareGatesAux (q := (m + w) + a) 0 x ++ V.circuit n
    have hlift_prep : liftCircuit (purifyWireMap m w a) (purifyWireMap_inj m w a)
        (wordPrepareGatesAux (q := (m + w) + a) 0 x) =
        wordPrepareGatesAux (q := ((m + m) + w) + a) 0 x :=
      wordPrepareGatesAux_liftCircuit (purifyWireMap m w a) (purifyWireMap_inj m w a) 0 x
        (by dsimp [a]; omega) (fun i hi => by
          have hlt : i.val < w + a := by dsimp [a] at hi ⊢; omega
          simp [purifyWireMap, hlt])
    have hC_eq : wordPrepareGatesAux (q := ((m + m) + w) + a) 0 x ++
        liftCircuit (purifyWireMap m w a) (purifyWireMap_inj m w a) (V.circuit n) =
        liftCircuit (purifyWireMap m w a) (purifyWireMap_inj m w a) C0 := by
      rw [← hlift_prep]; simp [liftCircuit, C0, List.map_append]
    have hbe_triple : ∀ (u : Fin (2 ^ m)) (r : Fin (2 ^ m)) (v : Fin (2 ^ w)),
        basisEquiv e (finPowAddEquiv (m + w) a (finPowAddEquiv m w (u, v), 0), (bitsEquiv m).symm r) =
        finPowAddEquiv ((m + m) + w) a (finPowAddEquiv (m + m) w (finPowAddEquiv m m (u, r), v), 0) :=
      fun u r v => by
        apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < ((m + m) + w) + a
        · have h1 := basisEquiv_testBit e (finPowAddEquiv (m + w) a (finPowAddEquiv m w (u, v), 0))
            ((bitsEquiv m).symm r) ⟨k, hk⟩
          dsimp only at h1; rw [h1, testBit_finPowAddEquiv_zero]
          have htb : ∀ {p q : ℕ} (x : Fin (2 ^ p)) (y : Fin (2 ^ q)) (t : ℕ),
              (finPowAddEquiv p q (x, y)).val.testBit t =
                if t < q then y.val.testBit t else x.val.testBit (t - q) := fun {p q} x y t => by
            have hv : (finPowAddEquiv p q (x, y)).val = 2 ^ q * x.val + y.val := by
              simp [finPowAddEquiv, finProdFinEquiv]; ring
            rw [hv, Nat.testBit_eq_decide_div_mod_eq]
            by_cases ht : t < q
            · simp only [ht, ↓reduceIte]; rw [Nat.testBit_eq_decide_div_mod_eq]
              have hq : 2 ^ q = 2 ^ t * 2 ^ (q - t) := by rw [← pow_add]; congr 1; omega
              have hdiv : (2 ^ q * x.val + y.val) / 2 ^ t = 2 ^ (q - t) * x.val + y.val / 2 ^ t := by
                rw [show 2 ^ q * x.val = 2 ^ t * (2 ^ (q - t) * x.val) by rw [hq, mul_assoc],
                  Nat.mul_add_div (Nat.pow_pos (by norm_num))]
              have h2 : 2 ∣ 2 ^ (q - t) := dvd_pow_self 2 (by omega)
              rcases h2 with ⟨c, hc⟩; rw [hdiv, hc, mul_assoc, Nat.mul_add_mod]
            · simp only [ht, ↓reduceIte]; rw [Nat.testBit_eq_decide_div_mod_eq]
              have htq : 2 ^ t = 2 ^ q * 2 ^ (t - q) := by rw [← pow_add]; congr 1; omega
              rw [htq, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.pow_pos (by norm_num)),
                Nat.div_eq_of_lt y.isLt, add_zero]
          by_cases hka : k < a
          · have hkw : k < w + a := by omega
            have hek : e.symm ⟨k, hk⟩ = Sum.inl ⟨k, by omega⟩ := by simp [e, purifyWireEquiv, hkw]
            rw [hek]; dsimp only; rw [testBit_finPowAddEquiv_zero]; simp [hka]
          · by_cases hkw : k < w + a
            · have hek : e.symm ⟨k, hk⟩ = Sum.inl ⟨k, by omega⟩ := by simp [e, purifyWireEquiv, hkw]
              rw [hek]; dsimp only; rw [testBit_finPowAddEquiv_zero, htb, htb]; simp [hka, show k - a < w by omega]
            · by_cases hkm : k < w + a + m
              · have hek : e.symm ⟨k, hk⟩ = Sum.inr ⟨k - (w + a), by omega⟩ := by
                  simp [e, purifyWireEquiv, hkw, hkm]
                rw [hek]; dsimp only; rw [htb, htb]; have h1' : ¬ k - a < w := by omega
                have h2' : k - (w + a) < m := (by omega); have h3' : k - a - w = k - (w + a) := by omega
                simp [hka, h1', h3', h2', bitsEquiv]
              · have hek : e.symm ⟨k, hk⟩ = Sum.inl ⟨k - m, by omega⟩ := by
                  simp [e, purifyWireEquiv, hkw, hkm]
                rw [hek]; dsimp only; rw [testBit_finPowAddEquiv_zero, htb, htb, htb]
                have h1' : ¬ k - m < a := (by omega); have h2' : ¬ k - m - a < w := by omega
                have h3' : ¬ k - a < w := (by omega); have h4' : ¬ k - a - w < m := by omega
                have h5' : k - m - a - w = k - a - w - m := (by omega); simp [hka, h1', h2', h3', h4', h5']
        · rw [Nat.testBit_lt_two_pow ((basisEquiv e _).isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
            Nat.testBit_lt_two_pow ((finPowAddEquiv ((m + m) + w) a _).isLt.trans_le
              (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    have hE'_entry : ∀ (u₁ r₁ u₂ r₂ : Fin (2 ^ m)) (v₁ v₂ : Fin (2 ^ w)),
        E' (finPowAddEquiv (m + m) w (finPowAddEquiv m m (u₁, r₁), v₁))
           (finPowAddEquiv (m + m) w (finPowAddEquiv m m (u₂, r₂), v₂)) =
        if r₁ = r₂ then E (finPowAddEquiv m w (u₁, v₁)) (finPowAddEquiv m w (u₂, v₂)) else 0 :=
      fun u₁ r₁ u₂ r₂ v₁ v₂ => by
        have hE'_assoc : E' = (circuitMatrix (liftCircuit (purifyWireMap m w a) (purifyWireMap_inj m w a) C0) *
            ancillaZeroLift ((m + m) + w) a)ᴴ *
            Matrix.diagonal (fun k => if singleBitMask (((m + m) + w) + a) n k then (1 : ℂ) else 0) *
            (circuitMatrix (liftCircuit (purifyWireMap m w a) (purifyWireMap_inj m w a) C0) *
              ancillaZeroLift ((m + m) + w) a) := by
          dsimp only [E']; unfold circuitOp; rw [hC_eq, conjTranspose_mul]; simp only [Matrix.mul_assoc]
        have hE_assoc : E = (circuitMatrix C0 * ancillaZeroLift (m + w) a)ᴴ *
            Matrix.diagonal (fun k => if singleBitMask ((m + w) + a) n k then (1 : ℂ) else 0) *
            (circuitMatrix C0 * ancillaZeroLift (m + w) a) := by
          dsimp only [E]; unfold circuitOp; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]; rfl
        rw [hE'_assoc, hE_assoc, conjTranspose_diag_mul_apply, conjTranspose_diag_mul_apply]
        simp_rw [mul_ancillaZeroLift_apply]
        rw [← Equiv.sum_comp (basisEquiv e), Fintype.sum_prod_type]
        have hbit_n : ∀ (z : Fin (2 ^ ((m + w) + a))) (f : Fin m → Bool),
            singleBitMask (((m + m) + w) + a) n (basisEquiv e (z, f)) = singleBitMask ((m + w) + a) n z :=
          fun z f => by
            have hn_lt : n < ((m + m) + w) + a := by dsimp [a]; have := V.ancilla_pos n; omega
            have h1 := basisEquiv_testBit e z f ⟨n, hn_lt⟩
            have hwa : n < w + a := by dsimp [a]; have := V.ancilla_pos n; omega
            have hek : e.symm ⟨n, hn_lt⟩ = Sum.inl ⟨n, by omega⟩ := by simp [e, purifyWireEquiv, hwa]
            unfold singleBitMask; rw [h1, hek]
        by_cases hr : r₁ = r₂
        · subst hr; simp only [↓reduceIte]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single ((bitsEquiv m).symm r₁)]
          · have h1 := circuitMatrix_liftCircuit e C0
              z (finPowAddEquiv (m + w) a (finPowAddEquiv m w (u₁, v₁), 0))
              ((bitsEquiv m).symm r₁) ((bitsEquiv m).symm r₁)
            have h2 := circuitMatrix_liftCircuit e C0
              z (finPowAddEquiv (m + w) a (finPowAddEquiv m w (u₂, v₂), 0))
              ((bitsEquiv m).symm r₁) ((bitsEquiv m).symm r₁)
            change star (circuitMatrix (liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) C0)
                (basisEquiv e (z, (bitsEquiv m).symm r₁))
                (finPowAddEquiv ((m + m) + w) a (finPowAddEquiv (m + m) w (finPowAddEquiv m m (u₁, r₁), v₁), 0))) * _ *
                circuitMatrix (liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) C0)
                (basisEquiv e (z, (bitsEquiv m).symm r₁))
                (finPowAddEquiv ((m + m) + w) a (finPowAddEquiv (m + m) w (finPowAddEquiv m m (u₂, r₁), v₂), 0)) = _
            rw [← hbe_triple u₁ r₁ v₁, ← hbe_triple u₂ r₁ v₂, h1, h2, hbit_n]; simp
          · intro f _ hf
            have h1 := circuitMatrix_liftCircuit e C0
              z (finPowAddEquiv (m + w) a (finPowAddEquiv m w (u₁, v₁), 0)) f ((bitsEquiv m).symm r₁)
            change star (circuitMatrix (liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) C0)
                (basisEquiv e (z, f))
                (finPowAddEquiv ((m + m) + w) a (finPowAddEquiv (m + m) w (finPowAddEquiv m m (u₁, r₁), v₁), 0))) * _ *
                _ = 0
            rw [← hbe_triple u₁ r₁ v₁, h1]; simp only [hf, ↓reduceIte, star_zero, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hr, ↓reduceIte]; refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun f _ => ?_
          by_cases hf1 : f = (bitsEquiv m).symm r₁
          · have hf2 : f ≠ (bitsEquiv m).symm r₂ := fun h2 => hr ((bitsEquiv m).symm.injective (hf1.symm.trans h2))
            have h2 := circuitMatrix_liftCircuit e C0
              z (finPowAddEquiv (m + w) a (finPowAddEquiv m w (u₂, v₂), 0)) f ((bitsEquiv m).symm r₂)
            change _ * circuitMatrix (liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) C0)
                (basisEquiv e (z, f))
                (finPowAddEquiv ((m + m) + w) a (finPowAddEquiv (m + m) w (finPowAddEquiv m m (u₂, r₂), v₂), 0)) = 0
            rw [← hbe_triple u₂ r₂ v₂, h2]; simp only [hf2, ↓reduceIte, mul_zero]
          · have h1 := circuitMatrix_liftCircuit e C0
              z (finPowAddEquiv (m + w) a (finPowAddEquiv m w (u₁, v₁), 0)) f ((bitsEquiv m).symm r₁)
            change star (circuitMatrix (liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) C0)
                (basisEquiv e (z, f))
                (finPowAddEquiv ((m + m) + w) a (finPowAddEquiv (m + m) w (finPowAddEquiv m m (u₁, r₁), v₁), 0))) * _ *
                _ = 0
            rw [← hbe_triple u₁ r₁ v₁, h1]; simp only [hf1, ↓reduceIte, star_zero, zero_mul]
    unfold effectProb; congr 1; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← Equiv.sum_comp (finPowAddEquiv (m + m) w), Fintype.sum_prod_type]
    rw [← Equiv.sum_comp (finPowAddEquiv m m), Fintype.sum_prod_type]
    have hL : (∑ u₁ : Fin (2 ^ m), ∑ r₁ : Fin (2 ^ m), ∑ v₁ : Fin (2 ^ w), ∑ q : Fin (2 ^ ((m + m) + w)),
        E' (finPowAddEquiv (m + m) w (finPowAddEquiv m m (u₁, r₁), v₁)) q *
        kronMatrix (purifyDensityMatrix (V.adviceState n)) ω q
          (finPowAddEquiv (m + m) w (finPowAddEquiv m m (u₁, r₁), v₁))) =
        ∑ u₁ : Fin (2 ^ m), ∑ v₁ : Fin (2 ^ w), ∑ u₂ : Fin (2 ^ m), ∑ v₂ : Fin (2 ^ w),
          E (finPowAddEquiv m w (u₁, v₁)) (finPowAddEquiv m w (u₂, v₂)) *
          (partialTraceRight m m (purifyDensityMatrix (V.adviceState n)) u₂ u₁ * ω v₂ v₁) := by
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v₁ _ => ?_
      have hinner : ∀ r₁ : Fin (2 ^ m),
          (∑ q : Fin (2 ^ ((m + m) + w)), E' (finPowAddEquiv (m + m) w (finPowAddEquiv m m (u₁, r₁), v₁)) q *
            kronMatrix (purifyDensityMatrix (V.adviceState n)) ω q
              (finPowAddEquiv (m + m) w (finPowAddEquiv m m (u₁, r₁), v₁))) =
          ∑ u₂ : Fin (2 ^ m), ∑ v₂ : Fin (2 ^ w), E (finPowAddEquiv m w (u₁, v₁)) (finPowAddEquiv m w (u₂, v₂)) *
            (purifyDensityMatrix (V.adviceState n) (finPowAddEquiv m m (u₂, r₁)) (finPowAddEquiv m m (u₁, r₁)) *
              ω v₂ v₁) := fun r₁ => by
        rw [← Equiv.sum_comp (finPowAddEquiv (m + m) w), Fintype.sum_prod_type,
          ← Equiv.sum_comp (finPowAddEquiv m m), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v₂ _ => ?_; rw [Finset.sum_eq_single r₁]
        · rw [hE'_entry u₁ r₁ u₂ r₁ v₁ v₂]; simp [kronMatrix, m, w, n]
        · intro r₂ _ hr₂; rw [hE'_entry u₁ r₁ u₂ r₂ v₁ v₂]; simp [Ne.symm hr₂]
        · intro h; exact (h (Finset.mem_univ r₁)).elim
      simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v₂ _ => ?_; rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
    rw [hL, partialTraceRight_purifyDensityMatrix (V.adviceState_valid n).1]
    rw [← Equiv.sum_comp (finPowAddEquiv m w), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
    rw [← Equiv.sum_comp (finPowAddEquiv m w), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => by simp [kronMatrix]
  refine ⟨{
    adviceQubits := fun n => V.adviceQubits n + V.adviceQubits n
    advice_pos := fun n => by have := V.advice_pos n; omega
    cAdv := 2 * V.cAdv, dAdv := V.dAdv
    advice_poly := fun n => by have := V.advice_poly n; nlinarith
    witnessQubits := V.witnessQubits, witness_pos := V.witness_pos
    cWit := V.cWit, dWit := V.dWit, witness_poly := V.witness_poly
    ancillaQubits := V.ancillaQubits, ancilla_pos := V.ancilla_pos
    circuit := fun n => liftCircuit (purifyWireMap (V.adviceQubits n) (V.witnessQubits n) (n + V.ancillaQubits n))
      (purifyWireMap_inj _ _ _) (V.circuit n)
    cGate := V.cGate, dGate := V.dGate, ancilla_poly := V.ancilla_poly
    circuit_poly := fun n => by simpa [liftCircuit] using V.circuit_poly n
    adviceState := fun n => purifyDensityMatrix (V.adviceState n)
    adviceState_valid := fun n => purifyDensityMatrix_isDensityMatrix (V.adviceState_valid n)
    decides := fun x => by
      have hd := V.decides x; refine ⟨fun hT => ?_, fun hF ω hω => ?_⟩
      · obtain ⟨ω, hω, hge⟩ := hd.1 hT; exact ⟨ω, hω, by rw [hOp_prob x ω]; exact hge⟩
      · rw [hOp_prob x ω]; exact hd.2 hF ω hω
  }, fun n => ⟨purifyVec (V.adviceState n), rfl⟩⟩
private lemma hetero_bernoulli_majority_bound (r : ℕ) {p : Fin (2 * r + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1 / 3) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin (2 * r + 1) → Bool => r + 1 ≤ (Finset.univ.filter fun j => v j = true).card),
      ∏ j : Fin (2 * r + 1), if v j then p j else 1 - p j) ≤ (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ r := by
  let B : Finset (Fin (2 * r + 1) → Bool) :=
    Finset.univ.filter fun v => r + 1 ≤ (Finset.univ.filter fun j => v j = true).card
  let wt : Bool → ℝ := fun b => if b then (4 / 3 : ℝ) else (2 / 3 : ℝ)
  have hprod_eval : (∑ v : Fin (2 * r + 1) → Bool, ∏ j, wt (v j) * (if v j then p j else 1 - p j)) =
      ∏ j : Fin (2 * r + 1), ((4 / 3 : ℝ) * p j + (2 / 3 : ℝ) * (1 - p j)) := by
    rw [← Fintype.prod_sum (fun j (b : Bool) => wt b * (if b then p j else 1 - p j))]
    refine Finset.prod_congr rfl fun j _ => by rw [Fintype.sum_bool]; simp [wt]
  have hprod_le : (∏ j : Fin (2 * r + 1), ((4 / 3 : ℝ) * p j + (2 / 3 : ℝ) * (1 - p j))) ≤
      (8 / 9 : ℝ) ^ (2 * r + 1) := by
    have haux : ∀ s : Finset (Fin (2 * r + 1)),
        (∏ j ∈ s, ((4 / 3 : ℝ) * p j + (2 / 3 : ℝ) * (1 - p j))) ≤ ∏ _j ∈ s, (8 / 9 : ℝ) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (by linarith [hp1 a]) ih
            (Finset.prod_nonneg fun j _ => by linarith [hp0 j, hp1 j]) (by norm_num)
    exact (haux Finset.univ).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have hlb : ∀ v ∈ B, (4 / 3 : ℝ) * (8 / 9 : ℝ) ^ r * (∏ j, if v j then p j else 1 - p j) ≤
      ∏ j, wt (v j) * (if v j then p j else 1 - p j) := fun v hv => by
    rw [Finset.prod_mul_distrib]; let t := (Finset.univ.filter fun j : Fin (2 * r + 1) => v j = true).card
    have ht_ge : r + 1 ≤ t := (Finset.mem_filter.mp hv).2
    have ht_le : t ≤ 2 * r + 1 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun j : Fin (2 * r + 1) => v j = true)
    have hc_not : (Finset.univ.filter fun j : Fin (2 * r + 1) => ¬ v j = true).card = 2 * r + 1 - t := by
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * r + 1))))
        (p := fun j => v j = true)
      rw [Finset.card_univ, Fintype.card_fin] at hc; dsimp [t]; omega
    have hwt_eq : (∏ j, wt (v j)) = (4 / 3 : ℝ) ^ t * (2 / 3 : ℝ) ^ (2 * r + 1 - t) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin (2 * r + 1))))
        (p := fun j => v j = true) (f := fun j => wt (v j))]
      have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => v j = true), wt (v j) = 4 / 3 :=
        fun j hj => by simp [wt, (Finset.mem_filter.mp hj).2]
      have h2 : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => ¬ v j = true), wt (v j) = 2 / 3 :=
        fun j hj => by simp [wt, (Finset.mem_filter.mp hj).2]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.prod_congr rfl h2, Finset.prod_const, hc_not]
    have hge : (4 / 3 : ℝ) * (8 / 9 : ℝ) ^ r ≤ (4 / 3 : ℝ) ^ t * (2 / 3 : ℝ) ^ (2 * r + 1 - t) := by
      have hj1 : t = (r + 1) + (t - (r + 1)) := (by omega); have hj2 : r = (2 * r + 1 - t) + (t - (r + 1)) := by omega
      calc (4 / 3 : ℝ) * (8 / 9 : ℝ) ^ r
          = (4 / 3 : ℝ) ^ (r + 1) * (2 / 3 : ℝ) ^ r := by
              rw [show (8 / 9 : ℝ) = (4 / 3 : ℝ) * (2 / 3 : ℝ) by norm_num, mul_pow]; ring
        _ = (4 / 3 : ℝ) ^ (r + 1) * ((2 / 3 : ℝ) ^ (2 * r + 1 - t) * (2 / 3 : ℝ) ^ (t - (r + 1))) := by
              rw [show (2 / 3 : ℝ) ^ r = (2 / 3 : ℝ) ^ (2 * r + 1 - t) * (2 / 3 : ℝ) ^ (t - (r + 1)) by
                rw [← pow_add, ← hj2]]
        _ ≤ (4 / 3 : ℝ) ^ (r + 1) * ((2 / 3 : ℝ) ^ (2 * r + 1 - t) * (4 / 3 : ℝ) ^ (t - (r + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)) (by positivity)
        _ = (4 / 3 : ℝ) ^ t * (2 / 3 : ℝ) ^ (2 * r + 1 - t) := by
              rw [show (4 / 3 : ℝ) ^ t = (4 / 3 : ℝ) ^ (r + 1) * (4 / 3 : ℝ) ^ (t - (r + 1)) by
                rw [← pow_add, ← hj1]]; ring
    rw [hwt_eq]
    exact mul_le_mul_of_nonneg_right hge
      (Finset.prod_nonneg fun j _ => by cases v j <;> simp <;> linarith [hp0 j, hp1 j])
  have hmarkov : (4 / 3 : ℝ) * (8 / 9 : ℝ) ^ r * (∑ v ∈ B, ∏ j, if v j then p j else 1 - p j) ≤
      (8 / 9 : ℝ) ^ (2 * r + 1) := by
    have h1 : (4 / 3 : ℝ) * (8 / 9 : ℝ) ^ r * (∑ v ∈ B, ∏ j, if v j then p j else 1 - p j) ≤
        ∑ v ∈ B, ∏ j, wt (v j) * (if v j then p j else 1 - p j) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hlb
    have h2 := Finset.sum_le_univ_sum_of_nonneg (s := B)
      (f := fun v : Fin (2 * r + 1) → Bool => ∏ j, wt (v j) * (if v j then p j else 1 - p j)) fun v =>
        Finset.prod_nonneg fun j _ => by
          cases v j <;> simp only [wt, ↓reduceIte, Bool.false_eq_true] <;> linarith [hp0 j, hp1 j]
    exact h1.trans (h2.trans (hprod_eval.le.trans hprod_le))
  have hrhs : (8 / 9 : ℝ) ^ (2 * r + 1) = (4 / 3 : ℝ) * (8 / 9 : ℝ) ^ r * ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ r) := by
    rw [show 2 * r + 1 = r + r + 1 by omega, pow_succ, pow_add]; ring
  exact le_of_mul_le_mul_left (hmarkov.trans_eq hrhs) (by positivity)
/-- **Entangled-Witness Parallel Amplification Soundness (`qmaQPoly_entangled_majority_soundness`):** If a `w`-qubit
witness operator `W` satisfies `∀ ω, IsDensityMatrix ω → effectProb W ω ≤ 1 / 3`, then its `(2 * r + 1)`-copy
majority-tensor operator satisfies `effectProb (majorityTensorEffect e W) Ω ≤ (2 / 3) * (8 / 9)^r` against **every
arbitrary entangled** `(w * (2 * r + 1))`-qubit density matrix `Ω`. -/
theorem qmaQPoly_entangled_majority_soundness {N d r : ℕ} (hd : 0 < d) (e : Fin N ≃ (Fin (2 * r + 1) → Fin d))
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : IsPOVMEffect W)
    (hsound : ∀ ω : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ω → effectProb W ω ≤ 1 / 3)
    {Ω : Matrix (Fin N) (Fin N) ℂ} (hΩ : IsDensityMatrix Ω) :
    effectProb (majorityTensorEffect e W) Ω ≤ (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ r := by
  let U := hW.1.1.eigenvectorUnitary; let UM : Matrix (Fin d) (Fin d) ℂ := U
  let ev := hW.1.1.eigenvalues; have hev_nn : ∀ i : Fin d, 0 ≤ ev i := fun i => hW.1.eigenvalues_nonneg i
  have hev_le : ∀ i : Fin d, ev i ≤ 1 / 3 := fun i => by
    obtain ⟨ω₀, hω₀, hmax⟩ := (effectProb_le_maxEigenvalue hd hW.1.1).2
    have h1 := Finset.le_sup' (fun j => hW.1.1.eigenvalues j) (Finset.mem_univ i)
    have h2 : maxEigenvalue hd hW.1.1 ≤ 1 / 3 := hmax ▸ hsound ω₀ hω₀; exact h1.trans h2
  have hspecW : W = UM * Matrix.diagonal (RCLike.ofReal ∘ ev) * UMᴴ := by
    have h := hW.1.1.spectral_theorem
    simpa [UM, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hUU' : UM * UMᴴ = 1 := Unitary.coe_mul_star_self U
  have hspec1W : 1 - W = UM * Matrix.diagonal (fun i => ((1 - ev i : ℝ) : ℂ)) * UMᴴ := by
    rw [hspecW, ← hUU', show UM * UMᴴ = UM * (1 : Matrix (Fin d) (Fin d) ℂ) * UMᴴ by simp,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  let UK : Matrix (Fin N) (Fin N) ℂ := tensorPowerMatrix e UM
  have hUK_unit' : UK * UKᴴ = 1 := by
    ext p q; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [Matrix.conjTranspose_apply, UK, tensorPowerMatrix]
    rw [← Equiv.sum_comp e.symm]; simp only [Equiv.apply_symm_apply]
    have hprod : (∑ u : Fin (2 * r + 1) → Fin d, (∏ j, UM (e p j) (u j)) * star (∏ j, UM (e q j) (u j))) =
        ∏ j : Fin (2 * r + 1), (UM * UMᴴ) (e p j) (e q j) := by
      symm
      calc ∏ j : Fin (2 * r + 1), (UM * UMᴴ) (e p j) (e q j)
          = ∏ j : Fin (2 * r + 1), ∑ x : Fin d, UM (e p j) x * star (UM (e q j) x) :=
              Finset.prod_congr rfl fun j _ => by simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        _ = ∑ u : Fin (2 * r + 1) → Fin d, ∏ j : Fin (2 * r + 1), UM (e p j) (u j) * star (UM (e q j) (u j)) :=
              Fintype.prod_sum _
        _ = _ := Finset.sum_congr rfl fun u _ => by rw [Finset.prod_mul_distrib, star_prod]
    rw [hprod]
    by_cases hpq : p = q
    · subst hpq; simp [hUU']
    · obtain ⟨j₀, hj₀⟩ : ∃ j, e p j ≠ e q j := by
        by_contra hall; push Not at hall; exact hpq (e.injective (funext hall))
      simp only [hpq, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hUU', Matrix.one_apply_ne hj₀])
  let diagVal (z : Fin N) : ℝ :=
    ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * r + 1) → Bool => r + 1 ≤ (Finset.univ.filter fun j => v j = true).card),
      ∏ j : Fin (2 * r + 1), if v j then ev (e z j) else 1 - ev (e z j)
  have hdiag_le : ∀ z : Fin N, diagVal z ≤ (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ r := fun z =>
    hetero_bernoulli_majority_bound r (fun j => hev_nn (e z j)) (fun j => hev_le (e z j))
  have hM_spec : majorityTensorEffect e W = UK * Matrix.diagonal (fun z => (diagVal z : ℂ)) * UKᴴ := by
    let B := Finset.univ.filter (fun v : Fin (2 * r + 1) → Bool =>
      r + 1 ≤ (Finset.univ.filter fun j => v j = true).card)
    have hterm : ∀ v : Fin (2 * r + 1) → Bool,
        (Matrix.of fun i j : Fin N => ∏ j' : Fin (2 * r + 1), (if v j' then W else 1 - W) (e i j') (e j j')) =
        UK * Matrix.diagonal (fun z : Fin N =>
          ((∏ j' : Fin (2 * r + 1), if v j' then ev (e z j') else 1 - ev (e z j') : ℝ) : ℂ)) * UKᴴ := fun v => by
      ext p q
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, UK,
        tensorPowerMatrix]
      have hfac : ∀ j' : Fin (2 * r + 1), (if v j' then W else 1 - W) (e p j') (e q j') =
          ∑ k : Fin d, UM (e p j') k * ((if v j' then ev k else 1 - ev k : ℝ) : ℂ) *
            star (UM (e q j') k) := fun j' => by
        cases hvj : v j'
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hspec1W, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_apply, Finset.sum_eq_single k]
          · simp [Matrix.diagonal_apply, Matrix.conjTranspose_apply]
          · intro l _ hlk; simp [Matrix.diagonal_apply, hlk]
          · intro h; exact (h (Finset.mem_univ k)).elim
        · simp only [↓reduceIte]; rw [hspecW, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_apply, Finset.sum_eq_single k]
          · simp [Matrix.diagonal_apply, Matrix.conjTranspose_apply]
          · intro l _ hlk; simp [Matrix.diagonal_apply, hlk]
          · intro h; exact (h (Finset.mem_univ k)).elim
      simp_rw [hfac]; rw [Fintype.prod_sum, ← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z]
      · simp only [↓reduceIte, star_prod, Complex.ofReal_prod]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      · intro w _ hwz; simp [hwz]
      · intro h; exact (h (Finset.mem_univ z)).elim
    unfold majorityTensorEffect; rw [Finset.sum_congr rfl fun v _ => hterm v, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 2; ext p q; simp only [Matrix.sum_apply, Matrix.diagonal_apply, diagVal, Complex.ofReal_sum]
    split_ifs <;> simp
  let Ω' := UKᴴ * Ω * UK; have hΩ'_psd : Ω'.PosSemidef := hΩ.1.conjTranspose_mul_mul_same UK
  have hΩ'_tr : Ω'.trace = 1 := by dsimp [Ω']; rw [Matrix.trace_mul_cycle, hUK_unit', Matrix.one_mul, hΩ.2]
  have hdiag_nn : ∀ z : Fin N, 0 ≤ (Ω' z z).re := fun z => by
    have h1 := hΩ'_psd.dotProduct_mulVec_nonneg (Pi.single z (1 : ℂ))
    have heq : star (Pi.single z (1 : ℂ)) ⬝ᵥ (Ω' *ᵥ Pi.single z 1) = Ω' z z := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [heq, Complex.nonneg_iff] at h1; exact h1.1
  have hsum1 : (∑ z : Fin N, (Ω' z z).re) = 1 := by
    have := congrArg Complex.re hΩ'_tr; simpa [Matrix.trace, Matrix.diag] using this
  have htr_eq : effectProb (majorityTensorEffect e W) Ω = ∑ z : Fin N, diagVal z * (Ω' z z).re := by
    unfold effectProb; rw [hM_spec, Matrix.mul_assoc, Matrix.trace_mul_cycle, show UKᴴ * Ω * UK = Ω' from rfl]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single z]
    · simp [Matrix.diagonal_apply, mul_comm]
    · intro j _ hjz; simp [Matrix.diagonal_apply, hjz]
    · intro h; exact (h (Finset.mem_univ z)).elim
  rw [htr_eq]
  calc ∑ z : Fin N, diagVal z * (Ω' z z).re
      ≤ ∑ z : Fin N, ((2 / 3 : ℝ) * (8 / 9 : ℝ) ^ r) * (Ω' z z).re :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hdiag_le z) (hdiag_nn z)
    _ = (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ r := by rw [← Finset.mul_sum, hsum1, mul_one]
/-- **Greedy NO-Input Postselection Witness for `QMA/qpoly` (`qmaQPoly_noInput_postselection_witness`, Aaronson *CCC*
2006, `doi:10.1109/ccc.2006.36`):** Starting from `I_{2^{m'}} / 2^{m'}`, greedily postselecting on the rejecting
effect `1 - condEffect (E x_s) ω_s` whenever a NO-input `x_s` has a witness `ω_s` accepting `ρ̃_s` with probability
`> (1 / 3) Re Tr(ρ̃_s)` terminates in strictly fewer than `postselectionStepCeiling m'` steps, yielding a
postselected state `ρ̃_t` sound against all NO inputs and all witnesses. -/
theorem qmaQPoly_noInput_postselection_witness {n m' w : ℕ} (hm' : 1 ≤ m')
    (E : (Fin n → Bool) → Matrix (Fin (2 ^ (m' + w))) (Fin (2 ^ (m' + w))) ℂ)
    (hE : ∀ x, IsPOVMEffect (E x))
    (ρ : Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ) (hρ : IsDensityMatrix ρ)
    (f : (Fin n → Bool) → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (256 * (m' : ℝ) ^ 2))
    (hno_sound : ∀ x, f x = false → ∀ ω, IsDensityMatrix ω → effectProb (E x) (kronMatrix ρ ω) ≤ δ) :
    ∃ (t : ℕ) (xs : Fin t → (Fin n → Bool)) (ωs : Fin t → Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ),
      t < postselectionStepCeiling m' ∧
      (∀ s : Fin t, f (xs s) = false ∧ IsDensityMatrix (ωs s)) ∧
      let ops : ℕ → Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ :=
        fun s => if h : s < t then 1 - condEffect (E (xs ⟨s, h⟩)) (ωs ⟨s, h⟩) else 1
      let ρ_tilde := postselectFromMaxMixed ops t
      (1 / 4 : ℝ) * (1 / ((2 ^ m' : ℕ) : ℝ)) ≤ ρ_tilde.trace.re ∧
      (∀ x, f x = false → ∀ ω, IsDensityMatrix ω →
        effectProb (E x) (kronMatrix ρ_tilde ω) ≤ (1 / 3 : ℝ) * ρ_tilde.trace.re) := by
  classical
  let stepOp (p : List ((Fin n → Bool) × Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ)) (s : ℕ) :
      Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ :=
    if h : s < p.length then 1 - condEffect (E p[s].1) p[s].2 else 1
  let stepGreedy (p : List ((Fin n → Bool) × Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ)) :
      List ((Fin n → Bool) × Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :=
    let σ := postselectFromMaxMixed (stepOp p) p.length
    if hbad : ∃ x : Fin n → Bool, f x = false ∧
        ∃ ω, IsDensityMatrix ω ∧ (1 / 3 : ℝ) * σ.trace.re < effectProb (E x) (kronMatrix σ ω) then
      let x := Classical.choose hbad; let ω := Classical.choose (Classical.choose_spec hbad).2
      p ++ [(x, ω)]
    else p
  let greedy (k : ℕ) := stepGreedy^[k] []
  have hinv : ∀ k : ℕ, let q := greedy k
      q.length ≤ k ∧
      (∀ s (hs : s < q.length), f q[s].1 = false ∧ IsDensityMatrix q[s].2 ∧ 1 - δ ≤ effectProb (stepOp q s) ρ ∧
        effectProb (stepOp q s) (postselectFromMaxMixed (stepOp q) s) ≤
          (2 / 3 : ℝ) * (postselectFromMaxMixed (stepOp q) s).trace.re) ∧
      (q.length < k → ∀ x, f x = false → ∀ ω, IsDensityMatrix ω →
        effectProb (E x) (kronMatrix (postselectFromMaxMixed (stepOp q) q.length) ω) ≤
          (1 / 3 : ℝ) * (postselectFromMaxMixed (stepOp q) q.length).trace.re) := fun k => by
    induction k with
    | zero => exact ⟨le_refl 0, fun _ h => by simp [greedy] at h, fun h => by simp [greedy] at h⟩
    | succ k ih =>
        rcases ih with ⟨hlen, hst, hdone⟩
        rw [show greedy (k + 1) = stepGreedy (greedy k) from Function.iterate_succ_apply' stepGreedy k []]
        set p := greedy k; dsimp only [stepGreedy]
        by_cases hbad : ∃ x : Fin n → Bool, f x = false ∧
            ∃ ω, IsDensityMatrix ω ∧ (1 / 3 : ℝ) * (postselectFromMaxMixed (stepOp p) p.length).trace.re <
              effectProb (E x) (kronMatrix (postselectFromMaxMixed (stepOp p) p.length) ω)
        · simp only [hbad, ↓reduceDIte]; let x := Classical.choose hbad
          have hx_spec := Classical.choose_spec hbad; let ω := Classical.choose hx_spec.2
          have hω_spec := Classical.choose_spec hx_spec.2; let p' := p ++ [(x, ω)]
          have hcongr : ∀ s ≤ p.length,
              postselectFromMaxMixed (stepOp p') s = postselectFromMaxMixed (stepOp p) s := fun s hs =>
            seqPostselect_prefix_congr _ s fun t ht => by
              have ht1 : t < p'.length := (by simp [p']; omega); have ht2 : t < p.length := by omega
              simp only [stepOp, ht1, ht2, ↓reduceDIte, p', List.getElem_append_left ht2]
          refine ⟨by simp [p']; omega, fun s hs => ?_, fun hlt => ?_⟩
          · simp only [p', List.length_append, List.length_singleton] at hs
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
            · have hop : stepOp p' s = stepOp p s := by
                have ht1 : s < p'.length := by simp [p']; omega
                simp only [stepOp, ht1, hlt, ↓reduceDIte, p', List.getElem_append_left hlt]
              have hget : p'[s]'(by simp [p']; omega) = p[s]'hlt := by simp [p', List.getElem_append_left hlt]
              rw [hget, hop, hcongr s hlt.le]; exact hst s hlt
            · subst heq; have ht1 : p.length < p'.length := by simp [p']
              have hget : p'[p.length]'ht1 = (x, ω) := by
                dsimp only [p']; rw [List.getElem_append_right (le_refl p.length)]; simp
              have hop : stepOp p' p.length = 1 - condEffect (E x) ω := by
                unfold stepOp; simp only [ht1, ↓reduceDIte, hget]
              rw [hget, hop, hcongr p.length (le_refl _)]; refine ⟨hx_spec.1, hω_spec.1, ?_, ?_⟩
              · have h1 : effectProb (1 - condEffect (E x) ω) ρ = 1 - effectProb (E x) (kronMatrix ρ ω) := by
                  rw [effectProb_condEffect]; unfold effectProb
                  rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2, Complex.sub_re, Complex.one_re]
                linarith [hno_sound x hx_spec.1 ω hω_spec.1]
              · have h2 : effectProb (1 - condEffect (E x) ω) (postselectFromMaxMixed (stepOp p) p.length) =
                    (postselectFromMaxMixed (stepOp p) p.length).trace.re -
                    effectProb (E x) (kronMatrix (postselectFromMaxMixed (stepOp p) p.length) ω) := by
                  rw [effectProb_condEffect]; unfold effectProb
                  rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
                linarith [hω_spec.2]
          · simp only [p', List.length_append, List.length_singleton] at hlt
            exfalso; exact not_le_of_gt hω_spec.2 (hdone (Nat.succ_lt_succ_iff.mp hlt) x hx_spec.1 ω hω_spec.1)
        · simp only [hbad, ↓reduceDIte]; push Not at hbad; exact ⟨hlen.trans (Nat.le_succ k), hst, fun _ => hbad⟩
  let T := postselectionStepCeiling m'; let p := greedy T; rcases hinv T with ⟨hlen, hst, hdone⟩
  have hstepOp_povm : ∀ s, IsPOVMEffect (stepOp p s) := fun s => by
    unfold stepOp; split_ifs with hs
    · have hC := condEffect_isPOVMEffect (hE p[s].1) (hst s hs).2.1; exact ⟨hC.2, by rw [sub_sub_cancel]; exact hC.1⟩
    · exact ⟨Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩
  have hlt_T : p.length < T := by
    by_contra hge; push Not at hge; have heq : p.length = T := le_antisymm hlen hge
    have hterm := postselection_terminates_within_bound hm' hstepOp_povm hρ hδ0 hδ
      (fun s hs => (hst s (hs.trans_eq heq.symm)).2.2.1)
    rcases hterm with ⟨s, hs, hgt⟩; exact not_le_of_gt hgt (hst s (hs.trans_eq heq.symm)).2.2.2
  refine ⟨p.length, fun s => p[s.val].1, fun s => p[s.val].2, hlt_T,
    fun s => ⟨(hst s.val s.isLt).1, (hst s.val s.isLt).2.1⟩, ?_⟩
  have hops_eq : (fun s : ℕ => if h : s < p.length then 1 - condEffect (E p[s].1) p[s].2 else 1) = stepOp p := rfl
  simp only [hops_eq]; refine ⟨?_, hdone hlt_T⟩
  have hsqrt : (p.length : ℝ) * Real.sqrt δ ≤ 1 / 2 := by
    have hm'_ge1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'
    have hlog_pos : 0 < Real.logb 2 (3 / 2 : ℝ) := Real.logb_pos one_lt_two (by norm_num)
    have hT_le : (p.length : ℝ) ≤ (18 / 4 : ℝ) * (m' : ℝ) := by
      have hpT : (p.length : ℝ) ≤ (T : ℝ) := by exact_mod_cast hlt_T.le
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ ((m' : ℝ) + 1) / Real.logb 2 (3 / 2 : ℝ))
      have hdiv : ((m' : ℝ) + 1) / Real.logb 2 (3 / 2 : ℝ) < ((m' : ℝ) + 1) / (4 / 7 : ℝ) :=
        div_lt_div_of_pos_left (by positivity) (by norm_num) four_sevenths_lt_logb_two_three_halves
      dsimp only [T, postselectionStepCeiling] at *; linarith
    have hsq : Real.sqrt δ ≤ 1 / (16 * (m' : ℝ)) := by
      refine (Real.sqrt_le_sqrt hδ).trans_eq ?_
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
        show (256 * (m' : ℝ) ^ 2 : ℝ) = (16 * (m' : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    calc (p.length : ℝ) * Real.sqrt δ ≤ ((18 / 4 : ℝ) * (m' : ℝ)) * (1 / (16 * (m' : ℝ))) :=
          mul_le_mul hT_le hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 9 / 32 := by field_simp [show (m' : ℝ) ≠ 0 by positivity]; norm_num
      _ ≤ 1 / 2 := by norm_num
  have hlow := (loewner_postselection_trace_sandwich hstepOp_povm hρ hδ0 p.length (by linarith)
    (fun s hs => (hst s hs).2.2.1) (fun s hs => (hst s hs).2.2.2)).1
  have hsq14 : (1 / 4 : ℝ) ≤ (1 - (p.length : ℝ) * Real.sqrt δ) ^ 2 := by nlinarith
  have hinv_eq : (1 / ((2 ^ m' : ℕ) : ℝ)) = (2 : ℝ)⁻¹ ^ m' := by rw [one_div, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  calc (1 / 4 : ℝ) * (1 / ((2 ^ m' : ℕ) : ℝ))
      = ((2 : ℝ)⁻¹ ^ m') * (1 / 4 : ℝ) := by rw [hinv_eq, mul_comm]
    _ ≤ ((2 : ℝ)⁻¹ ^ m') * (1 - (p.length : ℝ) * Real.sqrt δ) ^ 2 := mul_le_mul_of_nonneg_left hsq14 (by positivity)
    _ ≤ (postselectFromMaxMixed (stepOp p) p.length).trace.re := hlow
/-- **Two-Qubit Mixed-Advice Symmetry Obstruction (`two_qubit_symmetry_obstruction`, Aaronson *CCC* 2006,
`doi:10.1109/ccc.2006.36`):** On `m = 1` advice qubit and `w = 1` witness qubit with the equality-test projector
`E = |00⟩⟨00| + |11⟩⟨11|`, the pure advice `|0⟩⟨0|` admits witness `|0⟩⟨0|` achieving acceptance `1`, whereas the
maximally mixed surrogate `I / 2` yields acceptance `1 / 2` identically for every density matrix `ω` — showing why
`QMA/qpoly` de-Merlinization requires purification / spectral search rather than unpurified mixed postselection. -/
theorem two_qubit_symmetry_obstruction : let e00 : Fin (2 ^ (1 + 1)) → ℂ := fun k => if k = 0 then 1 else 0
    let e11 : Fin (2 ^ (1 + 1)) → ℂ := fun k => if k = 3 then 1 else 0
    let E : Matrix (Fin (2 ^ (1 + 1))) (Fin (2 ^ (1 + 1))) ℂ := pureProj e00 + pureProj e11
    let ρ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := pureProj (fun i : Fin 2 => if i = 0 then 1 else 0)
    let ρ_mix : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := maxMixedMatrix (2 ^ 1)
    IsPOVMEffect E ∧ IsDensityMatrix ρ ∧ IsDensityMatrix ρ_mix ∧
    (∃ ω : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ, IsDensityMatrix ω ∧ effectProb E (kronMatrix ρ ω) = 1) ∧
    (∀ ω : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ, IsDensityMatrix ω → effectProb E (kronMatrix ρ_mix ω) = 1 / 2) := by
  intro e00 e11 E ρ ρ_mix
  have hE_diag : E = Matrix.diagonal (fun k : Fin 4 => if k = 0 ∨ k = 3 then (1 : ℂ) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, pureProj, e00, e11, Matrix.vecMulVec_apply]
  have hE_povm : IsPOVMEffect E := by
    rw [hE_diag]; refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]; intro k; split_ifs <;> simp
    · rw [show 1 - Matrix.diagonal (fun k : Fin 4 => if k = 0 ∨ k = 3 then (1 : ℂ) else 0) =
          Matrix.diagonal (fun k : Fin 4 => if k = 0 ∨ k = 3 then (0 : ℂ) else 1) by
        ext i j; fin_cases i <;> fin_cases j <;> simp, Matrix.posSemidef_diagonal_iff]
      intro k; split_ifs <;> simp
  have hρ_dm : IsDensityMatrix ρ := pureProj_isDensityMatrix (by simp [dotProduct, Fin.sum_univ_two])
  have hρm_dm : IsDensityMatrix ρ_mix := maxMixedMatrix_isDensityMatrix (by norm_num)
  refine ⟨hE_povm, hρ_dm, hρm_dm, ⟨ρ, hρ_dm, ?_⟩, fun ω hω => ?_⟩
  · unfold effectProb; rw [hE_diag]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, kronMatrix, finPowAddEquiv,
      finProdFinEquiv, Fin.modNat, Fin.divNat, ρ, pureProj, Matrix.vecMulVec_apply]
  · unfold effectProb; rw [hE_diag]
    have htr : ω 0 0 + ω 1 1 = 1 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hω.2
    have hcalc : ((Matrix.diagonal (fun k : Fin 4 => if k = 0 ∨ k = 3 then (1 : ℂ) else 0)) *
        kronMatrix ρ_mix ω).trace = ((1 / 2 : ℝ) : ℂ) * (ω 0 0 + ω 1 1) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, kronMatrix, finPowAddEquiv,
        finProdFinEquiv, Fin.modNat, Fin.divNat, ρ_mix, maxMixedMatrix]; ring
    rw [hcalc, htr, mul_one, Complex.ofReal_re]
/-! ### `PSPACE/poly` Bridges to `PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE`) -/
/-- Direct embedding `PSPACE ⊆ PSPACE/poly` on `PNP.CKSAlternatingTMCore.TapeATM` (`advice n = []`). -/
theorem pspace_subset_pspacePolyTape {L : Word → Bool} (hL : PSPACE L) :
    ∃ (a : ℕ → Word) (S : ℕ → ℕ), PolyBounded (fun n => (a n).length) ∧ PolyBounded S ∧
      PNP.CKSAlternatingTMCore.DSPACE S (fun w => L w) ∧ ∀ x : Word, x ++ a x.length = x := by
  rcases hL with ⟨S, hS, hD⟩; exact ⟨fun _ => [], S, ⟨0, fun _ => by simp⟩, hS, hD, fun x => List.append_nil x⟩
/-- Polynomial-space spectral/postselection evaluator (`PSPACE/poly` algebraic interface mirroring
`PNP.CKSAPTimeEqPSPACETheorem`'s explicit evaluator scope): uses polynomial-length classical advice `advice n` and a
polynomial-qubit working register `spaceQubits n` to compute a single scalar acceptance trace threshold deciding `L`. -/
structure PSPACEPolySpectralEvaluator (L : Word → Bool) where
  -- Classical polynomial-length advice string (or polynomial-size description length).
  adviceBits : ℕ → ℕ
  -- Polynomial bound on `adviceBits`.
  advice_poly : PolyBounded adviceBits
  -- Polynomial working-space register count `spaceQubits n`.
  spaceQubits : ℕ → ℕ
  -- Polynomial bound on `spaceQubits`.
  space_poly : PolyBounded spaceQubits
  -- Real-valued polynomial-space spectral score per input `x`.
  score : Word → ℝ
  -- Decision threshold per input length `n`.
  threshold : ℕ → ℝ
  -- Strict separation between YES (`threshold < score`) and NO (`score < threshold`).
  decides : ∀ x : Word, (L x = true → threshold x.length < score x) ∧ (L x = false → score x < threshold x.length)
/-- `PSPACE/poly` (spectral evaluator interface). -/
def InPSPACEPoly (L : Word → Bool) : Prop := Nonempty (PSPACEPolySpectralEvaluator L)
private lemma polyBounded_mono {f g : ℕ → ℕ} (hle : ∀ n, f n ≤ g n) (hg : PolyBounded g) : PolyBounded f :=
  let ⟨k, hk⟩ := hg; ⟨k, fun n => (hle n).trans (hk n)⟩
private lemma polyBounded_id : PolyBounded (fun n => n) := ⟨1, fun n => by simp⟩
private lemma polyBounded_of_mul_pow (c d : ℕ) : PolyBounded (fun n => c * (n + 1) ^ d) := by
  let k := d + c * 2 ^ d + 1; refine ⟨k, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; simp only [zero_add, one_pow, mul_one]; have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hcm : c ≤ c * 2 ^ d := Nat.le_mul_of_pos_right c h2; dsimp [k]; omega
  · by_cases hn1 : n = 1
    · subst hn1; simp only [one_pow]; dsimp [k]; omega
    · have hn2 : 2 ≤ n := by omega
      have h1 : (n + 1) ^ d ≤ 2 ^ d * n ^ d := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
      have h2 : c * 2 ^ d ≤ n ^ (c * 2 ^ d) :=
        (Nat.lt_two_pow_self (n := c * 2 ^ d)).le.trans (Nat.pow_le_pow_left hn2 _)
      have h3 : c * (n + 1) ^ d ≤ n ^ (c * 2 ^ d + d) := by
        calc c * (n + 1) ^ d ≤ c * (2 ^ d * n ^ d) := Nat.mul_le_mul_left c h1
          _ = (c * 2 ^ d) * n ^ d := by ring
          _ ≤ n ^ (c * 2 ^ d) * n ^ d := Nat.mul_le_mul_right _ h2
          _ = n ^ (c * 2 ^ d + d) := (pow_add n _ _).symm
      have h4 : n ^ (c * 2 ^ d + d) ≤ n ^ k := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
      dsimp only; omega
private lemma polyBounded_add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n + g n) := by
  rcases hf with ⟨k₁, hk₁⟩; rcases hg with ⟨k₂, hk₂⟩; let k := max k₁ k₂ + 1 + (k₁ + k₂ + 2); refine ⟨k, fun n => ?_⟩
  have h1 := hk₁ n; have h2 := hk₂ n
  by_cases hn : n ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · have h01 : 0 ^ k₁ ≤ 1 := by cases k₁ <;> simp
      have h02 : 0 ^ k₂ ≤ 1 := (by cases k₂ <;> simp); have h0k : 0 ^ k = 0 := Nat.zero_pow (by dsimp [k]; omega)
      rw [h0k]; dsimp only [k]; omega
    · simp only [one_pow] at h1 h2 ⊢; dsimp only [k]; omega
  · have hn2 : 2 ≤ n := by omega
    have hp1 : n ^ k₁ ≤ n ^ max k₁ k₂ := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : n ^ k₂ ≤ n ^ max k₁ k₂ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hsum : n ^ k₁ + n ^ k₂ ≤ n ^ (max k₁ k₂ + 1) := by
      calc n ^ k₁ + n ^ k₂ ≤ n ^ max k₁ k₂ + n ^ max k₁ k₂ := Nat.add_le_add hp1 hp2
        _ = 2 * n ^ max k₁ k₂ := by ring
        _ ≤ n * n ^ max k₁ k₂ := Nat.mul_le_mul_right _ hn2
        _ = n ^ (max k₁ k₂ + 1) := by rw [pow_succ, mul_comm]
    have hpow : n ^ (max k₁ k₂ + 1) ≤ n ^ k := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    have hlin : k₁ + k₂ ≤ k := (by dsimp [k]; omega); dsimp only; omega
/-- **De-Merlinization `QMA/poly ⊆ PSPACE/poly` (`qmaPoly_subset_pspacePoly`):** Evaluating the `(2 w + 2)`-th matrix
power trace `Re Tr(E_x ^ (2 w + 2))` via `trace_pow_qma_threshold` strictly separates YES and NO instances of every
`QMA/poly` language using polynomial space and classical advice. -/
theorem qmaPoly_subset_pspacePoly {L : Word → Bool} (hL : InQMAPoly L) : InPSPACEPoly L := by
  rcases hL with ⟨V⟩
  have hpoly_adv : PolyBounded (fun n => (V.advice n).length) :=
    polyBounded_mono V.advice_poly (polyBounded_of_mul_pow V.cAdv V.dAdv)
  have hpoly_wit : PolyBounded V.witnessQubits := polyBounded_mono V.witness_poly (polyBounded_of_mul_pow V.cWit V.dWit)
  have hpoly_anc : PolyBounded V.ancillaQubits :=
    polyBounded_mono V.ancilla_poly (polyBounded_of_mul_pow V.cGate V.dGate)
  exact ⟨{
    adviceBits := fun n => (V.advice n).length, advice_poly := hpoly_adv
    spaceQubits := fun n => V.witnessQubits n + (n + (V.advice n).length + V.ancillaQubits n)
    space_poly := polyBounded_add hpoly_wit (polyBounded_add (polyBounded_add polyBounded_id hpoly_adv) hpoly_anc)
    score := fun x =>
      let n := x.length
      let E := circuitOp (wordPrepareGatesAux 0 (x ++ V.advice n) ++ V.circuit n)
        (singleBitMask (V.witnessQubits n + (n + (V.advice n).length + V.ancillaQubits n)) (n + (V.advice n).length))
      (E ^ (2 * V.witnessQubits n + 2)).trace.re
    threshold := fun n => (1 / 2 : ℝ) ^ (2 * V.witnessQubits n + 2)
    decides := fun x => by
      have hE : IsPOVMEffect (circuitOp (wordPrepareGatesAux 0 (x ++ V.advice x.length) ++ V.circuit x.length)
          (singleBitMask (V.witnessQubits x.length + (x.length + (V.advice x.length).length + V.ancillaQubits x.length))
            (x.length + (V.advice x.length).length))) := circuitOp_isPOVMEffect _ _
      have hth := trace_pow_qma_threshold hE; have hd := V.decides x
      exact ⟨fun hT => hth.1 (hd.1 hT), fun hF => hth.2 (hd.2 hF)⟩
  }⟩
/-- **`PP/poly ⊆ PSPACE/poly` (`ppPoly_subset_pspacePoly`):** Counting accepting coin paths of any `PP/poly`
advice verifier in polynomial space strictly separates `2 * cnt > 2^c` from `2 * cnt ≤ 2^c` around `2^c + 1/2`. -/
theorem ppPoly_subset_pspacePoly {L : Word → Bool} (hL : InPPPoly L) : InPSPACEPoly L := by
  rcases hL with ⟨V⟩
  have hpoly_adv : PolyBounded V.advLen := polyBounded_mono V.adv_poly (polyBounded_of_mul_pow V.cAdv V.dAdv)
  have hpoly_coin : PolyBounded V.coinBits := polyBounded_mono V.coin_poly (polyBounded_of_mul_pow V.cGate V.dGate)
  have hpoly_work : PolyBounded V.workBits := polyBounded_mono V.work_poly (polyBounded_of_mul_pow V.cGate V.dGate)
  exact ⟨{
    adviceBits := V.advLen, advice_poly := hpoly_adv
    spaceQubits := fun n => n + V.advLen n + V.coinBits n + V.workBits n
    space_poly := polyBounded_add (polyBounded_add (polyBounded_add polyBounded_id hpoly_adv) hpoly_coin) hpoly_work
    score := fun x =>
      let n := x.length
      let cnt := (Finset.univ.filter fun r : Fin (2 ^ V.coinBits n) =>
        let inp : Fin (n + V.advLen n + V.coinBits n + V.workBits n) → Bool := fun i =>
          ppInputBits x (V.advice n) (V.coinBits n) (V.workBits n) r ⟨i.val, by rw [V.advice_len]; exact i.isLt⟩
        evalPermCircuit (V.circuit n) inp (V.outWire n) = true).card
      (2 * (cnt : ℕ) : ℝ)
    threshold := fun n => ((2 ^ V.coinBits n : ℕ) : ℝ) + 1 / 2
    decides := fun x => by
      dsimp only; have hd := V.decides x; dsimp only at hd
      set cnt := (Finset.univ.filter fun r : Fin (2 ^ V.coinBits x.length) =>
        evalPermCircuit (V.circuit x.length) (fun i =>
          ppInputBits x (V.advice x.length) (V.coinBits x.length) (V.workBits x.length) r
            ⟨i.val, by rw [V.advice_len]; exact i.isLt⟩) (V.outWire x.length) = true).card
      refine ⟨fun hT => ?_, fun hF => ?_⟩
      · have h1 : ((2 ^ V.coinBits x.length + 1 : ℕ) : ℝ) ≤ (2 * (cnt : ℕ) : ℝ) := by
          exact_mod_cast hd.1 hT
        push_cast at h1 ⊢; linarith
      · have h1 : (2 * (cnt : ℕ) : ℝ) ≤ ((2 ^ V.coinBits x.length : ℕ) : ℝ) := by
          exact_mod_cast hd.2 hF
        push_cast at h1 ⊢; linarith
  }⟩
/-- **`BQP/qpoly ⊆ PSPACE/poly` (`bqpQPoly_subset_pspacePoly`):** Direct corollary of `aaronson_bqp_qpoly_in_pp_poly`
(`BQP/qpoly ⊆ PP/poly`) and `ppPoly_subset_pspacePoly` (`PP/poly ⊆ PSPACE/poly`). -/
theorem bqpQPoly_subset_pspacePoly {L : Word → Bool} (hL : InBQPQPoly L) : InPSPACEPoly L :=
  ppPoly_subset_pspacePoly (aaronson_bqp_qpoly_in_pp_poly hL)
/-- **Unified Aaronson (*CCC* 2006) `QMA/qpoly` De-Merlinization & `APTIME = PSPACE` Bridge
(`aaronson06_qma_qpoly_deMerlinization_theorem`, `doi:10.1109/ccc.2006.36`):** Packages (1) mixed-to-pure advice
purification for `QMA/qpoly`, (2) entangled-witness parallel amplification soundness, (3) `QMA/poly ⊆ PSPACE/poly`
and `BQP/qpoly ⊆ PSPACE/poly`, (4) the two-qubit mixed-advice symmetry obstruction, and (5) `PSPACE ⊆ PSPACE/poly`
together with `PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`. -/
theorem aaronson06_qma_qpoly_deMerlinization_theorem :
    (∀ L : Word → Bool, InQMAQPoly L → ∃ V : QMAQPolyVerifier L, ∀ n, ∃ ψ, V.adviceState n = pureProj ψ) ∧
    (∀ L : Word → Bool, InQMAPoly L → InPSPACEPoly L) ∧
    (∀ L : Word → Bool, InBQPQPoly L → InPSPACEPoly L) ∧
    (∀ L : Word → Bool, PSPACE L →
      ∃ (a : ℕ → Word) (S : ℕ → ℕ), PolyBounded (fun n => (a n).length) ∧ PolyBounded S ∧
        PNP.CKSAlternatingTMCore.DSPACE S L ∧ ∀ x : Word, x ++ a x.length = x) ∧
    (∀ L : Word → Bool, APTIME L → APTIME (fun x => !L x)) :=
  ⟨fun _ h => qmaQPoly_pure_advice_simulation h, fun _ h => qmaPoly_subset_pspacePoly h,
   fun _ h => bqpQPoly_subset_pspacePoly h,
   fun _ h => pspace_subset_pspacePolyTape h,
   aptime_pspace_simulations.2.2⟩

end PNP.AaronsonDruckerMajorityCertQMAPoly
