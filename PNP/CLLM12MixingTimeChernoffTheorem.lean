/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import PNP.CLLM12MarkovReversibilizationCore
import PNP.CLLM12SpectralChernoffCore
import PNP.BCP83MarkovLogSpaceCore
import PNP.MRT19Width3AndDPT24WhiteBoxBPLTheorem
import PNP.AKS87ExpanderWalkHittingCore
import PNP.AKS87ExpanderChernoffCore

/-!
# Mixing-Time Chernoff–Hoeffding Bounds, `Appendix A`, and Log-Space / Expander Bridges (`CLLM '12`)

This module completes the `CLLM '12` Markov-chain concentration theory of Chung, Lam, Liu, and
Mitzenmacher (*Chernoff-Hoeffding Bounds for Markov Chains: Generalized and Simplified*, *STACS 2012*,
pp. 124–135, `https://doi.org/10.4230/LIPIcs.STACS.2012.124`; full proof version
`arXiv:1201.0559v2`, `https://doi.org/10.48550/arXiv.1201.0559`) and connects it to the live
bounded-space and expander anchors of the repository:

1. **Arithmetic Sub-Walk Factorization & Weighted Jensen (`walkExpect_prod_arith`,
   `walkExpect_exp_arith_jensen`):**
   Splits length-`t` walk trajectories across `T` arithmetic residue classes `a + k * T < t`,
   proving exact reduction to `C.pow T` starting from `φ ᵥ* C.mat ^ a` and uniform weighted Jensen
   bounds for arbitrary `t ≥ T`.
2. **Repaired `Theorem 3.1`, Additive Hoeffding & 2-State Tightness (`[CLLM12-E3, E4]`):**
   Proves `theorem_3_1_upper` and `theorem_3_1_lower` for all `t ≥ 1`, `T ≥ 1`, `δ ≥ 0` (covering
   both `1 ≤ t < T` and `t ≥ T` with `1 / 144`, and `1 / 72` when `T ∣ t`), derives the additive
   Hoeffding bound (`mixingTime_additive_hoeffding`), and exhibits the symmetric two-state Markov
   chain (`twoStateChain_tightness`) matching `t / T(1/8)` up to absolute constants.
3. **Repaired `Appendix A` (`splitThreeChain`, `[CLLM12-E6]`):**
   Builds the explicit aperiodic irreversible three-gadget chain `splitThreeChain C : MarkovChain (n * 3)`,
   proves `spectralExp (splitThreeChain C) = 1` for EVERY `n ≥ 1` via the universal orthogonal
   witness `y := δ_{(0, mid)} - π' ⊥ π'` (and refutes `δ_{(0, mid)} ⊥ π'`), establishes the
   repaired mixing bound `IsMixingTime (splitThreeChain C) (1/4) (8 * T + 12)` via exact renewal
   decomposition + `C₃^{12}` + rational `Q(3/8)` MGF contraction (`u = ![1, 75/128, 15/32]`,
   `ρ = 4/5`), and exhibits the `n = 1` counterexample refuting published `8 * T`.
4. **Live Anchors Bridges (`BCP '83`, `MRT '19`/`DPT '24`, `AKS '87`):**
   - `BCP '83`: lifts rational transition matrices `ratTransMat M` of `ProbLogSpaceMachine` and
     `LogSpaceProbFamily` (`InL ⊆ InRL ⊆ InBPL ⊆ InPL`) to `ℝ` stochastic matrices.
   - `MRT '19` / `DPT '24`: connects `dobrushinCoeff` to `tvDist`, `IsMixingTime`, and
     `spectralExp`, and proves `τ(M') = 1 ∧ λ(M') = 1` vs `8 * T + 12` mixing for `splitThreeChain`.
   - `AKS '87`: embeds every `LabelledGraph (Fin n) L` satisfying `IsSpectral G lam` into a
     uniform-stationary `MarkovChain n` with `spectralExp ≤ lam`, yielding offset-free `CLLM '12`
     expander Chernoff bounds strengthening `aks87_expander_two_sided_chernoff`.
-/

set_option autoImplicit false

namespace PNP.CLLM12MixingTimeChernoffTheorem

open scoped BigOperators Matrix
open Finset PNP.CLLM12MarkovReversibilizationCore PNP.CLLM12SpectralChernoffCore

/-! ## Section 1: Arithmetic Sub-Walk Indexing, Weighted Jensen, and Product Law -/

/-- Number of elements `k` with `a + k * T < t`. -/
def arithSubLen (T t a : ℕ) : ℕ :=
  if a < t then (t - 1 - a) / T + 1 else 0

/-- Characterization `k < arithSubLen T t a ↔ a + k * T < t` when `1 ≤ T`. -/
theorem lt_arithSubLen_iff {T t a k : ℕ} (hT : 1 ≤ T) :
    k < arithSubLen T t a ↔ a + k * T < t := by
  unfold arithSubLen
  split_ifs with ha
  · have hm : k * T ≤ t - 1 - a ↔ k ≤ (t - 1 - a) / T :=
      (Nat.le_div_iff_mul_le hT).symm
    omega
  · constructor <;> intro h <;> omega

/-- When `1 ≤ T ≤ t` and `a < T`, `t / T ≤ arithSubLen T t a` and `1 ≤ t / T`. -/
theorem div_le_arithSubLen {T t a : ℕ} (hT : 1 ≤ T) (ht : T ≤ t) (ha : a < T) :
    t / T ≤ arithSubLen T t a := by
  have hat : a < t := lt_of_lt_of_le ha ht
  unfold arithSubLen
  simp only [hat, ↓reduceIte]
  have h1 : 1 ≤ t / T := Nat.div_pos ht hT
  have hmul : (t / T - 1) * T ≤ t - 1 - a := by
    have hdiv : (t / T) * T ≤ t := Nat.div_mul_le_self t T
    rw [Nat.sub_mul, one_mul]
    omega
  have hle : t / T - 1 ≤ (t - 1 - a) / T := (Nat.le_div_iff_mul_le hT).mpr hmul
  omega

/-- When `T ∣ t` with `1 ≤ T ≤ t` and `a < T`, every residue class has exact length `t / T`. -/
theorem arithSubLen_eq_div_of_dvd {T t a : ℕ} (hT : 1 ≤ T) (ht : T ≤ t) (hdvd : T ∣ t)
    (ha : a < T) : arithSubLen T t a = t / T := by
  refine le_antisymm ?_ (div_le_arithSubLen hT ht ha)
  have hat : a < t := lt_of_lt_of_le ha ht
  unfold arithSubLen
  simp only [hat, ↓reduceIte]
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    omega
  have hdivq : (T * q) / T = q := Nat.mul_div_right q hT
  rw [hdivq]
  have hlt : T * q - 1 - a < q * T := by
    have hcomm : T * q = q * T := Nat.mul_comm T q
    omega
  have hdiv_lt : (T * q - 1 - a) / T < q := (Nat.div_lt_iff_lt_mul hT).mpr hlt
  omega

/-- Bijection between `Fin t` and `Σ a : Fin T, Fin (arithSubLen T t a.1)` for `1 ≤ T`. -/
def arithResidueEquiv (T t : ℕ) (hT : 1 ≤ T) :
    Fin t ≃ Σ a : Fin T, Fin (arithSubLen T t a.1) where
  toFun i :=
    ⟨⟨i.1 % T, Nat.mod_lt _ hT⟩,
      ⟨i.1 / T, (lt_arithSubLen_iff hT).mpr (by
        have hmod := Nat.mod_add_div i.1 T
        rw [Nat.mul_comm T (i.1 / T)] at hmod
        exact lt_of_eq_of_lt hmod i.isLt)⟩⟩
  invFun ak :=
    ⟨ak.1.1 + ak.2.1 * T, (lt_arithSubLen_iff hT).mp ak.2.isLt⟩
  left_inv i := by
    ext
    dsimp only
    have hmul : i.1 / T * T = T * (i.1 / T) := Nat.mul_comm _ _
    rw [hmul, Nat.mod_add_div]
  right_inv ak := by
    rcases ak with ⟨⟨a, ha⟩, ⟨k, hk⟩⟩
    have hsig : ∀ {a₁ a₂ : Fin T}, a₁ = a₂ →
        ∀ {x₁ : Fin (arithSubLen T t a₁.1)} {x₂ : Fin (arithSubLen T t a₂.1)},
        x₁.1 = x₂.1 → (⟨a₁, x₁⟩ : Σ a : Fin T, Fin (arithSubLen T t a.1)) = ⟨a₂, x₂⟩ := by
      intro a₁ a₂ ha_eq x₁ x₂ hx_eq
      subst ha_eq
      congr 1
      exact Fin.ext hx_eq
    refine hsig (Fin.ext ?_) ?_
    · dsimp only
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    · dsimp only
      rw [Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt ha, zero_add]

/-- Total sum of arithmetic sub-walk lengths equals `t`. -/
theorem sum_arithSubLen_eq {T t : ℕ} (hT : 1 ≤ T) :
    ∑ a : Fin T, arithSubLen T t a.1 = t := by
  have hc := (Fintype.card_congr (arithResidueEquiv T t hT)).symm
  simpa [Fintype.card_sigma] using hc

/-- Iterated row-stochastic vector-matrix multiplication preserves coordinate sums. -/
theorem sum_vecMul_pow {n : ℕ} (C : MarkovChain n) (x : Fin n → ℝ) :
    ∀ k : ℕ, ∑ j : Fin n, (x ᵥ* C.mat ^ k) j = ∑ i : Fin n, x i
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, ← Matrix.vecMul_vecMul, C.sum_vecMul, sum_vecMul_pow C x k]

/-- Iterated row-stochastic vector-matrix multiplication preserves `IsProbDist`. -/
theorem isProbDist_vecMul_pow {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : IsProbDist φ) :
    ∀ k : ℕ, IsProbDist (φ ᵥ* C.mat ^ k)
  | 0 => by simpa using hφ
  | k + 1 => by
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      exact C.isProbDist_vecMul (isProbDist_vecMul_pow C hφ k)

/-- Iterated `L₂(π)` norm contraction: `‖φ ᵥ* C.mat ^ k‖_π ≤ ‖φ‖_π`. -/
theorem piNorm_vecMul_pow_le {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ) :
    ∀ k : ℕ, piNorm C.stat (φ ᵥ* C.mat ^ k) ≤ piNorm C.stat φ
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      exact (C.piNorm_vecMul_le _).trans (piNorm_vecMul_pow_le C φ k)

/-- Total walk probability `walkProb C φ t (fun _ => True) = 1` for every `IsProbDist φ`
(via `walkWeight_sum_eq_one`). -/
theorem walkProb_le_one {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : IsProbDist φ)
    (t : ℕ) (E : (Fin t → Fin n) → Prop) [DecidablePred E] :
    walkProb C φ t E ≤ 1 := by
  calc walkProb C φ t E
      ≤ walkExpect C φ t (fun _ => 1) := by
        refine walkExpect_mono C hφ.1 fun p => ?_
        split_ifs <;> norm_num
    _ = ∑ p : Fin t → Fin n, walkWeight C φ t p := by
        unfold walkExpect
        refine Finset.sum_congr rfl fun p _ => mul_one _
    _ = 1 := walkWeight_sum_eq_one C hφ t

/-- Weighted Jensen inequality for `Real.exp`:
`exp (∑ i ∈ s, w i * x i) ≤ ∑ i ∈ s, w i * exp (x i)` when `0 ≤ w i` and `∑ i ∈ s, w i = 1`. -/
theorem exp_sum_mul_le_sum_exp {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    Real.exp (∑ i ∈ s, w i * x i) ≤ ∑ i ∈ s, w i * Real.exp (x i) := by
  simpa [smul_eq_mul] using convexOn_exp.map_sum_le hw0 hw1 (fun i _ => Set.mem_univ (x i))

private theorem walkProdVec_prefix_const {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ)
    {g : ℕ → Fin n → ℝ} {a : ℕ} (hg : ∀ m < a, g m = fun _ => 1) :
    ∀ m ≤ a, m = 0 ∨ (m ≥ 1 ∧ walkProdVec C φ g (m - 1) = φ ᵥ* C.mat ^ (m - 1)) := by
  intro m hm
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
      right
      refine ⟨Nat.succ_pos _, ?_⟩
      simp only [Nat.succ_sub_one]
      rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
      · rw [← hm0, pow_zero, Matrix.vecMul_one]
        ext j
        have hgm := congrFun (hg 0 (by omega)) j
        simp [walkProdVec, hgm]
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rcases ih (by omega) with h0 | ⟨_, hprev⟩
        · omega
        · simp only [Nat.succ_sub_one] at hprev
          rw [pow_succ, ← Matrix.vecMul_vecMul, ← hprev]
          ext j
          have hgm := congrFun (hg (m' + 1) (by omega)) j
          simp [walkProdVec, hgm]

private theorem walkProdVec_block_const {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ)
    (g : ℕ → Fin n → ℝ) {b T : ℕ} (hg : ∀ r, 1 ≤ r → r < T → g (b + r) = fun _ => 1) :
    ∀ r < T, walkProdVec C φ g (b + r) = walkProdVec C φ g b ᵥ* C.mat ^ r := by
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
      have hgm := hg (r + 1) (by omega) hr
      have hvec : walkProdVec C φ g (b + r) = walkProdVec C φ g b ᵥ* C.mat ^ r := ih (by omega)
      rw [show b + (r + 1) = (b + r) + 1 by omega, pow_succ, ← Matrix.vecMul_vecMul, ← hvec]
      ext j
      have hj : g (b + r + 1) j = 1 := by
        rw [Nat.add_assoc]; exact congrFun hgm j
      simp [walkProdVec, hj]

/-- **Arithmetic Sub-Walk Product Law (`walkExpect_prod_arith`):**
For any `T ≥ 1`, residue `a : Fin T`, `t ≥ 1` with `a.1 < t`, and `L = arithSubLen T t a.1 ≥ 1`,
the walk expectation of a product supported on times `a + k * T` reduces identically to the
`L`-step walk expectation under `C.pow T` starting from `φ ᵥ* C.mat ^ a.1`. -/
theorem walkExpect_prod_arith {n : ℕ} (C : MarkovChain n) (φ : Fin n → ℝ)
    {T t : ℕ} (hT : 1 ≤ T) (ht : 1 ≤ t) (a : Fin T) (ha : a.1 < t)
    (h : Fin (arithSubLen T t a.1) → Fin n → ℝ) :
    walkExpect C φ t
        (fun p => ∏ k : Fin (arithSubLen T t a.1),
          h k (p ⟨a.1 + k.1 * T, (lt_arithSubLen_iff hT).mp k.isLt⟩)) =
      walkExpect (C.pow T) (φ ᵥ* C.mat ^ a.1) (arithSubLen T t a.1)
        (fun q => ∏ k : Fin (arithSubLen T t a.1), h k (q k)) := by
  let L : ℕ := arithSubLen T t a.1
  have hL : 1 ≤ L := by
    have h0 : 0 < L := (lt_arithSubLen_iff hT).mpr (by simpa using ha)
    exact h0
  let hnat : ℕ → Fin n → ℝ := fun k j => if hk : k < L then h ⟨k, hk⟩ j else 1
  let g : ℕ → Fin n → ℝ := fun i j =>
    if i % T = a.1 ∧ i / T < L then hnat (i / T) j else 1
  have hg_prod : ∀ p : Fin t → Fin n,
      (∏ k : Fin (arithSubLen T t a.1),
        h k (p ⟨a.1 + k.1 * T, (lt_arithSubLen_iff hT).mp k.isLt⟩)) =
        ∏ i : Fin t, g i (p i) := by
    intro p
    let e := arithResidueEquiv T t hT
    rw [← Fintype.prod_equiv e.symm
      (fun ak => g (e.symm ak).1 (p (e.symm ak)))
      (fun i => g i.1 (p i)) (fun ak => rfl)]
    rw [Fintype.prod_sigma]
    have hother : ∀ b : Fin T, b ≠ a →
        (∏ k : Fin (arithSubLen T t b.1),
          g (e.symm ⟨b, k⟩).1 (p (e.symm ⟨b, k⟩))) = 1 := by
      intro b hba
      refine Finset.prod_eq_one fun k _ => ?_
      dsimp only [e, arithResidueEquiv, Equiv.coe_fn_symm_mk, g]
      have hmod : (b.1 + k.1 * T) % T = b.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
      have hne : (b.1 : ℕ) ≠ a.1 := Fin.val_injective.ne hba
      simp only [hmod, hne, false_and, ↓reduceIte]
    rw [Finset.prod_eq_single a (fun b _ hba => hother b hba) (fun ha_mem => absurd (Finset.mem_univ a) ha_mem)]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp only [e, arithResidueEquiv, Equiv.coe_fn_symm_mk, g, hnat]
    have hmod : (a.1 + k.1 * T) % T = a.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    have hdiv : (a.1 + k.1 * T) / T = k.1 := by
      rw [Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt a.isLt, zero_add]
    have hk : k.1 < L := k.isLt
    simp only [hmod, hdiv, hk, and_self, ↓reduceIte, ↓reduceDIte]
  have hg_eq : walkExpect C φ t
      (fun p => ∏ k : Fin (arithSubLen T t a.1),
        h k (p ⟨a.1 + k.1 * T, (lt_arithSubLen_iff hT).mp k.isLt⟩)) =
      walkExpect C φ t (fun p => ∏ i : Fin t, g i.1 (p i)) := by
    unfold walkExpect
    refine Finset.sum_congr rfl fun p _ => ?_
    exact congrArg (walkWeight C φ t p * ·) (hg_prod p)
  rw [hg_eq]
  obtain ⟨tm, htm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨Lm, hLm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have ht1 : walkExpect C φ t (fun p => ∏ i : Fin t, g i (p i)) =
      ∑ j : Fin n, walkProdVec C φ g (t - 1) j := by
    subst htm
    simpa [Nat.succ_sub_one] using walkExpect_prod_eq_sum C φ g tm
  have ht2 : walkExpect (C.pow T) (φ ᵥ* C.mat ^ a.1) L (fun q => ∏ k : Fin L, h k (q k)) =
      ∑ j : Fin n, walkProdVec (C.pow T) (φ ᵥ* C.mat ^ a.1) hnat (L - 1) j := by
    have hprod_eq : (fun q : Fin L → Fin n => ∏ k : Fin L, h k (q k)) =
        (fun q : Fin L → Fin n => ∏ k : Fin L, hnat k.1 (q k)) := by
      ext q
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [hnat]
      split_ifs with hk
      · rfl
      · exact absurd k.isLt hk
    rw [hprod_eq, hLm]
    simpa [Nat.succ_sub_one] using walkExpect_prod_eq_sum (C.pow T) (φ ᵥ* C.mat ^ a.1) hnat Lm
  rw [ht1, ht2]
  have hg_pre : ∀ m < a.1, g m = fun _ => 1 := fun m hm => by
    ext j
    dsimp only [g]
    have hmT : m < T := lt_of_lt_of_le hm a.isLt.le
    have hmod : m % T ≠ a.1 := by rw [Nat.mod_eq_of_lt hmT]; omega
    simp [hmod]
  have hg_block : ∀ (k r : ℕ), 1 ≤ r → r < T → g (a.1 + k * T + r) = fun _ => 1 := by
    intro k r hr1 hrT
    ext j
    dsimp only [g]
    have hmod : (a.1 + k * T + r) % T = (a.1 + r) % T := by
      calc (a.1 + k * T + r) % T = ((a.1 + r) + k * T) % T := by ring_nf
        _ = (a.1 + r) % T := Nat.add_mul_mod_self_right _ _ _
    have hne : (a.1 + k * T + r) % T ≠ a.1 := by
      rw [hmod]
      by_cases har : a.1 + r < T
      · rw [Nat.mod_eq_of_lt har]; omega
      · have hmod2 : (a.1 + r) % T = a.1 + r - T := by
          have : a.1 + r < 2 * T := by omega
          have hq1 : (a.1 + r) / T = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          have hdiv := Nat.mod_add_div (a.1 + r) T
          rw [hq1, mul_one] at hdiv
          omega
        rw [hmod2]; omega
    simp [hne]
  have hmain : ∀ k < L,
      walkProdVec C φ g (a.1 + k * T) =
        walkProdVec (C.pow T) (φ ᵥ* C.mat ^ a.1) hnat k := by
    intro k
    induction k with
    | zero =>
        intro hk0
        rw [zero_mul, add_zero]
        have hga : g a.1 = hnat 0 := by
          ext j
          dsimp only [g]
          rw [Nat.mod_eq_of_lt a.isLt, Nat.div_eq_of_lt a.isLt]
          simp [hk0]
        rcases eq_or_lt_of_le (Nat.zero_le a.1) with ha0 | ha_pos
        · rw [← ha0, pow_zero, Matrix.vecMul_one]
          ext j
          have hj : g 0 j = hnat 0 j := by
            have h0 := congrFun hga j
            rwa [← ha0] at h0
          simp only [walkProdVec]
          exact congrArg (φ j * ·) hj
        · obtain ⟨ap, hap⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a.1 ≠ 0)
          have hpre := walkProdVec_prefix_const C φ hg_pre a.1 (le_refl a.1)
          rcases hpre with h0 | ⟨_, hvec⟩
          · omega
          · rw [hap] at hvec ⊢
            simp only [Nat.succ_sub_one] at hvec
            ext j
            have hj : g (ap + 1) j = hnat 0 j := by
              have h0 := congrFun hga j
              rwa [hap] at h0
            simp only [walkProdVec, hvec, pow_succ, ← Matrix.vecMul_vecMul]
            exact congrArg (((φ ᵥ* C.mat ^ ap) ᵥ* C.mat) j * ·) hj
    | succ k ih =>
        intro hk1
        have hk0 : k < L := lt_of_lt_of_le (Nat.lt_succ_self k) hk1.le
        have ihk := ih hk0
        obtain ⟨Tm, hTm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
        have hblk := walkProdVec_block_const C φ g (b := a.1 + k * T) (T := T)
          (fun r hr1 hrT => hg_block k r hr1 hrT) Tm (by omega)
        have hg_step : g (a.1 + (k + 1) * T) = hnat (k + 1) := by
          ext j
          dsimp only [g]
          have hmod : (a.1 + (k + 1) * T) % T = a.1 := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
          have hdiv : (a.1 + (k + 1) * T) / T = k + 1 := by
            rw [Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt a.isLt, zero_add]
          simp [hmod, hdiv, hk1]
        have hsucc_eq : a.1 + (k + 1) * T = (a.1 + k * T + Tm) + 1 :=
          calc a.1 + (k + 1) * T = a.1 + k * T + T := by ring
            _ = a.1 + k * T + (Tm + 1) := congrArg (a.1 + k * T + ·) hTm
            _ = (a.1 + k * T + Tm) + 1 := by ring
        rw [hsucc_eq]
        ext j
        have hj := congrFun hg_step j
        rw [hsucc_eq] at hj
        simp only [walkProdVec, hj]
        rw [hblk, ihk, Matrix.vecMul_vecMul]
        have hpow_succ : C.mat ^ Tm * C.mat = (C.pow T).mat := by
          dsimp only [MarkovChain.pow]
          have hT1 : Tm + 1 = T := by omega
          rw [← pow_succ, hT1]
        rw [hpow_succ]
  have hlast_rem : t - 1 - (a.1 + (L - 1) * T) < T := by
    have hLval : L = (t - 1 - a.1) / T + 1 := by
      dsimp only [L, arithSubLen]
      simp only [ha, ↓reduceIte]
    rw [hLval, Nat.add_sub_cancel]
    have hdiv := Nat.div_add_mod (t - 1 - a.1) T
    have hmod_lt := Nat.mod_lt (t - 1 - a.1) hT
    rw [mul_comm] at hdiv
    omega
  have hlast_le : a.1 + (L - 1) * T ≤ t - 1 := by
    have hlt : a.1 + (L - 1) * T < t := (lt_arithSubLen_iff hT).mp (Nat.sub_lt hL Nat.zero_lt_one)
    omega
  set rend := t - 1 - (a.1 + (L - 1) * T)
  have htm1_eq : t - 1 = a.1 + (L - 1) * T + rend := by omega
  have hblk_end := walkProdVec_block_const C φ g (b := a.1 + (L - 1) * T) (T := T)
    (fun r hr1 hrT => hg_block (L - 1) r hr1 hrT) rend hlast_rem
  rw [htm1_eq, hblk_end, sum_vecMul_pow, hmain (L - 1) (Nat.sub_lt hL Nat.zero_lt_one)]

/-- Unified weighted Jensen reduction across `T` arithmetic residue classes (`T ≤ t`):
valid for every real parameter `r : ℝ` (positive for upper tails and negative for lower tails). -/
theorem walkExpect_exp_arith_jensen {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ}
    (hφ : IsProbDist φ) {T t : ℕ} (hT : 1 ≤ T) (ht : T ≤ t) (f : Fin n → ℝ) (r : ℝ) :
    walkExpect C φ t (fun p => Real.exp (r * ∑ i : Fin t, f (p i))) ≤
      ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
        walkExpect (C.pow T) (φ ᵥ* C.mat ^ a.1) (arithSubLen T t a.1)
          (fun p' => Real.exp ((r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
            ∑ k : Fin (arithSubLen T t a.1), f (p' k))) := by
  have ht_pos : 1 ≤ t := hT.trans ht
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  let e := arithResidueEquiv T t hT
  have hw0 : ∀ a ∈ (Finset.univ : Finset (Fin T)),
      0 ≤ (arithSubLen T t a.1 : ℝ) / (t : ℝ) := fun a _ => by positivity
  have hw1 : ∑ a : Fin T, (arithSubLen T t a.1 : ℝ) / (t : ℝ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_arithSubLen_eq hT, div_self ht_rpos.ne']
  have hpt : ∀ p : Fin t → Fin n,
      Real.exp (r * ∑ i : Fin t, f (p i)) ≤
        ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
          Real.exp ((r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
            ∑ k : Fin (arithSubLen T t a.1),
              f (p ⟨a.1 + k.1 * T, (lt_arithSubLen_iff hT).mp k.isLt⟩)) := by
    intro p
    have hLa_pos : ∀ a : Fin T, (0 : ℝ) < (arithSubLen T t a.1 : ℝ) := fun a => by
      have h1 : 0 < arithSubLen T t a.1 :=
        lt_of_lt_of_le (Nat.div_pos ht hT) (div_le_arithSubLen hT ht a.isLt)
      exact Nat.cast_pos.mpr h1
    have hsplit : r * ∑ i : Fin t, f (p i) =
        ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
          ((r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
            ∑ k : Fin (arithSubLen T t a.1),
              f (p ⟨a.1 + k.1 * T, (lt_arithSubLen_iff hT).mp k.isLt⟩)) := by
      have hsum_eq : ∑ i : Fin t, f (p i) =
          ∑ a : Fin T, ∑ k : Fin (arithSubLen T t a.1),
            f (p ⟨a.1 + k.1 * T, (lt_arithSubLen_iff hT).mp k.isLt⟩) := by
        rw [← Fintype.sum_equiv e.symm
          (fun ak => f (p (e.symm ak))) (fun i => f (p i)) (fun _ => rfl), Fintype.sum_sigma]
        rfl
      rw [hsum_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha_ne : (arithSubLen T t a.1 : ℝ) ≠ 0 := (hLa_pos a).ne'
      have ht_ne : (t : ℝ) ≠ 0 := ht_rpos.ne'
      field_simp [ha_ne, ht_ne]
    rw [hsplit]
    exact exp_sum_mul_le_sum_exp Finset.univ _ _ hw0 hw1
  have hmono : walkExpect C φ t (fun p => Real.exp (r * ∑ i : Fin t, f (p i))) ≤
      walkExpect C φ t (fun p => ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
        Real.exp ((r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
          ∑ k : Fin (arithSubLen T t a.1),
            f (p ⟨a.1 + k.1 * T, (lt_arithSubLen_iff hT).mp k.isLt⟩))) :=
    walkExpect_mono C hφ.1 hpt
  have hlin : walkExpect C φ t (fun p => ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
        Real.exp ((r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
          ∑ k : Fin (arithSubLen T t a.1),
            f (p ⟨a.1 + k.1 * T, (lt_arithSubLen_iff hT).mp k.isLt⟩))) =
      ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
        walkExpect C φ t (fun p =>
          ∏ k : Fin (arithSubLen T t a.1),
            Real.exp ((r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
              f (p ⟨a.1 + k.1 * T, (lt_arithSubLen_iff hT).mp k.isLt⟩))) := by
    unfold walkExpect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
    rw [Real.exp_sum]
    ring
  calc walkExpect C φ t (fun p => Real.exp (r * ∑ i : Fin t, f (p i)))
      ≤ walkExpect C φ t (fun p => ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
          Real.exp ((r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
            ∑ k : Fin (arithSubLen T t a.1),
              f (p ⟨a.1 + k.1 * T, (lt_arithSubLen_iff hT).mp k.isLt⟩))) := hmono
    _ = ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
          walkExpect C φ t (fun p =>
            ∏ k : Fin (arithSubLen T t a.1),
              Real.exp ((r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
                f (p ⟨a.1 + k.1 * T, (lt_arithSubLen_iff hT).mp k.isLt⟩))) := hlin
    _ = ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
          walkExpect (C.pow T) (φ ᵥ* C.mat ^ a.1) (arithSubLen T t a.1)
            (fun p' => Real.exp ((r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
              ∑ k : Fin (arithSubLen T t a.1), f (p' k))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        have ha_lt : a.1 < t := lt_of_lt_of_le a.isLt ht
        have heq := walkExpect_prod_arith C φ hT ht_pos a ha_lt
          (fun _ j => Real.exp ((r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) * f j))
        refine heq.trans ?_
        unfold walkExpect
        refine Finset.sum_congr rfl fun p' _ => ?_
        dsimp only
        rw [← Real.exp_sum, ← Finset.mul_sum]

/-! ## Section 2: Repaired `Theorem 3.1`, Additive Hoeffding & 2-State Tightness (`[CLLM12-E3, E4]`) -/

private theorem one_le_piNorm_of_isProbDist {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ}
    (hφ : IsProbDist φ) : 1 ≤ piNorm C.stat φ := by
  have h1 : piNorm C.stat (piPar C.stat φ) = 1 := by
    rw [C.piNorm_par_of_nonneg hφ.1, hφ.2]
  exact h1 ▸ (C.piNorm_par_perp_le φ).1

private theorem mean_nonneg_le_one {n : ℕ} (C : MarkovChain n) {f : Fin n → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    0 ≤ ∑ j : Fin n, C.stat j * f j ∧ ∑ j : Fin n, C.stat j * f j ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (C.stat_nonneg j) (hf j).1, ?_⟩
  calc ∑ j : Fin n, C.stat j * f j
      ≤ ∑ j : Fin n, C.stat j * 1 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf j).2 (C.stat_nonneg j)
    _ = 1 := by simp [C.stat_sum]

/-- Helper bounding `2 * ‖φ‖_π * Real.exp (-c)` below by `1` whenever `0 ≤ c ≤ 1 / 72`. -/
private theorem two_piNorm_mul_exp_ge_one {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ}
    (hφ : IsProbDist φ) {c : ℝ} (hc : c ≤ 1 / 72) :
    1 ≤ 2 * piNorm C.stat φ * Real.exp (-c) := by
  have hphi : 1 ≤ piNorm C.stat φ := one_le_piNorm_of_isProbDist C hφ
  have hexp : (1 / 2 : ℝ) ≤ Real.exp (-c) := by
    linarith [Real.add_one_le_exp (-c)]
  nlinarith

/-- Divisible upper-tail helper (`T ≤ t` and parameter `r₀ := min δ 1 * (t / T) / (36 * t)`). -/
private theorem theorem_3_1_mgf_above {n : ℕ} (C : MarkovChain n)
    {φ : Fin n → ℝ} (hφ : IsProbDist φ) {T t : ℕ} (hT : 1 ≤ T) (ht : T ≤ t)
    (hmix : IsMixingTime C (1 / 8) T) (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let q : ℕ := t / T
    let r : ℝ := min δ 1 * (q : ℝ) / (36 * (t : ℝ))
    let μ : ℝ := ∑ j : Fin n, C.stat j * f j
    walkExpect C φ t (fun p => Real.exp (r * ∑ i : Fin t, f (p i))) ≤
      2 * piNorm C.stat φ * Real.exp ((1 + min δ 1 / 2) * r * (μ * (t : ℝ))) := by
  dsimp only
  set q : ℕ := t / T
  set r : ℝ := min δ 1 * (q : ℝ) / (36 * (t : ℝ))
  set μ : ℝ := ∑ j : Fin n, C.stat j * f j
  have ht_pos : 1 ≤ t := hT.trans ht
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hμ := mean_nonneg_le_one C hf
  have hlam : spectralExp (C.pow T) ≤ 1 / 2 := by
    have h1 := claim_3_1_mixing_to_spectral C (by norm_num : (0 : ℝ) ≤ 1 / 8) hmix
    have hsqrt : Real.sqrt (2 * (1 / 8 : ℝ)) = 1 / 2 := by
      rw [show (2 : ℝ) * (1 / 8) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h1.trans_eq hsqrt
  have hlam_lt : spectralExp (C.pow T) < 1 := lt_of_le_of_lt hlam (by norm_num)
  have h1mlam : (1 / 2 : ℝ) ≤ 1 - spectralExp (C.pow T) := by linarith
  have h1mlam_pos : 0 < 1 - spectralExp (C.pow T) := by linarith
  have hjensen := walkExpect_exp_arith_jensen C hφ hT ht f r
  have ha_bnd : ∀ a : Fin T,
      walkExpect (C.pow T) (φ ᵥ* C.mat ^ a.1) (arithSubLen T t a.1)
          (fun p' => Real.exp ((r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
            ∑ k : Fin (arithSubLen T t a.1), f (p' k))) ≤
        2 * piNorm C.stat φ * Real.exp ((1 + min δ 1 / 2) * r * (μ * (t : ℝ))) := by
    intro a
    set La : ℕ := arithSubLen T t a.1
    have hLa_ge_q : q ≤ La := div_le_arithSubLen hT ht a.isLt
    have hq_pos : 1 ≤ q := Nat.div_pos ht hT
    have hLa_pos : 1 ≤ La := hq_pos.trans hLa_ge_q
    have hLa_rpos : (0 : ℝ) < (La : ℝ) := Nat.cast_pos.mpr hLa_pos
    set ra : ℝ := r * (t : ℝ) / (La : ℝ)
    have hra_eq : ra = min δ 1 * (q : ℝ) / (36 * (La : ℝ)) := by
      dsimp only [ra, r]
      field_simp [ht_rpos.ne', hLa_rpos.ne']
    have hra0 : 0 ≤ ra := by
      rw [hra_eq]
      have hm0 : 0 ≤ min δ 1 := le_min hδ zero_le_one
      positivity
    have hra_ub : ra ≤ min δ 1 / 36 := by
      rw [hra_eq, div_le_iff₀ (by positivity : (0 : ℝ) < 36 * (La : ℝ))]
      have hqLa : (q : ℝ) ≤ (La : ℝ) := Nat.cast_le.mpr hLa_ge_q
      have hm0 : 0 ≤ min δ 1 := le_min hδ zero_le_one
      calc min δ 1 * (q : ℝ) ≤ min δ 1 * (La : ℝ) := mul_le_mul_of_nonneg_left hqLa hm0
        _ = min δ 1 / 36 * (36 * (La : ℝ)) := by ring
    have hra_18 : ra ≤ (1 - spectralExp (C.pow T)) / 18 := by
      calc ra ≤ min δ 1 / 36 := hra_ub
        _ ≤ 1 / 36 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        _ = (1 / 2 : ℝ) / 18 := by norm_num
        _ ≤ (1 - spectralExp (C.pow T)) / 18 := div_le_div_of_nonneg_right h1mlam (by norm_num)
    have hmgf := claim_3_2_mgf_step_dep (C.pow T) hlam_lt
      (isProbDist_vecMul_pow C hφ a.1) hLa_pos (fun _ => f) (fun _ => hf) hra0 hra_18
    have hMsum_eq : (∑ i : Fin La, ∑ j : Fin n, (C.pow T).stat j * f j) = μ * (La : ℝ) := by
      simp only [MarkovChain.pow, μ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    have hnorm_le : piNorm (C.pow T).stat (φ ᵥ* C.mat ^ a.1) ≤ piNorm C.stat φ := by
      simpa [MarkovChain.pow] using piNorm_vecMul_pow_le C φ a.1
    rw [hMsum_eq] at hmgf
    have hexp_le :
        (ra + 9 * ra ^ 2 / (1 - spectralExp (C.pow T))) * (μ * (La : ℝ)) ≤
          (1 + min δ 1 / 2) * r * (μ * (t : ℝ)) := by
      have h18 : 9 * ra ^ 2 / (1 - spectralExp (C.pow T)) ≤ 18 * ra ^ 2 := by
        rw [div_le_iff₀ h1mlam_pos]
        have : 0 ≤ ra ^ 2 := sq_nonneg ra
        nlinarith
      have hraLa : ra * (La : ℝ) = r * (t : ℝ) := by
        dsimp only [ra]; field_simp [hLa_rpos.ne']
      have h9 : (ra + 9 * ra ^ 2 / (1 - spectralExp (C.pow T))) * (La : ℝ) ≤
          (1 + min δ 1 / 2) * (r * (t : ℝ)) := by
        calc (ra + 9 * ra ^ 2 / (1 - spectralExp (C.pow T))) * (La : ℝ)
            ≤ (ra + 18 * ra ^ 2) * (La : ℝ) := by
              exact mul_le_mul_of_nonneg_right (add_le_add le_rfl h18) hLa_rpos.le
          _ = (1 + 18 * ra) * (ra * (La : ℝ)) := by ring
          _ = (1 + 18 * ra) * (r * (t : ℝ)) := by rw [hraLa]
          _ ≤ (1 + min δ 1 / 2) * (r * (t : ℝ)) := by
              refine mul_le_mul_of_nonneg_right (by linarith) ?_
              have hm0 : 0 ≤ min δ 1 := le_min hδ zero_le_one
              dsimp only [r]; positivity
      calc (ra + 9 * ra ^ 2 / (1 - spectralExp (C.pow T))) * (μ * (La : ℝ))
          = ((ra + 9 * ra ^ 2 / (1 - spectralExp (C.pow T))) * (La : ℝ)) * μ := by ring
        _ ≤ ((1 + min δ 1 / 2) * (r * (t : ℝ))) * μ :=
            mul_le_mul_of_nonneg_right h9 hμ.1
        _ = (1 + min δ 1 / 2) * r * (μ * (t : ℝ)) := by ring
    refine hmgf.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hnorm_le zero_le_two)
      (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by
        exact mul_nonneg zero_le_two (piNorm_nonneg _ _))
  refine hjensen.trans ?_
  calc ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
        walkExpect (C.pow T) (φ ᵥ* C.mat ^ a.1) (arithSubLen T t a.1)
          (fun p' => Real.exp ((r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
            ∑ k : Fin (arithSubLen T t a.1), f (p' k)))
      ≤ ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
          (2 * piNorm C.stat φ * Real.exp ((1 + min δ 1 / 2) * r * (μ * (t : ℝ)))) := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (ha_bnd a) (by positivity)
    _ = (∑ a : Fin T, (arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
          (2 * piNorm C.stat φ * Real.exp ((1 + min δ 1 / 2) * r * (μ * (t : ℝ)))) := by
        rw [← Finset.sum_mul]
    _ = 2 * piNorm C.stat φ * Real.exp ((1 + min δ 1 / 2) * r * (μ * (t : ℝ))) := by
        rw [← Finset.sum_div, ← Nat.cast_sum, sum_arithSubLen_eq hT, div_self ht_rpos.ne', one_mul]

/-- Lower-tail MGF helper (`T ≤ t` and parameter `r := δ * (t / T) / (36 * t)`). -/
private theorem theorem_3_1_mgf_below {n : ℕ} (C : MarkovChain n)
    {φ : Fin n → ℝ} (hφ : IsProbDist φ) {T t : ℕ} (hT : 1 ≤ T) (ht : T ≤ t)
    (hmix : IsMixingTime C (1 / 8) T) (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let q : ℕ := t / T
    let r : ℝ := δ * (q : ℝ) / (36 * (t : ℝ))
    let μ : ℝ := ∑ j : Fin n, C.stat j * f j
    walkExpect C φ t (fun p => Real.exp (-(r * ∑ i : Fin t, f (p i)))) ≤
      2 * piNorm C.stat φ * Real.exp ((-1 + δ / 2) * r * (μ * (t : ℝ))) := by
  dsimp only
  set q : ℕ := t / T
  set r : ℝ := δ * (q : ℝ) / (36 * (t : ℝ))
  set μ : ℝ := ∑ j : Fin n, C.stat j * f j
  have ht_pos : 1 ≤ t := hT.trans ht
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hμ := mean_nonneg_le_one C hf
  have hlam : spectralExp (C.pow T) ≤ 1 / 2 := by
    have h1 := claim_3_1_mixing_to_spectral C (by norm_num : (0 : ℝ) ≤ 1 / 8) hmix
    have hsqrt : Real.sqrt (2 * (1 / 8 : ℝ)) = 1 / 2 := by
      rw [show (2 : ℝ) * (1 / 8) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h1.trans_eq hsqrt
  have hlam_lt : spectralExp (C.pow T) < 1 := lt_of_le_of_lt hlam (by norm_num)
  have h1mlam : (1 / 2 : ℝ) ≤ 1 - spectralExp (C.pow T) := by linarith
  have h1mlam_pos : 0 < 1 - spectralExp (C.pow T) := by linarith
  have hjensen := walkExpect_exp_arith_jensen C hφ hT ht f (-r)
  have heq_neg : (fun p : Fin t → Fin n => Real.exp (-(r * ∑ i : Fin t, f (p i)))) =
      (fun p : Fin t → Fin n => Real.exp ((-r) * ∑ i : Fin t, f (p i))) := by
    ext p; congr 1; ring
  rw [heq_neg]
  have ha_bnd : ∀ a : Fin T,
      walkExpect (C.pow T) (φ ᵥ* C.mat ^ a.1) (arithSubLen T t a.1)
          (fun p' => Real.exp ((-r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
            ∑ k : Fin (arithSubLen T t a.1), f (p' k))) ≤
        2 * piNorm C.stat φ * Real.exp ((-1 + δ / 2) * r * (μ * (t : ℝ))) := by
    intro a
    set La : ℕ := arithSubLen T t a.1
    have hLa_ge_q : q ≤ La := div_le_arithSubLen hT ht a.isLt
    have hq_pos : 1 ≤ q := Nat.div_pos ht hT
    have hLa_pos : 1 ≤ La := hq_pos.trans hLa_ge_q
    have hLa_rpos : (0 : ℝ) < (La : ℝ) := Nat.cast_pos.mpr hLa_pos
    set ra : ℝ := r * (t : ℝ) / (La : ℝ)
    have hra_eq : ra = δ * (q : ℝ) / (36 * (La : ℝ)) := by
      dsimp only [ra, r]
      field_simp [ht_rpos.ne', hLa_rpos.ne']
    have hra0 : 0 ≤ ra := by rw [hra_eq]; positivity
    have hra_ub : ra ≤ δ / 36 := by
      rw [hra_eq, div_le_iff₀ (by positivity : (0 : ℝ) < 36 * (La : ℝ))]
      have hqLa : (q : ℝ) ≤ (La : ℝ) := Nat.cast_le.mpr hLa_ge_q
      calc δ * (q : ℝ) ≤ δ * (La : ℝ) := mul_le_mul_of_nonneg_left hqLa hδ0
        _ = δ / 36 * (36 * (La : ℝ)) := by ring
    have hra_18 : ra ≤ (1 - spectralExp (C.pow T)) / 18 := by
      calc ra ≤ δ / 36 := hra_ub
        _ ≤ 1 / 36 := div_le_div_of_nonneg_right hδ1 (by norm_num)
        _ = (1 / 2 : ℝ) / 18 := by norm_num
        _ ≤ (1 - spectralExp (C.pow T)) / 18 := div_le_div_of_nonneg_right h1mlam (by norm_num)
    have heq_sub :
        (fun p' : Fin La → Fin n =>
          Real.exp ((-r * (t : ℝ) / (La : ℝ)) * ∑ k : Fin La, f (p' k))) =
        (fun p' : Fin La → Fin n => Real.exp (-(ra * ∑ k : Fin La, f (p' k)))) := by
      ext p'; congr 1; dsimp only [ra]; ring
    rw [heq_sub]
    have hmgf := claim_B_1_mgf_step_dep (C.pow T) hlam_lt
      (isProbDist_vecMul_pow C hφ a.1) hLa_pos (fun _ => f) (fun _ => hf) hra0 hra_18
    have hMsum_eq : (∑ i : Fin La, ∑ j : Fin n, (C.pow T).stat j * f j) = μ * (La : ℝ) := by
      simp only [MarkovChain.pow, μ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    have hnorm_le : piNorm (C.pow T).stat (φ ᵥ* C.mat ^ a.1) ≤ piNorm C.stat φ := by
      simpa [MarkovChain.pow] using piNorm_vecMul_pow_le C φ a.1
    rw [hMsum_eq] at hmgf
    have hexp_le :
        (-ra + 9 * ra ^ 2 / (1 - spectralExp (C.pow T))) * (μ * (La : ℝ)) ≤
          (-1 + δ / 2) * r * (μ * (t : ℝ)) := by
      have h18 : 9 * ra ^ 2 / (1 - spectralExp (C.pow T)) ≤ 18 * ra ^ 2 := by
        rw [div_le_iff₀ h1mlam_pos]
        have : 0 ≤ ra ^ 2 := sq_nonneg ra
        nlinarith
      have hraLa : ra * (La : ℝ) = r * (t : ℝ) := by
        dsimp only [ra]; field_simp [hLa_rpos.ne']
      have h9 : (-ra + 9 * ra ^ 2 / (1 - spectralExp (C.pow T))) * (La : ℝ) ≤
          (-1 + δ / 2) * (r * (t : ℝ)) := by
        calc (-ra + 9 * ra ^ 2 / (1 - spectralExp (C.pow T))) * (La : ℝ)
            ≤ (-ra + 18 * ra ^ 2) * (La : ℝ) :=
              mul_le_mul_of_nonneg_right (add_le_add le_rfl h18) hLa_rpos.le
          _ = (-1 + 18 * ra) * (ra * (La : ℝ)) := by ring
          _ = (-1 + 18 * ra) * (r * (t : ℝ)) := by rw [hraLa]
          _ ≤ (-1 + δ / 2) * (r * (t : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [r]; positivity)
      calc (-ra + 9 * ra ^ 2 / (1 - spectralExp (C.pow T))) * (μ * (La : ℝ))
          = ((-ra + 9 * ra ^ 2 / (1 - spectralExp (C.pow T))) * (La : ℝ)) * μ := by ring
        _ ≤ ((-1 + δ / 2) * (r * (t : ℝ))) * μ :=
            mul_le_mul_of_nonneg_right h9 hμ.1
        _ = (-1 + δ / 2) * r * (μ * (t : ℝ)) := by ring
    refine hmgf.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hnorm_le zero_le_two)
      (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by
        exact mul_nonneg zero_le_two (piNorm_nonneg _ _))
  refine hjensen.trans ?_
  calc ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
        walkExpect (C.pow T) (φ ᵥ* C.mat ^ a.1) (arithSubLen T t a.1)
          (fun p' => Real.exp ((-r * (t : ℝ) / (arithSubLen T t a.1 : ℝ)) *
            ∑ k : Fin (arithSubLen T t a.1), f (p' k)))
      ≤ ∑ a : Fin T, ((arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
          (2 * piNorm C.stat φ * Real.exp ((-1 + δ / 2) * r * (μ * (t : ℝ)))) := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (ha_bnd a) (by positivity)
    _ = (∑ a : Fin T, (arithSubLen T t a.1 : ℝ) / (t : ℝ)) *
          (2 * piNorm C.stat φ * Real.exp ((-1 + δ / 2) * r * (μ * (t : ℝ)))) := by
        rw [← Finset.sum_mul]
    _ = 2 * piNorm C.stat φ * Real.exp ((-1 + δ / 2) * r * (μ * (t : ℝ))) := by
        rw [← Finset.sum_div, ← Nat.cast_sum, sum_arithSubLen_eq hT, div_self ht_rpos.ne', one_mul]

/-- **Repaired `CLLM '12` Theorem 3.1 (Divisible-Horizon Upper Tail, `T ∣ t`):**
When `T ∣ t` (`1 ≤ T ≤ t`) and `IsMixingTime C (1/8) T`, recovers the exact `1 / (72 * T)` exponent
with zero dependence on `real.log` and full `[0, ∞)` validity in `δ`. -/
theorem theorem_3_1_upper_div {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : IsProbDist φ)
    {T t : ℕ} (hT : 1 ≤ T) (ht : T ≤ t) (hdvd : T ∣ t) (hmix : IsMixingTime C (1 / 8) T)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    let μ : ℝ := ∑ j : Fin n, C.stat j * f j
    walkProb C φ t (fun p => (1 + δ) * (μ * t) ≤ ∑ i : Fin t, f (p i)) ≤
      2 * piNorm C.stat φ * Real.exp (-(min δ 1 * δ * (μ * t) / (72 * T))) := by
  dsimp only
  set q : ℕ := t / T
  set r : ℝ := min δ 1 * (q : ℝ) / (36 * (t : ℝ))
  set μ : ℝ := ∑ j : Fin n, C.stat j * f j
  have ht_pos : 1 ≤ t := hT.trans ht
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hμ := mean_nonneg_le_one C hf
  have hr0 : 0 ≤ r := by
    have hm0 : 0 ≤ min δ 1 := le_min hδ zero_le_one
    positivity
  have hmk := walkProb_ge_le_exp C hφ.1 (fun p : Fin t → Fin n => ∑ i : Fin t, f (p i))
    hr0 ((1 + δ) * (μ * (t : ℝ)))
  have hmgf := theorem_3_1_mgf_above C hφ hT ht hmix f hf hδ
  have hqT : (q : ℝ) * (T : ℝ) = (t : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hexp_eq : -r * ((1 + δ) * (μ * (t : ℝ))) + (1 + min δ 1 / 2) * r * (μ * (t : ℝ)) ≤
      -(min δ 1 * δ * (μ * (t : ℝ)) / (72 * (T : ℝ))) := by
    have hr_simp : r * (t : ℝ) = min δ 1 * (t : ℝ) / (36 * (T : ℝ)) := by
      have hrt : r * (t : ℝ) = min δ 1 * (q : ℝ) / 36 := by
        dsimp only [r]; field_simp [ht_rpos.ne']
      calc r * (t : ℝ) = min δ 1 * (q : ℝ) / 36 := hrt
        _ = min δ 1 * ((q : ℝ) * (T : ℝ)) / (36 * (T : ℝ)) := by
            field_simp [hT_rpos.ne']
        _ = min δ 1 * (t : ℝ) / (36 * (T : ℝ)) := by rw [hqT]
    have hcoeff : min δ 1 / 2 - δ ≤ -(δ / 2) := by linarith [min_le_left δ 1]
    calc -r * ((1 + δ) * (μ * (t : ℝ))) + (1 + min δ 1 / 2) * r * (μ * (t : ℝ))
        = (min δ 1 / 2 - δ) * ((r * (t : ℝ)) * μ) := by ring
      _ ≤ -(δ / 2) * ((r * (t : ℝ)) * μ) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (mul_nonneg hr0 ht_rpos.le) hμ.1)
      _ = -(min δ 1 * δ * (μ * (t : ℝ)) / (72 * (T : ℝ))) := by
          rw [hr_simp]; ring
  calc walkProb C φ t (fun p => (1 + δ) * (μ * t) ≤ ∑ i : Fin t, f (p i))
      ≤ Real.exp (-r * ((1 + δ) * (μ * t))) *
          walkExpect C φ t (fun p => Real.exp (r * ∑ i : Fin t, f (p i))) := hmk
    _ ≤ Real.exp (-r * ((1 + δ) * (μ * t))) *
          (2 * piNorm C.stat φ * Real.exp ((1 + min δ 1 / 2) * r * (μ * t))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = 2 * piNorm C.stat φ *
          Real.exp (-r * ((1 + δ) * (μ * t)) + (1 + min δ 1 / 2) * r * (μ * t)) := by
        rw [mul_left_comm, ← Real.exp_add]
    _ ≤ 2 * piNorm C.stat φ * Real.exp (-(min δ 1 * δ * (μ * t) / (72 * T))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_eq)
          (mul_nonneg zero_le_two (piNorm_nonneg _ _))

/-- **Repaired `CLLM '12` Theorem 3.1 (General Horizon Upper Tail, `[CLLM12-E3, E4]`):**
Holds for EVERY `1 ≤ T`, EVERY `1 ≤ t` (both `1 ≤ t < T` and `T ≤ t`), and EVERY `δ ≥ 0`
(both `δ ≤ 1` and `δ > 1`) with exponent `-(min δ 1 * δ * (μ * t) / (144 * T))`. -/
theorem theorem_3_1_upper {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : IsProbDist φ)
    {T t : ℕ} (hT : 1 ≤ T) (ht : 1 ≤ t) (hmix : IsMixingTime C (1 / 8) T)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    let μ : ℝ := ∑ j : Fin n, C.stat j * f j
    walkProb C φ t (fun p => (1 + δ) * (μ * t) ≤ ∑ i : Fin t, f (p i)) ≤
      2 * piNorm C.stat φ * Real.exp (-(min δ 1 * δ * (μ * t) / (144 * T))) := by
  dsimp only
  set μ : ℝ := ∑ j : Fin n, C.stat j * f j
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hμ := mean_nonneg_le_one C hf
  by_cases hTt : T ≤ t
  · set q : ℕ := t / T
    set r : ℝ := min δ 1 * (q : ℝ) / (36 * (t : ℝ))
    have hq_pos : 1 ≤ q := Nat.div_pos hTt hT
    have hr0 : 0 ≤ r := by
      have hm0 : 0 ≤ min δ 1 := le_min hδ zero_le_one
      positivity
    have hmk := walkProb_ge_le_exp C hφ.1 (fun p : Fin t → Fin n => ∑ i : Fin t, f (p i))
      hr0 ((1 + δ) * (μ * (t : ℝ)))
    have hmgf := theorem_3_1_mgf_above C hφ hT hTt hmix f hf hδ
    have ht_lt : t < 2 * q * T := by
      have hsucc := Nat.lt_mul_div_succ t hT
      have h2q : t / T + 1 ≤ 2 * q := by dsimp only [q]; omega
      calc t < T * (t / T + 1) := hsucc
        _ = (t / T + 1) * T := Nat.mul_comm _ _
        _ ≤ (2 * q) * T := Nat.mul_le_mul_right T h2q
    have ht_ltR : (t : ℝ) ≤ 2 * (q : ℝ) * (T : ℝ) := by exact_mod_cast ht_lt.le
    have hrt_lb : min δ 1 * (t : ℝ) / (72 * (T : ℝ)) ≤ r * (t : ℝ) := by
      have hm0 : 0 ≤ min δ 1 := le_min hδ zero_le_one
      have hr_s : r * (t : ℝ) = min δ 1 * (q : ℝ) / 36 := by
        dsimp only [r]; field_simp [ht_rpos.ne']
      rw [hr_s, div_le_div_iff₀ (by positivity) (by norm_num)]
      calc min δ 1 * (t : ℝ) * 36
          ≤ min δ 1 * (2 * (q : ℝ) * (T : ℝ)) * 36 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_ltR hm0) (by norm_num)
        _ = min δ 1 * (q : ℝ) * (72 * (T : ℝ)) := by ring
    have hexp_eq :
        -r * ((1 + δ) * (μ * (t : ℝ))) + (1 + min δ 1 / 2) * r * (μ * (t : ℝ)) ≤
          -(min δ 1 * δ * (μ * (t : ℝ)) / (144 * (T : ℝ))) := by
      have hcoeff : min δ 1 / 2 - δ ≤ -(δ / 2) := by linarith [min_le_left δ 1]
      calc -r * ((1 + δ) * (μ * (t : ℝ))) + (1 + min δ 1 / 2) * r * (μ * (t : ℝ))
          = (min δ 1 / 2 - δ) * ((r * (t : ℝ)) * μ) := by ring
        _ ≤ -(δ / 2) * ((r * (t : ℝ)) * μ) :=
            mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (mul_nonneg hr0 ht_rpos.le) hμ.1)
        _ ≤ -(δ / 2) * ((min δ 1 * (t : ℝ) / (72 * (T : ℝ))) * μ) := by
            have hneg : -(δ / 2) ≤ 0 := by linarith
            exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hrt_lb hμ.1) hneg
        _ = -(min δ 1 * δ * (μ * (t : ℝ)) / (144 * (T : ℝ))) := by ring
    calc walkProb C φ t (fun p => (1 + δ) * (μ * t) ≤ ∑ i : Fin t, f (p i))
        ≤ Real.exp (-r * ((1 + δ) * (μ * t))) *
            walkExpect C φ t (fun p => Real.exp (r * ∑ i : Fin t, f (p i))) := hmk
      _ ≤ Real.exp (-r * ((1 + δ) * (μ * t))) *
            (2 * piNorm C.stat φ * Real.exp ((1 + min δ 1 / 2) * r * (μ * t))) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = 2 * piNorm C.stat φ *
            Real.exp (-r * ((1 + δ) * (μ * t)) + (1 + min δ 1 / 2) * r * (μ * t)) := by
          rw [mul_left_comm, ← Real.exp_add]
      _ ≤ 2 * piNorm C.stat φ * Real.exp (-(min δ 1 * δ * (μ * t) / (144 * T))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_eq)
            (mul_nonneg zero_le_two (piNorm_nonneg _ _))
  · have ht_lt_T : t < T := Nat.lt_of_not_ge hTt
    by_cases hcap : (1 + δ) * (μ * (t : ℝ)) ≤ (t : ℝ)
    · have hmul_le : (1 + δ) * μ ≤ 1 := by
        nlinarith [ht_rpos]
      have hprod_le : min δ 1 * δ * μ ≤ 1 := by
        calc min δ 1 * δ * μ ≤ 1 * (1 + δ) * μ := by
              refine mul_le_mul_of_nonneg_right ?_ hμ.1
              exact mul_le_mul (min_le_right δ 1) (by linarith) hδ zero_le_one
          _ = (1 + δ) * μ := by ring
          _ ≤ 1 := hmul_le
      have hc : min δ 1 * δ * (μ * (t : ℝ)) / (144 * (T : ℝ)) ≤ 1 / 72 := by
        rw [div_le_iff₀ (by positivity)]
        have htT_r : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht_lt_T.le
        calc min δ 1 * δ * (μ * (t : ℝ))
            = (min δ 1 * δ * μ) * (t : ℝ) := by ring
          _ ≤ 1 * (T : ℝ) := mul_le_mul hprod_le htT_r ht_rpos.le zero_le_one
          _ ≤ (1 / 72 : ℝ) * (144 * (T : ℝ)) := by nlinarith [hT_rpos]
      exact (walkProb_le_one C hφ t _).trans (two_piNorm_mul_exp_ge_one C hφ hc)
    · have hzero : walkProb C φ t (fun p => (1 + δ) * (μ * t) ≤ ∑ i : Fin t, f (p i)) = 0 := by
        unfold walkProb walkExpect
        refine Finset.sum_eq_zero fun p _ => ?_
        have hsum_le : ∑ i : Fin t, f (p i) ≤ (t : ℝ) := by
          calc ∑ i : Fin t, f (p i) ≤ ∑ _i : Fin t, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hf _).2
            _ = (t : ℝ) := by simp
        have hfalse : ¬((1 + δ) * (μ * t) ≤ ∑ i : Fin t, f (p i)) := by linarith
        simp [hfalse]
      rw [hzero]
      exact mul_nonneg (mul_nonneg zero_le_two (piNorm_nonneg _ _)) (Real.exp_pos _).le

/-- **Repaired `CLLM '12` Theorem 3.1 (Divisible-Horizon Lower Tail, `T ∣ t`):**
When `T ∣ t` (`1 ≤ T ≤ t`) and `0 ≤ δ ≤ 1`, recovers the exact `1 / (72 * T)` lower-tail exponent. -/
theorem theorem_3_1_lower_div {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : IsProbDist φ)
    {T t : ℕ} (hT : 1 ≤ T) (ht : T ≤ t) (hdvd : T ∣ t) (hmix : IsMixingTime C (1 / 8) T)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let μ : ℝ := ∑ j : Fin n, C.stat j * f j
    walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (1 - δ) * (μ * t)) ≤
      2 * piNorm C.stat φ * Real.exp (-(δ ^ 2 * (μ * t) / (72 * T))) := by
  dsimp only
  set q : ℕ := t / T
  set r : ℝ := δ * (q : ℝ) / (36 * (t : ℝ))
  set μ : ℝ := ∑ j : Fin n, C.stat j * f j
  have ht_pos : 1 ≤ t := hT.trans ht
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hμ := mean_nonneg_le_one C hf
  have hr0 : 0 ≤ r := by positivity
  have hmk := walkProb_le_le_exp C hφ.1 (fun p : Fin t → Fin n => ∑ i : Fin t, f (p i))
    hr0 ((1 - δ) * (μ * (t : ℝ)))
  have hmgf := theorem_3_1_mgf_below C hφ hT ht hmix f hf hδ0 hδ1
  have hqT : (q : ℝ) * (T : ℝ) = (t : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
  have hexp_eq : r * ((1 - δ) * (μ * (t : ℝ))) + (-1 + δ / 2) * r * (μ * (t : ℝ)) =
      -(δ ^ 2 * (μ * (t : ℝ)) / (72 * (T : ℝ))) := by
    have hr_simp : r * (t : ℝ) = δ * (t : ℝ) / (36 * (T : ℝ)) := by
      dsimp only [r]
      field_simp [ht_rpos.ne', hT_rpos.ne']
      nlinarith [hqT]
    calc r * ((1 - δ) * (μ * (t : ℝ))) + (-1 + δ / 2) * r * (μ * (t : ℝ))
        = -(δ / 2) * ((r * (t : ℝ)) * μ) := by ring
      _ = -(δ ^ 2 * (μ * (t : ℝ)) / (72 * (T : ℝ))) := by rw [hr_simp]; ring
  calc walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (1 - δ) * (μ * t))
      ≤ Real.exp (r * ((1 - δ) * (μ * t))) *
          walkExpect C φ t (fun p => Real.exp (-(r * ∑ i : Fin t, f (p i)))) := hmk
    _ ≤ Real.exp (r * ((1 - δ) * (μ * t))) *
          (2 * piNorm C.stat φ * Real.exp ((-1 + δ / 2) * r * (μ * t))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = 2 * piNorm C.stat φ *
          Real.exp (r * ((1 - δ) * (μ * t)) + (-1 + δ / 2) * r * (μ * t)) := by
        rw [mul_left_comm, ← Real.exp_add]
    _ = 2 * piNorm C.stat φ * Real.exp (-(δ ^ 2 * (μ * t) / (72 * T))) := by rw [hexp_eq]

/-- **Repaired `CLLM '12` Theorem 3.1 (General Horizon Lower Tail, `[CLLM12-E3, E4]`):**
Holds for EVERY `1 ≤ T`, EVERY `1 ≤ t`, and EVERY `0 ≤ δ ≤ 1` with exponent
`-(δ ^ 2 * (μ * t) / (144 * T))`. -/
theorem theorem_3_1_lower {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : IsProbDist φ)
    {T t : ℕ} (hT : 1 ≤ T) (ht : 1 ≤ t) (hmix : IsMixingTime C (1 / 8) T)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let μ : ℝ := ∑ j : Fin n, C.stat j * f j
    walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (1 - δ) * (μ * t)) ≤
      2 * piNorm C.stat φ * Real.exp (-(δ ^ 2 * (μ * t) / (144 * T))) := by
  dsimp only
  set μ : ℝ := ∑ j : Fin n, C.stat j * f j
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hμ := mean_nonneg_le_one C hf
  by_cases hTt : T ≤ t
  · set q : ℕ := t / T
    set r : ℝ := δ * (q : ℝ) / (36 * (t : ℝ))
    have hq_pos : 1 ≤ q := Nat.div_pos hTt hT
    have hr0 : 0 ≤ r := by positivity
    have hmk := walkProb_le_le_exp C hφ.1 (fun p : Fin t → Fin n => ∑ i : Fin t, f (p i))
      hr0 ((1 - δ) * (μ * (t : ℝ)))
    have hmgf := theorem_3_1_mgf_below C hφ hT hTt hmix f hf hδ0 hδ1
    have ht_lt : t < 2 * q * T := by
      have hsucc := Nat.lt_mul_div_succ t hT
      have h2q : t / T + 1 ≤ 2 * q := by dsimp only [q]; omega
      calc t < T * (t / T + 1) := hsucc
        _ = (t / T + 1) * T := Nat.mul_comm _ _
        _ ≤ (2 * q) * T := Nat.mul_le_mul_right T h2q
    have ht_ltR : (t : ℝ) ≤ 2 * (q : ℝ) * (T : ℝ) := by exact_mod_cast ht_lt.le
    have hrt_lb : δ * (t : ℝ) / (72 * (T : ℝ)) ≤ r * (t : ℝ) := by
      have hr_s : r * (t : ℝ) = δ * (q : ℝ) / 36 := by
        dsimp only [r]; field_simp [ht_rpos.ne']
      rw [hr_s, div_le_div_iff₀ (by positivity) (by norm_num)]
      calc δ * (t : ℝ) * 36
          ≤ δ * (2 * (q : ℝ) * (T : ℝ)) * 36 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_ltR hδ0) (by norm_num)
        _ = δ * (q : ℝ) * (72 * (T : ℝ)) := by ring
    have hexp_eq :
        r * ((1 - δ) * (μ * (t : ℝ))) + (-1 + δ / 2) * r * (μ * (t : ℝ)) ≤
          -(δ ^ 2 * (μ * (t : ℝ)) / (144 * (T : ℝ))) := by
      calc r * ((1 - δ) * (μ * (t : ℝ))) + (-1 + δ / 2) * r * (μ * (t : ℝ))
          = -(δ / 2) * ((r * (t : ℝ)) * μ) := by ring
        _ ≤ -(δ / 2) * ((δ * (t : ℝ) / (72 * (T : ℝ))) * μ) := by
            have hneg : -(δ / 2) ≤ 0 := by linarith
            exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hrt_lb hμ.1) hneg
        _ = -(δ ^ 2 * (μ * (t : ℝ)) / (144 * (T : ℝ))) := by ring
    calc walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (1 - δ) * (μ * t))
        ≤ Real.exp (r * ((1 - δ) * (μ * t))) *
            walkExpect C φ t (fun p => Real.exp (-(r * ∑ i : Fin t, f (p i)))) := hmk
      _ ≤ Real.exp (r * ((1 - δ) * (μ * t))) *
            (2 * piNorm C.stat φ * Real.exp ((-1 + δ / 2) * r * (μ * t))) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = 2 * piNorm C.stat φ *
            Real.exp (r * ((1 - δ) * (μ * t)) + (-1 + δ / 2) * r * (μ * t)) := by
          rw [mul_left_comm, ← Real.exp_add]
      _ ≤ 2 * piNorm C.stat φ * Real.exp (-(δ ^ 2 * (μ * t) / (144 * T))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_eq)
            (mul_nonneg zero_le_two (piNorm_nonneg _ _))
  · have ht_lt_T : t < T := Nat.lt_of_not_ge hTt
    have hc : δ ^ 2 * (μ * (t : ℝ)) / (144 * (T : ℝ)) ≤ 1 / 72 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : δ ^ 2 ≤ 1 := by nlinarith
      have htT_r : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht_lt_T.le
      have hmt : μ * (t : ℝ) ≤ (T : ℝ) := by
        calc μ * (t : ℝ) ≤ 1 * (t : ℝ) := mul_le_mul_of_nonneg_right hμ.2 ht_rpos.le
          _ ≤ (T : ℝ) := by linarith
      calc δ ^ 2 * (μ * (t : ℝ)) ≤ 1 * (T : ℝ) :=
            mul_le_mul hsq hmt (mul_nonneg hμ.1 ht_rpos.le) zero_le_one
        _ ≤ (1 / 72 : ℝ) * (144 * (T : ℝ)) := by nlinarith [hT_rpos]
    exact (walkProb_le_one C hφ t _).trans (two_piNorm_mul_exp_ge_one C hφ hc)

/-- **Two-Sided Multiplicative Mixing-Time Chernoff Bound (`theorem_3_1_two_sided`):**
Combines `theorem_3_1_upper` and `theorem_3_1_lower` for `0 ≤ δ ≤ 1` (`t ≥ 1`, `T ≥ 1`). -/
theorem theorem_3_1_two_sided {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ} (hφ : IsProbDist φ)
    {T t : ℕ} (hT : 1 ≤ T) (ht : 1 ≤ t) (hmix : IsMixingTime C (1 / 8) T)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let μ : ℝ := ∑ j : Fin n, C.stat j * f j
    walkProb C φ t (fun p => δ * (μ * t) ≤ |∑ i : Fin t, f (p i) - μ * t|) ≤
      4 * piNorm C.stat φ * Real.exp (-(δ ^ 2 * (μ * t) / (144 * T))) := by
  dsimp only
  set μ : ℝ := ∑ j : Fin n, C.stat j * f j
  have hup := theorem_3_1_upper C hφ hT ht hmix f hf hδ0
  have hlow := theorem_3_1_lower C hφ hT ht hmix f hf hδ0 hδ1
  rw [min_eq_left hδ1, ← sq] at hup
  have hpt :
      walkProb C φ t (fun p => δ * (μ * t) ≤ |∑ i : Fin t, f (p i) - μ * t|) ≤
        walkProb C φ t (fun p => (1 + δ) * (μ * t) ≤ ∑ i : Fin t, f (p i)) +
          walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (1 - δ) * (μ * t)) := by
    have hsum_eq :
        walkProb C φ t (fun p => (1 + δ) * (μ * t) ≤ ∑ i : Fin t, f (p i)) +
          walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (1 - δ) * (μ * t)) =
        walkExpect C φ t (fun p =>
          (if (1 + δ) * (μ * t) ≤ ∑ i : Fin t, f (p i) then (1 : ℝ) else 0) +
          (if ∑ i : Fin t, f (p i) ≤ (1 - δ) * (μ * t) then 1 else 0)) := by
      unfold walkProb walkExpect
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsum_eq]
    refine walkExpect_mono C hφ.1 fun p => ?_
    set S := ∑ i : Fin t, f (p i)
    change (if δ * (μ * t) ≤ |S - μ * t| then (1 : ℝ) else 0) ≤
      (if (1 + δ) * (μ * t) ≤ S then 1 else 0) + (if S ≤ (1 - δ) * (μ * t) then 1 else 0)
    by_cases h1 : δ * (μ * t) ≤ |S - μ * t|
    · simp only [h1, ↓reduceIte]
      rcases le_abs'.mp h1 with hlt | hge
      · have h3 : S ≤ (1 - δ) * (μ * t) := by linarith
        simp only [h3, ↓reduceIte]
        split_ifs <;> norm_num
      · have h2 : (1 + δ) * (μ * t) ≤ S := by linarith
        simp only [h2, ↓reduceIte]
        split_ifs <;> norm_num
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
  calc walkProb C φ t (fun p => δ * (μ * t) ≤ |∑ i : Fin t, f (p i) - μ * t|)
      ≤ walkProb C φ t (fun p => (1 + δ) * (μ * t) ≤ ∑ i : Fin t, f (p i)) +
          walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (1 - δ) * (μ * t)) := hpt
    _ ≤ 2 * piNorm C.stat φ * Real.exp (-(δ ^ 2 * (μ * t) / (144 * T))) +
          2 * piNorm C.stat φ * Real.exp (-(δ ^ 2 * (μ * t) / (144 * T))) :=
        add_le_add hup hlow
    _ = 4 * piNorm C.stat φ * Real.exp (-(δ ^ 2 * (μ * t) / (144 * T))) := by ring

/-- **Additive Hoeffding Specialization (`mixingTime_additive_hoeffding`):**
For `0 < ε ≤ 1`, `IsMixingTime C (1/8) T`, and any `[0, 1]`-valued `f`:
`Pr[|∑ f(X_i) - μ t| ≥ ε t] ≤ 4 ‖φ‖_π exp (-(ε^2 t / (144 T)))` (plus both one-sided tails). -/
theorem mixingTime_additive_hoeffding {n : ℕ} (C : MarkovChain n) {φ : Fin n → ℝ}
    (hφ : IsProbDist φ) {T t : ℕ} (hT : 1 ≤ T) (ht : 1 ≤ t)
    (hmix : IsMixingTime C (1 / 8) T) (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let μ : ℝ := ∑ j : Fin n, C.stat j * f j
    walkProb C φ t (fun p => (μ + ε) * t ≤ ∑ i : Fin t, f (p i)) ≤
      2 * piNorm C.stat φ * Real.exp (-(ε ^ 2 * t / (144 * T))) ∧
    walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (μ - ε) * t) ≤
      2 * piNorm C.stat φ * Real.exp (-(ε ^ 2 * t / (144 * T))) ∧
    walkProb C φ t (fun p => ε * t ≤ |∑ i : Fin t, f (p i) - μ * t|) ≤
      4 * piNorm C.stat φ * Real.exp (-(ε ^ 2 * t / (144 * T))) := by
  dsimp only
  set μ : ℝ := ∑ j : Fin n, C.stat j * f j
  have hμ := mean_nonneg_le_one C hf
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hup : walkProb C φ t (fun p => (μ + ε) * t ≤ ∑ i : Fin t, f (p i)) ≤
      2 * piNorm C.stat φ * Real.exp (-(ε ^ 2 * t / (144 * T))) := by
    rcases eq_or_lt_of_le hμ.1 with hμ0 | hμ_pos
    · have hf0 : ∀ j : Fin n, f j = 0 := fun j => by
        have hsum0 : ∑ i : Fin n, C.stat i * f i = 0 := hμ0.symm
        have hle := Finset.single_le_sum (f := fun i => C.stat i * f i)
          (fun i _ => mul_nonneg (C.stat_nonneg i) (hf i).1) (Finset.mem_univ j)
        have hzero : C.stat j * f j = 0 := le_antisymm (by linarith)
          (mul_nonneg (C.stat_nonneg j) (hf j).1)
        exact (mul_eq_zero.mp hzero).resolve_left (C.stat_pos j).ne'
      have hw0 : walkProb C φ t (fun p => (μ + ε) * t ≤ ∑ i : Fin t, f (p i)) = 0 := by
        unfold walkProb walkExpect
        refine Finset.sum_eq_zero fun p _ => ?_
        have hS : ∑ i : Fin t, f (p i) = 0 := Finset.sum_eq_zero fun i _ => hf0 _
        have hgt : 0 < (μ + ε) * (t : ℝ) := mul_pos (by linarith) ht_rpos
        have hfalse : ¬((μ + ε) * t ≤ ∑ i : Fin t, f (p i)) := by linarith
        simp [hfalse]
      rw [hw0]
      exact mul_nonneg (mul_nonneg zero_le_two (piNorm_nonneg _ _)) (Real.exp_pos _).le
    · set δ : ℝ := ε / μ
      have hδ0 : 0 ≤ δ := div_nonneg hε0.le hμ_pos.le
      have hmult : (1 + δ) * (μ * (t : ℝ)) = (μ + ε) * (t : ℝ) := by
        calc (1 + ε / μ) * (μ * (t : ℝ))
            = (μ + ε / μ * μ) * (t : ℝ) := by ring
          _ = (μ + ε) * (t : ℝ) := by rw [div_mul_cancel₀ ε hμ_pos.ne']
      have h31 := theorem_3_1_upper C hφ hT ht hmix f hf hδ0
      have hprod_lb : ε ^ 2 * (t : ℝ) ≤ min δ 1 * δ * (μ * (t : ℝ)) := by
        have hε2 : ε ^ 2 ≤ min δ 1 * δ * μ := by
          rcases le_total δ 1 with hle | hgt
          · have h1 : min δ 1 * δ * μ = ε ^ 2 / μ := by
              rw [min_eq_left hle]; dsimp only [δ]; field_simp [hμ_pos.ne']
            rw [h1, le_div_iff₀ hμ_pos]
            exact mul_le_of_le_one_right (sq_nonneg ε) hμ.2
          · rw [min_eq_right hgt, one_mul]
            have h1 : δ * μ = ε := div_mul_cancel₀ ε hμ_pos.ne'
            rw [h1]
            nlinarith
        exact (mul_le_mul_of_nonneg_right hε2 ht_rpos.le).trans_eq (by ring)
      have hexp : Real.exp (-(min δ 1 * δ * (μ * t) / (144 * T))) ≤
          Real.exp (-(ε ^ 2 * t / (144 * T))) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv := div_le_div_of_nonneg_right hprod_lb (by positivity : (0 : ℝ) ≤ 144 * (T : ℝ))
        linarith
      change walkProb C φ t (fun p => (1 + δ) * (μ * t) ≤ ∑ i : Fin t, f (p i)) ≤ _ at h31
      simp only [hmult] at h31
      exact h31.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg zero_le_two (piNorm_nonneg _ _)))
  have hlow : walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (μ - ε) * t) ≤
      2 * piNorm C.stat φ * Real.exp (-(ε ^ 2 * t / (144 * T))) := by
    by_cases hlt : μ < ε
    · have hw0 : walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (μ - ε) * t) = 0 := by
        unfold walkProb walkExpect
        refine Finset.sum_eq_zero fun p _ => ?_
        have hS0 : 0 ≤ ∑ i : Fin t, f (p i) := Finset.sum_nonneg fun i _ => (hf _).1
        have hneg : (μ - ε) * (t : ℝ) < 0 := mul_neg_of_neg_of_pos (by linarith) ht_rpos
        have hfalse : ¬(∑ i : Fin t, f (p i) ≤ (μ - ε) * t) := by linarith
        simp [hfalse]
      rw [hw0]
      exact mul_nonneg (mul_nonneg zero_le_two (piNorm_nonneg _ _)) (Real.exp_pos _).le
    · have hε_le_μ : ε ≤ μ := le_of_not_gt hlt
      have hμ_pos : 0 < μ := lt_of_lt_of_le hε0 hε_le_μ
      set δ : ℝ := ε / μ
      have hδ0 : 0 ≤ δ := div_nonneg hε0.le hμ_pos.le
      have hδ1 : δ ≤ 1 := (div_le_one hμ_pos).mpr hε_le_μ
      have hmult : (1 - δ) * (μ * (t : ℝ)) = (μ - ε) * (t : ℝ) := by
        calc (1 - ε / μ) * (μ * (t : ℝ))
            = (μ - ε / μ * μ) * (t : ℝ) := by ring
          _ = (μ - ε) * (t : ℝ) := by rw [div_mul_cancel₀ ε hμ_pos.ne']
      have h31 := theorem_3_1_lower C hφ hT ht hmix f hf hδ0 hδ1
      have hprod_lb : ε ^ 2 * (t : ℝ) ≤ δ ^ 2 * (μ * (t : ℝ)) := by
        have h1 : δ ^ 2 * μ = ε ^ 2 / μ := by dsimp only [δ]; field_simp [hμ_pos.ne']
        have h2 : ε ^ 2 ≤ δ ^ 2 * μ := by
          rw [h1, le_div_iff₀ hμ_pos]
          exact mul_le_of_le_one_right (sq_nonneg ε) hμ.2
        exact (mul_le_mul_of_nonneg_right h2 ht_rpos.le).trans_eq (by ring)
      have hexp : Real.exp (-(δ ^ 2 * (μ * t) / (144 * T))) ≤
          Real.exp (-(ε ^ 2 * t / (144 * T))) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv := div_le_div_of_nonneg_right hprod_lb (by positivity : (0 : ℝ) ≤ 144 * (T : ℝ))
        linarith
      change walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (1 - δ) * (μ * t)) ≤ _ at h31
      simp only [hmult] at h31
      exact h31.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg zero_le_two (piNorm_nonneg _ _)))
  refine ⟨hup, hlow, ?_⟩
  have hpt :
      walkProb C φ t (fun p => ε * t ≤ |∑ i : Fin t, f (p i) - μ * t|) ≤
        walkProb C φ t (fun p => (μ + ε) * t ≤ ∑ i : Fin t, f (p i)) +
          walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (μ - ε) * t) := by
    have hsum_eq :
        walkProb C φ t (fun p => (μ + ε) * t ≤ ∑ i : Fin t, f (p i)) +
          walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (μ - ε) * t) =
        walkExpect C φ t (fun p =>
          (if (μ + ε) * t ≤ ∑ i : Fin t, f (p i) then (1 : ℝ) else 0) +
          (if ∑ i : Fin t, f (p i) ≤ (μ - ε) * t then 1 else 0)) := by
      unfold walkProb walkExpect
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsum_eq]
    refine walkExpect_mono C hφ.1 fun p => ?_
    set S := ∑ i : Fin t, f (p i)
    change (if ε * t ≤ |S - μ * t| then (1 : ℝ) else 0) ≤
      (if (μ + ε) * t ≤ S then 1 else 0) + (if S ≤ (μ - ε) * t then 1 else 0)
    by_cases h1 : ε * t ≤ |S - μ * t|
    · simp only [h1, ↓reduceIte]
      rcases le_abs'.mp h1 with hlt | hge
      · have h3 : S ≤ (μ - ε) * t := by linarith
        simp only [h3, ↓reduceIte]
        split_ifs <;> norm_num
      · have h2 : (μ + ε) * t ≤ S := by linarith
        simp only [h2, ↓reduceIte]
        split_ifs <;> norm_num
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
  calc walkProb C φ t (fun p => ε * t ≤ |∑ i : Fin t, f (p i) - μ * t|)
      ≤ walkProb C φ t (fun p => (μ + ε) * t ≤ ∑ i : Fin t, f (p i)) +
          walkProb C φ t (fun p => ∑ i : Fin t, f (p i) ≤ (μ - ε) * t) := hpt
    _ ≤ 2 * piNorm C.stat φ * Real.exp (-(ε ^ 2 * t / (144 * T))) +
          2 * piNorm C.stat φ * Real.exp (-(ε ^ 2 * t / (144 * T))) := add_le_add hup hlow
    _ = 4 * piNorm C.stat φ * Real.exp (-(ε ^ 2 * t / (144 * T))) := by ring

/-- Symmetric lazy 2-state Markov chain `[[1 - p, p], [p, 1 - p]]` (`0 < p < 1/2`)
witnessing asymptotic tightness of `t / T(1/8)` in `Theorem 3.1`. -/
noncomputable def twoStateChain (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) : MarkovChain 2 where
  mat := ![![1 - p, p], ![p, 1 - p]]
  nonneg i j := by fin_cases i <;> fin_cases j <;> simp <;> linarith
  row_sum i := by fin_cases i <;> simp
  stat := ![1 / 2, 1 / 2]
  stat_pos i := by fin_cases i <;> norm_num
  stat_sum := by norm_num [Fin.sum_univ_two]
  stat_inv := by
    ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- Exact spectral expansion `λ(twoStateChain p) = 1 - 2 * p`. -/
theorem twoStateChain_spectralExp (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    spectralExp (twoStateChain p hp0 hp1) = 1 - 2 * p := by
  let C := twoStateChain p hp0 hp1
  have hle : spectralExp C ≤ 1 - 2 * p := by
    refine spectralExp_le_of_forall C (by linarith) fun y hy => ?_
    rw [piInner_stat_right C.stat_pos, Fin.sum_univ_two] at hy
    have hy1 : y 1 = -y 0 := by linarith
    have hmul : y ᵥ* C.mat = (1 - 2 * p) • y := by
      ext j
      fin_cases j
      · simp [C, twoStateChain, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hy1]; ring
      · simp [C, twoStateChain, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hy1]; ring
    rw [hmul, piNorm_smul C.stat_pos, abs_of_nonneg (by linarith)]
  have hge : 1 - 2 * p ≤ spectralExp C := by
    let y : Fin 2 → ℝ := ![1, -1]
    have hy_ne : y ≠ 0 := fun h0 => by
      have := congrFun h0 0; norm_num [y] at this
    have hy_orth : piInner C.stat y C.stat = 0 := by
      rw [piInner_stat_right C.stat_pos, Fin.sum_univ_two]; norm_num [y]
    have hmul : y ᵥ* C.mat = (1 - 2 * p) • y := by
      ext j
      fin_cases j
      · simp [C, twoStateChain, y, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      · simp [C, twoStateChain, y, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
    refine le_spectralExp_of_witness C hy_ne hy_orth ?_
    rw [hmul, piNorm_smul C.stat_pos, abs_of_nonneg (by linarith)]
  exact le_antisymm hle hge

private theorem twoStateChain_matPow (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∀ (k : ℕ) (i j : Fin 2), ((twoStateChain p hp0 hp1).mat ^ k) i j =
      (![![(1 + (1 - 2 * p) ^ k) / 2, (1 - (1 - 2 * p) ^ k) / 2],
        ![(1 - (1 - 2 * p) ^ k) / 2, (1 + (1 - 2 * p) ^ k) / 2]]) i j
  | 0, i, j => by
      fin_cases i <;> fin_cases j <;> simp
  | k + 1, i, j => by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two,
        twoStateChain_matPow p hp0 hp1 k 0 j, twoStateChain_matPow p hp0 hp1 k 1 j]
      fin_cases i <;> fin_cases j <;>
        simp [twoStateChain] <;> ring

/-- **2-State Asymptotic Tightness (`twoStateChain_tightness`):**
For every `0 < p < 1/2`, `T := Nat.ceil (1 / p)` is a `1/8`-mixing horizon (`T ≤ 1/p + 1`)
for `twoStateChain p`, yet on the coordinate indicator `f = ![1, 0]` (`μ = 1/2`), starting from
`diracDist 0` satisfies `exp (-2 * p * t) ≤ Pr[∑ f(X_i) = t]`, matching `exp (-Ω(t / T))` up to
universal constants. -/
theorem twoStateChain_tightness (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (t : ℕ) (ht : 1 ≤ t) :
    let C := twoStateChain p hp0 hp1
    let T := Nat.ceil (1 / p)
    let f : Fin 2 → ℝ := ![1, 0]
    (1 ≤ T ∧ IsMixingTime C (1 / 8) T) ∧
    (∑ j : Fin 2, C.stat j * f j = 1 / 2) ∧
    Real.exp (-2 * p * t) ≤
      walkProb C (diracDist 0) t (fun q => (1 + 1) * ((1 / 2 : ℝ) * t) ≤ ∑ i : Fin t, f (q i)) := by
  dsimp only
  let C := twoStateChain p hp0 hp1
  let T := Nat.ceil (1 / p)
  let f : Fin 2 → ℝ := ![1, 0]
  have hT_pos : 1 ≤ T := Nat.ceil_pos.mpr (div_pos zero_lt_one hp0)
  have hpT : 1 ≤ p * (T : ℝ) := by
    have hc : 1 / p ≤ (T : ℝ) := Nat.le_ceil (1 / p)
    exact (div_le_iff₀' hp0).mp hc
  have hmix : IsMixingTime C (1 / 8) T := by
    have hpow_le : (1 - 2 * p) ^ T ≤ 1 / 4 := by
      have h12p : 1 - 2 * p ≤ Real.exp (-(2 * p)) := by linarith [Real.add_one_le_exp (-(2 * p))]
      have hpow : (1 - 2 * p) ^ T ≤ Real.exp (-(2 * p)) ^ T :=
        pow_le_pow_left₀ (by linarith) h12p T
      have hexpT : Real.exp (-(2 * p)) ^ T = Real.exp (-2 * (p * (T : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ zero_le_two h1 2
          _ = Real.exp ((2 : ℕ) * (1 : ℝ)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 2 := by norm_num
      have hexp2 : Real.exp (-2 * (p * (T : ℝ))) ≤ 1 / 4 := by
        calc Real.exp (-2 * (p * (T : ℝ)))
            ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
          _ ≤ (4 : ℝ)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr he2
          _ = 1 / 4 := by norm_num
      exact hpow.trans (hexpT ▸ hexp2)
    intro x hx
    unfold tvDist
    have hx_sum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
    have hpow := twoStateChain_matPow p hp0 hp1 T
    have hx0 : (x ᵥ* C.mat ^ T) 0 - C.stat 0 =
        (x 0 - x 1) * (1 - 2 * p) ^ T / 2 := by
      change (x ᵥ* (twoStateChain p hp0 hp1).mat ^ T) 0 - (twoStateChain p hp0 hp1).stat 0 = _
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hpow, hpow]
      simp [twoStateChain]
      linarith
    have hx1 : (x ᵥ* C.mat ^ T) 1 - C.stat 1 =
        -((x 0 - x 1) * (1 - 2 * p) ^ T / 2) := by
      change (x ᵥ* (twoStateChain p hp0 hp1).mat ^ T) 1 - (twoStateChain p hp0 hp1).stat 1 = _
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hpow, hpow]
      simp [twoStateChain]
      linarith
    have hdiff_abs : |x 0 - x 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hx.1 0, hx.1 1]
    rw [Fin.sum_univ_two]
    change (1 / 2 : ℝ) * (|(x ᵥ* C.mat ^ T) 0 - C.stat 0| + |(x ᵥ* C.mat ^ T) 1 - C.stat 1|) ≤
      1 / 8
    rw [hx0, hx1, abs_neg]
    have hhalf : |(x 0 - x 1) * (1 - 2 * p) ^ T / 2| ≤ 1 / 8 := by
      rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - 2 * p) T),
        show |(2 : ℝ)| = 2 by norm_num]
      calc |x 0 - x 1| * (1 - 2 * p) ^ T / 2
          ≤ 1 * (1 / 4) / 2 := by
            gcongr
            exact pow_nonneg (by linarith) T
        _ = 1 / 8 := by norm_num
    linarith
  have hmean : ∑ j : Fin 2, C.stat j * f j = 1 / 2 := by
    rw [Fin.sum_univ_two]; norm_num [C, twoStateChain, f]
  have hwalk : Real.exp (-2 * p * t) ≤
      walkProb C (diracDist 0) t (fun q => (1 + 1) * ((1 / 2 : ℝ) * t) ≤ ∑ i : Fin t, f (q i)) := by
    let p0 : Fin t → Fin 2 := fun _ => 0
    have hp0_mem : p0 ∈ (Finset.univ : Finset (Fin t → Fin 2)) := Finset.mem_univ p0
    have hterm_ge : (1 - p) ^ (t - 1) ≤
        walkWeight C (diracDist 0) t p0 *
          (if (1 + 1) * ((1 / 2 : ℝ) * t) ≤ ∑ i : Fin t, f (p0 i) then 1 else 0) := by
      have hcond : (1 + 1) * ((1 / 2 : ℝ) * (t : ℝ)) ≤ ∑ i : Fin t, f (p0 i) := by
        simp [p0, f, Finset.sum_const]
        linarith
      simp only [hcond, ↓reduceIte, mul_one]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      simp [walkWeight, p0, diracDist, C, twoStateChain, Finset.prod_const]
    have hnonneg : ∀ q ∈ (Finset.univ : Finset (Fin t → Fin 2)),
        0 ≤ walkWeight C (diracDist 0) t q *
          (if (1 + 1) * ((1 / 2 : ℝ) * t) ≤ ∑ i : Fin t, f (q i) then (1 : ℝ) else 0) :=
      fun q _ => mul_nonneg (walkWeight_nonneg C (diracDist_isProbDist 0).1 t q)
        (by split_ifs <;> norm_num)
    have hsum_ge :
        walkWeight C (diracDist 0) t p0 *
          (if (1 + 1) * ((1 / 2 : ℝ) * t) ≤ ∑ i : Fin t, f (p0 i) then 1 else 0) ≤
        walkProb C (diracDist 0) t (fun q => (1 + 1) * ((1 / 2 : ℝ) * t) ≤ ∑ i : Fin t, f (q i)) := by
      unfold walkProb walkExpect
      exact Finset.single_le_sum hnonneg hp0_mem
    have hexp_1mp : Real.exp (-2 * p) ≤ 1 - p := by
      have hexp2 : 1 + 2 * p ≤ Real.exp (2 * p) := by linarith [Real.add_one_le_exp (2 * p)]
      have hprod : 1 ≤ (1 - p) * (1 + 2 * p) := by nlinarith
      have hinv : Real.exp (-2 * p) = (Real.exp (2 * p))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      rw [hinv]
      calc (Real.exp (2 * p))⁻¹ ≤ (1 + 2 * p)⁻¹ :=
            (inv_le_inv₀ (Real.exp_pos _) (by linarith)).mpr hexp2
        _ ≤ ((1 - p) * (1 + 2 * p)) * (1 + 2 * p)⁻¹ :=
            le_mul_of_one_le_left (by positivity) hprod
        _ = 1 - p := by field_simp [(by linarith : 1 + 2 * p ≠ 0)]
    have hexp_pow : Real.exp (-2 * p * t) ≤ (1 - p) ^ (t - 1) := by
      have h1 : Real.exp (-2 * p * t) ≤ Real.exp (-2 * p * ((t - 1 : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have htm1 : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
        nlinarith
      have h2 : Real.exp (-2 * p * ((t - 1 : ℕ) : ℝ)) = Real.exp (-2 * p) ^ (t - 1) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact h1.trans (h2 ▸ pow_le_pow_left₀ (Real.exp_pos _).le hexp_1mp (t - 1))
    exact hexp_pow.trans (hterm_ge.trans hsum_ge)
  exact ⟨⟨hT_pos, hmix⟩, hmean, hwalk⟩

/-! ## Section 3: Repaired `Appendix A` Explicit Irreversible Gadget (`[CLLM12-E6]`) -/

/-- The 3-state gadget chain (`0 = in`, `1 = mid`, `2 = out`) with transitions
`0 → {0: 1/2, 1: 1/2}`, `1 → {2: 1}`, `2 → {0: 1}` and stationary distribution `(1/2, 1/4, 1/4)`. -/
noncomputable def threeStateChain : MarkovChain 3 where
  mat := ![![1 / 2, 1 / 2, 0], ![0, 0, 1], ![1, 0, 0]]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  row_sum i := by fin_cases i <;> norm_num [Fin.sum_univ_three]
  stat := ![1 / 2, 1 / 4, 1 / 4]
  stat_pos i := by fin_cases i <;> norm_num
  stat_sum := by norm_num [Fin.sum_univ_three]
  stat_inv := by
    ext j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three]

private def twoThreeStateNat : Matrix (Fin 3) (Fin 3) ℕ :=
  ![![1, 1, 0], ![0, 0, 2], ![2, 0, 0]]

private theorem twoThreeStateNat_pow_12 (i j : Fin 3) :
    (twoThreeStateNat ^ 12) i j =
      (![![2025, 1013, 1058], ![2116, 1012, 968], ![2025 + 1, 1058, 1012]]) i j := by
  have h2 : ∀ a b : Fin 3, (twoThreeStateNat ^ 2) a b =
      (![![1, 1, 2], ![4, 0, 0], ![2, 2, 0]]) a b := fun a b => by
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> rfl
  have h4 : ∀ a b : Fin 3, (twoThreeStateNat ^ 4) a b =
      (![![9, 5, 2], ![4, 4, 8], ![10, 2, 4]]) a b := fun a b => by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [h2]
    fin_cases a <;> fin_cases b <;> rfl
  have h8 : ∀ a b : Fin 3, (twoThreeStateNat ^ 8) a b =
      (![![121, 69, 66], ![132, 52, 72], ![138, 66, 52]]) a b := fun a b => by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [h4]
    fin_cases a <;> fin_cases b <;> rfl
  rw [show (12 : ℕ) = 8 + 4 by rfl, pow_add, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [h8, h4]
  fin_cases i <;> fin_cases j <;> rfl

private theorem threeStateChain_matPow_eq :
    ∀ (k : ℕ) (i j : Fin 3),
      (threeStateChain.mat ^ k) i j = ((twoThreeStateNat ^ k) i j : ℝ) / (2 : ℝ) ^ k
  | 0, i, j => by
      simp only [pow_zero, Matrix.one_apply, div_one]
      split_ifs <;> simp
  | k + 1, i, j => by
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      simp only [Fin.sum_univ_three, Nat.cast_add, Nat.cast_mul]
      rw [threeStateChain_matPow_eq k 0 j, threeStateChain_matPow_eq k 1 j,
        threeStateChain_matPow_eq k 2 j]
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        · simp [threeStateChain, twoThreeStateNat, pow_succ']; ring

/-- Exact rational verification that `threeStateChain` mixes to total variation `≤ 1 / 16`
within `12` steps (`tvDist ≤ 17 / 1024 < 1 / 16`). -/
theorem threeStateChain_isMixingTime_12 :
    IsMixingTime threeStateChain (1 / 16) 12 := by
  have hdirac : ∀ c₀ : Fin 3,
      tvDist (diracDist c₀ ᵥ* threeStateChain.mat ^ 12) threeStateChain.stat ≤ 1 / 16 := by
    have hpow12 : ∀ i j : Fin 3, (threeStateChain.mat ^ 12) i j =
        (((![![2025, 1013, 1058], ![2116, 1012, 968], ![2025 + 1, 1058, 1012]]) i j : ℕ) : ℝ) /
          4096 := fun i j => by
      rw [threeStateChain_matPow_eq, twoThreeStateNat_pow_12]; norm_num
    intro c₀
    unfold tvDist
    rw [Fin.sum_univ_three]
    have h0 : (diracDist c₀ ᵥ* threeStateChain.mat ^ 12) 0 = (threeStateChain.mat ^ 12) c₀ 0 := by
      simp [Matrix.vecMul, dotProduct, diracDist]
    have h1 : (diracDist c₀ ᵥ* threeStateChain.mat ^ 12) 1 = (threeStateChain.mat ^ 12) c₀ 1 := by
      simp [Matrix.vecMul, dotProduct, diracDist]
    have h2 : (diracDist c₀ ᵥ* threeStateChain.mat ^ 12) 2 = (threeStateChain.mat ^ 12) c₀ 2 := by
      simp [Matrix.vecMul, dotProduct, diracDist]
    rw [h0, h1, h2, hpow12, hpow12, hpow12]
    fin_cases c₀ <;> norm_num [threeStateChain]
  intro x hx
  have hx_eq : ∀ c : Fin 3,
      (x ᵥ* threeStateChain.mat ^ 12) c - threeStateChain.stat c =
        ∑ c₀ : Fin 3, x c₀ * ((diracDist c₀ ᵥ* threeStateChain.mat ^ 12) c -
          threeStateChain.stat c) := fun c => by
    have hx_sum : x = ∑ c₀ : Fin 3, x c₀ • diracDist c₀ := by
      ext j; simp [diracDist]
    calc (x ᵥ* threeStateChain.mat ^ 12) c - threeStateChain.stat c
        = ((∑ c₀ : Fin 3, x c₀ • diracDist c₀) ᵥ* threeStateChain.mat ^ 12) c -
            (∑ c₀ : Fin 3, x c₀) * threeStateChain.stat c := by
          rw [← hx_sum, hx.2, one_mul]
      _ = ∑ c₀ : Fin 3,
            x c₀ * ((diracDist c₀ ᵥ* threeStateChain.mat ^ 12) c - threeStateChain.stat c) := by
          rw [Matrix.sum_vecMul, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c₀ _ => ?_
          rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_sub]
  unfold tvDist
  have hsum_eq : ∑ c : Fin 3, |(x ᵥ* threeStateChain.mat ^ 12) c - threeStateChain.stat c| =
      ∑ c : Fin 3,
        |∑ c₀ : Fin 3, x c₀ * ((diracDist c₀ ᵥ* threeStateChain.mat ^ 12) c -
          threeStateChain.stat c)| :=
    Finset.sum_congr rfl fun c _ => congrArg abs (hx_eq c)
  rw [hsum_eq]
  have hsum : ∑ c : Fin 3,
      |∑ c₀ : Fin 3, x c₀ * ((diracDist c₀ ᵥ* threeStateChain.mat ^ 12) c -
        threeStateChain.stat c)| ≤ ∑ c₀ : Fin 3, x c₀ * (1 / 8 : ℝ) := by
    calc ∑ c : Fin 3, |∑ c₀ : Fin 3,
          x c₀ * ((diracDist c₀ ᵥ* threeStateChain.mat ^ 12) c - threeStateChain.stat c)|
        ≤ ∑ c : Fin 3, ∑ c₀ : Fin 3,
            x c₀ * |(diracDist c₀ ᵥ* threeStateChain.mat ^ 12) c - threeStateChain.stat c| := by
          refine Finset.sum_le_sum fun c _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c₀ _ => ?_)
          rw [abs_mul, abs_of_nonneg (hx.1 c₀)]
      _ = ∑ c₀ : Fin 3, x c₀ * ∑ c : Fin 3,
            |(diracDist c₀ ᵥ* threeStateChain.mat ^ 12) c - threeStateChain.stat c| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₀ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ c₀ : Fin 3, x c₀ * (1 / 8 : ℝ) := by
          refine Finset.sum_le_sum fun c₀ _ => mul_le_mul_of_nonneg_left ?_ (hx.1 c₀)
          have hd := hdirac c₀
          unfold tvDist at hd
          linarith
  have h18 : ∑ c₀ : Fin 3, x c₀ * (1 / 8 : ℝ) = 1 / 8 := by
    rw [← Finset.sum_mul, hx.2, one_mul]
  linarith [hsum, h18]

/-- Explicit index bijection between `Fin n × Fin 3` and `Fin (n * 3)`. -/
def splitEquiv (n : ℕ) : Fin n × Fin 3 ≃ Fin (n * 3) where
  toFun p := ⟨p.1.1 * 3 + p.2.1, by
    have hp1 : p.1.1 < n := p.1.isLt
    have hp2 : p.2.1 < 3 := p.2.isLt
    calc p.1.1 * 3 + p.2.1 < p.1.1 * 3 + 3 := by omega
      _ = (p.1.1 + 1) * 3 := by ring
      _ ≤ n * 3 := Nat.mul_le_mul_right 3 hp1⟩
  invFun k :=
    (⟨k.1 / 3, (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr k.isLt⟩,
      ⟨k.1 % 3, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    rcases p with ⟨⟨u, hu⟩, ⟨c, hc⟩⟩
    ext
    · dsimp only
      rw [Nat.mul_comm u 3, Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hc, add_zero]
    · dsimp only
      rw [Nat.mul_comm u 3, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  right_inv k := by
    ext
    dsimp only
    rw [Nat.mul_comm (k.1 / 3) 3, Nat.div_add_mod]

/-- **Repaired `CLLM '12` `Appendix A` Aperiodic Irreversible Chain (`splitThreeChain`):**
Splits each vertex `v` into `(v, in), (v, mid), (v, out)` with `(v, in) → (v, in)` (`1/2`),
`(v, in) → (v, mid)` (`1/2`), `(v, mid) → (v, out)` (`1`), `(v, out) → (w, in)` (`M v w`). -/
noncomputable def splitThreeChain {n : ℕ} (C : MarkovChain n) : MarkovChain (n * 3) where
  mat i j :=
    let p := (splitEquiv n).symm i
    let q := (splitEquiv n).symm j
    if p.2 = 0 then if q.1 = p.1 ∧ (q.2 = 0 ∨ q.2 = 1) then 1 / 2 else 0
    else if p.2 = 1 then if q.1 = p.1 ∧ q.2 = 2 then 1 else 0
    else if q.2 = 0 then C.mat p.1 q.1 else 0
  nonneg i j := by
    dsimp only
    split_ifs <;> first | positivity | exact C.nonneg _ _
  row_sum i := by
    rw [← Fintype.sum_equiv (splitEquiv n) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    set p := (splitEquiv n).symm i
    simp only [Equiv.symm_apply_apply]
    rcases p with ⟨u, c⟩
    fin_cases c
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte]
      have h1 : ∀ x : Fin n,
          ∑ d : Fin 3, (if x = u ∧ (d = 0 ∨ d = 1) then (1 / 2 : ℝ) else 0) =
            if x = u then 1 else 0 := fun x => by
        by_cases hx : x = u <;> simp [hx, Fin.sum_univ_three]; norm_num
      simp_rw [h1]
      simp
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
      have h1 : ∀ x : Fin n,
          ∑ d : Fin 3, (if x = u ∧ d = 2 then (1 : ℝ) else 0) =
            if x = u then 1 else 0 := fun x => by
        by_cases hx : x = u <;> simp [hx]
      simp_rw [h1]
      simp
    · simp only [Fin.isValue, Fin.reduceFinMk]
      have h1 : ∀ x : Fin n,
          (∑ d : Fin 3,
            if (2 : Fin 3) = 0 then if x = u ∧ (d = 0 ∨ d = 1) then (1 / 2 : ℝ) else 0
            else if (2 : Fin 3) = 1 then if x = u ∧ d = 2 then 1 else 0
            else if d = 0 then C.mat u x else 0) = C.mat u x := fun x => by
        rw [Fin.sum_univ_three]
        simp
      change ∑ x : Fin n, ∑ d : Fin 3, _ = 1
      simp_rw [h1]
      exact C.row_sum u
  stat j :=
    let q := (splitEquiv n).symm j
    C.stat q.1 * threeStateChain.stat q.2
  stat_pos j := mul_pos (C.stat_pos _) (threeStateChain.stat_pos _)
  stat_sum := by
    rw [← Fintype.sum_equiv (splitEquiv n) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, ← Finset.mul_sum, threeStateChain.stat_sum, mul_one,
      C.stat_sum]
  stat_inv := by
    ext j
    rw [← (splitEquiv n).apply_symm_apply j]
    rcases (splitEquiv n).symm j with ⟨v, d⟩
    simp only [Matrix.vecMul, dotProduct]
    rw [← Fintype.sum_equiv (splitEquiv n) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · have h1 : ∀ u : Fin n,
          (∑ c : Fin 3, C.stat u * threeStateChain.stat c *
            (if c = 0 then if v = u ∧ ((0 : Fin 3) = 0 ∨ (0 : Fin 3) = 1) then (1 / 2 : ℝ) else 0
             else if c = 1 then if v = u ∧ (0 : Fin 3) = 2 then (1 : ℝ) else 0
             else if (0 : Fin 3) = 0 then C.mat u v else 0)) =
          (1 / 4 : ℝ) * (if u = v then C.stat v else 0) + (1 / 4 : ℝ) * (C.stat u * C.mat u v) :=
        fun u => by
          rw [Fin.sum_univ_three]
          by_cases huv : v = u
          · subst huv; simp [threeStateChain]; ring
          · have hne : u ≠ v := Ne.symm huv
            simp [huv, hne, threeStateChain]; ring
      change ∑ u : Fin n, ∑ c : Fin 3, C.stat u * threeStateChain.stat c *
          (if c = 0 then if v = u ∧ ((0 : Fin 3) = 0 ∨ (0 : Fin 3) = 1) then (1 / 2 : ℝ) else 0
           else if c = 1 then if v = u ∧ (0 : Fin 3) = 2 then (1 : ℝ) else 0
           else if (0 : Fin 3) = 0 then C.mat u v else 0) =
        C.stat v * threeStateChain.stat 0
      rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_ite_eq']
      have hinv := congrFun C.stat_inv v
      simp only [Matrix.vecMul, dotProduct] at hinv
      rw [hinv]
      simp only [Finset.mem_univ, ↓reduceIte, threeStateChain]
      change 1 / 4 * C.stat v + 1 / 4 * C.stat v = C.stat v * (1 / 2)
      ring
    · have h1 : ∀ u : Fin n,
          (∑ c : Fin 3, C.stat u * threeStateChain.stat c *
            (if c = 0 then if v = u ∧ ((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 1) then (1 / 2 : ℝ) else 0
             else if c = 1 then if v = u ∧ (1 : Fin 3) = 2 then (1 : ℝ) else 0
             else if (1 : Fin 3) = 0 then C.mat u v else 0)) =
          (1 / 4 : ℝ) * (if u = v then C.stat v else 0) := fun u => by
        rw [Fin.sum_univ_three]
        by_cases huv : v = u
        · subst huv; simp [threeStateChain]; ring
        · have hne : u ≠ v := Ne.symm huv
          simp [huv, hne, threeStateChain]
      change ∑ u : Fin n, ∑ c : Fin 3, C.stat u * threeStateChain.stat c *
          (if c = 0 then if v = u ∧ ((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 1) then (1 / 2 : ℝ) else 0
           else if c = 1 then if v = u ∧ (1 : Fin 3) = 2 then (1 : ℝ) else 0
           else if (1 : Fin 3) = 0 then C.mat u v else 0) =
        C.stat v * threeStateChain.stat 1
      rw [Finset.sum_congr rfl fun u _ => h1 u, ← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, threeStateChain]
      change 1 / 4 * C.stat v = C.stat v * (1 / 4)
      ring
    · have h1 : ∀ u : Fin n,
          (∑ c : Fin 3, C.stat u * threeStateChain.stat c *
            (if c = 0 then if v = u ∧ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1) then (1 / 2 : ℝ) else 0
             else if c = 1 then if v = u ∧ (2 : Fin 3) = 2 then (1 : ℝ) else 0
             else if (2 : Fin 3) = 0 then C.mat u v else 0)) =
          (1 / 4 : ℝ) * (if u = v then C.stat v else 0) := fun u => by
        rw [Fin.sum_univ_three]
        by_cases huv : v = u
        · subst huv; simp [threeStateChain]; ring
        · have hne : u ≠ v := Ne.symm huv
          simp [huv, hne, threeStateChain]
      change ∑ u : Fin n, ∑ c : Fin 3, C.stat u * threeStateChain.stat c *
          (if c = 0 then if v = u ∧ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1) then (1 / 2 : ℝ) else 0
           else if c = 1 then if v = u ∧ (2 : Fin 3) = 2 then (1 : ℝ) else 0
           else if (2 : Fin 3) = 0 then C.mat u v else 0) =
        C.stat v * threeStateChain.stat 2
      rw [Finset.sum_congr rfl fun u _ => h1 u, ← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, threeStateChain]
      change 1 / 4 * C.stat v = C.stat v * (1 / 4)
      ring

private theorem splitThreeChain_mat_apply {n : ℕ} (C : MarkovChain n)
    (u v : Fin n) (c0 d : Fin 3) :
    (splitThreeChain C).mat (splitEquiv n (u, c0)) (splitEquiv n (v, d)) =
      if c0 = 0 then if v = u ∧ (d = 0 ∨ d = 1) then (1 / 2 : ℝ) else 0
      else if c0 = 1 then if v = u ∧ d = 2 then (1 : ℝ) else 0
      else if d = 0 then C.mat u v else 0 := by
  dsimp only [splitThreeChain]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem splitThreeChain_stat_apply {n : ℕ} (C : MarkovChain n) (u : Fin n) (c : Fin 3) :
    (splitThreeChain C).stat (splitEquiv n (u, c)) = C.stat u * threeStateChain.stat c := by
  dsimp only [splitThreeChain]
  rw [Equiv.symm_apply_apply]

/-- **Repaired `Appendix A` Universal Spectral Degeneracy (`[CLLM12-E6]`):**
For EVERY `n ≥ 1` and every `C : MarkovChain n`, `spectralExp (splitThreeChain C) = 1`,
witnessed by the valid nonzero orthogonal vector `y := diracDist (0, mid) - π' ⊥ π'`,
while `diracDist (0, mid)` itself is NOT orthogonal to `π'` (`⟨diracDist (0, mid), π'⟩_π' = 1 ≠ 0`). -/
theorem appendixA_spectralExp_eq_one {n : ℕ} (C : MarkovChain n) :
    let M' := splitThreeChain C
    let v0 : Fin n := ⟨0, C.n_pos⟩
    let kMid := splitEquiv n (v0, 1)
    let y := diracDist kMid - M'.stat
    spectralExp M' = 1 ∧
    (y ≠ 0 ∧ piInner M'.stat y M'.stat = 0 ∧
      piNorm M'.stat (y ᵥ* M'.mat) = piNorm M'.stat y) ∧
    piInner M'.stat (diracDist kMid) M'.stat = 1 := by
  dsimp only
  let M' := splitThreeChain C
  let v0 : Fin n := ⟨0, C.n_pos⟩
  let kMid := splitEquiv n (v0, 1)
  let kOut := splitEquiv n (v0, 2)
  let y := diracDist kMid - M'.stat
  have hy_orth : piInner M'.stat y M'.stat = 0 := by
    rw [piInner_stat_right M'.stat_pos]
    simp only [y, Pi.sub_apply, Finset.sum_sub_distrib, (diracDist_isProbDist kMid).2,
      M'.stat_sum, sub_self]
  have hstat_mid : M'.stat kMid = C.stat v0 * (1 / 4 : ℝ) := by
    simp [M', splitThreeChain, kMid, threeStateChain]
  have hstat_out : M'.stat kOut = C.stat v0 * (1 / 4 : ℝ) := by
    simp [M', splitThreeChain, kOut, threeStateChain]
  have hy_ne : y ≠ 0 := by
    intro h0
    have hk := congrFun h0 kMid
    have hst_le : M'.stat kMid ≤ 1 / 4 := by
      rw [hstat_mid]
      nlinarith [C.stat_le_one v0]
    simp only [y, Pi.sub_apply, Pi.zero_apply, diracDist, ↓reduceIte] at hk
    linarith
  have hdirac_step : diracDist kMid ᵥ* M'.mat = diracDist kOut := by
    ext j
    simp only [Matrix.vecMul, dotProduct]
    have hsingle : ∑ i : Fin (n * 3), diracDist kMid i * M'.mat i j = M'.mat kMid j := by
      simp [diracDist]
    rw [hsingle]
    have hj_eq : j = kOut ↔ (splitEquiv n).symm j = (v0, 2) := by
      constructor
      · intro h; subst h; simp [kOut]
      · intro h; exact (Equiv.symm_apply_eq (splitEquiv n)).mp h
    dsimp only [M', splitThreeChain, kMid]
    rw [Equiv.symm_apply_apply]
    simp only [one_ne_zero, ↓reduceIte]
    by_cases hj : j = kOut
    · subst hj
      simp [diracDist, kOut]
    · have hnp : ¬(((splitEquiv n).symm j).1 = v0 ∧ ((splitEquiv n).symm j).2 = 2) := by
        intro hp
        apply hj
        exact hj_eq.mpr (Prod.ext hp.1 hp.2)
      simp [hj, diracDist, hnp]
  have hymul : y ᵥ* M'.mat = diracDist kOut - M'.stat := by
    dsimp only [y]
    rw [Matrix.sub_vecMul, hdirac_step, M'.stat_inv]
  have hnorm_dirac : ∀ k : Fin (n * 3),
      piInner M'.stat (diracDist k - M'.stat) (diracDist k - M'.stat) =
        1 / M'.stat k - 1 := fun k => by
    have hdd : piInner M'.stat (diracDist k) (diracDist k) = 1 / M'.stat k := by
      unfold piInner
      rw [Finset.sum_eq_single k (fun x _ hx => by simp [diracDist, hx])
        (fun h => absurd (Finset.mem_univ k) h)]
      simp [diracDist]
    have hpi_self : piInner M'.stat M'.stat M'.stat = 1 := by
      rw [piInner_stat_right M'.stat_pos, M'.stat_sum]
    rw [piInner_sub_left, piInner_sub_right, piInner_sub_right, hdd,
      piInner_stat_right M'.stat_pos, piInner_stat_left M'.stat_pos,
      (diracDist_isProbDist k).2, hpi_self]
    ring
  have hnorm_eq : piNorm M'.stat (y ᵥ* M'.mat) = piNorm M'.stat y := by
    unfold piNorm
    rw [hymul, hnorm_dirac kOut, hnorm_dirac kMid, hstat_out, hstat_mid]
  have h1_le : 1 ≤ spectralExp M' := by
    refine le_spectralExp_of_witness M' hy_ne hy_orth ?_
    rw [one_mul, hnorm_eq]
  have hmid_orth : piInner M'.stat (diracDist kMid) M'.stat = 1 := by
    rw [piInner_stat_right M'.stat_pos, (diracDist_isProbDist kMid).2]
  exact ⟨le_antisymm (spectralExp_le_one M') h1_le, ⟨hy_ne, hy_orth, hnorm_eq⟩, hmid_orth⟩

/-- Renewal step-count distribution on `threeStateChain`: probability that starting from state
`c₀ : Fin 3`, after `s` steps the chain is at `c` and took exactly `k` transitions `2 → 0`
(each triggering one `C.mat` step). -/
noncomputable def threeStepCount : ℕ → ℕ → Fin 3 → Fin 3 → ℝ
  | 0, k, c0, c => if k = 0 ∧ c0 = c then 1 else 0
  | s + 1, k, c0, c =>
      if c0 = 0 then
        (1 / 2 : ℝ) * threeStepCount s k 0 c + (1 / 2 : ℝ) * threeStepCount s k 1 c
      else if c0 = 1 then
        threeStepCount s k 2 c
      else
        match k with
        | 0 => 0
        | k' + 1 => threeStepCount s k' 0 c

private theorem threeStepCount_nonneg :
    ∀ s k c0 c, 0 ≤ threeStepCount s k c0 c
  | 0, _, _, _ => by unfold threeStepCount; split_ifs <;> norm_num
  | s + 1, k, c0, c => by
      unfold threeStepCount
      fin_cases c0
      · exact add_nonneg (mul_nonneg (by norm_num) (threeStepCount_nonneg s k 0 c))
          (mul_nonneg (by norm_num) (threeStepCount_nonneg s k 1 c))
      · exact threeStepCount_nonneg s k 2 c
      · cases k with
        | zero => norm_num
        | succ k' => exact threeStepCount_nonneg s k' 0 c

private theorem threeStepCount_eq_zero_of_lt :
    ∀ {s k : ℕ}, s < k → ∀ c0 c, threeStepCount s k c0 c = 0
  | 0, k, hk, c0, c => by
      unfold threeStepCount
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
  | s + 1, k, hk, c0, c => by
      unfold threeStepCount
      fin_cases c0
      · rw [threeStepCount_eq_zero_of_lt (by omega) 0 c,
          threeStepCount_eq_zero_of_lt (by omega) 1 c]; norm_num
      · exact threeStepCount_eq_zero_of_lt (by omega) 2 c
      · cases k with
        | zero => rfl
        | succ k' => exact threeStepCount_eq_zero_of_lt (by omega) 0 c

private theorem threeStepCount_top_zero_zero (s : ℕ) (c : Fin 3) :
    threeStepCount (s + 1) (s + 1) 0 c = 0 := by
  simp only [threeStepCount, ↓reduceIte,
    threeStepCount_eq_zero_of_lt (Nat.lt_succ_self s) 0 c,
    threeStepCount_eq_zero_of_lt (Nat.lt_succ_self s) 1 c, mul_zero, add_zero]

private theorem threeStepCount_top_one_zero (s : ℕ) (c : Fin 3) :
    threeStepCount (s + 1) (s + 1) 1 c = 0 := by
  simp only [threeStepCount, one_ne_zero, ↓reduceIte,
    threeStepCount_eq_zero_of_lt (Nat.lt_succ_self s) 2 c]

private theorem sum_threeStepCount_eq_matPow :
    ∀ (s : ℕ) (c0 c : Fin 3),
      ∑ k ∈ Finset.range (s + 1), threeStepCount s k c0 c = (threeStateChain.mat ^ s) c0 c
  | 0, c0, c => by
      rw [Finset.range_one, Finset.sum_singleton]
      simp only [threeStepCount, true_and, pow_zero, Matrix.one_apply]
  | s + 1, c0, c => by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
      rcases (by fin_cases c0 <;> simp : c0 = 0 ∨ c0 = 1 ∨ c0 = 2) with rfl | rfl | rfl
      · have hstep : ∑ k ∈ Finset.range (s + 2), threeStepCount (s + 1) k 0 c =
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range (s + 1), threeStepCount s k 0 c +
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range (s + 1), threeStepCount s k 1 c := by
          rw [Finset.sum_range_succ _ (s + 1), threeStepCount_top_zero_zero s c, add_zero]
          have hcon : ∀ k, threeStepCount (s + 1) k 0 c =
              (1 / 2 : ℝ) * threeStepCount s k 0 c + (1 / 2 : ℝ) * threeStepCount s k 1 c :=
            fun k => by simp [threeStepCount]
          simp_rw [hcon, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hstep, sum_threeStepCount_eq_matPow s 0 c, sum_threeStepCount_eq_matPow s 1 c]
        simp [threeStateChain]
      · have hstep : ∑ k ∈ Finset.range (s + 2), threeStepCount (s + 1) k 1 c =
            ∑ k ∈ Finset.range (s + 1), threeStepCount s k 2 c := by
          rw [Finset.sum_range_succ _ (s + 1), threeStepCount_top_one_zero s c, add_zero]
          refine Finset.sum_congr rfl fun k _ => by simp [threeStepCount]
        rw [hstep, sum_threeStepCount_eq_matPow s 2 c]
        simp [threeStateChain]
      · have hstep : ∑ k ∈ Finset.range (s + 2), threeStepCount (s + 1) k 2 c =
            ∑ k ∈ Finset.range (s + 1), threeStepCount s k 0 c := by
          rw [Finset.sum_range_succ']
          have hne0 : (2 : Fin 3) ≠ 0 := by decide
          have hne1 : (2 : Fin 3) ≠ 1 := by decide
          have h0 : threeStepCount (s + 1) 0 2 c = 0 := by
            simp only [threeStepCount, hne0, hne1, ↓reduceIte]
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [threeStepCount, hne0, hne1, ↓reduceIte]
        rw [hstep, sum_threeStepCount_eq_matPow s 0 c]
        simp [threeStateChain]

private theorem splitThreeChain_matPow_eq {n : ℕ} (C : MarkovChain n) :
    ∀ (s : ℕ) (u v : Fin n) (c0 c : Fin 3),
      ((splitThreeChain C).mat ^ s) (splitEquiv n (u, c0)) (splitEquiv n (v, c)) =
        ∑ k ∈ Finset.range (s + 1), threeStepCount s k c0 c * (C.mat ^ k) u v
  | 0, u, v, c0, c => by
      rw [Finset.range_one, Finset.sum_singleton]
      simp only [pow_zero, Matrix.one_apply, threeStepCount]
      by_cases huc : u = v ∧ c0 = c
      · simp [huc.1, huc.2]
      · have h_ne : splitEquiv n (u, c0) ≠ splitEquiv n (v, c) := fun h => by
          apply huc
          have hp := (splitEquiv n).injective h
          exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
        by_cases hc : c0 = c
        · have huv : u ≠ v := fun huv => huc ⟨huv, hc⟩
          simp [hc, huv]
        · simp [h_ne, hc]
  | s + 1, u, v, c0, c => by
      rw [pow_succ', Matrix.mul_apply, ← Fintype.sum_equiv (splitEquiv n) _ _ (fun _ => rfl),
        Fintype.sum_prod_type]
      simp_rw [splitThreeChain_mat_apply C u _ c0 _]
      rcases (by fin_cases c0 <;> simp : c0 = 0 ∨ c0 = 1 ∨ c0 = 2) with rfl | rfl | rfl
      · simp only [Fin.isValue, ↓reduceIte]
        have hw : ∀ w : Fin n,
            (∑ d : Fin 3, (if w = u ∧ (d = 0 ∨ d = 1) then (1 / 2 : ℝ) else 0) *
              ((splitThreeChain C).mat ^ s) (splitEquiv n (w, d)) (splitEquiv n (v, c))) =
            if u = w then
              (1 / 2 : ℝ) * ((splitThreeChain C).mat ^ s) (splitEquiv n (u, 0)) (splitEquiv n (v, c)) +
              (1 / 2 : ℝ) * ((splitThreeChain C).mat ^ s) (splitEquiv n (u, 1)) (splitEquiv n (v, c))
            else 0 := fun w => by
          rw [Fin.sum_univ_three]
          by_cases hwu : w = u
          · subst hwu; simp
          · have huw : u ≠ w := Ne.symm hwu
            simp [hwu, huw]
        simp_rw [hw]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [splitThreeChain_matPow_eq C s u v 0 c, splitThreeChain_matPow_eq C s u v 1 c]
        rw [Finset.sum_range_succ _ (s + 1), threeStepCount_top_zero_zero s c, zero_mul, add_zero]
        have hcon : ∑ k ∈ Finset.range (s + 1), threeStepCount (s + 1) k 0 c * (C.mat ^ k) u v =
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range (s + 1), threeStepCount s k 0 c * (C.mat ^ k) u v +
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range (s + 1), threeStepCount s k 1 c * (C.mat ^ k) u v := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [threeStepCount, ↓reduceIte]; ring
        rw [hcon]
      · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
        have hw : ∀ w : Fin n,
            (∑ d : Fin 3, (if w = u ∧ d = 2 then (1 : ℝ) else 0) *
              ((splitThreeChain C).mat ^ s) (splitEquiv n (w, d)) (splitEquiv n (v, c))) =
            if u = w then ((splitThreeChain C).mat ^ s) (splitEquiv n (u, 2)) (splitEquiv n (v, c))
            else 0 := fun w => by
          rw [Fin.sum_univ_three]
          by_cases hwu : w = u
          · subst hwu; simp
          · have huw : u ≠ w := Ne.symm hwu
            simp [hwu, huw]
        simp_rw [hw]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [splitThreeChain_matPow_eq C s u v 2 c, Finset.sum_range_succ _ (s + 1),
          threeStepCount_top_one_zero s c, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k _ => by
          simp only [threeStepCount, one_ne_zero, ↓reduceIte]
      · have hne0 : (2 : Fin 3) ≠ 0 := by decide
        have hne1 : (2 : Fin 3) ≠ 1 := by decide
        simp only [Fin.isValue, hne0, ↓reduceIte, hne1]
        have hw : ∀ w : Fin n,
            (∑ d : Fin 3, (if d = 0 then C.mat u w else 0) *
              ((splitThreeChain C).mat ^ s) (splitEquiv n (w, d)) (splitEquiv n (v, c))) =
            C.mat u w * ((splitThreeChain C).mat ^ s) (splitEquiv n (w, 0)) (splitEquiv n (v, c)) :=
          fun w => by rw [Fin.sum_univ_three]; simp
        simp_rw [hw]
        have hsub : ∀ w : Fin n,
            C.mat u w * ((splitThreeChain C).mat ^ s) (splitEquiv n (w, 0)) (splitEquiv n (v, c)) =
              ∑ k ∈ Finset.range (s + 1),
                threeStepCount s k 0 c * (C.mat u w * (C.mat ^ k) w v) := fun w => by
          rw [splitThreeChain_matPow_eq C s w v 0 c, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hsub]
        rw [Finset.sum_comm]
        have h0 : threeStepCount (s + 1) 0 2 c * (C.mat ^ 0) u v = 0 := by
          simp only [threeStepCount, hne0, hne1, ↓reduceIte, zero_mul]
        symm
        rw [Finset.sum_range_succ', h0, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have htc : threeStepCount (s + 1) (k + 1) 2 c = threeStepCount s k 0 c := by
          simp only [threeStepCount, hne0, hne1, ↓reduceIte]
        rw [htc, ← Finset.mul_sum, pow_succ', Matrix.mul_apply]

private theorem threeStepCount_mgf_bound :
    ∀ (s : ℕ) (c0 : Fin 3),
      (∑ k ∈ Finset.range (s + 1), ∑ c : Fin 3,
          threeStepCount s k c0 c * (3 / 8 : ℝ) ^ k * (![1, 75 / 128, 15 / 32] : Fin 3 → ℝ) c) ≤
        (4 / 5 : ℝ) ^ s * (![1, 75 / 128, 15 / 32] : Fin 3 → ℝ) c0
  | 0, c0 => by
      rw [Finset.range_one, Finset.sum_singleton]
      fin_cases c0 <;> norm_num [Fin.sum_univ_three, threeStepCount]
  | s + 1, c0 => by
      let u : Fin 3 → ℝ := ![1, 75 / 128, 15 / 32]
      have ih0 := threeStepCount_mgf_bound s 0
      have ih1 := threeStepCount_mgf_bound s 1
      have ih2 := threeStepCount_mgf_bound s 2
      rcases (by fin_cases c0 <;> simp : c0 = 0 ∨ c0 = 1 ∨ c0 = 2) with rfl | rfl | rfl
      · have hsplit :
            (∑ k ∈ Finset.range (s + 2), ∑ c : Fin 3,
              threeStepCount (s + 1) k 0 c * (3 / 8 : ℝ) ^ k * u c) =
            (1 / 2 : ℝ) * (∑ k ∈ Finset.range (s + 1), ∑ c : Fin 3,
              threeStepCount s k 0 c * (3 / 8 : ℝ) ^ k * u c) +
            (1 / 2 : ℝ) * (∑ k ∈ Finset.range (s + 1), ∑ c : Fin 3,
              threeStepCount s k 1 c * (3 / 8 : ℝ) ^ k * u c) := by
          rw [Finset.sum_range_succ _ (s + 1)]
          have htop : ∑ c : Fin 3, threeStepCount (s + 1) (s + 1) 0 c * (3 / 8 : ℝ) ^ (s + 1) * u c = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            rw [threeStepCount_top_zero_zero s c]; ring
          rw [htop, add_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [threeStepCount, ↓reduceIte]; ring
        change (∑ k ∈ Finset.range (s + 2), ∑ c : Fin 3,
            threeStepCount (s + 1) k 0 c * (3 / 8 : ℝ) ^ k * u c) ≤
          (4 / 5 : ℝ) ^ (s + 1) * u 0
        rw [hsplit]
        have hstep : (1 / 2 : ℝ) * ((4 / 5 : ℝ) ^ s * u 0) + (1 / 2 : ℝ) * ((4 / 5 : ℝ) ^ s * u 1) ≤
            (4 / 5 : ℝ) ^ (s + 1) * u 0 := by
          rw [pow_succ']
          have hu0 : u 0 = 1 := rfl
          have hu1 : u 1 = 75 / 128 := rfl
          rw [hu0, hu1]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) s]
        exact (add_le_add (mul_le_mul_of_nonneg_left ih0 (by norm_num))
          (mul_le_mul_of_nonneg_left ih1 (by norm_num))).trans hstep
      · have hsplit :
            (∑ k ∈ Finset.range (s + 2), ∑ c : Fin 3,
              threeStepCount (s + 1) k 1 c * (3 / 8 : ℝ) ^ k * u c) =
            ∑ k ∈ Finset.range (s + 1), ∑ c : Fin 3,
              threeStepCount s k 2 c * (3 / 8 : ℝ) ^ k * u c := by
          rw [Finset.sum_range_succ _ (s + 1)]
          have htop : ∑ c : Fin 3, threeStepCount (s + 1) (s + 1) 1 c * (3 / 8 : ℝ) ^ (s + 1) * u c = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            rw [threeStepCount_top_one_zero s c]; ring
          rw [htop, add_zero]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by
            simp only [threeStepCount, one_ne_zero, ↓reduceIte]
        change (∑ k ∈ Finset.range (s + 2), ∑ c : Fin 3,
            threeStepCount (s + 1) k 1 c * (3 / 8 : ℝ) ^ k * u c) ≤
          (4 / 5 : ℝ) ^ (s + 1) * u 1
        rw [hsplit]
        have hstep : (4 / 5 : ℝ) ^ s * u 2 = (4 / 5 : ℝ) ^ (s + 1) * u 1 := by
          rw [pow_succ']
          have hu1 : u 1 = 75 / 128 := rfl
          have hu2 : u 2 = 15 / 32 := rfl
          rw [hu1, hu2]; ring
        exact ih2.trans_eq hstep
      · have hne0 : (2 : Fin 3) ≠ 0 := by decide
        have hne1 : (2 : Fin 3) ≠ 1 := by decide
        have hsplit :
            (∑ k ∈ Finset.range (s + 2), ∑ c : Fin 3,
              threeStepCount (s + 1) k 2 c * (3 / 8 : ℝ) ^ k * u c) =
            (3 / 8 : ℝ) * ∑ k ∈ Finset.range (s + 1), ∑ c : Fin 3,
              threeStepCount s k 0 c * (3 / 8 : ℝ) ^ k * u c := by
          rw [Finset.sum_range_succ']
          have h0 : ∑ c : Fin 3, threeStepCount (s + 1) 0 2 c * (3 / 8 : ℝ) ^ 0 * u c = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            simp only [threeStepCount, hne0, hne1, ↓reduceIte, zero_mul]
          rw [h0, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          have htc : threeStepCount (s + 1) (k + 1) 2 c = threeStepCount s k 0 c := by
            simp only [threeStepCount, hne0, hne1, ↓reduceIte]
          rw [htc, pow_succ']; ring
        change (∑ k ∈ Finset.range (s + 2), ∑ c : Fin 3,
            threeStepCount (s + 1) k 2 c * (3 / 8 : ℝ) ^ k * u c) ≤
          (4 / 5 : ℝ) ^ (s + 1) * u 2
        rw [hsplit]
        have hstep : (3 / 8 : ℝ) * ((4 / 5 : ℝ) ^ s * u 0) = (4 / 5 : ℝ) ^ (s + 1) * u 2 := by
          rw [pow_succ']
          have hu0 : u 0 = 1 := rfl
          have hu2 : u 2 = 15 / 32 := rfl
          rw [hu0, hu2]; ring
        exact (mul_le_mul_of_nonneg_left ih0 (by norm_num)).trans_eq hstep

/-- **Repaired `CLLM '12` `Appendix A` Mixing-Time Theorem (`appendixA_mixing_time`, `[CLLM12-E6]`):**
If `IsMixingTime C (1/8) T`, then `splitThreeChain C` mixes to total variation `≤ 1/4`
in `8 * T + 12` steps (valid for all `T ≥ 0`, including `T = 0` where `8 * 0 + 12 = 12`). -/
theorem appendixA_mixing_time {n : ℕ} (C : MarkovChain n) {T : ℕ}
    (hmix : IsMixingTime C (1 / 8) T) :
    IsMixingTime (splitThreeChain C) (1 / 4) (8 * T + 12) := by
  let M' := splitThreeChain C
  set s : ℕ := 8 * T + 12
  have htail_small : ∀ c0 : Fin 3,
      (∑ k ∈ Finset.range (min T (s + 1)), ∑ c : Fin 3, threeStepCount s k c0 c) ≤ 1 / 16 := by
    intro c0
    rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hT_pos
    · simp
    · have hmin_eq : min T (s + 1) = T := Nat.min_eq_left (by dsimp only [s]; omega)
      rw [hmin_eq]
      let u : Fin 3 → ℝ := ![1, 75 / 128, 15 / 32]
      have hu_lb : ∀ c : Fin 3, (15 / 32 : ℝ) ≤ u c := fun c => by
        fin_cases c <;> norm_num [u]
      have hu_ub : u c0 ≤ 1 := by fin_cases c0 <;> norm_num [u]
      have hmgf := threeStepCount_mgf_bound s c0
      have h1 : (∑ k ∈ Finset.range T, ∑ c : Fin 3,
            threeStepCount s k c0 c * (3 / 8 : ℝ) ^ k) ≤ (32 / 15 : ℝ) * (4 / 5 : ℝ) ^ s := by
        have hsub : ∑ k ∈ Finset.range T, ∑ c : Fin 3, threeStepCount s k c0 c * (3 / 8 : ℝ) ^ k * (15 / 32 : ℝ) ≤
            ∑ k ∈ Finset.range (s + 1), ∑ c : Fin 3, threeStepCount s k c0 c * (3 / 8 : ℝ) ^ k * u c := by
          have hsub1 : Finset.range T ⊆ Finset.range (s + 1) :=
            Finset.range_mono (by dsimp only [s]; omega)
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun k _ _ => ?_) |>.trans' ?_
          · exact Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg
              (threeStepCount_nonneg s k c0 c) (by positivity)) (by fin_cases c <;> norm_num [u])
          · refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun c _ => ?_
            exact mul_le_mul_of_nonneg_left (hu_lb c)
              (mul_nonneg (threeStepCount_nonneg s k c0 c) (by positivity))
        have hfact : ∑ k ∈ Finset.range T, ∑ c : Fin 3, threeStepCount s k c0 c * (3 / 8 : ℝ) ^ k * (15 / 32 : ℝ) =
            (15 / 32 : ℝ) * ∑ k ∈ Finset.range T, ∑ c : Fin 3, threeStepCount s k c0 c * (3 / 8 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        rw [hfact] at hsub
        have hle_u := hsub.trans (hmgf.trans (mul_le_mul_of_nonneg_left hu_ub (by positivity)))
        linarith
      have hmk : ∑ k ∈ Finset.range T, ∑ c : Fin 3, threeStepCount s k c0 c ≤
          (8 / 3 : ℝ) ^ (T - 1) * ∑ k ∈ Finset.range T, ∑ c : Fin 3,
            threeStepCount s k c0 c * (3 / 8 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        have hpow_le : (1 : ℝ) ≤ (8 / 3 : ℝ) ^ (T - 1) * (3 / 8 : ℝ) ^ k := by
          have hk_le : k ≤ T - 1 := by omega
          have h1 : (3 / 8 : ℝ) ^ (T - 1) ≤ (3 / 8 : ℝ) ^ k :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
          have hid : (8 / 3 : ℝ) ^ (T - 1) * (3 / 8 : ℝ) ^ (T - 1) = 1 := by
            rw [← mul_pow]; norm_num
          calc (1 : ℝ) = (8 / 3 : ℝ) ^ (T - 1) * (3 / 8 : ℝ) ^ (T - 1) := hid.symm
            _ ≤ (8 / 3 : ℝ) ^ (T - 1) * (3 / 8 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
        calc threeStepCount s k c0 c = threeStepCount s k c0 c * 1 := (mul_one _).symm
          _ ≤ threeStepCount s k c0 c * ((8 / 3 : ℝ) ^ (T - 1) * (3 / 8 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hpow_le (threeStepCount_nonneg s k c0 c)
          _ = (8 / 3 : ℝ) ^ (T - 1) * (threeStepCount s k c0 c * (3 / 8 : ℝ) ^ k) := by ring
      have hpow_num : (8 / 3 : ℝ) ^ (T - 1) * ((32 / 15 : ℝ) * (4 / 5 : ℝ) ^ s) ≤ 1 / 16 := by
        have hT1 : (8 / 3 : ℝ) ^ (T - 1) = (3 / 8 : ℝ) * (8 / 3 : ℝ) ^ T := by
          obtain ⟨Tm, hTm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
          rw [hTm, Nat.succ_sub_one, pow_succ']
          ring
        have hs_eq : (4 / 5 : ℝ) ^ s = ((4 / 5 : ℝ) ^ 8) ^ T * (4 / 5 : ℝ) ^ 12 := by
          dsimp only [s]; rw [pow_add, pow_mul]
        have hbase_le : ((8 / 3 : ℝ) * (4 / 5 : ℝ) ^ 8) ^ T ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        have hfinal : (4 / 5 : ℝ) ^ 13 ≤ 1 / 16 := by norm_num
        calc (8 / 3 : ℝ) ^ (T - 1) * ((32 / 15 : ℝ) * (4 / 5 : ℝ) ^ s)
            = (4 / 5 : ℝ) * (((8 / 3 : ℝ) * (4 / 5 : ℝ) ^ 8) ^ T) * (4 / 5 : ℝ) ^ 12 := by
              rw [hT1, hs_eq, mul_pow]; ring
          _ ≤ (4 / 5 : ℝ) * 1 * (4 / 5 : ℝ) ^ 12 := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbase_le (by norm_num)) (by positivity)
          _ = (4 / 5 : ℝ) ^ 13 := by ring
          _ ≤ 1 / 16 := hfinal
      exact hmk.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans hpow_num)
  have hdirac : ∀ (u : Fin n) (c0 : Fin 3),
      tvDist (diracDist (splitEquiv n (u, c0)) ᵥ* M'.mat ^ s) M'.stat ≤ 1 / 4 := by
    intro u c0
    have hC3_mix : tvDist (diracDist c0 ᵥ* threeStateChain.mat ^ s) threeStateChain.stat ≤ 1 / 16 := by
      have hs12 : 12 ≤ s := by dsimp only [s]; omega
      exact (threeStateChain.tvDist_vecMul_pow_le (diracDist c0) hs12).trans
        (threeStateChain_isMixingTime_12 (diracDist c0) (diracDist_isProbDist c0))
    have hsplit_tv :
        ∑ c : Fin 3, ∑ v : Fin n,
          |(diracDist (splitEquiv n (u, c0)) ᵥ* M'.mat ^ s) (splitEquiv n (v, c)) -
            M'.stat (splitEquiv n (v, c))| ≤ 1 / 2 := by
      have hterm_eq : ∀ (c : Fin 3) (v : Fin n),
          (diracDist (splitEquiv n (u, c0)) ᵥ* M'.mat ^ s) (splitEquiv n (v, c)) -
            M'.stat (splitEquiv n (v, c)) =
          (∑ k ∈ Finset.range (s + 1), threeStepCount s k c0 c * ((C.mat ^ k) u v - C.stat v)) +
            ((threeStateChain.mat ^ s) c0 c - threeStateChain.stat c) * C.stat v := by
        intro c v
        have hdm : (diracDist (splitEquiv n (u, c0)) ᵥ* M'.mat ^ s) (splitEquiv n (v, c)) =
            (M'.mat ^ s) (splitEquiv n (u, c0)) (splitEquiv n (v, c)) := by
          simp [Matrix.vecMul, dotProduct, diracDist]
        rw [hdm, splitThreeChain_matPow_eq C s u v c0 c]
        have hstat : M'.stat (splitEquiv n (v, c)) = C.stat v * threeStateChain.stat c := by
          dsimp only [M', splitThreeChain]; rw [Equiv.symm_apply_apply]
        have hsum_c3 : (threeStateChain.mat ^ s) c0 c =
            ∑ k ∈ Finset.range (s + 1), threeStepCount s k c0 c :=
          (sum_threeStepCount_eq_matPow s c0 c).symm
        rw [hstat, hsum_c3]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      have htri :
          ∑ c : Fin 3, ∑ v : Fin n,
            |(diracDist (splitEquiv n (u, c0)) ᵥ* M'.mat ^ s) (splitEquiv n (v, c)) -
              M'.stat (splitEquiv n (v, c))| ≤
          (∑ c : Fin 3, ∑ v : Fin n, ∑ k ∈ Finset.range (s + 1),
              threeStepCount s k c0 c * |(C.mat ^ k) u v - C.stat v|) +
            ∑ c : Fin 3, ∑ v : Fin n,
              |(threeStateChain.mat ^ s) c0 c - threeStateChain.stat c| * C.stat v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [hterm_eq]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg (threeStepCount_nonneg s k c0 c)]
        · rw [abs_mul, abs_of_nonneg (C.stat_nonneg v)]
      have hterm1 :
          ∑ c : Fin 3, ∑ v : Fin n, ∑ k ∈ Finset.range (s + 1),
              threeStepCount s k c0 c * |(C.mat ^ k) u v - C.stat v| ≤ 3 / 8 := by
        have hreord2 :
            (∑ c : Fin 3, ∑ k ∈ Finset.range (s + 1),
              threeStepCount s k c0 c * ∑ v : Fin n, |(C.mat ^ k) u v - C.stat v|) =
            ∑ k ∈ Finset.range (s + 1),
              (∑ c : Fin 3, threeStepCount s k c0 c) * ∑ v : Fin n, |(C.mat ^ k) u v - C.stat v| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul]
        have hstep1 :
            (∑ c : Fin 3, ∑ v : Fin n, ∑ k ∈ Finset.range (s + 1),
              threeStepCount s k c0 c * |(C.mat ^ k) u v - C.stat v|) =
            ∑ k ∈ Finset.range (s + 1),
              (∑ c : Fin 3, threeStepCount s k c0 c) * ∑ v : Fin n, |(C.mat ^ k) u v - C.stat v| := by
          calc _ = ∑ c : Fin 3, ∑ k ∈ Finset.range (s + 1),
                  ∑ v : Fin n, threeStepCount s k c0 c * |(C.mat ^ k) u v - C.stat v| := by
                refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
            _ = ∑ c : Fin 3, ∑ k ∈ Finset.range (s + 1),
                  threeStepCount s k c0 c * ∑ v : Fin n, |(C.mat ^ k) u v - C.stat v| := by
                refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ =>
                  (Finset.mul_sum _ _ _).symm
            _ = _ := hreord2
        rw [hstep1]
        have hsplit_range : ∀ F : ℕ → ℝ,
            ∑ k ∈ Finset.range (s + 1), F k =
              (∑ k ∈ Finset.range (min T (s + 1)), F k) +
              (∑ k ∈ Finset.Ico (min T (s + 1)) (s + 1), F k) := fun F =>
          (Finset.sum_range_add_sum_Ico F (min_le_right T (s + 1))).symm
        rw [hsplit_range]
        have hsmall_sum :
            ∑ k ∈ Finset.range (min T (s + 1)),
              (∑ c : Fin 3, threeStepCount s k c0 c) * ∑ v : Fin n, |(C.mat ^ k) u v - C.stat v| ≤
              ∑ k ∈ Finset.range (min T (s + 1)), (∑ c : Fin 3, threeStepCount s k c0 c) * 2 := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
            (Finset.sum_nonneg fun c _ => threeStepCount_nonneg s k c0 c)
          have hdist : tvDist (diracDist u ᵥ* C.mat ^ k) C.stat ≤ 1 :=
            tvDist_le_one_of_isProbDist (isProbDist_vecMul_pow C (diracDist_isProbDist u) k)
              C.stat_isProbDist
          have hdm : ∀ v, (diracDist u ᵥ* C.mat ^ k) v = (C.mat ^ k) u v := fun v => by
            simp [Matrix.vecMul, dotProduct, diracDist]
          unfold tvDist at hdist
          simp_rw [hdm] at hdist
          linarith
        have hsmall2 : ∑ k ∈ Finset.range (min T (s + 1)), (∑ c : Fin 3, threeStepCount s k c0 c) * 2 ≤
            1 / 8 := by
          rw [← Finset.sum_mul]
          linarith [htail_small c0]
        have hbig_sum :
            ∑ k ∈ Finset.Ico (min T (s + 1)) (s + 1),
              (∑ c : Fin 3, threeStepCount s k c0 c) * ∑ v : Fin n, |(C.mat ^ k) u v - C.stat v| ≤
              ∑ k ∈ Finset.Ico (min T (s + 1)) (s + 1),
                (∑ c : Fin 3, threeStepCount s k c0 c) * (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_
            (Finset.sum_nonneg fun c _ => threeStepCount_nonneg s k c0 c)
          rw [Finset.mem_Ico] at hk
          have hkT : T ≤ k := by
            have : min T (s + 1) = T := Nat.min_eq_left (by dsimp only [s]; omega)
            omega
          have hmix_k := hmix.mono hkT (diracDist u) (diracDist_isProbDist u)
          have hdm : ∀ v, (diracDist u ᵥ* C.mat ^ k) v = (C.mat ^ k) u v := fun v => by
            simp [Matrix.vecMul, dotProduct, diracDist]
          unfold tvDist at hmix_k
          simp_rw [hdm] at hmix_k
          linarith
        have htotal_mass : ∑ k ∈ Finset.Ico (min T (s + 1)) (s + 1),
            ∑ c : Fin 3, threeStepCount s k c0 c ≤ 1 := by
          have hsum_all : ∑ k ∈ Finset.range (s + 1), ∑ c : Fin 3, threeStepCount s k c0 c = 1 := by
            rw [Finset.sum_comm]
            calc ∑ c : Fin 3, ∑ k ∈ Finset.range (s + 1), threeStepCount s k c0 c
                = ∑ c : Fin 3, (threeStateChain.mat ^ s) c0 c := by
                  refine Finset.sum_congr rfl fun c _ => sum_threeStepCount_eq_matPow s c0 c
              _ = 1 := threeStateChain.matPow_rowSum s c0
          have hsub_ico : Finset.Ico (min T (s + 1)) (s + 1) ⊆ Finset.range (s + 1) := by
            intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          calc ∑ k ∈ Finset.Ico (min T (s + 1)) (s + 1), ∑ c : Fin 3, threeStepCount s k c0 c
              ≤ ∑ k ∈ Finset.range (s + 1), ∑ c : Fin 3, threeStepCount s k c0 c :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun k _ _ =>
                  Finset.sum_nonneg fun c _ => threeStepCount_nonneg s k c0 c
            _ = 1 := hsum_all
        have hbig2 : ∑ k ∈ Finset.Ico (min T (s + 1)) (s + 1),
            (∑ c : Fin 3, threeStepCount s k c0 c) * (1 / 4 : ℝ) ≤ 1 / 4 := by
          rw [← Finset.sum_mul]; linarith
        linarith [hsmall_sum, hsmall2, hbig_sum, hbig2]
      have hterm2 :
          ∑ c : Fin 3, ∑ v : Fin n,
            |(threeStateChain.mat ^ s) c0 c - threeStateChain.stat c| * C.stat v ≤ 1 / 8 := by
        have hfact : ∀ c : Fin 3,
            (∑ v : Fin n, |(threeStateChain.mat ^ s) c0 c - threeStateChain.stat c| * C.stat v) =
            |(threeStateChain.mat ^ s) c0 c - threeStateChain.stat c| := fun c => by
          rw [← Finset.mul_sum, C.stat_sum, mul_one]
        simp_rw [hfact]
        have hdm : ∀ c, (diracDist c0 ᵥ* threeStateChain.mat ^ s) c = (threeStateChain.mat ^ s) c0 c :=
          fun c => by simp [Matrix.vecMul, dotProduct, diracDist]
        unfold tvDist at hC3_mix
        simp_rw [hdm] at hC3_mix
        linarith
      linarith [htri, hterm1, hterm2]
    unfold tvDist
    change (1 / 2 : ℝ) * ∑ j : Fin (n * 3), |(diracDist (splitEquiv n (u, c0)) ᵥ* M'.mat ^ s) j - M'.stat j| ≤ 1 / 4
    rw [← Fintype.sum_equiv (splitEquiv n) _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    linarith [hsplit_tv]
  intro x hx
  have hx_eq : ∀ j : Fin (n * 3),
      (x ᵥ* M'.mat ^ s) j - M'.stat j =
        ∑ j₀ : Fin (n * 3), x j₀ * ((diracDist j₀ ᵥ* M'.mat ^ s) j - M'.stat j) := fun j => by
    have hx_sum : x = ∑ j₀ : Fin (n * 3), x j₀ • diracDist j₀ := by
      ext i; simp [diracDist]
    calc (x ᵥ* M'.mat ^ s) j - M'.stat j
        = ((∑ j₀ : Fin (n * 3), x j₀ • diracDist j₀) ᵥ* M'.mat ^ s) j -
            (∑ j₀ : Fin (n * 3), x j₀) * M'.stat j := by
          rw [← hx_sum, hx.2, one_mul]
      _ = ∑ j₀ : Fin (n * 3), x j₀ * ((diracDist j₀ ᵥ* M'.mat ^ s) j - M'.stat j) := by
          rw [Matrix.sum_vecMul, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j₀ _ => ?_
          rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_sub]
  unfold tvDist
  have hsum_eq : ∑ j : Fin (n * 3), |(x ᵥ* M'.mat ^ s) j - M'.stat j| =
      ∑ j : Fin (n * 3),
        |∑ j₀ : Fin (n * 3), x j₀ * ((diracDist j₀ ᵥ* M'.mat ^ s) j - M'.stat j)| :=
    Finset.sum_congr rfl fun j _ => congrArg abs (hx_eq j)
  rw [hsum_eq]
  have hsum : ∑ j : Fin (n * 3),
      |∑ j₀ : Fin (n * 3), x j₀ * ((diracDist j₀ ᵥ* M'.mat ^ s) j - M'.stat j)| ≤
      ∑ j₀ : Fin (n * 3), x j₀ * (1 / 2 : ℝ) := by
    calc ∑ j : Fin (n * 3),
          |∑ j₀ : Fin (n * 3), x j₀ * ((diracDist j₀ ᵥ* M'.mat ^ s) j - M'.stat j)|
        ≤ ∑ j : Fin (n * 3), ∑ j₀ : Fin (n * 3),
            x j₀ * |(diracDist j₀ ᵥ* M'.mat ^ s) j - M'.stat j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₀ _ => ?_)
          rw [abs_mul, abs_of_nonneg (hx.1 j₀)]
      _ = ∑ j₀ : Fin (n * 3), x j₀ * ∑ j : Fin (n * 3),
            |(diracDist j₀ ᵥ* M'.mat ^ s) j - M'.stat j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₀ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j₀ : Fin (n * 3), x j₀ * (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun j₀ _ => mul_le_mul_of_nonneg_left ?_ (hx.1 j₀)
          have hpair := hdirac ((splitEquiv n).symm j₀).1 ((splitEquiv n).symm j₀).2
          rw [Prod.mk.eta, Equiv.apply_symm_apply] at hpair
          unfold tvDist at hpair
          linarith
  have hhalf : ∑ j₀ : Fin (n * 3), x j₀ * (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Finset.sum_mul, hx.2, one_mul]
  linarith [hsum, hhalf]

/-- Trivial 1-state Markov chain `[[1]]` (`T_{1/8} = 0`, stationary `![1]`). -/
noncomputable def trivialOneChain : MarkovChain 1 where
  mat := ![![1]]
  nonneg _ _ := by norm_num
  row_sum _ := by norm_num
  stat := ![1]
  stat_pos _ := by norm_num
  stat_sum := by norm_num
  stat_inv := by ext j; fin_cases j; norm_num [Matrix.vecMul, dotProduct]

/-- **`[CLLM12-E6]` Constructive `n = 1` Counterexample to Published `8 * T` Bound:**
On `trivialOneChain : MarkovChain 1`, `IsMixingTime trivialOneChain (1/8) 0` holds, yet
`splitThreeChain trivialOneChain` at `8 * 0 = 0` steps from `diracDist (0, 1)` has
`tvDist = 3/4 > 1/4` (and at `2` steps still `1/2 > 1/4`), refuting `8 * T` without the `+ 12`
gadget burn-in while `appendixA_mixing_time` proves `IsMixingTime (splitThreeChain trivialOneChain) (1/4) 12`. -/
theorem published_appendixA_8T_false :
    let M' := splitThreeChain trivialOneChain
    let kMid := splitEquiv 1 (0, 1)
    IsMixingTime trivialOneChain (1 / 8) 0 ∧
    tvDist (diracDist kMid ᵥ* M'.mat ^ (8 * 0)) M'.stat = 3 / 4 ∧
    ¬ IsMixingTime M' (1 / 4) (8 * 0) ∧
    tvDist (diracDist kMid ᵥ* M'.mat ^ 2) M'.stat = 1 / 2 ∧
    IsMixingTime M' (1 / 4) (8 * 0 + 12) := by
  dsimp only
  let M' := splitThreeChain trivialOneChain
  let kMid := splitEquiv 1 (0, 1)
  have hmix0 : IsMixingTime trivialOneChain (1 / 8) 0 := by
    intro x hx
    unfold tvDist
    have hx0 : x 0 = 1 := by simpa using hx.2
    rw [pow_zero, Matrix.vecMul_one, Fin.sum_univ_one]
    simp [trivialOneChain, hx0]
  have htv0 : tvDist (diracDist kMid ᵥ* M'.mat ^ (8 * 0)) M'.stat = 3 / 4 := by
    unfold tvDist
    rw [mul_zero, pow_zero, Matrix.vecMul_one,
      ← Fintype.sum_equiv (splitEquiv 1) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have h00 : M'.stat (splitEquiv 1 (0, 0)) = 1 / 2 := by
      simp [M', splitThreeChain, threeStateChain, trivialOneChain]
    have h01 : M'.stat (splitEquiv 1 (0, 1)) = 1 / 4 := by
      simp [M', splitThreeChain, threeStateChain, trivialOneChain]
    have h02 : M'.stat (splitEquiv 1 (0, 2)) = 1 / 4 := by
      simp [M', splitThreeChain, threeStateChain, trivialOneChain]
    have hd0 : diracDist kMid (splitEquiv 1 (0, 0)) = 0 := by
      dsimp only [diracDist, kMid]; split_ifs with h
      · have := congrArg Fin.val h; simp [splitEquiv] at this
      · rfl
    have hd1 : diracDist kMid (splitEquiv 1 (0, 1)) = 1 := by simp [diracDist, kMid]
    have hd2 : diracDist kMid (splitEquiv 1 (0, 2)) = 0 := by
      dsimp only [diracDist, kMid]; split_ifs with h
      · have := congrArg Fin.val h; simp [splitEquiv] at this
      · rfl
    rw [Fin.sum_univ_one, Fin.sum_univ_three]
    change (1 / 2 : ℝ) * (|diracDist kMid (splitEquiv 1 (0, 0)) - M'.stat (splitEquiv 1 (0, 0))| +
      |diracDist kMid (splitEquiv 1 (0, 1)) - M'.stat (splitEquiv 1 (0, 1))| +
      |diracDist kMid (splitEquiv 1 (0, 2)) - M'.stat (splitEquiv 1 (0, 2))|) = 3 / 4
    rw [hd0, hd1, hd2, h00, h01, h02]
    norm_num
  have hnot : ¬ IsMixingTime M' (1 / 4) (8 * 0) := by
    intro hm
    have hle := hm (diracDist kMid) (diracDist_isProbDist kMid)
    linarith
  have htv2 : tvDist (diracDist kMid ᵥ* M'.mat ^ 2) M'.stat = 1 / 2 := by
    unfold tvDist
    rw [← Fintype.sum_equiv (splitEquiv 1) _ _ (fun _ => rfl), Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_three]
    have hstep1 : diracDist kMid ᵥ* M'.mat = diracDist (splitEquiv 1 (0, 2)) := by
      ext j
      simp only [Matrix.vecMul, dotProduct]
      have hsingle : ∑ i : Fin (1 * 3), diracDist kMid i * M'.mat i j = M'.mat kMid j := by
        simp [diracDist]
      rw [hsingle]
      dsimp only [M', splitThreeChain, kMid]
      rw [Equiv.symm_apply_apply]
      simp only [one_ne_zero, ↓reduceIte]
      by_cases hj : j = splitEquiv 1 (0, 2)
      · subst hj; simp [diracDist, Equiv.symm_apply_apply]
      · have hnp : ¬(((splitEquiv 1).symm j).1 = 0 ∧ ((splitEquiv 1).symm j).2 = 2) := by
          intro hp; apply hj; exact (Equiv.symm_apply_eq (splitEquiv 1)).mp (Prod.ext hp.1 hp.2)
        simp [hj, diracDist, hnp]
    have hstep2 : diracDist (splitEquiv 1 (0, 2)) ᵥ* M'.mat = diracDist (splitEquiv 1 (0, 0)) := by
      ext j
      simp only [Matrix.vecMul, dotProduct]
      have hsingle : ∑ i : Fin (1 * 3),
          diracDist (splitEquiv 1 (0, 2)) i * M'.mat i j = M'.mat (splitEquiv 1 (0, 2)) j := by
        simp [diracDist]
      rw [hsingle]
      dsimp only [M', splitThreeChain]
      rw [Equiv.symm_apply_apply]
      have hne0 : (2 : Fin 3) ≠ 0 := by decide
      have hne1 : (2 : Fin 3) ≠ 1 := by decide
      simp only [hne0, ↓reduceIte, hne1]
      by_cases hj : j = splitEquiv 1 (0, 0)
      · subst hj; simp [diracDist, Equiv.symm_apply_apply, trivialOneChain]
      · have hnp : ((splitEquiv 1).symm j).2 ≠ 0 := by
          intro h2; apply hj
          exact (Equiv.symm_apply_eq (splitEquiv 1)).mp
            (Prod.ext (Subsingleton.elim _ _) h2)
        simp [hj, diracDist, hnp]
    have hpow2 : diracDist kMid ᵥ* M'.mat ^ 2 = diracDist (splitEquiv 1 (0, 0)) := by
      rw [pow_two, ← Matrix.vecMul_vecMul, hstep1, hstep2]
    change (1 / 2 : ℝ) * (|(diracDist kMid ᵥ* M'.mat ^ 2) (splitEquiv 1 (0, 0)) - M'.stat (splitEquiv 1 (0, 0))| +
      |(diracDist kMid ᵥ* M'.mat ^ 2) (splitEquiv 1 (0, 1)) - M'.stat (splitEquiv 1 (0, 1))| +
      |(diracDist kMid ᵥ* M'.mat ^ 2) (splitEquiv 1 (0, 2)) - M'.stat (splitEquiv 1 (0, 2))|) = 1 / 2
    rw [hpow2]
    have h00 : M'.stat (splitEquiv 1 (0, 0)) = 1 / 2 := by
      simp [M', splitThreeChain, threeStateChain, trivialOneChain]
    have h01 : M'.stat (splitEquiv 1 (0, 1)) = 1 / 4 := by
      simp [M', splitThreeChain, threeStateChain, trivialOneChain]
    have h02 : M'.stat (splitEquiv 1 (0, 2)) = 1 / 4 := by
      simp [M', splitThreeChain, threeStateChain, trivialOneChain]
    have d0 : diracDist (splitEquiv 1 (0, 0)) (splitEquiv 1 (0, 0)) = 1 := by simp [diracDist]
    have d1 : diracDist (splitEquiv 1 (0, 0)) (splitEquiv 1 (0, 1)) = 0 := by
      dsimp only [diracDist]; split_ifs with h
      · have := congrArg Fin.val h; simp [splitEquiv] at this
      · rfl
    have d2 : diracDist (splitEquiv 1 (0, 0)) (splitEquiv 1 (0, 2)) = 0 := by
      dsimp only [diracDist]; split_ifs with h
      · have := congrArg Fin.val h; simp [splitEquiv] at this
      · rfl
    rw [d0, d1, d2, h00, h01, h02]
    norm_num
  exact ⟨hmix0, htv0, hnot, htv2, appendixA_mixing_time trivialOneChain hmix0⟩

/-! ## Section 4: Live Bridges to `BCP '83`, `MRT '19` / `DPT '24`, and `AKS '87` -/

section Bridges

open PNP.BCP83MarkovLogSpaceCore
open PNP.WeightedPRGPseudodistCore
open PNP.MRT19Width3AndDPT24WhiteBoxBPLTheorem
open PNP.AKS87ExpanderWalkHittingCore hiding walkProb
open PNP.AKS87ExpanderChernoffCore

/-- Real-valued lift of `BCP '83`'s rational transition matrix `ratTransMat M`. -/
noncomputable def probMachineRealMat {m : ℕ} (M : ProbLogSpaceMachine m) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (ratTransMat M i j : ℝ)

/-- Every `probMachineRealMat M` is row-stochastic (`IsRowStochastic`). -/
theorem probMachineRealMat_isRowStochastic {m : ℕ} (M : ProbLogSpaceMachine m) :
    IsRowStochastic (probMachineRealMat M) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · unfold probMachineRealMat
    exact_mod_cast ratTransMat_nonneg M i j
  · unfold probMachineRealMat
    have hrs : (∑ j : Fin m, (ratTransMat M i j : ℝ)) = ((∑ j : Fin m, ratTransMat M i j : ℚ) : ℝ) := by
      rw [Rat.cast_sum]
    rw [hrs, ratTransMat_rowSum M i]
    norm_num

/-- Exact matrix powering commutation between `ratTransMat M` (`ℚ`) and `probMachineRealMat M` (`ℝ`). -/
theorem probMachineRealMat_pow_eq {m : ℕ} (M : ProbLogSpaceMachine m) :
    ∀ (t : ℕ) (i j : Fin m),
      (probMachineRealMat M ^ t) i j = ((ratTransMat M ^ t) i j : ℝ)
  | 0, i, j => by
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | t + 1, i, j => by
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      simp only [Rat.cast_sum, Rat.cast_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [probMachineRealMat_pow_eq M t k j]
      rfl

/-- **`BCP '83` ↔ `CLLM '12` Acceptance Bridge (`bcp83_acceptProb_eq_realMatPow`):**
Every `ProbLogSpaceMachine` `M`'s exact `t`-step acceptance probability `acceptProb M t` equals
the `(M.start, M.accept)` entry of `probMachineRealMat M ^ t`; when `C : MarkovChain m` has
transition matrix `probMachineRealMat M` and `IsMixingTime C eps t`, `acceptProb M t` is within
`2 * eps` of `C.stat M.accept`. -/
theorem bcp83_acceptProb_eq_realMatPow {m : ℕ} (M : ProbLogSpaceMachine m) (t : ℕ) :
    (acceptProb M t : ℝ) = (probMachineRealMat M ^ t) M.start M.accept := by
  rw [probMachineRealMat_pow_eq]
  exact congrArg ((↑) : ℚ → ℝ) (acceptProb_eq_matPow M t)

/-- Stationary convergence of a `ProbLogSpaceMachine` backed by a `MarkovChain m`. -/
theorem bcp83_acceptProb_sub_stat_le {m : ℕ} (M : ProbLogSpaceMachine m) (C : MarkovChain m)
    (hmat : C.mat = probMachineRealMat M) {eps : ℝ} {t : ℕ}
    (hmix : IsMixingTime C eps t) :
    |(acceptProb M t : ℝ) - C.stat M.accept| ≤ 2 * eps := by
  rw [bcp83_acceptProb_eq_realMatPow, ← hmat]
  have htv := hmix (diracDist M.start) (diracDist_isProbDist M.start)
  have hdm : (diracDist M.start ᵥ* C.mat ^ t) M.accept = (C.mat ^ t) M.start M.accept := by
    simp [Matrix.vecMul, dotProduct, diracDist]
  have hsingle : |(C.mat ^ t) M.start M.accept - C.stat M.accept| ≤
      ∑ j : Fin m, |(diracDist M.start ᵥ* C.mat ^ t) j - C.stat j| := by
    rw [← hdm]
    exact Finset.single_le_sum (f := fun j => |(diracDist M.start ᵥ* C.mat ^ t) j - C.stat j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ M.accept)
  unfold tvDist at htv
  linarith

/-- **`BCP '83` `LogSpaceProbFamily` Real-Matrix Bridge (`bcp83_logspace_hierarchy_realMat`):**
Connects `InL ⊆ InRL ⊆ InBPL ⊆ InPL` directly to `probMachineRealMat` powering on every input
`x : List Bool`. -/
theorem bcp83_logspace_hierarchy_realMat (L : List Bool → Bool) :
    ((InL L → InRL L) ∧ (InRL L → InBPL L) ∧ (InBPL L → InPL L)) ∧
    (∀ (F : LogSpaceProbFamily) (x : List Bool),
      (acceptProb ((F.machine x.length).instantiate (wordToVec x)) (F.timeBound x.length) : ℝ) =
        (probMachineRealMat ((F.machine x.length).instantiate (wordToVec x)) ^
          F.timeBound x.length)
          ((F.machine x.length).instantiate (wordToVec x)).start
          ((F.machine x.length).instantiate (wordToVec x)).accept) :=
  ⟨logspace_prob_inclusion_chain L, fun F x =>
    bcp83_acceptProb_eq_realMatPow ((F.machine x.length).instantiate (wordToVec x))
      (F.timeBound x.length)⟩

/-- **Dobrushin-to-TV Contraction (`tvDist_vecMul_le_dobrushinCoeff`):**
Every probability distribution `x` on a `MarkovChain n` satisfies
`tvDist (x ᵥ* C.mat) C.stat ≤ dobrushinCoeff C.mat`. -/
theorem tvDist_vecMul_le_dobrushinCoeff {n : ℕ} [NeZero n] (C : MarkovChain n)
    {x : Fin n → ℝ} (hx : IsProbDist x) :
    tvDist (x ᵥ* C.mat) C.stat ≤ dobrushinCoeff C.mat := by
  have hdiff : ∀ j : Fin n, (x ᵥ* C.mat) j - C.stat j =
      ∑ i : Fin n, ∑ k : Fin n, x i * C.stat k * (C.mat i j - C.mat k j) := fun j => by
    have hs1 : ∑ i : Fin n, ∑ k : Fin n, x i * C.stat k * C.mat i j = (x ᵥ* C.mat) j := by
      calc ∑ i : Fin n, ∑ k : Fin n, x i * C.stat k * C.mat i j
          = ∑ i : Fin n, (x i * C.mat i j) * ∑ k : Fin n, C.stat k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : Fin n, x i * C.mat i j := by simp [C.stat_sum]
        _ = (x ᵥ* C.mat) j := rfl
    have hs2 : ∑ i : Fin n, ∑ k : Fin n, x i * C.stat k * C.mat k j = C.stat j := by
      have hinv := congrFun C.stat_inv j
      simp only [Matrix.vecMul, dotProduct] at hinv
      calc ∑ i : Fin n, ∑ k : Fin n, x i * C.stat k * C.mat k j
          = ∑ i : Fin n, x i * ∑ k : Fin n, C.stat k * C.mat k j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ i : Fin n, x i) * C.stat j := by simp_rw [hinv, ← Finset.sum_mul]
        _ = C.stat j := by rw [hx.2, one_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hs1, hs2]
  have hl1 : ∑ j : Fin n, |(x ᵥ* C.mat) j - C.stat j| ≤ 2 * dobrushinCoeff C.mat := by
    calc ∑ j : Fin n, |(x ᵥ* C.mat) j - C.stat j|
        = ∑ j : Fin n, |∑ i : Fin n, ∑ k : Fin n, x i * C.stat k * (C.mat i j - C.mat k j)| := by
          refine Finset.sum_congr rfl fun j _ => by rw [hdiff j]
      _ ≤ ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, x i * C.stat k * |C.mat i j - C.mat k j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hx.1 i) (C.stat_nonneg k))]
      _ = ∑ i : Fin n, ∑ k : Fin n, x i * C.stat k * ∑ j : Fin n, |C.mat i j - C.mat k j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i : Fin n, ∑ k : Fin n, x i * C.stat k * (2 * dobrushinCoeff C.mat) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left (row_tv_le_two_dobrushinCoeff C.mat i k)
            (mul_nonneg (hx.1 i) (C.stat_nonneg k))
      _ = 2 * dobrushinCoeff C.mat := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, C.stat_sum, mul_one, hx.2, one_mul]
  unfold tvDist
  linarith

private theorem dobrushinCoeff_pow_le {n : ℕ} [NeZero n] (C : MarkovChain n) {τ : ℝ}
    (hτ : dobrushinCoeff C.mat ≤ τ) : ∀ k : ℕ, dobrushinCoeff (C.mat ^ k) ≤ τ ^ k
  | 0 => by
      rw [pow_zero, pow_zero]
      refine dobrushinCoeff_le_one ⟨fun i j => by simp only [Matrix.one_apply]; split_ifs <;> norm_num,
        fun i => by simp [Matrix.one_apply]⟩
  | k + 1 => by
      have hτ0 : 0 ≤ τ := (dobrushinCoeff_nonneg C.mat).trans hτ
      rw [pow_succ']
      have hstC : IsRowStochastic C.mat := ⟨C.nonneg, C.row_sum⟩
      have hstK : IsRowStochastic (C.mat ^ k) := ⟨C.matPow_nonneg k, C.matPow_rowSum k⟩
      calc dobrushinCoeff (C.mat * C.mat ^ k)
          ≤ dobrushinCoeff C.mat * dobrushinCoeff (C.mat ^ k) := dobrushinCoeff_submult hstC hstK
        _ ≤ τ * τ ^ k := mul_le_mul hτ (dobrushinCoeff_pow_le C hτ k) (dobrushinCoeff_nonneg _) hτ0
        _ = τ ^ (k + 1) := by rw [pow_succ']

/-- **`MRT '19` ↔ `CLLM '12` Dobrushin-Mixing-Spectral Bridge (`dobrushin_implies_mixing_and_spectral`):**
If `dobrushinCoeff C.mat ≤ τ`, then `dobrushinCoeff (C.mat ^ T) ≤ τ ^ T`, `IsMixingTime C (τ ^ T) T`,
and `spectralExp (C.pow T) ≤ √(2 * τ ^ T)`. -/
theorem dobrushin_implies_mixing_and_spectral {n : ℕ} [NeZero n] (C : MarkovChain n) {τ : ℝ}
    (hτ : dobrushinCoeff C.mat ≤ τ) (T : ℕ) :
    dobrushinCoeff (C.mat ^ T) ≤ τ ^ T ∧
    IsMixingTime C (τ ^ T) T ∧
    spectralExp (C.pow T) ≤ Real.sqrt (2 * τ ^ T) := by
  have hτ0 : 0 ≤ τ := (dobrushinCoeff_nonneg C.mat).trans hτ
  have hpow_le := dobrushinCoeff_pow_le C hτ T
  have hmix : IsMixingTime C (τ ^ T) T := by
    intro x hx
    exact (tvDist_vecMul_le_dobrushinCoeff (C.pow T) hx).trans hpow_le
  have hspec := claim_3_1_mixing_to_spectral C (pow_nonneg hτ0 T) hmix
  exact ⟨hpow_le, hmix, hspec⟩

/-- **Dobrushin vs. `CLLM '12` Mixing-Time Separation (`dobrushin_vs_cllm12_appendixA_separation`):**
On `M' := splitThreeChain trivialOneChain`, BOTH the single-step Dobrushin coefficient `τ(M')` and
the single-step spectral expansion `λ(M')` equal `1`, yet `M'` mixes to `1/4` in `12` steps and
satisfies `λ((M')^{12}) ≤ √(1/2) < 1`. -/
theorem dobrushin_vs_cllm12_appendixA_separation :
    let M' := splitThreeChain trivialOneChain
    haveI : NeZero (1 * 3) := ⟨by decide⟩
    dobrushinCoeff M'.mat = 1 ∧
    spectralExp M' = 1 ∧
    IsMixingTime M' (1 / 4) 12 ∧
    spectralExp (M'.pow 12) ≤ Real.sqrt (1 / 2) := by
  dsimp only
  let M' := splitThreeChain trivialOneChain
  have : NeZero (1 * 3) := ⟨by decide⟩
  have hstoch : IsRowStochastic M'.mat := ⟨M'.nonneg, M'.row_sum⟩
  have hdob_ge : 1 ≤ dobrushinCoeff M'.mat := by
    let u := splitEquiv 1 (0, 1)
    let v := splitEquiv 1 (0, 2)
    have htv := row_tv_le_two_dobrushinCoeff M'.mat u v
    have hrow : ∑ w : Fin (1 * 3), |M'.mat u w - M'.mat v w| = 2 := by
      rw [← Fintype.sum_equiv (splitEquiv 1) _ _ (fun _ => rfl), Fintype.sum_prod_type,
        Fin.sum_univ_one, Fin.sum_univ_three]
      have h00 : M'.mat u (splitEquiv 1 (0, 0)) = 0 := by
        dsimp only [u, M']; rw [splitThreeChain_mat_apply]; simp
      have h01 : M'.mat u (splitEquiv 1 (0, 1)) = 0 := by
        dsimp only [u, M']; rw [splitThreeChain_mat_apply]; simp
      have h02 : M'.mat u (splitEquiv 1 (0, 2)) = 1 := by
        dsimp only [u, M']; rw [splitThreeChain_mat_apply]; simp
      have h10 : M'.mat v (splitEquiv 1 (0, 0)) = 1 := by
        dsimp only [v, M']; rw [splitThreeChain_mat_apply]; simp [trivialOneChain]
      have h11 : M'.mat v (splitEquiv 1 (0, 1)) = 0 := by
        dsimp only [v, M']; rw [splitThreeChain_mat_apply]; simp
      have h12 : M'.mat v (splitEquiv 1 (0, 2)) = 0 := by
        dsimp only [v, M']; rw [splitThreeChain_mat_apply]; simp
      change |M'.mat u (splitEquiv 1 (0, 0)) - M'.mat v (splitEquiv 1 (0, 0))| +
        |M'.mat u (splitEquiv 1 (0, 1)) - M'.mat v (splitEquiv 1 (0, 1))| +
        |M'.mat u (splitEquiv 1 (0, 2)) - M'.mat v (splitEquiv 1 (0, 2))| = 2
      rw [h00, h01, h02, h10, h11, h12]
      norm_num
    linarith
  have hdob_eq : dobrushinCoeff M'.mat = 1 := le_antisymm (dobrushinCoeff_le_one hstoch) hdob_ge
  have hspec1 : spectralExp M' = 1 := (appendixA_spectralExp_eq_one trivialOneChain).1
  have hmix12 : IsMixingTime M' (1 / 4) 12 := published_appendixA_8T_false.2.2.2.2
  have hpow12 : spectralExp (M'.pow 12) ≤ Real.sqrt (1 / 2) := by
    have h1 := claim_3_1_mixing_to_spectral M' (by norm_num : (0 : ℝ) ≤ 1 / 4) hmix12
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h1
    exact h1
  exact ⟨hdob_eq, hspec1, hmix12, hpow12⟩

/-- Uniform random-walk `MarkovChain n` extracted from an `AKS '87` `lam`-spectral expander
`G : LabelledGraph (Fin n) L` (`[Nonempty (Fin n)]`, `[Nonempty L]`). -/
noncomputable def expanderChain {n : ℕ} {L : Type*} [Fintype L] [Nonempty L]
    (G : LabelledGraph (Fin n) L) (hn : 0 < n) {lam : ℝ} (hG : IsSpectral G lam) :
    MarkovChain n where
  mat u v := ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) / (Fintype.card L : ℝ)
  nonneg _ _ := by positivity
  row_sum u := by
    have hL : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hpart : ∑ v : Fin n, (Finset.univ.filter fun e : L => G.nbr u e = v).card =
        Fintype.card L := by
      have hmaps : ∀ e ∈ (Finset.univ : Finset L), G.nbr u e ∈ (Finset.univ : Finset (Fin n)) :=
        fun _ _ => Finset.mem_univ _
      rw [← Finset.card_univ (α := L)]
      exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
    rw [hpart, div_self hL.ne']
  stat _ := 1 / (n : ℝ)
  stat_pos _ := div_pos zero_lt_one (Nat.cast_pos.mpr hn)
  stat_sum := by
    have hn_r : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    simp [hn_r]
  stat_inv := by
    ext v
    have hL : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let δv : Fin n → ℝ := fun w => if w = v then 1 else 0
    have hwalk : ∀ u : Fin n, walk G δv u =
        ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) / (Fintype.card L : ℝ) := by
      intro u
      unfold walk avg δv
      rw [Finset.sum_boole]
    have havg := hG.2.1 δv
    have hwalk_fun : walk G δv = fun u : Fin n =>
        ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) / (Fintype.card L : ℝ) :=
      funext hwalk
    rw [hwalk_fun] at havg
    have hsum_eq : ∑ u : Fin n,
        ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) / (Fintype.card L : ℝ) = 1 := by
      have havg_δ : avg δv = 1 / (n : ℝ) := by
        unfold avg δv
        simp [Finset.mem_univ]
      rw [havg_δ] at havg
      unfold avg at havg
      rw [Fintype.card_fin] at havg
      exact (div_eq_iff hn_r.ne').mp havg |>.trans (by field_simp [hn_r.ne'])
    simp only [Matrix.vecMul, dotProduct]
    rw [← Finset.mul_sum, hsum_eq, mul_one]

/-- Time reversal of `expanderChain G` acts on vectors by the normalized `AKS '87` walk
operator `walk G`: `g ᵥ* (expanderChain G hn hG).timeRev.mat = walk G g`. -/
theorem expanderChain_timeRev_vecMul_eq_walk {n : ℕ} {L : Type*} [Fintype L] [Nonempty L]
    (G : LabelledGraph (Fin n) L) (hn : 0 < n) {lam : ℝ} (hG : IsSpectral G lam)
    (g : Fin n → ℝ) :
    g ᵥ* (expanderChain G hn hG).timeRev.mat = walk G g := by
  ext u
  have hn_ne : (1 / (n : ℝ)) ≠ 0 := (div_pos zero_lt_one (Nat.cast_pos.mpr hn)).ne'
  simp only [Matrix.vecMul, dotProduct, MarkovChain.timeRev, expanderChain]
  have hterm : ∀ v : Fin n,
      g v * ((1 / (n : ℝ)) *
        (((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) / (Fintype.card L : ℝ)) /
        (1 / (n : ℝ))) =
      (((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) * g v) / (Fintype.card L : ℝ) := by
    intro v
    rw [mul_div_cancel_left₀ _ hn_ne]
    ring
  simp_rw [hterm, ← Finset.sum_div]
  unfold walk avg
  congr 1
  have hfib : (∑ e : L, g (G.nbr u e)) =
      ∑ v : Fin n, ∑ _e ∈ Finset.univ.filter (fun e : L => G.nbr u e = v), g v := by
    rw [← Finset.sum_fiberwise Finset.univ (fun e : L => G.nbr u e) (fun e => g (G.nbr u e))]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2]
  rw [hfib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **Spectral Equivalence (`expanderChain_spectralExp_le`):**
Every `lam`-spectral expander `G : LabelledGraph (Fin n) L` embeds into `expanderChain G hn hG`
with `spectralExp (expanderChain G hn hG) ≤ lam` (via `spectralExp_timeRev_eq`). -/
theorem expanderChain_spectralExp_le {n : ℕ} {L : Type*} [Fintype L] [Nonempty L]
    (G : LabelledGraph (Fin n) L) (hn : 0 < n) {lam : ℝ} (hG : IsSpectral G lam) :
    spectralExp (expanderChain G hn hG) ≤ lam := by
  let C := expanderChain G hn hG
  have hrev_le : spectralExp C.timeRev ≤ lam := by
    refine spectralExp_le_of_forall C.timeRev hG.1 fun g hg => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hg0 : avg g = 0 := by
      change piInner C.stat g C.stat = 0 at hg
      rw [piInner_stat_right C.stat_pos] at hg
      unfold avg
      rw [hg, zero_div]
    have hpi_eq : ∀ f : Fin n → ℝ, piInner C.stat f f = (n : ℝ) ^ 2 * avg (fun u => f u ^ 2) := by
      intro f
      unfold piInner avg
      change (∑ i : Fin n, f i * f i / (1 / (n : ℝ))) =
        (n : ℝ) ^ 2 * ((∑ i : Fin n, f i ^ 2) / (Fintype.card (Fin n) : ℝ))
      rw [Fintype.card_fin]
      calc ∑ i : Fin n, f i * f i / (1 / (n : ℝ))
          = (n : ℝ) * ∑ i : Fin n, f i ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            field_simp [hn_pos.ne']
        _ = (n : ℝ) ^ 2 * ((∑ i : Fin n, f i ^ 2) / (n : ℝ)) := by
            field_simp [hn_pos.ne']
    have hsq : piNorm C.stat (g ᵥ* C.timeRev.mat) ^ 2 ≤ (lam * piNorm C.stat g) ^ 2 := by
      rw [piNorm_sq C.stat_pos, mul_pow, piNorm_sq C.stat_pos]
      rw [expanderChain_timeRev_vecMul_eq_walk G hn hG, hpi_eq, hpi_eq]
      have hc := hG.2.2 g hg0
      have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hG.1 (piNorm_nonneg _ _)) hsq
  rwa [spectralExp_timeRev_eq C] at hrev_le

/-- Exact walk-expectation equivalence between `walkExpect (expanderChain G)` from uniform `C.stat`
and `AKS '87` uniform path average `avg (fun p => F (walkPath G m p.1 p.2))`. -/
theorem expanderChain_walkExpect_eq_avg {n : ℕ} {L : Type*} [Fintype L] [Nonempty L]
    (G : LabelledGraph (Fin n) L) (hn : 0 < n) {lam : ℝ} (hG : IsSpectral G lam)
    (m : ℕ) (F : (Fin (m + 1) → Fin n) → ℝ) :
    walkExpect (expanderChain G hn hG) (expanderChain G hn hG).stat (m + 1) F =
      avg (fun p : Fin n × (Fin m → L) => F (walkPath G m p.1 p.2)) := by
  let C := expanderChain G hn hG
  have hpoint : ∀ (k : ℕ) (u : Fin n) (Gfn : (Fin (k + 1) → Fin n) → ℝ),
      walkExpect C (diracDist u) (k + 1) Gfn =
        avg (fun es : Fin k → L => Gfn (walkPath G k u es)) := by
    intro k
    induction k with
    | zero =>
        intro u Gfn
        let e : (Fin 1 → Fin n) ≃ Fin n := Equiv.funUnique (Fin 1) (Fin n)
        have hl : walkExpect C (diracDist u) 1 Gfn = Gfn (fun _ => u) := by
          unfold walkExpect
          have hsum_eq : (∑ p : Fin 1 → Fin n, walkWeight C (diracDist u) 1 p * Gfn p) =
              ∑ v : Fin n, diracDist u v * Gfn (fun _ => v) := by
            refine Fintype.sum_equiv e _ _ fun p => ?_
            have hp : p = (fun _ : Fin 1 => e p) := funext fun i => by fin_cases i; rfl
            conv_lhs => rw [hp]
            simp [walkWeight]
          rw [hsum_eq]
          simp [diracDist]
        have hr : avg (fun es : Fin 0 → L => Gfn (walkPath G 0 u es)) = Gfn (fun _ => u) := by
          have heq : (fun es : Fin 0 → L => Gfn (walkPath G 0 u es)) = fun _ => Gfn (fun _ => u) := by
            ext es; rfl
          rw [heq, avg_const]
        exact hl.trans hr.symm
    | succ k ih =>
        intro u Gfn
        have hw_cons : ∀ (v : Fin n) (q : Fin (k + 1) → Fin n),
            walkWeight C (diracDist u) (k + 2) (Fin.cons v q) =
              (if v = u then C.mat u (q 0) * (∏ j : Fin k, C.mat (q j.castSucc) (q j.succ)) else 0) :=
          fun v q => by
            simp only [walkWeight, Fin.cons_zero]
            by_cases hvu : v = u
            · subst hvu
              simp only [diracDist, ↓reduceIte, one_mul]
              rw [Fin.prod_univ_succ]
              simp only [Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ]
            · simp [diracDist, hvu]
        have hstep : walkExpect C (diracDist u) (k + 2) Gfn =
            ∑ w : Fin n, C.mat u w *
              walkExpect C (diracDist w) (k + 1) (fun q => Gfn (Fin.cons u q)) := by
          unfold walkExpect
          rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin n))
            (fun x : Fin n × (Fin (k + 1) → Fin n) =>
              walkWeight C (diracDist u) (k + 2) (Fin.cons x.1 x.2) * Gfn (Fin.cons x.1 x.2))
            (fun p => walkWeight C (diracDist u) (k + 2) p * Gfn p)
            (fun _ => rfl), Fintype.sum_prod_type]
          simp_rw [hw_cons]
          have hsum_v : ∀ v : Fin n,
              (∑ q : Fin (k + 1) → Fin n,
                (if v = u then C.mat u (q 0) * ∏ j : Fin k, C.mat (q j.castSucc) (q j.succ) else 0) *
                  Gfn (Fin.cons v q)) =
              if u = v then ∑ q : Fin (k + 1) → Fin n,
                (C.mat u (q 0) * ∏ j : Fin k, C.mat (q j.castSucc) (q j.succ)) *
                  Gfn (Fin.cons u q) else 0 := fun v => by
            by_cases hv : v = u
            · subst hv; simp
            · have huv : u ≠ v := Ne.symm hv
              simp [hv, huv]
          simp_rw [hsum_v]
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ↓reduceIte]
          have hfib_q : ∀ w : Fin n,
              (∑ q : Fin (k + 1) → Fin n,
                diracDist w (q 0) * (∏ j : Fin k, C.mat (q j.castSucc) (q j.succ)) *
                  Gfn (Fin.cons u q)) =
              ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 1) → Fin n => q 0 = w),
                (∏ j : Fin k, C.mat (q j.castSucc) (q j.succ)) * Gfn (Fin.cons u q) := by
            intro w
            have hdir_ite : ∀ q : Fin (k + 1) → Fin n,
                (diracDist w (q 0) * ∏ j : Fin k, C.mat (q j.castSucc) (q j.succ)) *
                  Gfn (Fin.cons u q) =
                if q 0 = w then
                  (∏ j : Fin k, C.mat (q j.castSucc) (q j.succ)) * Gfn (Fin.cons u q)
                else 0 := fun q => by
              by_cases hq : q 0 = w
              · simp [diracDist, hq]
              · simp [diracDist, hq]
            simp_rw [hdir_ite, Finset.sum_filter]
          rw [← Finset.sum_fiberwise Finset.univ (fun q : Fin (k + 1) → Fin n => q 0)]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          have hsub :
              (∑ q ∈ Finset.univ.filter (fun q : Fin (k + 1) → Fin n => q 0 = w),
                C.mat u (q 0) * (∏ j : Fin k, C.mat (q j.castSucc) (q j.succ)) *
                  Gfn (Fin.cons u q)) =
              C.mat u w *
                ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 1) → Fin n => q 0 = w),
                  (∏ j : Fin k, C.mat (q j.castSucc) (q j.succ)) * Gfn (Fin.cons u q) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q hq => ?_
            rw [(Finset.mem_filter.mp hq).2]; ring
          rw [hsub, ← hfib_q w, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [walkWeight, mul_assoc]
        rw [hstep]
        have hih : ∀ w : Fin n,
            walkExpect C (diracDist w) (k + 1) (fun q => Gfn (Fin.cons u q)) =
              avg (fun es : Fin k → L => Gfn (Fin.cons u (walkPath G k w es))) :=
          fun w => ih w (fun q => Gfn (Fin.cons u q))
        simp_rw [hih]
        have havg_step :
            (∑ w : Fin n, C.mat u w *
              avg (fun es : Fin k → L => Gfn (Fin.cons u (walkPath G k w es)))) =
            avg (fun e : L => avg (fun es : Fin k → L =>
              Gfn (Fin.cons u (walkPath G k (G.nbr u e) es)))) := by
          unfold avg
          dsimp only [C, expanderChain]
          have hdiv :
              (∑ w : Fin n,
                ((Finset.univ.filter fun e : L => G.nbr u e = w).card : ℝ) / (Fintype.card L : ℝ) *
                  ((∑ es : Fin k → L, Gfn (Fin.cons u (walkPath G k w es))) /
                    (Fintype.card (Fin k → L) : ℝ))) =
              (∑ w : Fin n, ((Finset.univ.filter fun e : L => G.nbr u e = w).card : ℝ) *
                ((∑ es : Fin k → L, Gfn (Fin.cons u (walkPath G k w es))) /
                  (Fintype.card (Fin k → L) : ℝ))) / (Fintype.card L : ℝ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun w _ => by ring
          rw [hdiv]
          congr 1
          rw [← Finset.sum_fiberwise Finset.univ (fun e : L => G.nbr u e)]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun e he => ?_
          have hnbr : G.nbr u e = w := (Finset.mem_filter.mp he).2
          rw [hnbr]
        rw [havg_step, ← avg_prod (fun p : L × (Fin k → L) =>
          Gfn (Fin.cons u (walkPath G k (G.nbr u p.1) p.2)))]
        have hpe : (fun p : L × (Fin k → L) =>
            Gfn (Fin.cons u (walkPath G k (G.nbr u p.1) p.2))) =
            fun p : L × (Fin k → L) =>
              Gfn (walkPath G (k + 1) u ((Fin.consEquiv fun _ => L) p)) := by
          ext p
          simp [walkPath, Fin.consEquiv]
        rw [hpe]
        exact avg_equiv (Fin.consEquiv fun _ => L) (fun es => Gfn (walkPath G (k + 1) u es))
  have hstat_exp : walkExpect C C.stat (m + 1) F =
      avg (fun u : Fin n => walkExpect C (diracDist u) (m + 1) F) := by
    have hsplit : ∀ p : Fin (m + 1) → Fin n,
        walkWeight C C.stat (m + 1) p =
          ∑ u : Fin n, (1 / (n : ℝ)) * walkWeight C (diracDist u) (m + 1) p := fun p => by
      simp only [walkWeight, C, expanderChain]
      have hp0 : (1 / (n : ℝ)) = ∑ u : Fin n, (1 / (n : ℝ)) * diracDist u (p 0) := by
        simp [diracDist]
      conv_lhs => rw [hp0, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    have hr : avg (fun u : Fin n => walkExpect C (diracDist u) (m + 1) F) =
        ∑ u : Fin n, ∑ p : Fin (m + 1) → Fin n,
          (1 / (n : ℝ)) * walkWeight C (diracDist u) (m + 1) p * F p := by
      unfold avg walkExpect
      rw [Fintype.card_fin, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [one_div]; ring
    rw [hr]
    unfold walkExpect
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsplit p, Finset.sum_mul]
  rw [hstat_exp]
  simp_rw [hpoint m _ F]
  exact (avg_prod (fun p : Fin n × (Fin m → L) => F (walkPath G m p.1 p.2))).symm

/-- **Offset-Free `CLLM '12` ↔ `AKS '87` Expander Chernoff Strengthening
(`cllm12_expander_two_sided_offset_free`):**
Every `lam`-spectral expander `G : LabelledGraph (Fin n) L` (`0 < n`, `lam < 1`, `[Nonempty L]`)
satisfies:
1. Both multiplicative one-sided `CLLM '12` tails on `thresholdProb`; AND
2. The **offset-free** two-sided `deviationProb` bound
   `deviationProb G m B ε ≤ 4 * Real.exp (-((1 - lam) * ε ^ 2 * (m + 1) / 36))`
   for ALL `0 ≤ ε ≤ 1` (eliminating the `+ lam` offset of `aks87_expander_two_sided_chernoff`). -/
theorem cllm12_expander_two_sided_offset_free {n : ℕ} {L : Type*} [Fintype L] [Nonempty L]
    (G : LabelledGraph (Fin n) L) (hn : 0 < n) {lam : ℝ} (hG : IsSpectral G lam)
    (hlam : lam < 1) (m : ℕ) (B : Finset (Fin n)) :
    (∀ {δ : ℝ}, 0 ≤ δ →
      thresholdProb G m (fun _ => B) ((1 + δ) * (density B * (m + 1))) ≤
        2 * Real.exp (-(min δ 1 * δ * (1 - lam) * (density B * (m + 1)) / 36))) ∧
    (∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
      deviationProb G m B ε ≤ 4 * Real.exp (-((1 - lam) * ε ^ 2 * (m + 1) / 36))) := by
  let C := expanderChain G hn hG
  have hspec_le : spectralExp C ≤ lam := expanderChain_spectralExp_le G hn hG
  have hspec_lt : spectralExp C < 1 := lt_of_le_of_lt hspec_le hlam
  have hstat_norm : piNorm C.stat C.stat = 1 := C.piNorm_stat.2
  have hμ_eq : ∑ j : Fin n, C.stat j * ind B j = density B := by
    have hst : ∀ j : Fin n, C.stat j = (n : ℝ)⁻¹ := fun _ => by
      dsimp only [C, expanderChain]; simp
    simp_rw [hst, ← Finset.mul_sum]
    unfold density avg
    rw [Fintype.card_fin, div_eq_inv_mul]
  have h1mlam_le : 1 - lam ≤ 1 - spectralExp C := by linarith
  have hup_fn : ∀ {δ : ℝ}, 0 ≤ δ →
      thresholdProb G m (fun _ => B) ((1 + δ) * (density B * (m + 1))) ≤
        2 * Real.exp (-(min δ 1 * δ * (1 - lam) * (density B * (m + 1)) / 36)) := by
    intro δ hδ
    have hprob_eq : thresholdProb G m (fun _ => B) ((1 + δ) * (density B * (m + 1))) =
        walkProb C C.stat (m + 1)
          (fun p => (1 + δ) * (density B * (m + 1)) ≤ ∑ i : Fin (m + 1), ind B (p i)) := by
      unfold thresholdProb hitSum walkProb
      dsimp only
      rw [← expanderChain_walkExpect_eq_avg G hn hG m
        (fun p : Fin (m + 1) → Fin n =>
          if (1 + δ) * (density B * ((m : ℝ) + 1)) ≤ ∑ i : Fin (m + 1), ind B (p i) then 1 else 0)]
    rw [hprob_eq]
    have h32 := claim_3_2_chernoff C hspec_lt C.stat_isProbDist (by omega : 1 ≤ m + 1)
      (ind B) (fun j => ⟨ind_nonneg B j, ind_le_one B j⟩) hδ
    dsimp only at h32
    simp only [Nat.cast_add, Nat.cast_one] at h32
    rw [hstat_norm, hμ_eq, mul_one] at h32
    have hm_pos : 0 ≤ density B * ((m : ℝ) + 1) :=
      mul_nonneg (density_nonneg B) (by positivity)
    have hmin_pos : 0 ≤ min δ 1 * δ := mul_nonneg (le_min hδ zero_le_one) hδ
    have hexp : Real.exp (-(min δ 1 * δ * (1 - spectralExp C) * (density B * (m + 1)) / 36)) ≤
        Real.exp (-(min δ 1 * δ * (1 - lam) * (density B * (m + 1)) / 36)) := by
      refine Real.exp_le_exp.mpr ?_
      have hnum : min δ 1 * δ * (1 - lam) * (density B * (m + 1)) ≤
          min δ 1 * δ * (1 - spectralExp C) * (density B * (m + 1)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1mlam_le hmin_pos) hm_pos
      linarith
    exact h32.trans (mul_le_mul_of_nonneg_left hexp zero_le_two)
  refine ⟨fun hδ => hup_fn hδ, fun {ε} hε0 hε1 => ?_⟩
  have hdev_eq : deviationProb G m B ε =
      walkProb C C.stat (m + 1) (fun p => ε * (m + 1) ≤ |∑ i : Fin (m + 1), ind B (p i) - density B * (m + 1)|) := by
    unfold deviationProb hitSum walkProb
    dsimp only
    rw [← expanderChain_walkExpect_eq_avg G hn hG m
      (fun p : Fin (m + 1) → Fin n =>
        if ε * ((m : ℝ) + 1) ≤ |∑ i : Fin (m + 1), ind B (p i) - density B * ((m : ℝ) + 1)|
        then 1 else 0)]
  rw [hdev_eq]
  have hf : ∀ j : Fin n, 0 ≤ ind B j ∧ ind B j ≤ 1 := fun j => ⟨ind_nonneg B j, ind_le_one B j⟩
  have hμ_bnd : 0 ≤ density B ∧ density B ≤ 1 := by
    have := mean_nonneg_le_one C hf; rwa [hμ_eq] at this
  have hup_add :
      walkProb C C.stat (m + 1)
        (fun p => (density B + ε) * (m + 1) ≤ ∑ i : Fin (m + 1), ind B (p i)) ≤
        2 * Real.exp (-((1 - lam) * ε ^ 2 * (m + 1) / 36)) := by
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · exact (walkProb_le_one C C.stat_isProbDist (m + 1) _).trans (by norm_num)
    · rcases eq_or_lt_of_le hμ_bnd.1 with hμ0 | hμ_pos
      · have hw0 : walkProb C C.stat (m + 1)
            (fun p => (density B + ε) * (m + 1) ≤ ∑ i : Fin (m + 1), ind B (p i)) = 0 := by
          have hind0 : ∀ j : Fin n, ind B j = 0 := fun j => by
            have hle := Finset.single_le_sum (f := fun i => C.stat i * ind B i)
              (fun i _ => mul_nonneg (C.stat_nonneg i) (ind_nonneg B i)) (Finset.mem_univ j)
            have hzero : C.stat j * ind B j = 0 :=
              le_antisymm (by linarith [hμ_eq]) (mul_nonneg (C.stat_nonneg j) (ind_nonneg B j))
            exact (mul_eq_zero.mp hzero).resolve_left (C.stat_pos j).ne'
          unfold walkProb walkExpect
          refine Finset.sum_eq_zero fun p _ => ?_
          have hS : ∑ i : Fin (m + 1), ind B (p i) = 0 := Finset.sum_eq_zero fun i _ => hind0 _
          have hgt : 0 < (density B + ε) * ((m : ℝ) + 1) := mul_pos (by linarith) (by positivity)
          have hfalse : ¬((density B + ε) * (m + 1) ≤ ∑ i : Fin (m + 1), ind B (p i)) := by linarith
          simp [hfalse]
        rw [hw0]; positivity
      · set δ : ℝ := ε / density B
        have hδ0 : 0 ≤ δ := div_nonneg hε_pos.le hμ_pos.le
        have hmult : (1 + δ) * (density B * ((m : ℝ) + 1)) = (density B + ε) * ((m : ℝ) + 1) := by
          calc (1 + ε / density B) * (density B * ((m : ℝ) + 1))
              = (density B + ε / density B * density B) * ((m : ℝ) + 1) := by ring
            _ = (density B + ε) * ((m : ℝ) + 1) := by rw [div_mul_cancel₀ ε hμ_pos.ne']
        have h32 := claim_3_2_chernoff C hspec_lt C.stat_isProbDist (by omega : 1 ≤ m + 1)
          (ind B) hf hδ0
        dsimp only at h32
        simp only [Nat.cast_add, Nat.cast_one] at h32
        rw [hstat_norm, hμ_eq, mul_one] at h32
        change walkProb C C.stat (m + 1)
          (fun p => (1 + δ) * (density B * ((m : ℝ) + 1)) ≤ ∑ i : Fin (m + 1), ind B (p i)) ≤ _ at h32
        simp only [hmult] at h32
        have hm_pos : 0 ≤ (m : ℝ) + 1 := by positivity
        have hmin_lb : ε ^ 2 * ((m : ℝ) + 1) ≤ min δ 1 * δ * (density B * ((m : ℝ) + 1)) := by
          have hε2 : ε ^ 2 ≤ min δ 1 * δ * density B := by
            rcases le_total δ 1 with hle | hgt
            · have h1 : min δ 1 * δ * density B = ε ^ 2 / density B := by
                rw [min_eq_left hle]; dsimp only [δ]; field_simp [hμ_pos.ne']
              rw [h1, le_div_iff₀ hμ_pos]
              exact mul_le_of_le_one_right (sq_nonneg ε) hμ_bnd.2
            · rw [min_eq_right hgt, one_mul]
              have h1 : δ * density B = ε := div_mul_cancel₀ ε hμ_pos.ne'
              rw [h1]; nlinarith
          exact (mul_le_mul_of_nonneg_right hε2 hm_pos).trans_eq (by ring)
        have hexp :
            Real.exp (-(min δ 1 * δ * (1 - spectralExp C) * (density B * (m + 1)) / 36)) ≤
              Real.exp (-((1 - lam) * ε ^ 2 * (m + 1) / 36)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (1 - lam) * (ε ^ 2 * (m + 1)) ≤
              (1 - spectralExp C) * (min δ 1 * δ * (density B * (m + 1))) :=
            mul_le_mul h1mlam_le hmin_lb (by positivity) (by linarith)
          linarith
        exact h32.trans (mul_le_mul_of_nonneg_left hexp zero_le_two)
  have hlow_add :
      walkProb C C.stat (m + 1)
        (fun p => ∑ i : Fin (m + 1), ind B (p i) ≤ (density B - ε) * (m + 1)) ≤
        2 * Real.exp (-((1 - lam) * ε ^ 2 * (m + 1) / 36)) := by
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · exact (walkProb_le_one C C.stat_isProbDist (m + 1) _).trans (by norm_num)
    · by_cases hlt : density B < ε
      · have hw0 : walkProb C C.stat (m + 1)
            (fun p => ∑ i : Fin (m + 1), ind B (p i) ≤ (density B - ε) * (m + 1)) = 0 := by
          unfold walkProb walkExpect
          refine Finset.sum_eq_zero fun p _ => ?_
          have hS0 : 0 ≤ ∑ i : Fin (m + 1), ind B (p i) :=
            Finset.sum_nonneg fun i _ => ind_nonneg _ _
          have hneg : (density B - ε) * ((m : ℝ) + 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
          have hfalse : ¬(∑ i : Fin (m + 1), ind B (p i) ≤ (density B - ε) * (m + 1)) := by linarith
          simp [hfalse]
        rw [hw0]; positivity
      · have hε_le_μ : ε ≤ density B := le_of_not_gt hlt
        have hμ_pos : 0 < density B := lt_of_lt_of_le hε_pos hε_le_μ
        set δ : ℝ := ε / density B
        have hδ0 : 0 ≤ δ := div_nonneg hε_pos.le hμ_pos.le
        have hδ1 : δ ≤ 1 := (div_le_one hμ_pos).mpr hε_le_μ
        have hmult : (1 - δ) * (density B * ((m : ℝ) + 1)) = (density B - ε) * ((m : ℝ) + 1) := by
          calc (1 - ε / density B) * (density B * ((m : ℝ) + 1))
              = (density B - ε / density B * density B) * ((m : ℝ) + 1) := by ring
            _ = (density B - ε) * ((m : ℝ) + 1) := by rw [div_mul_cancel₀ ε hμ_pos.ne']
        have hB1 := claim_B_1_chernoff C hspec_lt C.stat_isProbDist (by omega : 1 ≤ m + 1)
          (ind B) hf hδ0 hδ1
        dsimp only at hB1
        simp only [Nat.cast_add, Nat.cast_one] at hB1
        rw [hstat_norm, hμ_eq, mul_one] at hB1
        change walkProb C C.stat (m + 1)
          (fun p => ∑ i : Fin (m + 1), ind B (p i) ≤ (1 - δ) * (density B * ((m : ℝ) + 1))) ≤ _ at hB1
        simp only [hmult] at hB1
        have hm_pos : 0 ≤ (m : ℝ) + 1 := by positivity
        have hsq_lb : ε ^ 2 * ((m : ℝ) + 1) ≤ δ ^ 2 * (density B * ((m : ℝ) + 1)) := by
          have h1 : δ ^ 2 * density B = ε ^ 2 / density B := by
            dsimp only [δ]; field_simp [hμ_pos.ne']
          have h2 : ε ^ 2 ≤ δ ^ 2 * density B := by
            rw [h1, le_div_iff₀ hμ_pos]
            exact mul_le_of_le_one_right (sq_nonneg ε) hμ_bnd.2
          exact (mul_le_mul_of_nonneg_right h2 hm_pos).trans_eq (by ring)
        have hexp :
            Real.exp (-(δ ^ 2 * (1 - spectralExp C) * (density B * (m + 1)) / 36)) ≤
              Real.exp (-((1 - lam) * ε ^ 2 * (m + 1) / 36)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (1 - lam) * (ε ^ 2 * (m + 1)) ≤
              (1 - spectralExp C) * (δ ^ 2 * (density B * (m + 1))) :=
            mul_le_mul h1mlam_le hsq_lb (by positivity) (by linarith)
          linarith
        exact hB1.trans (mul_le_mul_of_nonneg_left hexp zero_le_two)
  have hpt :
      walkProb C C.stat (m + 1)
          (fun p => ε * (m + 1) ≤ |∑ i : Fin (m + 1), ind B (p i) - density B * (m + 1)|) ≤
        walkProb C C.stat (m + 1)
          (fun p => (density B + ε) * (m + 1) ≤ ∑ i : Fin (m + 1), ind B (p i)) +
          walkProb C C.stat (m + 1)
            (fun p => ∑ i : Fin (m + 1), ind B (p i) ≤ (density B - ε) * (m + 1)) := by
    have hsum_eq :
        walkProb C C.stat (m + 1)
            (fun p => (density B + ε) * (m + 1) ≤ ∑ i : Fin (m + 1), ind B (p i)) +
          walkProb C C.stat (m + 1)
            (fun p => ∑ i : Fin (m + 1), ind B (p i) ≤ (density B - ε) * (m + 1)) =
        walkExpect C C.stat (m + 1) (fun p =>
          (if (density B + ε) * (m + 1) ≤ ∑ i : Fin (m + 1), ind B (p i) then (1 : ℝ) else 0) +
          (if ∑ i : Fin (m + 1), ind B (p i) ≤ (density B - ε) * (m + 1) then 1 else 0)) := by
      unfold walkProb walkExpect
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsum_eq]
    refine walkExpect_mono C C.stat_nonneg fun p => ?_
    set S := ∑ i : Fin (m + 1), ind B (p i)
    change (if ε * ((m : ℝ) + 1) ≤ |S - density B * ((m : ℝ) + 1)| then (1 : ℝ) else 0) ≤
      (if (density B + ε) * ((m : ℝ) + 1) ≤ S then 1 else 0) +
      (if S ≤ (density B - ε) * ((m : ℝ) + 1) then 1 else 0)
    by_cases h1 : ε * (m + 1) ≤ |S - density B * (m + 1)|
    · simp only [h1, ↓reduceIte]
      rcases le_abs'.mp h1 with hlt | hge
      · have h3 : S ≤ (density B - ε) * (m + 1) := by linarith
        simp only [h3, ↓reduceIte]
        split_ifs <;> norm_num
      · have h2 : (density B + ε) * (m + 1) ≤ S := by linarith
        simp only [h2, ↓reduceIte]
        split_ifs <;> norm_num
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
  linarith [hpt, hup_add, hlow_add]

end Bridges

end PNP.CLLM12MixingTimeChernoffTheorem
