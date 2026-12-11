/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import PNP.DPR24NearestNeighborCore
import PNP.DPR24KNearestNeighborsAndOrderStats
import PNP.DPR24KNNAndCircuitBridges
import PNP.RS10ForsterSignRankCore
import PNP.RS10AC0SignRankLowerBoundTheorem
import PNP.BeigelPerceptronOrderDegreeCore
import PNP.SherstovApproxDegreeDualCore
import PNP.SherstovPatternMatrixSpectrumCore
import PNP.SherstovDiscrepancyAndCommLB
import PNP.GoosPitassiCBSLiftingEngine
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.BeigelTaruiACCToSymPlusTheorem
import PNP.WilliamsACC0Bridge
import PNP.Williams14ACC0ThrToSymSymCore

/-!
# Exponential Nearest-Neighbor Lower Bounds, `HNN ⊈ MAJ ◦ MAJ`, and `ACC^0` Bridges (DPR24)

This module formalizes Sections 4–5 and the lower-bound / circuit-simulation results of DiCicco,
Podolskii, and Reichman, *"Nearest Neighbor Complexity and Boolean Circuits"* (ECCC `TR24-025`,
2024; `arXiv:2402.06740`, `doi:10.48550/arXiv.2402.06740`):

1. **Sign-Rank Upper Bound for `MPPTF(∞)` & Exponential `NN` / `kNN` Lower Bounds (`Corollaries 2, 4`):**
   - Proves self-contained `mpptf_bipartite_signRank_le`: any `m`-term `MPPTF` computing a bipartite
     Boolean function `F x y` via an affine-separable coordinate map induces `signRank (sgnMatrix F) ≤ m`
     using even/odd margin doubling (`2 L_i`, `2 R_j + 1`) and base `m + 2`.
   - Specializes this to `Fin (2 * n)` (`cor2_nn_ip_exp_lb`, `2 ^ (n / 2) ≤ r.size` for `NN`
     and its closure; `cor4_knn_ip_exp_lb`, `2 ^ (n / 2) ≤ Nat.choose r.size k ≤ r.size ^ k` for
     `kNN` and its closure) via `RS10ForsterSignRankCore.hadamard_ip_signRank_lb`, and combines with
     `ip_in_kNN` to witness explicit exponential separation `knn_separates_from_nn` (`NN ⊊ kNN`).
2. **Exponential Separation `HNN ⊈ MAJ ◦ MAJ` (`Theorem 2` via `OMB_{4mt} ◦ AND_2`):**
   - Defines `ombAnd2` matching `BeigelPerceptronOrderDegreeCore.ombBool` and embeds it into an
     explicit `(N + 1)`-term `MPPTF` (`ombAnd2_in_mpptf`) and `(N + 1)`-anchor `HNNRep`
     (`ombAnd2_in_hnn`).
   - Derives `ombBool_high_error_approxDeg_gt` directly from
     `BeigelPerceptronOrderDegreeCore.beigel_omb_weight_degree_lb`, constructs a public-coin
     `(2s + 1)`-seed randomized protocol `depth2MajLtf_randProtocol` for any `s`-gate weight-`W`
     `Depth2MAJLTFCircuit` with error `s / (2s + 1)`, and applies
     `SherstovDiscrepancyAndCommLB.sherstov_patternMatrix_randComm_lb` (`t = 16`) to prove
     `thm2_hnn_not_in_maj_ltf` (`2 ^ k ≤ 4 * (2 * s + 1) * (2 * W + 1)` whenever `32 * k ^ 3 ≤ m`),
     plus unit-weight `thm2_hnn_not_in_maj_maj` and connection to
     `RS10AC0SignRankLowerBoundTheorem.rs10_depth2_maj_ltf_exp_lb`.
3. **Constructive `ACC^0 ⊆ kNN_qpoly` and `ACC^0 ◦ THR ⊆ SYM ◦ MAJ ⊆ kSTAT_qpoly` Bridges:**
   - Compiles any `ACC0Circuit m` via `BeigelTarui.beigelTarui_acc0_subset_symPlus` and `Theorem 7`
     into a quasipolynomial-size `KNNRatRep (max n 1)` (`acc0_to_knn_qpoly`).
   - Compiles any `SymSymCircuit n` into `SymMajCircuit n` (`symSym_to_symMaj`) using the exact
     indicator identity `[t ≤ s] + [s ≤ t] = 1 + [s = t]`, and chains
     `Williams14ACC0ThrToSymSymCore.williams14_acc0_thr_to_sym_sym`, `thm6_sym_maj_kstat`, and
     `Theorem 4` into `acc0Thr_to_kstat_and_knn_qpoly`.
-/

set_option autoImplicit false

namespace PNP.DPR24LowerBoundsAndSeparations

open scoped BigOperators Matrix
open PNP.DPR24NearestNeighborCore
open PNP.DPR24KNearestNeighborsAndOrderStats
open PNP.DPR24KNNAndCircuitBridges
open PNP.RS10ForsterSignRankCore (IsSignMatrix sgnMatrix isSignMatrix_sgnMatrix signRank signRank_le_iff
  hadamardMatrix hadamard_ip_signRank_lb)
open PNP.RS10AC0SignRankLowerBoundTheorem (RS10Row RS10Col rs10InputBits rs10AC0Fn rs10AC0Matrix
  rs10AC0Circuit rs10AC0Circuit_depth3_linear_size rs10_depth2_maj_ltf_exp_lb rs10BlockBits)
open PNP.RS10SmoothDualMPPolyCore (pmEncodeWord)
open PNP.BeigelPerceptronOrderDegreeCore (ombBool ombBool_eq_of_max ombBool_all_false
  beigel_omb_weight_degree_lb)
open PNP.SherstovApproxDegreeDualCore (sgn sgnFn polySubmodule HasApproxDegLe)
open PNP.SherstovPatternMatrixSpectrumCore (PMRow PMCol pmExtract)
open PNP.SherstovDiscrepancyAndCommLB (HasSignRankLe sherstov_patternMatrix_randComm_lb)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.GoosPitassiCBSLiftingEngine (RandProtocol)
open PNP.ConstructiveKarpLipton (wordAssignment)
open PNP.ThresholdAndNaturalProofsFrontier (LTFGate Depth2MAJLTFCircuit intSum natSum)
open PNP.WilliamsPolynomialMethod (monomialMask popcount wordToMask maskToWord)
open PNP.WilliamsACC0Bridge (Word ACC0Circuit SymPlusCircuit SymTerm evalTermSumMask
  evalTermSumMask_nil evalTermSumMask_cons natSumList natSumList_nil natSumList_cons)
open PNP.BeigelTarui (beigelTarui_acc0_subset_symPlus wordToFinVec listOfFn_wordToFinVec
  maskToFinset finsetToMask monomialMask_finsetToMask finsetToMask_maskToFinset)
open PNP.MW18NQPNotInACC0AndCircuitSATCore (ACC0ThrCircuit)
open PNP.Williams14ACC0ThrToSymSymCore (SymSubGate SymSymCircuit williams14_acc0_thr_to_sym_sym)

/-! ## Section 1: Self-Contained `mpPTF(∞) → signRank ≤ m` & `Corollaries 2, 4` (`IP_n`) -/

/-- Concatenates two `n`-bit Boolean vectors `(x, y)` into `Fin (2 * n) → Bool`. -/
def concatSplit {n : ℕ} (x y : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun k => if h : k.val < n then x ⟨k.val, h⟩ else y ⟨k.val - n, by omega⟩

@[simp] private lemma concatSplit_left {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    concatSplit x y ⟨i.val, by omega⟩ = x i := by
  simp [concatSplit, i.isLt]

@[simp] private lemma concatSplit_right {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    concatSplit x y ⟨i.val + n, by omega⟩ = y i := by
  have hn : ¬ (i.val + n < n) := by omega
  simp [concatSplit, hn]

private def splitVecEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨j.val + n, by omega⟩
  invFun k := if h : k.val < n then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - n, by omega⟩
  left_inv
    | Sum.inl i => by dsimp only; simp [i.isLt]
    | Sum.inr j => by
      dsimp only
      have hn : ¬ (j.val + n < n) := by omega
      simp [hn]
  right_inv k := by
    by_cases h : k.val < n <;> simp only [h, ↓reduceDIte, Fin.ext_iff]
    exact Nat.sub_add_cancel (Nat.le_of_not_lt h)

/-- Any `IntAffineForm (2 * n)` splits linearly across `concatSplit x y` as `a x + b y`. -/
lemma intAffineForm_eval_concatSplit {n : ℕ} (L : IntAffineForm (2 * n)) (x y : Fin n → Bool) :
    L.eval (concatSplit x y) =
      ((∑ i : Fin n, L.weights ⟨i.val, by omega⟩ * boolToInt (x i)) + L.const) +
      (∑ j : Fin n, L.weights ⟨j.val + n, by omega⟩ * boolToInt (y j)) := by
  unfold IntAffineForm.eval
  rw [← Fintype.sum_equiv (splitVecEquiv n)
    (fun u => L.weights (splitVecEquiv n u) * boolToInt (concatSplit x y (splitVecEquiv n u)))
    (fun k => L.weights k * boolToInt (concatSplit x y k)) (fun _ => rfl),
    Fintype.sum_sum_type]
  simp only [splitVecEquiv, Equiv.coe_fn_mk, concatSplit_left, concatSplit_right]
  ring

/-- Self-contained `MPPTF(∞) → signRank ≤ m`: if `M : MPPTF d` computes `F x y` via any
bipartite map `embed x y` on which every `IntAffineForm d` is additively separable (`a x + b y`),
then `signRank (sgnMatrix F) ≤ M.termCount`. -/
theorem mpptf_bipartite_signRank_le {X Y : Type} [Fintype X] {d : ℕ}
    (M : MPPTF d) (F : X → Y → Bool) (embed : X → Y → Fin d → Bool)
    (hsep : ∀ L : IntAffineForm d, ∃ (a : X → ℤ) (b : Y → ℤ),
      ∀ x y, L.eval (embed x y) = a x + b y)
    (hM : ∀ x y, if F x y then ∃ L ∈ M.left, ∀ R ∈ M.right, L.eval (embed x y) ≤ R.eval (embed x y)
      else ∃ R ∈ M.right, ∀ L ∈ M.left, R.eval (embed x y) < L.eval (embed x y)) :
    signRank (sgnMatrix F) ≤ M.termCount := by
  classical
  rw [signRank_le_iff (isSignMatrix_sgnMatrix F)]
  let B : ℝ := (M.termCount : ℝ) + 2
  have hB_gt1 : 1 < B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) M.termCount]
  have hB_pos : 0 < B := by linarith
  have hB_ne : B ≠ 0 := ne_of_gt hB_pos
  let aPart : IntAffineForm d → X → ℤ := fun L => Classical.choose (hsep L)
  let bPart : IntAffineForm d → Y → ℤ := fun L => Classical.choose (Classical.choose_spec (hsep L))
  have hsplit : ∀ L x y, L.eval (embed x y) = aPart L x + bPart L y := fun L =>
    Classical.choose_spec (Classical.choose_spec (hsep L))
  let e : Fin M.left.length ⊕ Fin M.right.length ≃ Fin M.termCount := finSumFinEquiv
  let u0 : X → Fin M.left.length ⊕ Fin M.right.length → ℝ := fun x =>
    Sum.elim (fun i => B ^ (-(2 * aPart M.left[i] x)))
      (fun j => B ^ (-(2 * aPart M.right[j] x + 1)))
  let v0 : Y → Fin M.left.length ⊕ Fin M.right.length → ℝ := fun y =>
    Sum.elim (fun i => -(B ^ (-(2 * bPart M.left[i] y))))
      (fun j => B ^ (-(2 * bPart M.right[j] y)))
  refine ⟨fun x k => u0 x (e.symm k), fun y k => v0 y (e.symm k), fun x y => ?_⟩
  have hdot : dotProduct (fun k => u0 x (e.symm k)) (fun k => v0 y (e.symm k)) =
      (∑ j : Fin M.right.length, B ^ (-(2 * (M.right[j]).eval (embed x y) + 1))) -
      (∑ i : Fin M.left.length, B ^ (-(2 * (M.left[i]).eval (embed x y)))) := by
    dsimp only [dotProduct]
    rw [Fintype.sum_equiv e.symm _ (fun s => u0 x s * v0 y s) (fun _ => rfl),
      Fintype.sum_sum_type]
    have hL : ∀ i : Fin M.left.length, u0 x (Sum.inl i) * v0 y (Sum.inl i) =
        -(B ^ (-(2 * (M.left[i]).eval (embed x y)))) := fun i => by
      dsimp only [u0, v0, Sum.elim_inl]
      rw [mul_neg, ← zpow_add₀ hB_ne, hsplit M.left[i] x y]
      congr 2; ring
    have hR : ∀ j : Fin M.right.length, u0 x (Sum.inr j) * v0 y (Sum.inr j) =
        B ^ (-(2 * (M.right[j]).eval (embed x y) + 1)) := fun j => by
      dsimp only [u0, v0, Sum.elim_inr]
      rw [← zpow_add₀ hB_ne, hsplit M.right[j] x y]
      congr 2; ring
    simp only [hL, hR, Finset.sum_neg_distrib]; ring
  have hmx := hM x y
  cases hF : F x y <;> simp only [hF, Bool.false_eq_true, ↓reduceIte] at hmx
  · rcases hmx with ⟨R₀, hR₀, hlt⟩
    obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := List.mem_iff_getElem.mp hR₀
    let j₀' : Fin M.right.length := ⟨j₀, hj₀_lt⟩
    let M₀ : ℝ := B ^ (-(2 * (M.right[j₀']).eval (embed x y) + 1))
    have hM₀_pos : 0 < M₀ := zpow_pos hB_pos _
    have hsumR : M₀ ≤ ∑ j : Fin M.right.length, B ^ (-(2 * (M.right[j]).eval (embed x y) + 1)) := by
      dsimp only [M₀]
      exact Finset.single_le_sum
        (f := fun j : Fin M.right.length => B ^ (-(2 * (M.right[j]).eval (embed x y) + 1)))
        (fun j _ => (zpow_pos hB_pos _).le) (Finset.mem_univ j₀')
    have hL_each : ∀ i : Fin M.left.length,
        B ^ (-(2 * (M.left[i]).eval (embed x y))) ≤ B⁻¹ * M₀ := fun i => by
      have hi_lt : (M.right[j₀']).eval (embed x y) < (M.left[i]).eval (embed x y) := by
        simpa [j₀', hj₀_eq] using hlt M.left[i] (List.getElem_mem i.isLt)
      have hexp : -(2 * (M.left[i]).eval (embed x y)) ≤
          -(2 * (M.right[j₀']).eval (embed x y) + 1) - 1 := by omega
      calc B ^ (-(2 * (M.left[i]).eval (embed x y)))
          ≤ B ^ (-(2 * (M.right[j₀']).eval (embed x y) + 1) - 1) :=
            zpow_le_zpow_right₀ hB_gt1.le hexp
        _ = B⁻¹ * M₀ := by rw [sub_eq_add_neg, zpow_add₀ hB_ne, zpow_neg_one, mul_comm]
    have hsumL : (∑ i : Fin M.left.length, B ^ (-(2 * (M.left[i]).eval (embed x y)))) < M₀ := by
      calc (∑ i : Fin M.left.length, B ^ (-(2 * (M.left[i]).eval (embed x y))))
          ≤ ∑ _i : Fin M.left.length, (B⁻¹ * M₀) := Finset.sum_le_sum fun i _ => hL_each i
        _ = (M.left.length : ℝ) * B⁻¹ * M₀ := by simp [mul_assoc]
        _ < 1 * M₀ := by
          refine mul_lt_mul_of_pos_right ?_ hM₀_pos
          have hmL : (M.left.length : ℝ) < B := by
            have hle : M.left.length ≤ M.termCount := Nat.le_add_right _ _
            have hleR : (M.left.length : ℝ) ≤ M.termCount := by exact_mod_cast hle
            dsimp [B]; linarith
          calc (M.left.length : ℝ) * B⁻¹ < B * B⁻¹ := mul_lt_mul_of_pos_right hmL (inv_pos.mpr hB_pos)
            _ = 1 := mul_inv_cancel₀ hB_ne
        _ = M₀ := one_mul M₀
    have hsgn : sgnMatrix F x y = 1 := by simp [sgnMatrix, sgn, hF]
    rw [hsgn, one_mul, hdot]; linarith
  · rcases hmx with ⟨L₀, hL₀, hle⟩
    obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp hL₀
    let i₀' : Fin M.left.length := ⟨i₀, hi₀_lt⟩
    let M₀ : ℝ := B ^ (-(2 * (M.left[i₀']).eval (embed x y)))
    have hM₀_pos : 0 < M₀ := zpow_pos hB_pos _
    have hsumL : M₀ ≤ ∑ i : Fin M.left.length, B ^ (-(2 * (M.left[i]).eval (embed x y))) := by
      dsimp only [M₀]
      exact Finset.single_le_sum
        (f := fun i : Fin M.left.length => B ^ (-(2 * (M.left[i]).eval (embed x y))))
        (fun i _ => (zpow_pos hB_pos _).le) (Finset.mem_univ i₀')
    have hR_each : ∀ j : Fin M.right.length,
        B ^ (-(2 * (M.right[j]).eval (embed x y) + 1)) ≤ B⁻¹ * M₀ := fun j => by
      have hj_le : (M.left[i₀']).eval (embed x y) ≤ (M.right[j]).eval (embed x y) := by
        simpa [i₀', hi₀_eq] using hle M.right[j] (List.getElem_mem j.isLt)
      have hexp : -(2 * (M.right[j]).eval (embed x y) + 1) ≤
          -(2 * (M.left[i₀']).eval (embed x y)) - 1 := by omega
      calc B ^ (-(2 * (M.right[j]).eval (embed x y) + 1))
          ≤ B ^ (-(2 * (M.left[i₀']).eval (embed x y)) - 1) :=
            zpow_le_zpow_right₀ hB_gt1.le hexp
        _ = B⁻¹ * M₀ := by rw [sub_eq_add_neg, zpow_add₀ hB_ne, zpow_neg_one, mul_comm]
    have hsumR : (∑ j : Fin M.right.length, B ^ (-(2 * (M.right[j]).eval (embed x y) + 1))) < M₀ := by
      calc (∑ j : Fin M.right.length, B ^ (-(2 * (M.right[j]).eval (embed x y) + 1)))
          ≤ ∑ _j : Fin M.right.length, (B⁻¹ * M₀) := Finset.sum_le_sum fun j _ => hR_each j
        _ = (M.right.length : ℝ) * B⁻¹ * M₀ := by simp [mul_assoc]
        _ < 1 * M₀ := by
          refine mul_lt_mul_of_pos_right ?_ hM₀_pos
          have hmR : (M.right.length : ℝ) < B := by
            have hle : M.right.length ≤ M.termCount := Nat.le_add_left _ _
            have hleR : (M.right.length : ℝ) ≤ M.termCount := by exact_mod_cast hle
            dsimp [B]; linarith
          calc (M.right.length : ℝ) * B⁻¹ < B * B⁻¹ := mul_lt_mul_of_pos_right hmR (inv_pos.mpr hB_pos)
            _ = 1 := mul_inv_cancel₀ hB_ne
        _ = M₀ := one_mul M₀
    have hsgn : sgnMatrix F x y = -1 := by simp [sgnMatrix, sgn, hF]
    rw [hsgn, hdot]; linarith

/-- Any `m`-term `MPPTF (2 * n)` computing `f` witnesses `signRank (sgnMatrix (fun x y => f (concatSplit x y))) ≤ m`. -/
theorem mpptf_concatSplit_signRank_le {n : ℕ} (M : MPPTF (2 * n))
    (f : (Fin (2 * n) → Bool) → Bool) (hM : M.Computes f) :
    signRank (sgnMatrix (fun x y : Fin n → Bool => f (concatSplit x y))) ≤ M.termCount :=
  mpptf_bipartite_signRank_le M (fun x y => f (concatSplit x y)) concatSplit
    (fun L => ⟨_, _, intAffineForm_eval_concatSplit L⟩) (fun x y => hM (concatSplit x y))

/-- Bridges `DPR24KNNAndCircuitBridges.ipBool n (concatSplit x y)` to `RS10ForsterSignRankCore.ipBool n x y`. -/
theorem dpr24_ipBool_eq_rs10 (n : ℕ) (x y : Fin n → Bool) :
    DPR24KNNAndCircuitBridges.ipBool n (concatSplit x y) = RS10ForsterSignRankCore.ipBool n x y := by
  have hfold : ∀ (l : List (Fin n)) (init : Bool),
      l.foldl (fun acc i => xor acc (x i && y i)) init =
        decide (((if init then 1 else 0) + (l.map fun i => if x i && y i then 1 else 0).sum) % 2 = 1) := by
    intro l
    induction l with
    | nil => intro init; cases init <;> simp
    | cons a tl ih =>
      intro init
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      have hmod2 : ∀ a : ℕ, (1 + (1 + a)) % 2 = a % 2 := fun a => by omega
      cases init <;> cases x a <;> cases y a <;>
        simp [Bool.and_self, Bool.and_false, hmod2]
  dsimp only [DPR24KNNAndCircuitBridges.ipBool, RS10ForsterSignRankCore.ipBool]
  rw [hfold (List.finRange n) false, Fin.sum_univ_def]
  simp [concatSplit_left, concatSplit_right]

/-- Matrix identity `sgnMatrix (fun x y => DPR24.ipBool n (concatSplit x y)) = hadamardMatrix n`. -/
lemma sgnMatrix_dpr24_ipBool_eq_hadamard (n : ℕ) :
    sgnMatrix (fun x y : Fin n → Bool => DPR24KNNAndCircuitBridges.ipBool n (concatSplit x y)) =
      hadamardMatrix n := by
  funext x y; dsimp [sgnMatrix, hadamardMatrix]; rw [dpr24_ipBool_eq_rs10]

/-- `Corollary 2` (`NN(IP_n) ≥ 2^(n/2)`): every `NNRep n'` computing `g` with `IP_n` as a
subfunction has at least `2 ^ (n / 2)` anchors (`Real.sqrt (2^n) ≤ r.size`). -/
theorem cor2_nn_ip_exp_lb {n n' : ℕ} (r : NNRep n') (g : (Fin n' → Bool) → Bool)
    (hr : r.Computes g) (hsub : IsSubfunction (DPR24KNNAndCircuitBridges.ipBool n) g) :
    Real.sqrt ((2 ^ n : ℕ) : ℝ) ≤ (r.size : ℝ) ∧ 2 ^ (n / 2) ≤ r.size := by
  obtain ⟨v, hv⟩ := hsub
  obtain ⟨M₀, hm₀, hM₀⟩ := lemma4_nn_to_mpptf r g hr
  let M := M₀.subst v
  have hcomp : M.Computes (DPR24KNNAndCircuitBridges.ipBool n) := M₀.subst_computes hM₀ hv
  have hsr := mpptf_concatSplit_signRank_le M (DPR24KNNAndCircuitBridges.ipBool n) hcomp
  rw [sgnMatrix_dpr24_ipBool_eq_hadamard, MPPTF.subst_termCount, hm₀] at hsr
  obtain ⟨hreal, hnat⟩ := hadamard_ip_signRank_lb n
  exact ⟨hreal.trans (by exact_mod_cast hsr), hnat.trans hsr⟩

/-- `Corollary 4` (`kNN(IP_n)`): every `KNNRep n'` (`1 ≤ k`) computing `g` with `IP_n` as a
subfunction satisfies `2 ^ (n / 2) ≤ Nat.choose r.size k ≤ r.size ^ k`. -/
theorem cor4_knn_ip_exp_lb {n n' k : ℕ} (_hk : 1 ≤ k) (r : KNNRep n') (g : (Fin n' → Bool) → Bool)
    (hr : r.Computes k g) (hsub : IsSubfunction (DPR24KNNAndCircuitBridges.ipBool n) g) :
    2 ^ (n / 2) ≤ Nat.choose r.size k ∧ 2 ^ (n / 2) ≤ r.size ^ k := by
  obtain ⟨v, hv⟩ := hsub
  obtain ⟨M₀, hm₀, hM₀⟩ := thm3_kNN_to_mpptf r g hr
  let M := M₀.subst v
  have hcomp : M.Computes (DPR24KNNAndCircuitBridges.ipBool n) := M₀.subst_computes hM₀ hv
  have hsr := mpptf_concatSplit_signRank_le M (DPR24KNNAndCircuitBridges.ipBool n) hcomp
  rw [sgnMatrix_dpr24_ipBool_eq_hadamard, MPPTF.subst_termCount, hm₀] at hsr
  have h1 : 2 ^ (n / 2) ≤ Nat.choose r.size k := (hadamard_ip_signRank_lb n).2.trans hsr
  exact ⟨h1, h1.trans (Nat.choose_le_pow r.size k)⟩

/-- Explicit `NN ⊊ kNN` exponential separation via `IP_n`: `IP_n` admits a `(6n + 4)`-anchor
`KNNRatRep (2 * n)` (`k = 2n + 1`), whereas any `NNRep n'` subfunction requires `≥ 2 ^ (n / 2)`
anchors. -/
theorem knn_separates_from_nn {n : ℕ} (hn : 1 ≤ n) :
    (∃ r : KNNRatRep (2 * n), r.size = 6 * n + 4 ∧
        r.Computes (2 * n + 1) (DPR24KNNAndCircuitBridges.ipBool n)) ∧
    (∀ {n' : ℕ} (r : NNRep n') (g : (Fin n' → Bool) → Bool),
        r.Computes g → IsSubfunction (DPR24KNNAndCircuitBridges.ipBool n) g →
        2 ^ (n / 2) ≤ r.size) :=
  ⟨ip_in_kNN hn, fun r g hr hsub => (cor2_nn_ip_exp_lb r g hr hsub).2⟩

/-! ## Section 2: `HNN ⊈ MAJ ◦ MAJ` (`Theorem 2` via `OMB_{4mt} ◦ AND_2` + `Beigel` + `Sherstov`) -/

/-- `OMB_N ◦ AND_2` on `(u, v) ∈ {0,1}^{2N}`: fires on the largest `k < N` with `u_k ∧ v_k = true`,
returning `decide (k % 2 = 1)` (and `false` if no pair fires), matching `ombBool`. -/
def ombAnd2 (N : ℕ) (uv : Fin (2 * N) → Bool) : Bool :=
  ombBool N (fun k => uv ⟨k.val, by omega⟩ && uv ⟨k.val + N, by omega⟩)

private def ombAnd2Form (N : ℕ) (k : Fin N) : IntAffineForm (2 * N) where
  weights j :=
    if j.val = k.val ∨ j.val = k.val + N then -(2 * ((k.val : ℤ) + 1)) else 0
  const := 2 * ((k.val : ℤ) + 1) + 1

private lemma ombAnd2Form_eval {N : ℕ} (k : Fin N) (uv : Fin (2 * N) → Bool) :
    (ombAnd2Form N k).eval uv =
      2 * ((k.val : ℤ) + 1) *
        (1 - boolToInt (uv ⟨k.val, by omega⟩) - boolToInt (uv ⟨k.val + N, by omega⟩)) + 1 := by
  unfold IntAffineForm.eval ombAnd2Form
  dsimp only
  let i₁ : Fin (2 * N) := ⟨k.val, by omega⟩
  let i₂ : Fin (2 * N) := ⟨k.val + N, by omega⟩
  have hne : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
  have hsum : (∑ j : Fin (2 * N),
      (if j.val = k.val ∨ j.val = k.val + N then -(2 * ((k.val : ℤ) + 1)) else 0) * boolToInt (uv j)) =
      (-(2 * ((k.val : ℤ) + 1)) * boolToInt (uv i₁)) +
      (-(2 * ((k.val : ℤ) + 1)) * boolToInt (uv i₂)) := by
    rw [← Finset.sum_erase_add (s := Finset.univ) (a := i₂) _ (Finset.mem_univ _),
      ← Finset.sum_erase_add (s := Finset.univ.erase i₂) (a := i₁) _
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    have hz : ∑ j ∈ (Finset.univ.erase i₂).erase i₁,
        (if j.val = k.val ∨ j.val = k.val + N then -(2 * ((k.val : ℤ) + 1)) else 0) *
          boolToInt (uv j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have h1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
      have h2 : j ≠ i₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hv1 : j.val ≠ k.val := fun h => h1 (Fin.ext h)
      have hv2 : j.val ≠ k.val + N := fun h => h2 (Fin.ext h)
      simp [hv1, hv2]
    have hhi1 : (if i₁.val = k.val ∨ i₁.val = k.val + N then -(2 * ((k.val : ℤ) + 1)) else 0) =
        -(2 * ((k.val : ℤ) + 1)) := by simp [i₁]
    have hhi2 : (if i₂.val = k.val ∨ i₂.val = k.val + N then -(2 * ((k.val : ℤ) + 1)) else 0) =
        -(2 * ((k.val : ℤ) + 1)) := by simp [i₂]
    rw [hz, zero_add, hhi1, hhi2, add_comm]
  rw [hsum]
  change (-(2 * ((k.val : ℤ) + 1)) * boolToInt (uv i₁)) +
    (-(2 * ((k.val : ℤ) + 1)) * boolToInt (uv i₂)) + (2 * ((k.val : ℤ) + 1) + 1) =
    2 * ((k.val : ℤ) + 1) * (1 - boolToInt (uv i₁) - boolToInt (uv i₂)) + 1
  ring

private lemma ombAnd2Form_bounds {N : ℕ} (k : Fin N) (uv : Fin (2 * N) → Bool) :
    (ombAnd2Form N k).BoundedBy (2 * (N : ℤ) + 1) ∧
    ((uv ⟨k.val, by omega⟩ && uv ⟨k.val + N, by omega⟩) = true →
      (ombAnd2Form N k).eval uv = -(2 * ((k.val : ℤ) + 1)) + 1) ∧
    ((uv ⟨k.val, by omega⟩ && uv ⟨k.val + N, by omega⟩) = false →
      1 ≤ (ombAnd2Form N k).eval uv) := by
  refine ⟨⟨fun j => ?_, ?_⟩, fun ht => ?_, fun hf => ?_⟩
  · dsimp [ombAnd2Form]; split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity)]; omega
    · simp; omega
  · dsimp [ombAnd2Form]; rw [abs_of_nonneg (by positivity)]; omega
  · rw [ombAnd2Form_eval]
    simp only [Bool.and_eq_true] at ht
    simp [ht.1, ht.2, boolToInt]
  · rw [ombAnd2Form_eval]
    have hk1 : 1 ≤ (k.val : ℤ) + 1 := by omega
    cases hu : uv ⟨k.val, by omega⟩ <;> cases hv : uv ⟨k.val + N, by omega⟩ <;>
      (simp [hu, hv, boolToInt] at hf ⊢; try nlinarith)

/-- Explicit `(N + 1)`-term `MPPTF (2 * N)` with weights `≤ 2 * N + 1` computing `ombAnd2 N`. -/
theorem ombAnd2_in_mpptf (N : ℕ) :
    ∃ M : MPPTF (2 * N),
      M.termCount = N + 1 ∧
      M.WeightBoundedBy (2 * (N : ℤ) + 1) ∧
      M.Computes (ombAnd2 N) := by
  let idxs := List.finRange N
  let M : MPPTF (2 * N) :=
    { left := (idxs.filter (fun k => decide (k.val % 2 = 1))).map (ombAnd2Form N)
      right := ((idxs.filter (fun k => !decide (k.val % 2 = 1))).map (ombAnd2Form N)) ++
        [constIntForm (2 * N) 0] }
  have hterm : M.termCount = N + 1 := by
    have hfilt : ∀ ls : List (Fin N), (ls.filter (fun k => decide (k.val % 2 = 1))).length +
        (ls.filter (fun k => !decide (k.val % 2 = 1))).length = ls.length := fun ls => by
      induction ls with
      | nil => simp
      | cons a tl ih =>
        cases h : decide (a.val % 2 = 1) <;>
          simp only [List.filter_cons, h, Bool.not_true, Bool.not_false, Bool.false_eq_true,
            ↓reduceIte, List.length_cons] at ih ⊢ <;> omega
    rw [MPPTF.termCount]; dsimp [M]
    simp only [List.length_append, List.length_map, List.length_singleton, ← add_assoc]
    rw [hfilt idxs, List.length_finRange]
  have hW : M.WeightBoundedBy (2 * (N : ℤ) + 1) := by
    intro L hL; simp only [M, List.mem_append, List.mem_map, List.mem_singleton] at hL
    rcases hL with ⟨k, _, rfl⟩ | (⟨k, _, rfl⟩ | rfl)
    · exact (ombAnd2Form_bounds k (fun _ => false)).1
    · exact (ombAnd2Form_bounds k (fun _ => false)).1
    · exact (boundedBy_constIntForm (2 * N) 0).mono (by simp; omega)
  refine ⟨M, hterm, hW, fun uv => ?_⟩
  let act : Fin N → Bool := fun k => uv ⟨k.val, by omega⟩ && uv ⟨k.val + N, by omega⟩
  by_cases hnone : ∀ k : Fin N, act k = false
  · have hfa : ombAnd2 N uv = false := by
      dsimp [ombAnd2]; rw [show (fun k : Fin N => uv ⟨k.val, by omega⟩ && uv ⟨k.val + N, by omega⟩) =
        fun _ => false from funext hnone, ombBool_all_false]
    simp only [hfa, Bool.false_eq_true, ↓reduceIte]
    refine ⟨constIntForm (2 * N) 0, by simp [M], fun L hL => ?_⟩
    simp only [M, idxs, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hL
    rcases hL with ⟨k, _, rfl⟩
    rw [eval_constIntForm]
    exact lt_of_lt_of_le (by decide : (0 : ℤ) < 1) ((ombAnd2Form_bounds k uv).2.2 (hnone k))
  · rw [not_forall] at hnone; rcases hnone with ⟨k₀', hk₀'⟩
    let S := Finset.univ.filter fun k : Fin N => act k = true
    have hSne : S.Nonempty := ⟨k₀', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hk₀'⟩⟩
    let k₀ := S.max' hSne
    have hk₀_t : act k₀ = true := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hk₀_max : ∀ j : Fin N, k₀.val < j.val → act j = false := fun j hj => by
      by_contra hnt
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hnt⟩
      have hle := Finset.le_max' S j hmem; omega
    have hval0 : (ombAnd2Form N k₀).eval uv = -(2 * ((k₀.val : ℤ) + 1)) + 1 :=
      (ombAnd2Form_bounds k₀ uv).2.1 hk₀_t
    have hwin_lt : ∀ j : Fin N, j ≠ k₀ → (ombAnd2Form N k₀).eval uv < (ombAnd2Form N j).eval uv :=
      fun j hne => by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · by_cases hj : act j = true
          · rw [hval0, (ombAnd2Form_bounds j uv).2.1 hj]; omega
          · have hjf : act j = false := Bool.eq_false_iff.mpr hj
            have h1 := (ombAnd2Form_bounds j uv).2.2 hjf
            rw [hval0]; omega
        · have h1 := (ombAnd2Form_bounds j uv).2.2 (hk₀_max j hgt)
          rw [hval0]; omega
    have hwin_zero : (ombAnd2Form N k₀).eval uv < (constIntForm (2 * N) 0).eval uv := by
      rw [hval0, eval_constIntForm]; omega
    have hev : ombAnd2 N uv = decide (k₀.val % 2 = 1) :=
      ombBool_eq_of_max act k₀ hk₀_t hk₀_max
    rw [hev]; cases hpar : decide (k₀.val % 2 = 1) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ombAnd2Form N k₀, List.mem_append_left _ (List.mem_map.mpr
        ⟨k₀, List.mem_filter.mpr ⟨List.mem_finRange k₀, by simp [hpar]⟩, rfl⟩), fun L hL => ?_⟩
      simp only [M, idxs, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hL
      rcases hL with ⟨j, hj, rfl⟩
      exact hwin_lt j (fun h => by rw [h] at hj; simp [hpar] at hj)
    | true =>
      simp only [↓reduceIte]
      refine ⟨ombAnd2Form N k₀, List.mem_map.mpr
        ⟨k₀, List.mem_filter.mpr ⟨List.mem_finRange k₀, by simp [hpar]⟩, rfl⟩, fun R hR => ?_⟩
      simp only [M, idxs, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
        List.mem_singleton, true_and] at hR
      rcases hR with ⟨j, hj, rfl⟩ | rfl
      · exact le_of_lt (hwin_lt j (fun h => by rw [h] at hj; simp [hpar] at hj))
      · exact le_of_lt hwin_zero

/-- Explicit `(N + 1)`-anchor `HNNRep` upper bound for `ombAnd2 N` (in quadratic dimension). -/
theorem ombAnd2_in_hnn (N : ℕ) :
    let W := 2 * N + 1
    let dim := 6 * (2 * N) * W + 4 * W + 1
    ∃ (r : HNNRep dim) (g : (Fin dim → Bool) → Bool),
      r.size = N + 1 ∧ r.Computes g ∧ IsSubfunction (ombAnd2 N) g := by
  intro W dim
  obtain ⟨M, hm, hW, hM⟩ := ombAnd2_in_mpptf N
  obtain ⟨r, g, v, hsz, hg, hv⟩ := lemma5_mpptf_to_hnn_of_bound M (ombAnd2 N) hW hM
  exact ⟨r, g, hsz.trans hm, hg, ⟨v, hv⟩⟩

/-- High-error approximate-degree lower bound for `ombBool` derived from
`BeigelPerceptronOrderDegreeCore.beigel_omb_weight_degree_lb`: if `(2 / η) < 3 ^ (m / (32 * d ^ 2))`,
then `¬ HasApproxDegLe (sgnFn (ombBool m)) (1 - η) d`. -/
theorem ombBool_high_error_approxDeg_gt {m d : ℕ} (hd : 1 ≤ d) {η : ℝ}
    (hη0 : 0 < η) (_hη1 : η ≤ 1) (hgap : 2 / η < (3 : ℝ) ^ (m / (32 * d ^ 2))) :
    ¬ HasApproxDegLe (sgnFn (ombBool m)) (1 - η) d := by
  intro ⟨p, hp, happrox⟩
  let q : (Fin m → Bool) → ℝ := fun z => -(1 / η) * p z
  have hq_mem : q ∈ polySubmodule m d :=
    (polySubmodule m d).smul_mem (-(1 / η)) hp
  have hsep : ∀ z : Fin m → Bool,
      (ombBool m z = true → 1 ≤ q z) ∧ (ombBool m z = false → q z ≤ -1) ∧ |q z| ≤ 2 / η := by
    intro z
    have hz := abs_le.mp (happrox z)
    have hq_eq : q z = -(p z) / η := by dsimp [q]; ring
    have hbd_p : |p z| ≤ 2 := by
      cases hbz : ombBool m z
      · have hs : sgnFn (ombBool m) z = 1 := by simp [sgnFn, sgn, hbz]
        rw [hs] at hz; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hs : sgnFn (ombBool m) z = -1 := by simp [sgnFn, sgn, hbz]
        rw [hs] at hz; exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨fun ht => ?_, fun hf => ?_, ?_⟩
    · have hs : sgnFn (ombBool m) z = -1 := by simp [sgnFn, sgn, ht]
      rw [hs] at hz
      have hp_le : p z ≤ -η := by linarith
      rw [hq_eq, le_div_iff₀ hη0]; linarith
    · have hs : sgnFn (ombBool m) z = 1 := by simp [sgnFn, sgn, hf]
      rw [hs] at hz
      have hp_ge : η ≤ p z := by linarith
      rw [hq_eq, div_le_iff₀ hη0]; linarith
    · rw [hq_eq, abs_div, abs_neg, abs_of_pos hη0]
      exact div_le_div_of_nonneg_right hbd_p hη0.le
  have hlb := beigel_omb_weight_degree_lb hd hq_mem hsep
  linarith

private def aliceSendNat {X Y O : Type} (f : X → ℕ) :
    (b : ℕ) → (ℕ → DetCommProtocol X Y O) → DetCommProtocol X Y O
  | 0, cont => cont 0
  | b + 1, cont =>
      .alice (fun x => decide (f x % 2 = 1))
        (aliceSendNat (fun x => f x / 2) b (fun r => cont (2 * r)))
        (aliceSendNat (fun x => f x / 2) b (fun r => cont (2 * r + 1)))

private lemma nat_mod_two_mul (x M : ℕ) (hM : 0 < M) :
    x % (2 * M) = 2 * ((x / 2) % M) + x % 2 := by
  have hx := Nat.div_add_mod x 2
  have hdm := Nat.div_add_mod (x / 2) M
  have hmod1 : x % 2 < 2 := Nat.mod_lt x (by decide)
  have hmod2 : (x / 2) % M < M := Nat.mod_lt (x / 2) hM
  have hq : x = 2 * M * ((x / 2) / M) + (2 * ((x / 2) % M) + x % 2) := by
    calc x = 2 * (x / 2) + x % 2 := hx.symm
      _ = 2 * (M * ((x / 2) / M) + (x / 2) % M) + x % 2 :=
          congrArg (fun t => 2 * t + x % 2) hdm.symm
      _ = 2 * M * ((x / 2) / M) + (2 * ((x / 2) % M) + x % 2) := by ring
  have hlt : 2 * ((x / 2) % M) + x % 2 < 2 * M := by omega
  conv_lhs => rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma aliceSendNat_eval {X Y O : Type} (f : X → ℕ) (b : ℕ)
    (cont : ℕ → DetCommProtocol X Y O) (x : X) (y : Y) :
    (aliceSendNat f b cont).eval x y = (cont (f x % 2 ^ b)).eval x y := by
  induction b generalizing f cont with
  | zero => simp [aliceSendNat, pow_zero, Nat.mod_one]
  | succ b ih =>
    dsimp only [aliceSendNat, DetCommProtocol.eval]
    have hM : 0 < 2 ^ b := Nat.pow_pos (a := 2) (n := b) Nat.zero_lt_two
    have hsplit := nat_mod_two_mul (f x) (2 ^ b) hM
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2]
    by_cases hodd : f x % 2 = 1
    · simp only [hodd, decide_true, ↓reduceIte, ih]
      congr 2; rw [hsplit, hodd]
    · have hev : f x % 2 = 0 := by omega
      simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      congr 2; rw [hsplit, hev, Nat.add_zero]

private lemma aliceSendNat_ccCost_le {X Y O : Type} (f : X → ℕ) (b c₀ : ℕ)
    (cont : ℕ → DetCommProtocol X Y O) (hb : ∀ r, (cont r).ccCost ≤ c₀) :
    (aliceSendNat f b cont).ccCost ≤ b + c₀ := by
  induction b generalizing f cont with
  | zero => simp [aliceSendNat, hb 0]
  | succ b ih =>
    dsimp only [aliceSendNat, DetCommProtocol.ccCost]
    have hL := ih (fun x => f x / 2) (fun r => cont (2 * r)) (fun r => hb (2 * r))
    have hR := ih (fun x => f x / 2) (fun r => cont (2 * r + 1)) (fun r => hb (2 * r + 1))
    omega

private lemma fin_sum_two_mul (s : ℕ) (g : ℕ → ℕ) :
    ∑ r : Fin (2 * s), g r.val = ∑ j : Fin s, (g (2 * j.val) + g (2 * j.val + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have heq : 2 * (s + 1) = 2 * s + 1 + 1 := by omega
    let g' : Fin (2 * s + 1 + 1) → ℕ := fun r => g r.val
    have h0 : ∑ r : Fin (2 * (s + 1)), g r.val = ∑ r : Fin (2 * s + 1 + 1), g' r := by
      refine Fintype.sum_equiv (Fin.castOrderIso heq).toEquiv (fun r => g r.val) g' fun r => rfl
    rw [h0, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h1 : ∑ r : Fin (2 * s), g' r.castSucc.castSucc = ∑ r : Fin (2 * s), g r.val := by
      refine Finset.sum_congr rfl fun r _ => rfl
    rw [h1, ih, Fin.sum_univ_castSucc]
    simp only [g', Fin.val_castSucc, Fin.val_last]
    omega

private lemma wordAssignment_wordOfVec {m : ℕ} (z : Fin m → Bool) :
    wordAssignment (m := m) (List.ofFn z) = z := by
  funext i; simp [wordAssignment, OracleCircuit.lookup]

private lemma list_countP_eq_sum_map {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = (l.map fun a => if p a = true then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases p a <;> simp [Nat.add_comm]

private lemma ltfGate_weightedSum_split_eq {N : ℕ} (g : LTFGate (2 * N)) (u v : Fin N → Bool) :
    let rowSum := intSum (List.finRange N) (fun i => if u i then g.weights ⟨i.val, by omega⟩ else 0)
    let colSum := intSum (List.finRange N) (fun i => if v i then g.weights ⟨i.val + N, by omega⟩ else 0)
    g.weightedSum (concatSplit u v) = rowSum + colSum := by
  intro rowSum colSum
  dsimp only [LTFGate.weightedSum, rowSum, colSum]
  have hfin : List.finRange (2 * N) =
      (List.finRange N).map (fun i : Fin N => (⟨i.val, by omega⟩ : Fin (2 * N))) ++
      (List.finRange N).map (fun i : Fin N => (⟨i.val + N, by omega⟩ : Fin (2 * N))) := by
    refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
    by_cases hk : k < N
    · rw [List.getElem_append_left (by simp [hk])]; simp
    · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hfin, ThresholdAndNaturalProofsFrontier.intSum_append,
    ThresholdAndNaturalProofsFrontier.intSum_map, ThresholdAndNaturalProofsFrontier.intSum_map]
  congr 1
  · exact ThresholdAndNaturalProofsFrontier.intSum_congr fun i _ => by simp
  · exact ThresholdAndNaturalProofsFrontier.intSum_congr fun i _ => by simp

private lemma ltfGate_rowSum_bounds {N W : ℕ} (g : LTFGate (2 * N)) (hg : g.weightSum ≤ W)
    (u : Fin N → Bool) :
    let rowSum := intSum (List.finRange N) (fun i => if u i then g.weights ⟨i.val, by omega⟩ else 0);
    -(W : ℤ) ≤ rowSum ∧ rowSum ≤ (W : ℤ) := by
  intro rowSum
  have hnat_sum_le : ∀ (l : List (Fin N)) (f : Fin N → ℤ),
      -(natSum l (fun i => (f i).natAbs) : ℤ) ≤ intSum l (fun i => if u i then f i else 0) ∧
      intSum l (fun i => if u i then f i else 0) ≤ (natSum l (fun i => (f i).natAbs) : ℤ) := by
    intro l f; induction l with
    | nil => change -(0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0; omega
    | cons a tl ih =>
      have hns : natSum (a :: tl) (fun i => (f i).natAbs) =
          (f a).natAbs + natSum tl (fun i => (f i).natAbs) := by
        have hsh : ∀ xs init, xs.foldl (fun acc (x : Fin N) => acc + (f x).natAbs) init =
            init + natSum xs (fun i => (f i).natAbs) := by
          intro xs; induction xs with
          | nil => intro init; simp [natSum]
          | cons b ys ihy =>
            intro init; simp only [natSum, List.foldl_cons, Nat.zero_add] at ihy ⊢
            rw [ihy (init + (f b).natAbs), ihy ((f b).natAbs), Nat.add_assoc]
        simp only [natSum, List.foldl_cons, Nat.zero_add]; exact hsh tl _
      rw [ThresholdAndNaturalProofsFrontier.intSum_cons, hns]
      have ha : -((f a).natAbs : ℤ) ≤ f a ∧ f a ≤ ((f a).natAbs : ℤ) := by
        cases f a with | ofNat k => omega | negSucc k => change -(k + 1 : ℤ) ≤ -(k + 1 : ℤ) ∧ _; omega
      rw [Int.natCast_add]
      by_cases hu : u a <;> simp only [hu, ↓reduceIte, Bool.false_eq_true] <;>
        constructor <;> linarith [ha.1, ha.2, ih.1, ih.2]
  have hpart := hnat_sum_le (List.finRange N) (fun i => g.weights ⟨i.val, by omega⟩)
  have hws : natSum (List.finRange N) (fun i => (g.weights ⟨i.val, by omega⟩).natAbs) ≤ g.weightSum := by
    have heq_f : List.finRange (2 * N) =
        (List.finRange N).map (fun i : Fin N => (⟨i.val, by omega⟩ : Fin (2 * N))) ++
        (List.finRange N).map (fun i : Fin N => (⟨i.val + N, by omega⟩ : Fin (2 * N))) := by
      refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
      by_cases hk : k < N
      · rw [List.getElem_append_left (by simp [hk])]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    have hsh : ∀ {α : Type} (xs : List α) (h : α → ℕ) init,
        xs.foldl (fun acc x => acc + h x) init = init + natSum xs h := by
      intro α xs h; induction xs with
      | nil => intro init; simp [natSum]
      | cons b ys ihy =>
        intro init; simp only [natSum, List.foldl_cons, Nat.zero_add] at ihy ⊢
        rw [ihy (init + h b), ihy (h b), Nat.add_assoc]
    have hns_cons : ∀ {α : Type} (x : α) (xs : List α) (h : α → ℕ),
        natSum (x :: xs) h = h x + natSum xs h := fun x xs h => by
      simp only [natSum, List.foldl_cons, Nat.zero_add]; exact hsh xs h (h x)
    have hns_app : ∀ (l₁ l₂ : List (Fin (2 * N))) (h : Fin (2 * N) → ℕ),
        natSum (l₁ ++ l₂) h = natSum l₁ h + natSum l₂ h := fun l₁ l₂ h => by
      rw [natSum, List.foldl_append]; exact hsh l₂ _ _
    have hns_map : ∀ (l : List (Fin N)) (em : Fin N → Fin (2 * N)),
        natSum (l.map em) (fun i => (g.weights i).natAbs) =
          natSum l (fun i => (g.weights (em i)).natAbs) := by
      intro l em; induction l with
      | nil => rfl
      | cons a tl ih =>
        rw [List.map_cons, hns_cons, hns_cons, ih]
    unfold LTFGate.weightSum
    rw [heq_f, hns_app, hns_map]; omega
  dsimp only [rowSum] at hpart ⊢; omega

/-- Public-coin `(2s + 1)`-seed randomized communication protocol simulating any `s`-gate
`Depth2MAJLTFCircuit (2 * N)` with `L¹` weight bound `W` on any bipartite input map `(uMap, vMap)`,
with cost `≤ Nat.log 2 (2 * W + 1) + 2` and worst-case error `s / (2s + 1)`. -/
theorem depth2MajLtf_randProtocol {X Y : Type} {N W : ℕ}
    (C : Depth2MAJLTFCircuit (2 * N)) (hW : ∀ g ∈ C.gates, g.weightSum ≤ W)
    (uMap : X → Fin N → Bool) (vMap : Y → Fin N → Bool) :
    ∃ P : RandProtocol X Y Bool,
      P.cost ≤ Nat.log 2 (2 * W + 1) + 2 ∧
      P.ErrLe (fun x y o => o = C.eval (List.ofFn (concatSplit (uMap x) (vMap y))))
        ((C.gates.length : ℝ) / (2 * (C.gates.length : ℝ) + 1)) := by
  let s := C.gates.length
  let b := Nat.log 2 (2 * W + 1) + 1
  let rowSumOf (g : LTFGate (2 * N)) (u : Fin N → Bool) : ℤ :=
    intSum (List.finRange N) (fun i => if u i then g.weights ⟨i.val, by omega⟩ else 0)
  let colSumOf (g : LTFGate (2 * N)) (v : Fin N → Bool) : ℤ :=
    intSum (List.finRange N) (fun i => if v i then g.weights ⟨i.val + N, by omega⟩ else 0)
  let gateProto (g : LTFGate (2 * N)) : DetCommProtocol X Y Bool :=
    aliceSendNat (fun x => (rowSumOf g (uMap x) + (W : ℤ)).toNat) b
      (fun r => .bob (fun y => decide (g.threshold ≤ ((r : ℤ) - (W : ℤ)) + colSumOf g (vMap y)))
        (.leaf false) (.leaf true))
  let P : RandProtocol X Y Bool :=
    { Seed := Fin (2 * s + 1)
      run := fun r =>
        if hr : r.val < 2 * s then gateProto (C.gates[r.val / 2]'(by omega))
        else .leaf false }
  have hcost : P.cost ≤ b + 1 := by
    refine Finset.sup_le fun r _ => ?_
    dsimp [P]
    split_ifs with hr
    · exact aliceSendNat_ccCost_le _ b 1 _ (fun _ => by simp [DetCommProtocol.ccCost])
    · simp [DetCommProtocol.ccCost]
  refine ⟨P, hcost, fun x y => ?_⟩
  let z := concatSplit (uMap x) (vMap y)
  let w := List.ofFn z
  have hz_eval : ∀ j : Fin s, (gateProto (C.gates[j.val]'j.isLt)).eval x y = C.gates[j.val].eval z := by
    intro j
    let g := C.gates[j.val]'j.isLt
    have hg : g ∈ C.gates := List.getElem_mem j.isLt
    obtain ⟨hlo, hhi⟩ := ltfGate_rowSum_bounds g (hW g hg) (uMap x)
    have hlo' : -(W : ℤ) ≤ rowSumOf g (uMap x) := hlo
    have hhi' : rowSumOf g (uMap x) ≤ (W : ℤ) := hhi
    have hlt_pow : (rowSumOf g (uMap x) + (W : ℤ)).toNat < 2 ^ b := by
      have hpow : 2 * W + 1 < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) (2 * W + 1)
      have htoNat : (rowSumOf g (uMap x) + (W : ℤ)).toNat < 2 * W + 1 := by omega
      exact lt_trans htoNat hpow
    dsimp [gateProto]; rw [aliceSendNat_eval, Nat.mod_eq_of_lt hlt_pow]
    dsimp [DetCommProtocol.eval]
    have hsub : (((rowSumOf g (uMap x) + (W : ℤ)).toNat : ℤ) - (W : ℤ)) = rowSumOf g (uMap x) := by omega
    have hdec : decide (g.threshold ≤
        (((rowSumOf g (uMap x) + (W : ℤ)).toNat : ℤ) - (W : ℤ)) + colSumOf g (vMap y)) = g.eval z := by
      change decide (g.threshold ≤
          (((rowSumOf g (uMap x) + (W : ℤ)).toNat : ℤ) - (W : ℤ)) + colSumOf g (vMap y)) =
        decide (g.threshold ≤ g.weightedSum z)
      rw [hsub, ← ltfGate_weightedSum_split_eq g (uMap x) (vMap y)]
    change (if decide (g.threshold ≤
        (((rowSumOf g (uMap x) + (W : ℤ)).toNat : ℤ) - (W : ℤ)) + colSumOf g (vMap y)) = true
      then true else false) = g.eval z
    rw [hdec]; cases g.eval z <;> rfl
  let out := C.eval w
  have herr_sum : P.count (fun o => ¬ o = out) x y =
      (∑ j : Fin s, 2 * (if C.gates[j.val].eval z ≠ out then 1 else 0)) +
      (if false ≠ out then 1 else 0) := by
    dsimp only [RandProtocol.count]
    rw [Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) ?_ ?_
    · let bodyFn : ℕ → ℕ := fun k => if ¬ (if hk : k < 2 * s then
        (gateProto (C.gates[k / 2]'(by omega))).eval x y else false) = out then 1 else 0
      refine (Finset.sum_congr rfl fun i _ => ?_).trans
        ((fin_sum_two_mul s bodyFn).trans (Finset.sum_congr rfl fun j _ => ?_))
      · have hic : i.castSucc.val < 2 * s := i.isLt
        dsimp only [P, bodyFn]; simp only [hic, i.isLt, ↓reduceDIte]
        by_cases h1 : (gateProto (C.gates[i.val / 2]'(by omega))).eval x y = out
        · simp [h1]
        · simp [h1]
      · have hj0 : 2 * j.val < 2 * s := by omega
        have hj1 : 2 * j.val + 1 < 2 * s := by omega
        have hdiv0 : (2 * j.val) / 2 = j.val := by omega
        have hdiv1 : (2 * j.val + 1) / 2 = j.val := by omega
        have hget : ∀ a b (ha : a < s) (hb : b < s), a = b → C.gates[a]'ha = C.gates[b]'hb :=
          fun a b ha hb h => by subst h; rfl
        dsimp only [bodyFn]
        simp only [hj0, hj1, ↓reduceDIte]
        have hgate0 : C.gates[(2 * j.val) / 2]'(by omega) = C.gates[j.val] :=
          hget _ _ _ _ hdiv0
        have hgate1 : C.gates[(2 * j.val + 1) / 2]'(by omega) = C.gates[j.val] :=
          hget _ _ _ _ hdiv1
        rw [hgate0, hgate1, hz_eval j]
        by_cases hzv : C.gates[j.val].eval z = out <;> simp [hzv]
    · dsimp only [P]; simp [DetCommProtocol.eval]
  let nTrue := ∑ j : Fin s, if C.gates[j.val].eval z = true then 1 else 0
  have hfilter_eq : (C.gates.filter (fun g => g.eval (wordAssignment (m := 2 * N) w))).length = nTrue := by
    have hfin : C.gates = (List.finRange s).map (fun j : Fin s => C.gates[j.val]) := by
      rw [List.ext_getElem_iff]; simp [s]
    rw [← List.countP_eq_length_filter]
    conv_lhs => rw [hfin, List.countP_map, wordAssignment_wordOfVec]
    rw [list_countP_eq_sum_map, ← Fin.sum_univ_def]
    rfl
  have hcount_nat : P.count (fun o => ¬ o = out) x y ≤ s := by
    rw [herr_sum]
    have hsplit_s : (∑ j : Fin s, if C.gates[j.val].eval z = true then 1 else 0) +
        (∑ j : Fin s, if C.gates[j.val].eval z = false then 1 else 0) = s := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j : Fin s, (if C.gates[j.val].eval z = true then 1 else 0) +
          (if C.gates[j.val].eval z = false then 1 else 0) = 1 := fun j => by
        cases C.gates[j.val].eval z <;> simp
      simp_rw [h1, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    have hout_eq : out = decide (C.gates.length + 1 ≤
        2 * (C.gates.filter (fun g => g.eval (wordAssignment (m := 2 * N) w))).length) := rfl
    by_cases hCw : C.gates.length + 1 ≤
        2 * (C.gates.filter (fun g => g.eval (wordAssignment (m := 2 * N) w))).length
    · have hmaj : s + 1 ≤ 2 * nTrue := by rw [← hfilter_eq]; exact hCw
      have hout_t : out = true := hout_eq.trans (decide_eq_true hCw)
      have hsum_err : (∑ j : Fin s, 2 * (if C.gates[j.val].eval z ≠ true then 1 else 0)) =
          2 * (∑ j : Fin s, if C.gates[j.val].eval z = false then 1 else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        cases C.gates[j.val].eval z <;> simp
      rw [hout_t, hsum_err]; simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
      dsimp [nTrue] at hmaj; omega
    · have hmaj : 2 * nTrue ≤ s := by
        rw [hfilter_eq] at hCw; exact Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hCw)
      have hout_f : out = false := hout_eq.trans (decide_eq_false hCw)
      have hsum_err : (∑ j : Fin s, 2 * (if C.gates[j.val].eval z ≠ false then 1 else 0)) = 2 * nTrue := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        cases C.gates[j.val].eval z <;> simp
      rw [hout_f, hsum_err]; simp
      exact hmaj
  have hcard : (Fintype.card P.Seed : ℝ) = 2 * (s : ℝ) + 1 := by
    rw [show Fintype.card P.Seed = 2 * s + 1 from Fintype.card_fin (2 * s + 1)]
    push_cast; ring
  rw [hcard, div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast hcount_nat

private def pmSlot (j : Fin 16) (b : Bool) (p : ℕ) : ℕ :=
  4 * j.val + 2 * (if b then 1 else 0) + p

private lemma pmSlot_lt_64 (j : Fin 16) (b : Bool) {p : ℕ} (hp : p < 2) :
    pmSlot j b p < 64 := by
  have := j.isLt; dsimp [pmSlot]; cases b <;> simp <;> omega

private def pmIdxOf (m : ℕ) (i : Fin m) (j : Fin 16) (b : Bool) : Fin (4 * m * 16) :=
  ⟨64 * i.val + pmSlot j b (i.val % 2), by
    have hi := i.isLt
    have hsl := pmSlot_lt_64 j b (Nat.mod_lt i.val (by decide))
    omega⟩

/-- Row map embedding `x : PMRow m 16` into `4 * m * 16` inputs for `ombAnd2`. -/
def pmOmbRowMap {m : ℕ} (x : PMRow m 16) : Fin (4 * m * 16) → Bool := fun k =>
  let i : Fin m := ⟨k.val / 64, by have := k.isLt; omega⟩
  let j : Fin 16 := ⟨(k.val % 64) / 4, by omega⟩
  let b : Bool := decide (((k.val % 64) / 2) % 2 = 1)
  if k.val % 2 = i.val % 2 then (if b then !(x i j) else x i j) else false

/-- Column map embedding `vw : PMCol m 16` into `4 * m * 16` inputs for `ombAnd2`. -/
def pmOmbColMap {m : ℕ} (vw : PMCol m 16) : Fin (4 * m * 16) → Bool := fun k =>
  let i : Fin m := ⟨k.val / 64, by have := k.isLt; omega⟩
  let j : Fin 16 := ⟨(k.val % 64) / 4, by omega⟩
  let b : Bool := decide (((k.val % 64) / 2) % 2 = 1)
  if k.val % 2 = i.val % 2 then decide (vw.1 i = j) && decide (vw.2 i = b) else false

private lemma pmIdxOf_div_mod (m : ℕ) (i : Fin m) (j : Fin 16) (b : Bool) :
    let idx := pmIdxOf m i j b
    idx.val / 64 = i.val ∧
    (idx.val % 64) / 4 = j.val ∧
    decide (((idx.val % 64) / 2) % 2 = 1) = b ∧
    idx.val % 2 = i.val % 2 := by
  intro idx
  have hp : i.val % 2 < 2 := Nat.mod_lt i.val (by decide)
  have hsl : pmSlot j b (i.val % 2) < 64 := pmSlot_lt_64 j b hp
  have hdiv : idx.val / 64 = i.val := by
    dsimp [idx, pmIdxOf]; rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hsl, Nat.add_zero]
  have hmod64 : idx.val % 64 = pmSlot j b (i.val % 2) := by
    dsimp [idx, pmIdxOf]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsl]
  have hrem : 2 * (if b then 1 else 0) + i.val % 2 < 4 := by cases b <;> simp <;> omega
  have hj : (idx.val % 64) / 4 = j.val := by
    rw [hmod64]; dsimp [pmSlot]
    rw [Nat.add_assoc, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrem, Nat.add_zero]
  have hb : decide (((idx.val % 64) / 2) % 2 = 1) = b := by
    rw [hmod64]; dsimp [pmSlot]
    have hq2 : (4 * j.val + 2 * (if b then 1 else 0) + i.val % 2) / 2 =
        2 * j.val + (if b then 1 else 0) := by
      rw [show 4 * j.val + 2 * (if b then 1 else 0) + i.val % 2 =
        2 * (2 * j.val + (if b then 1 else 0)) + i.val % 2 by ring,
        Nat.mul_add_div (by decide), Nat.div_eq_of_lt hp, Nat.add_zero]
    simp only [hq2, Nat.mul_add_mod]
    cases b <;> simp
  have hpar : idx.val % 2 = i.val % 2 := by
    dsimp [idx, pmIdxOf, pmSlot]
    rw [show 64 * i.val + (4 * j.val + 2 * (if b then 1 else 0) + i.val % 2) =
      2 * (32 * i.val + 2 * j.val + (if b then 1 else 0)) + i.val % 2 by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  exact ⟨hdiv, hj, hb, hpar⟩

private lemma pmOmb_pair_eq_pmExtract {m : ℕ} (x : PMRow m 16) (vw : PMCol m 16) (i : Fin m) :
    (pmOmbRowMap x (pmIdxOf m i (vw.1 i) (vw.2 i)) &&
      pmOmbColMap vw (pmIdxOf m i (vw.1 i) (vw.2 i))) = pmExtract x vw i := by
  set idx := pmIdxOf m i (vw.1 i) (vw.2 i)
  obtain ⟨hdiv, hj_eq, hb_eq, hp_eq⟩ := pmIdxOf_div_mod m i (vw.1 i) (vw.2 i)
  have hfin_i : (⟨idx.val / 64, by have := idx.isLt; omega⟩ : Fin m) = i := Fin.ext hdiv
  have hfin_j : (⟨(idx.val % 64) / 4, by omega⟩ : Fin 16) = vw.1 i := Fin.ext hj_eq
  have hb_eq' : decide (((idx.val % 64) / 2) % 2 = 1) = vw.2 i := hb_eq
  dsimp only [pmOmbRowMap, pmOmbColMap, pmExtract]
  have hp_raw : idx.val % 2 = (idx.val / 64) % 2 := by rw [hp_eq, hdiv]
  simp only [hp_raw, ↓reduceIte, hfin_i, hfin_j, hb_eq', decide_true, Bool.and_self]
  cases vw.2 i <;> cases x i (vw.1 i) <;> rfl

/-- Exact reduction: `ombAnd2 (4 * m * 16) (concatSplit (pmOmbRowMap x) (pmOmbColMap vw))` equals
`ombBool m (pmExtract x vw)` for every `(x, vw) : PMRow m 16 × PMCol m 16`. -/
theorem ombAnd2_pmExtract_eq {m : ℕ} (x : PMRow m 16) (vw : PMCol m 16) :
    ombAnd2 (4 * m * 16) (concatSplit (pmOmbRowMap x) (pmOmbColMap vw)) =
      ombBool m (pmExtract x vw) := by
  let actK : Fin (4 * m * 16) → Bool := fun k =>
    pmOmbRowMap x k && pmOmbColMap vw k
  have hactK_eq : (fun k : Fin (4 * m * 16) =>
      concatSplit (pmOmbRowMap x) (pmOmbColMap vw) ⟨k.val, by omega⟩ &&
      concatSplit (pmOmbRowMap x) (pmOmbColMap vw) ⟨k.val + 4 * m * 16, by omega⟩) = actK := by
    funext k; simp [actK, concatSplit_left, concatSplit_right]
  dsimp only [ombAnd2]; rw [hactK_eq]
  have hmem_inv : ∀ k : Fin (4 * m * 16), actK k = true →
      ∃ i : Fin m, k = pmIdxOf m i (vw.1 i) (vw.2 i) ∧ pmExtract x vw i = true := by
    intro k hk
    dsimp [actK, pmOmbRowMap, pmOmbColMap] at hk
    let i : Fin m := ⟨k.val / 64, by have := k.isLt; omega⟩
    let j : Fin 16 := ⟨(k.val % 64) / 4, by omega⟩
    let b : Bool := decide (((k.val % 64) / 2) % 2 = 1)
    by_cases hp : k.val % 2 = (k.val / 64) % 2
    · have hk' := hk
      simp only [hp, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hk'
      rcases hk' with ⟨hxk, hjk, hbk⟩
      have hk_val : k = pmIdxOf m i (vw.1 i) (vw.2 i) := by
        apply Fin.ext; dsimp [pmIdxOf, pmSlot]
        have hjv : (vw.1 i).val = (k.val % 64) / 4 := congrArg Fin.val hjk
        have hbv : (if vw.2 i then 1 else 0) = ((k.val % 64) / 2) % 2 := by
          rw [hbk]
          cases hb : decide (((k.val % 64) / 2) % 2 = 1)
          · have hnb := decide_eq_false_iff_not.mp hb
            have hm2 : ((k.val % 64) / 2) % 2 = 0 := by omega
            simp [hm2]
          · have htb := decide_eq_true_eq.mp hb
            simp [htb]
        have hiv : i.val = k.val / 64 := rfl
        have hdiv64 : 64 * (k.val / 64) + k.val % 64 = k.val := Nat.div_add_mod k.val 64
        have hdiv4 : 4 * ((k.val % 64) / 4) + (k.val % 64) % 4 = k.val % 64 :=
          Nat.div_add_mod (k.val % 64) 4
        have hq2 : (k.val % 64) % 4 = 2 * (((k.val % 64) / 2) % 2) + k.val % 2 := by
          have h1 : k.val % 64 = 2 * ((k.val % 64) / 2) + (k.val % 64) % 2 :=
            (Nat.div_add_mod (k.val % 64) 2).symm
          have h2 : (k.val % 64) % 2 = k.val % 2 := Nat.mod_mod_of_dvd k.val (by decide)
          have h3 : (k.val % 64) / 2 = 2 * ((k.val % 64) / 4) + ((k.val % 64) / 2) % 2 := by
            have := Nat.div_add_mod ((k.val % 64) / 2) 2
            rw [Nat.div_div_eq_div_mul] at this; exact this.symm
          linarith
        have hip : i.val % 2 = k.val % 2 := by rw [hiv, hp]
        linarith
      refine ⟨i, hk_val, ?_⟩
      rw [← pmOmb_pair_eq_pmExtract x vw i, ← hk_val]
      exact hk
    · simp [hp] at hk
  by_cases hnone : ∀ i : Fin m, pmExtract x vw i = false
  · have hnoneK : ∀ k : Fin (4 * m * 16), actK k = false := fun k => by
      by_contra hnt
      obtain ⟨i, _, hi⟩ := hmem_inv k (Bool.eq_true_of_not_eq_false hnt)
      rw [hnone i] at hi; cases hi
    rw [show actK = fun _ => false from funext hnoneK,
      show pmExtract x vw = fun _ => false from funext hnone, ombBool_all_false, ombBool_all_false]
  · rw [not_forall] at hnone; rcases hnone with ⟨i', hi'⟩
    let Si := Finset.univ.filter fun i : Fin m => pmExtract x vw i = true
    have hSne : Si.Nonempty := ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hi'⟩⟩
    let i₀ := Si.max' hSne
    have hi₀_t : pmExtract x vw i₀ = true := (Finset.mem_filter.mp (Finset.max'_mem Si hSne)).2
    have hi₀_max : ∀ i : Fin m, i₀.val < i.val → pmExtract x vw i = false := fun i hi => by
      by_contra hnt
      have := Finset.le_max' Si i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hnt⟩)
      omega
    let k₀ := pmIdxOf m i₀ (vw.1 i₀) (vw.2 i₀)
    have hk₀_t : actK k₀ = true := by dsimp [actK, k₀]; rw [pmOmb_pair_eq_pmExtract]; exact hi₀_t
    have hk₀_max : ∀ k : Fin (4 * m * 16), k₀.val < k.val → actK k = false := fun k hk => by
      by_contra hnt
      obtain ⟨i, hki, hi_t⟩ := hmem_inv k (Bool.eq_true_of_not_eq_false hnt)
      have hii₀ : i.val ≤ i₀.val := by
        by_contra hgt; have := hi₀_max i (Nat.lt_of_not_ge hgt); simp [hi_t] at this
      have hbd : ∀ (q : Fin m) (jq : Fin 16) (bq : Bool),
          64 * q.val ≤ (pmIdxOf m q jq bq).val ∧ (pmIdxOf m q jq bq).val < 64 * q.val + 64 := by
        intro q jq bq
        have hsl := pmSlot_lt_64 jq bq (Nat.mod_lt q.val (by decide))
        dsimp [pmIdxOf]; omega
      have hk_le : k.val ≤ k₀.val := by
        rcases lt_or_eq_of_le hii₀ with hlt | heq
        · have h1 := (hbd i (vw.1 i) (vw.2 i)).2
          have h2 := (hbd i₀ (vw.1 i₀) (vw.2 i₀)).1
          rw [hki]; dsimp [k₀]; omega
        · have heqi : i = i₀ := Fin.ext heq; rw [hki, heqi]
      omega
    have hpar : k₀.val % 2 = i₀.val % 2 := (pmIdxOf_div_mod m i₀ (vw.1 i₀) (vw.2 i₀)).2.2.2
    rw [ombBool_eq_of_max actK k₀ hk₀_t hk₀_max, ombBool_eq_of_max (pmExtract x vw) i₀ hi₀_t hi₀_max, hpar]

/-- `Theorem 2` (`HNN ⊈ MAJ ◦ LTF`): `ombAnd2 (4 * m * 16)` has an explicit `(64 * m + 1)`-anchor
`HNNRep` (quadratic dimension), while every `Depth2MAJLTFCircuit` (`s` gates, weight bound `W`)
computing it on embedded inputs satisfies `1 ≤ s` (when `2 ≤ m`) and
`2 ^ k ≤ 4 * (2 * s + 1) * (2 * W + 1)` whenever `1 ≤ k` and `32 * k ^ 3 ≤ m`. -/
theorem thm2_hnn_not_in_maj_ltf {m k W : ℕ} (hk : 1 ≤ k) (hm : 32 * k ^ 3 ≤ m)
    (C : Depth2MAJLTFCircuit (2 * (4 * m * 16)))
    (hW : ∀ g ∈ C.gates, g.weightSum ≤ W)
    (hC : ∀ (x : PMRow m 16) (vw : PMCol m 16),
      C.eval (List.ofFn (concatSplit (pmOmbRowMap x) (pmOmbColMap vw))) =
        ombAnd2 (4 * m * 16) (concatSplit (pmOmbRowMap x) (pmOmbColMap vw))) :
    1 ≤ C.gates.length ∧ 2 ^ k ≤ 4 * (2 * C.gates.length + 1) * (2 * W + 1) := by
  let s := C.gates.length
  have hm2 : 2 ≤ m := by have hk3 : 1 ≤ k ^ 3 := one_le_pow₀ hk; omega
  have hs1 : 1 ≤ s := by
    by_contra hs0
    have hlen0 : C.gates = [] := List.eq_nil_of_length_eq_zero (by omega)
    let x0 : PMRow m 16 := fun _ _ => false
    let vw0 : PMCol m 16 := (fun _ => 0, fun i => decide (i.val = 1))
    have hevC : C.eval (List.ofFn (concatSplit (pmOmbRowMap x0) (pmOmbColMap vw0))) = false := by
      simp [ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit.eval, hlen0]
    have hevO : ombAnd2 (4 * m * 16) (concatSplit (pmOmbRowMap x0) (pmOmbColMap vw0)) = true := by
      rw [ombAnd2_pmExtract_eq]
      exact ombBool_eq_of_max (pmExtract x0 vw0) ⟨1, hm2⟩ (by simp [pmExtract, x0, vw0])
        (fun j hj => by
          have hne : j.val ≠ 1 := Nat.ne_of_gt hj
          simp [pmExtract, x0, vw0, hne])
    have := (hC x0 vw0).symm.trans hevC
    rw [hevO] at this; cases this
  refine ⟨hs1, ?_⟩
  let η : ℝ := 1 / (2 * (2 * (s : ℝ) + 1))
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp [η]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) s]
  by_cases hbig : (3 : ℝ) ^ k ≤ 2 / η
  · have h2le3 : (2 ^ k : ℝ) ≤ (3 : ℝ) ^ k := by
      exact_mod_cast (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
    have h2eta : 2 / η = 4 * (2 * (s : ℝ) + 1) := by dsimp [η]; field_simp; ring
    have hW1 : (1 : ℝ) ≤ 2 * (W : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) W]
    have hmul : 4 * (2 * (s : ℝ) + 1) ≤ 4 * (2 * (s : ℝ) + 1) * (2 * (W : ℝ) + 1) :=
      le_mul_of_one_le_right (by positivity) hW1
    have hfinR : (2 ^ k : ℝ) ≤ 4 * (2 * (s : ℝ) + 1) * (2 * (W : ℝ) + 1) :=
      h2le3.trans (hbig.trans (by rw [h2eta]; exact hmul))
    exact_mod_cast hfinR
  · have hk_le : k ≤ m / (32 * k ^ 2) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr
        (by nlinarith [show k * (32 * k ^ 2) = 32 * k ^ 3 by ring])
    have hpow3 : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (m / (32 * k ^ 2)) :=
      pow_le_pow_right₀ (by norm_num) hk_le
    have hgap3 : 2 / η < (3 : ℝ) ^ (m / (32 * k ^ 2)) := lt_of_lt_of_le (lt_of_not_ge hbig) hpow3
    have hdeg := ombBool_high_error_approxDeg_gt hk hη0 hη1 hgap3
    obtain ⟨P, hPcost, hPerr⟩ := depth2MajLtf_randProtocol C hW pmOmbRowMap pmOmbColMap
    have hPerr' : P.ErrLe (fun x vw v => v = ombBool m (pmExtract x vw))
        ((s : ℝ) / (2 * (s : ℝ) + 1)) := fun x vw => by
      have hx := hPerr x vw
      have hfn : ombBool m (pmExtract x vw) =
          C.eval (List.ofFn (concatSplit (pmOmbRowMap x) (pmOmbColMap vw))) :=
        (ombAnd2_pmExtract_eq x vw).symm.trans (hC x vw).symm
      simpa [hfn, s] using hx
    have hlb := sherstov_patternMatrix_randComm_lb (by decide : 0 < 16) (ombBool m)
      (by positivity : 0 ≤ (s : ℝ) / (2 * (s : ℝ) + 1))
      (by dsimp [η]; field_simp; ring_nf; linarith [Nat.cast_nonneg (α := ℝ) s]) hdeg P hPerr'
    have hgap_sq : ((1 - η - 2 * ((s : ℝ) / (2 * (s : ℝ) + 1))) ^ 2) = η ^ 2 := by
      dsimp [η]; field_simp; ring
    have hcost_ub : (4 : ℝ) ^ P.cost ≤ 16 * (2 * (W : ℝ) + 1) ^ 2 := by
      have h1 : (4 : ℝ) ^ P.cost ≤ (4 : ℝ) ^ (Nat.log 2 (2 * W + 1) + 2) :=
        pow_le_pow_right₀ (by norm_num) hPcost
      have h2 : 2 ^ Nat.log 2 (2 * W + 1) ≤ 2 * W + 1 := Nat.pow_log_le_self 2 (by omega)
      have h2R : ((2 ^ Nat.log 2 (2 * W + 1) : ℕ) : ℝ) ≤ 2 * (W : ℝ) + 1 := by exact_mod_cast h2
      have hpow4 : (4 : ℝ) ^ (Nat.log 2 (2 * W + 1) + 2) =
          16 * ((2 ^ Nat.log 2 (2 * W + 1) : ℕ) : ℝ) ^ 2 := by
        rw [pow_add, show (4 : ℝ) ^ 2 = 16 by norm_num, mul_comm _ 16]; congr 1
        push_cast; rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
      rw [hpow4] at h1
      have hsq : ((2 ^ Nat.log 2 (2 * W + 1) : ℕ) : ℝ) ^ 2 ≤ (2 * (W : ℝ) + 1) ^ 2 := by nlinarith
      linarith
    rw [hgap_sq] at hlb
    have hcomb : η ^ 2 * (16 : ℝ) ^ (k + 1) < 16 * (2 * (W : ℝ) + 1) ^ 2 := lt_of_lt_of_le hlb hcost_ub
    have h4pow : (16 : ℝ) ^ (k + 1) = 16 * ((4 : ℝ) ^ k) ^ 2 := by
      rw [pow_succ, mul_comm _ 16]; congr 1; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [h4pow] at hcomb
    have hsq_lt : (η * (4 : ℝ) ^ k) ^ 2 < (2 * (W : ℝ) + 1) ^ 2 := by nlinarith
    have hlin : η * (4 : ℝ) ^ k < 2 * (W : ℝ) + 1 := by
      nlinarith [show 0 ≤ η * (4 : ℝ) ^ k by positivity, show (0 : ℝ) ≤ 2 * (W : ℝ) + 1 by positivity]
    have h4k_lt : (4 : ℝ) ^ k < 2 * (2 * (s : ℝ) + 1) * (2 * (W : ℝ) + 1) := by
      have : (4 : ℝ) ^ k = (2 * (2 * (s : ℝ) + 1)) * (η * (4 : ℝ) ^ k) := by dsimp [η]; field_simp
      rw [this]; nlinarith [show 0 < 2 * (2 * (s : ℝ) + 1) by positivity]
    have h2k_le_4k : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by norm_num) k
    have hfinal : (2 : ℝ) ^ k ≤ 4 * (2 * (s : ℝ) + 1) * (2 * (W : ℝ) + 1) := by
      linarith [show 0 ≤ (2 * (s : ℝ) + 1) * (2 * (W : ℝ) + 1) by positivity]
    exact_mod_cast hfinal

/-- `Theorem 2` (`HNN ⊈ MAJ ◦ MAJ` specialization): any unit-weight `Depth2MAJLTFCircuit`
(`∀ g ∈ C.gates, ∀ i, |g.weights i| ≤ 1`) satisfies `2 ^ k ≤ 4 * (2 * C.gates.length + 1) * (256 * m + 1)`. -/
theorem thm2_hnn_not_in_maj_maj {m k : ℕ} (hk : 1 ≤ k) (hm : 32 * k ^ 3 ≤ m)
    (C : Depth2MAJLTFCircuit (2 * (4 * m * 16)))
    (hunit : ∀ g ∈ C.gates, ∀ i, |g.weights i| ≤ 1)
    (hC : ∀ (x : PMRow m 16) (vw : PMCol m 16),
      C.eval (List.ofFn (concatSplit (pmOmbRowMap x) (pmOmbColMap vw))) =
        ombAnd2 (4 * m * 16) (concatSplit (pmOmbRowMap x) (pmOmbColMap vw))) :
    1 ≤ C.gates.length ∧ 2 ^ k ≤ 4 * (2 * C.gates.length + 1) * (256 * m + 1) := by
  have hW : ∀ g ∈ C.gates, g.weightSum ≤ 128 * m := fun g hg => by
    have hnat : ∀ (l : List (Fin (2 * (4 * m * 16)))) (h : Fin (2 * (4 * m * 16)) → ℕ),
        (∀ i ∈ l, h i ≤ 1) → natSum l h ≤ l.length := fun l h hi => by
      induction l with
      | nil => rfl
      | cons a tl ih =>
        have hsh : ∀ (xs : List (Fin (2 * (4 * m * 16)))) init,
            xs.foldl (fun acc x => acc + h x) init = init + natSum xs h := by
          intro xs; induction xs with
          | nil => intro init; simp [natSum]
          | cons b ys ihy =>
            intro init; simp only [natSum, List.foldl_cons] at ihy ⊢
            rw [ihy (init + h b), ihy (0 + h b)]; omega
        simp only [natSum, List.foldl_cons, Nat.zero_add, List.length_cons]
        rw [hsh tl (h a)]
        have ha : h a ≤ 1 := hi a List.mem_cons_self
        have htl := ih fun b hb => hi b (List.mem_cons_of_mem a hb)
        omega
    unfold LTFGate.weightSum
    have hb : ∀ i ∈ List.finRange (2 * (4 * m * 16)), (g.weights i).natAbs ≤ 1 := fun i _ => by
      rcases abs_le.mp (hunit g hg i) with ⟨hlo, hhi⟩; omega
    exact (hnat _ _ hb).trans (by simp; omega)
  simpa [show 2 * (128 * m) = 256 * m by ring] using thm2_hnn_not_in_maj_ltf hk hm C hW hC

/-- Razborov–Sherstov depth-3 `AC^0` vs `MAJ ◦ LTF` bridge (`rs10_depth2_maj_ltf_exp_lb`). -/
theorem thm2_rs10_ac0_vs_maj_ltf {m W : ℕ} (hm : 2 ≤ m)
    (C : Depth2MAJLTFCircuit (rs10InputBits m))
    (hW : ∀ g ∈ C.gates, g.weightSum ≤ W)
    (hC : ∀ (x : RS10Row m) (vw : RS10Col m),
      C.eval (pmEncodeWord m rs10BlockBits x vw) = rs10AC0Fn m x vw) :
    ((rs10AC0Circuit m).WellFormed ∧ (rs10AC0Circuit m).depth ≤ 3 ∧
      (rs10AC0Circuit m).gates.length ≤ 4 * rs10InputBits m + m + 1) ∧
    (8 ≤ m → 2 ^ (m / 4) ≤ C.gates.length * (2 * W + 1) + 1) :=
  ⟨⟨(rs10AC0Circuit_depth3_linear_size m).1, (rs10AC0Circuit_depth3_linear_size m).2.1,
    (rs10AC0Circuit_depth3_linear_size m).2.2.2.1⟩,
    (rs10_depth2_maj_ltf_exp_lb hm C hW hC).2⟩

/-! ## Section 3: Constructive `ACC^0 ⊆ kNN_qpoly` & `ACC^0 ◦ THR ⊆ SYM ◦ MAJ ⊆ kSTAT_qpoly` Bridges -/

private def maskToAndClause (n mask : ℕ) : AndClause n :=
  ⟨maskToFinset n mask, ∅, Finset.disjoint_empty_right _⟩

private lemma countP_flatMap_replicate {α β : Type} (xs : List α) (cnt : α → ℕ) (f : α → β)
    (p : β → Bool) :
    (xs.flatMap (fun a => List.replicate (cnt a) (f a))).countP p =
      natSumList xs (fun a => if p (f a) then cnt a else 0) := by
  induction xs with
  | nil => simp [natSumList]
  | cons a tl ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_replicate, natSumList_cons, ih]

/-- `ACC^0 ⊆ kNN_qpoly` (`Beigel–Tarui` + `Theorem 7`): every well-formed `ACC0Circuit m`
(`m ≥ 2`) compiles constructively via `SymPlusCircuit` and `thm7_sym_and_kNN_general` into a
quasipolynomial-size `KNNRatRep (max n 1)` computing `C.eval (List.ofFn x)` as a subfunction. -/
theorem acc0_to_knn_qpoly {m : ℕ} (hm : 2 ≤ m) (C : ACC0Circuit m) (hwf : C.WellFormed) :
    let n := C.varCount
    let S := C.gates.length
    let d := C.depth
    let M₀ := 2 * (n + 1)
    let T := 3 * M₀
    let ℓ := Nat.log 2 (4 * T * (S + 1)) + 1
    let r := (PNP.BeigelTarui.primePowerFactors m).length
    let L := 1 + (r + 1) * d
    let W_max := max n (T * ((r + 1) * S))
    let δ_max := max (max ℓ m) 1
    let B₀ := max T 1
    let U := max (max 1 (Nat.log 2 B₀ + 1)) (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))
    ∃ (W_sp s' : ℕ) (rNN : KNNRatRep (max n 1)) (g : (Fin (max n 1) → Bool) → Bool),
      Nat.log 2 W_sp + 1 ≤ U ^ (2 ^ (L + 1) - 1) ∧
      s' ≤ W_sp ∧
      rNN.size = 6 * s' + 4 ∧
      rNN.Computes (2 * s' + 1) g ∧
      IsSubfunction (fun x : Fin n → Bool => C.eval (List.ofFn x)) g := by
  intro n S d M₀ T ℓ r L W_max δ_max B₀ U
  obtain ⟨SP, _, _, _, hlog, hsum_le, hword, _⟩ := beigelTarui_acc0_subset_symPlus hm C hwf
  let C_sa : SymAndCircuit n :=
    { clauses := SP.terms.flatMap fun t => List.replicate t.weight (maskToAndClause n t.mask)
      sym := SP.symGate }
  have heval : ∀ x : Fin n → Bool, C_sa.eval x = C.eval (List.ofFn x) := fun x => by
    let w : Word := List.ofFn x
    have hw : w.length = n := List.length_ofFn
    have hvec : wordToFinVec (n := n) w = x := by
      funext i; simp [w, wordToFinVec, OracleCircuit.lookup]
    have hsum_terms : ∀ (ts : List SymTerm),
        (∀ t ∈ ts, t.mask < 2 ^ n) →
        natSumList ts (fun t => if (maskToAndClause n t.mask).eval x then t.weight else 0) =
          evalTermSumMask n ts (wordToMask w) := by
      intro ts hwf_ts
      induction ts with
      | nil => simp [evalTermSumMask_nil, natSumList_nil]
      | cons t tl ih =>
        have ht_lt : t.mask < 2 ^ n := hwf_ts t List.mem_cons_self
        have htl := ih fun u hu => hwf_ts u (List.mem_cons_of_mem t hu)
        rw [natSumList_cons, evalTermSumMask_cons, htl]
        have hm_eq : (maskToAndClause n t.mask).eval x = monomialMask n t.mask (wordToMask w) := by
          have hmf := monomialMask_finsetToMask (maskToFinset n t.mask) w hw
          rw [finsetToMask_maskToFinset ht_lt, hvec] at hmf
          dsimp only [maskToAndClause, AndClause.eval]
          exact Bool.eq_iff_iff.mpr (by simpa using hmf.symm)
        rw [hm_eq]
    have hcnt : C_sa.clauses.countP (fun cl => cl.eval x) = evalTermSumMask n SP.terms (wordToMask w) := by
      dsimp only [C_sa]
      rw [countP_flatMap_replicate]
      exact hsum_terms SP.terms fun t ht => (SP.terms_wf t ht).1
    dsimp only [SymAndCircuit.eval]
    rw [hcnt]
    exact (hword w hw : SP.evalWord w = C.eval w)
  obtain ⟨rNN, g, hsz, hs_le, hr, hsub⟩ := thm7_sym_and_kNN_general C_sa
  have hC_len : C_sa.clauses.length ≤ SP.weightBound := by
    dsimp only [C_sa]
    have hlen_fm : ∀ (ts : List SymTerm),
        (ts.flatMap (fun t => List.replicate t.weight (maskToAndClause n t.mask))).length =
          natSumList ts (fun t => t.weight) := fun ts => by
      induction ts with
      | nil => simp [natSumList_nil]
      | cons t tl ih =>
        simp [List.flatMap_cons, List.length_append, List.length_replicate, natSumList_cons, ih]
    rw [hlen_fm]; exact hsum_le
  have heval_eq : C_sa.eval = fun x : Fin n → Bool => C.eval (List.ofFn x) := funext heval
  rw [heval_eq] at hsub
  exact ⟨SP.weightBound, _, rNN, g, hlog, hs_le.trans hC_len, hsz, hr, hsub⟩

private def symGateForm {n : ℕ} (g : SymSubGate n) (c : ℤ) : IntAffineForm n where
  weights i := 2 * (g.posMult i : ℤ) - 2 * (g.negMult i : ℤ)
  const := 2 * (g.constOnes : ℤ) + 2 * (∑ i : Fin n, (g.negMult i : ℤ)) + c

private lemma symGateForm_eval {n : ℕ} (g : SymSubGate n) (c : ℤ) (x : Fin n → Bool) :
    (symGateForm g c).eval x = 2 * (g.evalSum x : ℤ) + c := by
  unfold IntAffineForm.eval symGateForm SymSubGate.evalSum
  dsimp only
  push_cast
  have hpair : (∑ i : Fin n, (2 * (g.posMult i : ℤ) - 2 * (g.negMult i : ℤ)) * boolToInt (x i)) +
      2 * (∑ i : Fin n, (g.negMult i : ℤ)) =
      2 * ∑ i : Fin n,
        ((if x i = true then (g.posMult i : ℤ) else 0) +
         (if (!x i) = true then (g.negMult i : ℤ) else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> simp [boolToInt]
  linarith

private def symGateGeForm {n : ℕ} (g : SymSubGate n) (t : ℕ) : IntAffineForm n :=
  symGateForm g (-(2 * (t : ℤ)))

private def symGateLeForm {n : ℕ} (g : SymSubGate n) (t : ℕ) : IntAffineForm n where
  weights i := -(symGateForm g 0).weights i
  const := 2 * (t : ℤ) - (symGateForm g 0).const

private lemma symGateGeLe_eval {n : ℕ} (g : SymSubGate n) (t : ℕ) (x : Fin n → Bool) :
    (0 ≤ (symGateGeForm g t).eval x ↔ t ≤ g.evalSum x) ∧
    (0 ≤ (symGateLeForm g t).eval x ↔ g.evalSum x ≤ t) := by
  have hge : (symGateGeForm g t).eval x = 2 * (g.evalSum x : ℤ) - 2 * (t : ℤ) := by
    dsimp [symGateGeForm]; rw [symGateForm_eval]; ring
  have hle : (symGateLeForm g t).eval x = 2 * (t : ℤ) - 2 * (g.evalSum x : ℤ) := by
    have h0 := symGateForm_eval g 0 x
    unfold IntAffineForm.eval at h0 ⊢
    dsimp only [symGateLeForm]
    simp_rw [neg_mul, Finset.sum_neg_distrib]; linarith
  rw [hge, hle]; constructor <;> omega

private lemma symGateGeLe_boundedBy {n : ℕ} (g : SymSubGate n) {t : ℕ} (ht : t ≤ g.wireCount) :
    (symGateGeForm g t).BoundedBy (4 * (g.wireCount : ℤ)) ∧
    (symGateLeForm g t).BoundedBy (4 * (g.wireCount : ℤ)) := by
  have hsum_le : (∑ i : Fin n, ((g.posMult i : ℤ) + (g.negMult i : ℤ))) ≤ g.wireCount := by
    unfold SymSubGate.wireCount; push_cast; linarith [Int.natCast_nonneg g.constOnes]
  have hneg_le : (∑ i : Fin n, (g.negMult i : ℤ)) ≤ g.wireCount := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum_le
    linarith [Int.natCast_nonneg (g.posMult i)]
  have hw_bnd : ∀ i : Fin n, |2 * (g.posMult i : ℤ) - 2 * (g.negMult i : ℤ)| ≤ 4 * (g.wireCount : ℤ) :=
    fun i => by
      have hi_le : (g.posMult i : ℤ) + (g.negMult i : ℤ) ≤
          ∑ j : Fin n, ((g.posMult j : ℤ) + (g.negMult j : ℤ)) :=
        Finset.single_le_sum (f := fun j => (g.posMult j : ℤ) + (g.negMult j : ℤ))
          (fun j _ => by positivity) (Finset.mem_univ i)
      have hp0 : 0 ≤ (g.posMult i : ℤ) := by positivity
      have hn0 : 0 ≤ (g.negMult i : ℤ) := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hconst_b : 2 * (g.constOnes : ℤ) + 2 * (∑ i : Fin n, (g.negMult i : ℤ)) ≤
      2 * (g.wireCount : ℤ) := by
    have : (g.constOnes : ℤ) + (∑ i : Fin n, ((g.posMult i : ℤ) + (g.negMult i : ℤ))) =
        g.wireCount := by
      unfold SymSubGate.wireCount; push_cast; rfl
    have hsum_pos_nn : 0 ≤ ∑ i : Fin n, (g.posMult i : ℤ) :=
      Finset.sum_nonneg fun i _ => by positivity
    rw [Finset.sum_add_distrib] at this
    linarith
  have hpos : 0 ≤ 2 * (g.constOnes : ℤ) + 2 * (∑ i : Fin n, (g.negMult i : ℤ)) := by
    have hneg_nn : 0 ≤ ∑ i : Fin n, (g.negMult i : ℤ) := Finset.sum_nonneg fun i _ => by positivity
    linarith [Int.natCast_nonneg g.constOnes]
  have ht' : (t : ℤ) ≤ g.wireCount := by exact_mod_cast ht
  have ht0 : 0 ≤ (t : ℤ) := by positivity
  refine ⟨⟨hw_bnd, ?_⟩, ⟨fun i => by dsimp [symGateLeForm, symGateForm]; rw [abs_neg]; exact hw_bnd i, ?_⟩⟩
  · dsimp [symGateGeForm, symGateForm]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · dsimp [symGateLeForm, symGateForm]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma countP_eq_of_nodup_filter_range (w s : ℕ) (p : ℕ → Bool) (hs : s ≤ w) :
    ((List.range (w + 1)).filter p).countP (fun t => decide (s = t)) = if p s then 1 else 0 := by
  have hnodup : ((List.range (w + 1)).filter p).Nodup := List.nodup_range.filter p
  have hs_range : s ∈ List.range (w + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hs)
  by_cases hps : p s = true
  · rw [hps]; simp only [↓reduceIte]
    have hmem : s ∈ (List.range (w + 1)).filter p := List.mem_filter.mpr ⟨hs_range, hps⟩
    generalize hl : (List.range (w + 1)).filter p = l at hnodup hmem
    clear hs_range hps hs hl
    induction l with
    | nil => cases hmem
    | cons a tl ih =>
      obtain ⟨ha_notin, htl⟩ := List.nodup_cons.mp hnodup
      rw [List.countP_cons]
      rcases List.mem_cons.mp hmem with rfl | htl_m
      · have hz : tl.countP (fun t => decide (s = t)) = 0 :=
          List.countP_eq_zero.mpr fun t ht => by
            have hne : s ≠ t := fun h => ha_notin (h ▸ ht)
            simp [hne]
        simp [hz]
      · have hne : s ≠ a := fun h => ha_notin (h ▸ htl_m)
        simp [hne, ih htl htl_m]
  · simp only [hps, Bool.false_eq_true, ↓reduceIte]
    exact List.countP_eq_zero.mpr fun t ht heq => by
      have hm := (List.mem_filter.mp ht).2
      rw [← decide_eq_true_eq.mp heq] at hm; exact absurd hm hps

/-- Constructive depth/type conversion `SYM ◦ SYM → SYM ◦ MAJ`: compiles any `SS : SymSymCircuit n`
into an equivalent `SymMajCircuit n` (`size ≤ 2 * (SS.wireCount + SS.bottom.length)`, weights
`≤ 4 * SS.wireCount`). -/
theorem symSym_to_symMaj {n : ℕ} (SS : SymSymCircuit n) :
    ∃ C : SymMajCircuit n,
      C.size ≤ 2 * (SS.wireCount + SS.bottom.length) ∧
      C.WeightBoundedBy (4 * (SS.wireCount : ℤ)) ∧
      C.eval = SS.eval := by
  let activeT (g : SymSubGate n) : List ℕ := (List.range (g.wireCount + 1)).filter g.symFn
  let gateList (g : SymSubGate n) : List (IntAffineForm n) :=
    (activeT g).flatMap fun t => [symGateGeForm g t, symGateLeForm g t]
  let totalShift : ℕ := (SS.bottom.map fun g => (activeT g).length).sum
  let C : SymMajCircuit n :=
    { gates := SS.bottom.flatMap gateList
      sym := fun c => SS.topSym (c - totalShift) }
  have hgate_len : ∀ g : SymSubGate n, (gateList g).length = 2 * (activeT g).length := fun g => by
    dsimp [gateList]; induction activeT g with | nil => simp | cons a tl ih => simp [ih]; omega
  have hact_le : ∀ g : SymSubGate n, (activeT g).length ≤ g.wireCount + 1 := fun g =>
    (List.length_filter_le _ _).trans_eq List.length_range
  have hsum_act_le : totalShift ≤ SS.wireCount + SS.bottom.length := by
    dsimp [totalShift]; unfold SymSymCircuit.wireCount
    have hgen : ∀ gs : List (SymSubGate n),
        (gs.map fun g => (activeT g).length).sum ≤
          gs.length + (gs.map SymSubGate.wireCount).sum := fun gs => by
      induction gs with
      | nil => simp
      | cons g tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := hact_le g; omega
    have := hgen SS.bottom; omega
  have hC_sz : C.size ≤ 2 * (SS.wireCount + SS.bottom.length) := by
    dsimp [C, SymMajCircuit.size]
    have hfm : (SS.bottom.flatMap gateList).length = 2 * totalShift := by
      dsimp [totalShift]; induction SS.bottom with
      | nil => simp
      | cons g tl ih => simp [List.flatMap_cons, List.length_append, hgate_len g, ih]; omega
    rw [hfm]; omega
  have hW : C.WeightBoundedBy (4 * (SS.wireCount : ℤ)) := by
    intro L hL; simp only [C, List.mem_flatMap, gateList, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with ⟨g, hg, t, ht, rfl | rfl⟩
    · have ht_le : t ≤ g.wireCount := by
        dsimp [activeT] at ht; exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp ht).1)
      have hwg : g.wireCount ≤ SS.wireCount := SS.bottom_wireCount_le.2 g hg
      exact (symGateGeLe_boundedBy g ht_le).1.mono (by exact_mod_cast Nat.mul_le_mul_left 4 hwg)
    · have ht_le : t ≤ g.wireCount := by
        dsimp [activeT] at ht; exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp ht).1)
      have hwg : g.wireCount ≤ SS.wireCount := SS.bottom_wireCount_le.2 g hg
      exact (symGateGeLe_boundedBy g ht_le).2.mono (by exact_mod_cast Nat.mul_le_mul_left 4 hwg)
  refine ⟨C, hC_sz, hW, funext fun x => ?_⟩
  have hgate_cnt : ∀ g : SymSubGate n,
      (gateList g).countP (fun L => decide (0 ≤ L.eval x)) =
        (activeT g).length + (if g.eval x then 1 else 0) := fun g => by
    have hts : ∀ ts : List ℕ,
        (ts.flatMap fun t => [symGateGeForm g t, symGateLeForm g t]).countP (fun L => decide (0 ≤ L.eval x)) =
          ts.length + ts.countP (fun t => decide (g.evalSum x = t)) := fun ts => by
      induction ts with
      | nil => simp
      | cons t tl ih =>
        rw [List.flatMap_cons, List.countP_append, ih]
        simp only [List.countP_cons, List.countP_nil, List.length_cons, Nat.zero_add]
        have h1 := (symGateGeLe_eval g t x).1; have h2 := (symGateGeLe_eval g t x).2
        by_cases hge : t ≤ g.evalSum x <;> by_cases hle : g.evalSum x ≤ t
        · have heq : g.evalSum x = t := by omega
          simp [h1.mpr hge, h2.mpr hle, heq]; omega
        · have hne : g.evalSum x ≠ t := by omega
          simp [h1.mpr hge, mt h2.mp hle, hne]; omega
        · have hne : g.evalSum x ≠ t := by omega
          simp [mt h1.mp hge, h2.mpr hle, hne]; omega
        · omega
    dsimp [gateList]; rw [hts (activeT g)]
    congr 1; dsimp [activeT, SymSubGate.eval]
    exact countP_eq_of_nodup_filter_range g.wireCount (g.evalSum x) g.symFn (g.evalSum_le_wireCount x)
  have htot_cnt : C.gates.countP (fun L => decide (0 ≤ L.eval x)) =
      totalShift + SS.bottom.countP (fun g => g.eval x) := by
    dsimp [C, totalShift]
    induction SS.bottom with
    | nil => simp
    | cons g tl ih =>
      rw [List.flatMap_cons, List.countP_append, hgate_cnt g, ih, List.map_cons, List.sum_cons,
        List.countP_cons]
      cases g.eval x <;> simp <;> omega
  dsimp only [C, SymMajCircuit.eval, SymSymCircuit.eval]
  rw [htot_cnt, Nat.add_sub_cancel_left]

/-- Constructive `Williams14` + `DPR24` bridge (`ACC^0 ◦ THR ⊆ SYM ◦ SYM ⊆ SYM ◦ MAJ ⊆ kSTAT_qpoly`):
compiles any well-formed `ACC0ThrCircuit m` (`m ≥ 2`, depth `≤ d`, `n = C.varCount`) into a
quasipolynomial-size `KStatSingleRep n`, balanced `KStatRep n`, tie-free `KNNRatRep (n + 1)`
with `HasCommonDenomBound`, and `KHNNRep dim` (`ComputesOnSub`). -/
theorem acc0Thr_to_kstat_and_knn_qpoly {m : ℕ} (hm : 2 ≤ m) (n d : ℕ)
    (C : ACC0ThrCircuit m) (hwf : C.WellFormed) (hvc : C.varCount = n) (hd : C.depth ≤ d) :
    let f : (Fin n → Bool) → Bool := fun x => C.eval (List.ofFn x)
    let K := PNP.Williams14ACC0ThrToSymSymCore.williamsSubK n
    let D_bt := PNP.Williams14ACC0ThrToSymSymCore.williamsBTDeg m d (C.thrLayer.length * (2 * K))
      (C.thrLayer.length * PNP.Williams14ACC0ThrToSymSymCore.claTotalGates K + C.top.gates.length) 1
    ∃ (W_sp s_maj W_maj : ℕ),
      Nat.log 2 W_sp + 1 ≤ D_bt ∧
      s_maj ≤ 2 * (W_sp * ((2 * n * (n + 1) + 1) ^ D_bt + 2)) ∧
      W_maj ≤ 4 * (W_sp * ((2 * n * (n + 1) + 1) ^ D_bt + 1)) ∧
      (∃ (rk : KStatSingleRep n), rk.termCount = 2 * s_maj + 1 ∧ rk.Computes (s_maj + 1) f) ∧
      (∃ (r2 : KStatRep n), r2.termCount = 4 * s_maj + 2 ∧ r2.Computes (s_maj + 1) (s_maj + 1) f) ∧
      (∃ (rNN : KNNRatRep (n + 1)) (g : (Fin (n + 1) → Bool) → Bool),
        rNN.size ≤ 2 * (4 * s_maj + 2) ∧ rNN.Computes (2 * (s_maj + 1) - 1) g ∧ IsSubfunction f g) ∧
      (∃ (dim : ℕ) (rHNN : KHNNRep dim) (v : Fin dim → SubstCoord n),
        rHNN.size ≤ 2 * (4 * s_maj + 2) ∧ rHNN.ComputesOnSub (2 * (s_maj + 1) - 1) v f) := by
  intro f K D_bt
  obtain ⟨SS, W_sp, hlog, hbl, hwc, hev⟩ := williams14_acc0_thr_to_sym_sym hm n d C hwf hvc hd
  obtain ⟨CM, hCM_sz, hCM_W, hCM_ev⟩ := symSym_to_symMaj SS
  have hCM_ev_f : CM.eval = f := by
    rw [hCM_ev]; funext x
    have hw : (List.ofFn x : Word).length = n := List.length_ofFn
    have hvec : wordToFinVec (n := n) (List.ofFn x) = x := by
      funext i; simp [wordToFinVec, OracleCircuit.lookup]
    have h1 := hev (List.ofFn x) hw
    dsimp [SymSymCircuit.evalWord] at h1; rwa [hvec] at h1
  have hW_cm : CM.WeightBoundedBy ((4 * SS.wireCount : ℕ) : ℤ) := by
    simpa [Nat.cast_mul] using hCM_W
  obtain ⟨⟨rs, hrs_tc, _, hrs_c⟩, ⟨r2, hr2_tc, hr2_W, hr2_c⟩⟩ := thm6_sym_maj_kstat CM hW_cm
  rw [hCM_ev_f] at hrs_c hr2_c
  obtain ⟨rNN, g, hrNN_sz, _, hrNN_c, hrNN_sub⟩ := (thm4_kNN_closure_iff_kstat f).2 r2 hr2_W hr2_c
  obtain ⟨rHNN, v, hrHNN_sz, hrHNN_c⟩ := (thm4_kHNN_closure_poly_iff_kstat f).2 r2 hr2_W hr2_c
  have hsz_ub : CM.gates.length ≤ 2 * (W_sp * ((2 * n * (n + 1) + 1) ^ D_bt + 2)) := by
    have h1 : CM.size ≤ 2 * (SS.wireCount + SS.bottom.length) := hCM_sz
    have h2 : SS.wireCount + SS.bottom.length ≤ W_sp * ((2 * n * (n + 1) + 1) ^ D_bt + 2) := by
      calc SS.wireCount + SS.bottom.length
          ≤ W_sp * ((2 * n * (n + 1) + 1) ^ D_bt + 1) + W_sp := Nat.add_le_add hwc hbl
        _ = W_sp * ((2 * n * (n + 1) + 1) ^ D_bt + 2) := by ring
    exact h1.trans (Nat.mul_le_mul_left 2 h2)
  have hW_ub : 4 * SS.wireCount ≤ 4 * (W_sp * ((2 * n * (n + 1) + 1) ^ D_bt + 1)) :=
    Nat.mul_le_mul_left 4 hwc
  refine ⟨W_sp, CM.gates.length, 4 * SS.wireCount, hlog, hsz_ub, hW_ub,
    ⟨rs, hrs_tc, hrs_c⟩, ⟨r2, hr2_tc, hr2_c⟩,
    ⟨rNN, g, by simpa [hr2_tc] using hrNN_sz, by simpa using hrNN_c, hrNN_sub⟩,
    ⟨_, rHNN, v, by simpa [hr2_tc] using hrHNN_sz, by simpa using hrHNN_c⟩⟩

end PNP.DPR24LowerBoundsAndSeparations
