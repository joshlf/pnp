/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFS86CommClassTaxonomyCore
import PNP.BeigelPerceptronOrderDegreeCore
import PNP.Depth3ThresholdCircuitCore
import PNP.RS10ForsterSignRankCore
import PNP.SherstovApproxDegreeDualCore
import PNP.ThresholdAndNaturalProofsFrontier
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chattopadhyay–Mande Equality Decision Lists: Sign-Rank, `THR ∘ MAJ ⊊ THR ∘ THR`, & `P^{MA^{cc}} ⊈ UPP^{cc}`

This module formalizes the core results of Arkadev Chattopadhyay and Nikhil S. Mande, *"A Short
List of Equalities Induces Large Sign-Rank"* (*SIAM J. Comput.* 51(3):820–848, 2022,
`doi:10.1137/19m1271348`; preliminary version *FOCS 2018*, `doi:10.1109/focs.2018.00014`;
ECCC `TR17-083`), unconditionally in Lean 4 using only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Equality Decision List `EDL_{ℓ, m}` (`Section 1`):**
   - Defines `edlWord ℓ m` (`OMB_ℓ ∘ NOR_m`) and the two-party equality decision list
     `edlFn ℓ m x y = OMB_ℓ(EQ_m(x_0, y_0), ..., EQ_m(x_{ℓ-1}, y_{ℓ-1}))`, together with exact
     equivalence `edlFn ℓ m x y = edlWord ℓ m (x ⊕ y)`.
   - Provides the concrete `decide`-verified witness `edl32_witness` on `EDL_{3, 2}`.
2. **XOR Matrix Spectrum & Hahn–Banach Sign-Rank Duality (`Section 2`):**
   - Proves exact operator norm bound `xorMatrix_opNorm_le` (`‖(x, y) ↦ ψ(x ⊕ y)‖_op ≤ max_S |∑ ψ χ_S|`)
     and the XOR Hahn–Banach sign-rank duality theorem `xor_signRank_lb_of_l1_expectation_bound`
     bridging `PNP.RS10ForsterSignRankCore.{signRank_spec, rs10_theorem_2_1_signRank_lb}`.
3. **Unrestricted-Degree `L¹` Bound & `2^{Ω(n^{1/4})}` Sign-Rank Lower Bound (`Section 3`):**
   - Averages any `ℓ₁`-Fourier-bounded sign-agreeing witness `Q` over block fibers to `Q̄(z)` in
     the `{1, -δ}` basis (`δ = 1 / (2^m - 1)`), proving `2^{-N} ∑ |Q| ≤ Q̄(0^ℓ) + ℓ / 2^m`.
   - Uses a parity-preserving random pair-subset restriction `U' ⊆ Fin (ℓ / 2)` (`bad_pairSubset_count_le`)
     and an additive-error extension of Beigel's step amplification (`beigel_omb_approx_weight_degree_lb`
     via `BeigelPerceptronOrderDegreeCore.beigel_univariate_step_amp`) to prove
     `Q̄(0^ℓ) ≤ 5 (δ^t + 2^{-5t}) + 3^{-t}`.
   - Derives **`edl_signRank_exp_lb`**: for every `t ≥ 1`, `EDL_{ℓ(t), m(t)}` on `N(t) ≤ 423936 t^4`
     bits per party has `2 ^ t ≤ signRank (sgnMatrix (edlFn (cmEll t) (cmWidth t)))`,
     yielding `2^{Ω(N^{1/4})}`.
4. **`THR ∘ MAJ ⊊ THR ∘ THR` Depth-2 Threshold Separation (`Section 4`):**
   - Exhibits an explicit `2 ℓ`-bottom-gate `Depth2ThrThrCircuit` (`edlThrThrCircuit ℓ m`) computing
     `edlFn ℓ m` (`edl_in_thr_of_thr`, linear size in `N`).
   - Proves any `Depth2ThrMajCircuit` of size `s` and bottom weight sum `≤ W` satisfies
     `signRank ≤ s (2 W + 1) + 1`, and bridges live `Depth3ThresholdCircuitCore.Depth3Circuit`
     (`BottomFaninLe 1`, covering `IsMajMajAnd`) via `depth3_maj_fanin1_signRank_le`, separating
     `THR ∘ MAJ ⊊ THR ∘ THR` (`thr_maj_strict_subset_thr_thr`).
5. **`P^{MA^{cc}} ⊈ UPP^{cc}` Communication Class Separation (`Section 5`):**
   - Formalizes `MAOracleCommProtocol` and `InPMACC`, proves `edlFamily ∈ P^{MA^{cc}}` via
     `O(log N)` binary search querying `HasMACost _ (Nat.clog 2 (ℓ + 1)) 2` equality-OR oracles
     (`edlFamily_in_p_ma_cc`), and rules out `UPP^{cc}` via Paturi–Simon (`edlFamily_not_in_uppcc`).
-/

set_option autoImplicit false

namespace PNP.ChattopadhyayMandeEqualitySignRankCore

open scoped BigOperators
open Matrix
open PNP.BFS86CommClassTaxonomyCore
open PNP.BeigelPerceptronOrderDegreeCore
open PNP.CommunicationComplexityClassesCore
open PNP.Depth3ThresholdCircuitCore
open PNP.DeterministicQueryLiftingCore
open PNP.RS10ForsterSignRankCore
open PNP.SherstovApproxDegreeDualCore
open PNP.ThresholdAndNaturalProofsFrontier

/-! ## Section 1: Equality Decision List `EDL_{ℓ, m}` & Concrete `EDL_{3, 2}` Witness -/

/-- Blockwise equivalence `(Fin ℓ × Fin m) ≃ Fin (ℓ * m)` used to flatten `ℓ` blocks of `m` bits. -/
def blockIdxEquiv (ℓ m : ℕ) (hm : 0 < m) : (Fin ℓ × Fin m) ≃ Fin (ℓ * m) where
  toFun p := ⟨p.1.val * m + p.2.val, by
    calc p.1.val * m + p.2.val
        < p.1.val * m + m := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * m := (Nat.succ_mul _ _).symm
      _ ≤ ℓ * m := Nat.mul_le_mul_right m p.1.isLt⟩
  invFun q :=
    (⟨q.val / m, Nat.div_lt_of_lt_mul (Nat.mul_comm ℓ m ▸ q.isLt)⟩,
     ⟨q.val % m, Nat.mod_lt q.val hm⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_comm p.1.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm p.1.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv q := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm (q.val / m) m]
    exact Nat.div_add_mod q.val m

/-- Block `i : Fin ℓ` extracted from a flattened word `w : Fin (ℓ * m) → Bool`. -/
def blockSlice {ℓ m : ℕ} (hm : 0 < m) (w : Fin (ℓ * m) → Bool) (i : Fin ℓ) : Fin m → Bool :=
  fun j => w (blockIdxEquiv ℓ m hm (i, j))

/-- Flatten blockwise inputs `x : Fin ℓ → Fin m → Bool` to a single word `Fin (ℓ * m) → Bool`. -/
def flattenBlocks {ℓ m : ℕ} (hm : 0 < m) (x : Fin ℓ → Fin m → Bool) : Fin (ℓ * m) → Bool :=
  fun q => let p := (blockIdxEquiv ℓ m hm).symm q; x p.1 p.2

/-- Unflatten a word `Fin (ℓ * m) → Bool` back into `ℓ` blocks of `m` bits. -/
def unflattenBlocks {ℓ m : ℕ} (hm : 0 < m) (w : Fin (ℓ * m) → Bool) : Fin ℓ → Fin m → Bool :=
  blockSlice hm w

/-- `blockSlice` and `flattenBlocks` form an equivalence `(Fin ℓ → Fin m → Bool) ≃ (Fin (ℓ * m) → Bool)`. -/
def blockWordEquiv (ℓ m : ℕ) (hm : 0 < m) : (Fin ℓ → Fin m → Bool) ≃ (Fin (ℓ * m) → Bool) where
  toFun := flattenBlocks hm
  invFun := unflattenBlocks hm
  left_inv x := by
    funext i j
    simp [unflattenBlocks, blockSlice, flattenBlocks]
  right_inv w := by
    funext q
    simp [flattenBlocks, unflattenBlocks, blockSlice]

/-- All-zeros block predicate `NOR_m(v) = true ↔ ∀ j, v j = false`. -/
def norBool (m : ℕ) (v : Fin m → Bool) : Bool :=
  decide (∀ j : Fin m, v j = false)

/-- `norBool m v = true` iff `v = fun _ => false`. -/
theorem norBool_eq_true_iff {m : ℕ} (v : Fin m → Bool) :
    norBool m v = true ↔ v = fun _ => false := by
  simp only [norBool, decide_eq_true_eq]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

/-- Unary XOR-view of the Equality Decision List `EDL_{ℓ, m}`: `OMB_ℓ(NOR_m(w_0), ..., NOR_m(w_{ℓ-1}))`. -/
def edlWord (ℓ m : ℕ) (hm : 0 < m) (w : Fin (ℓ * m) → Bool) : Bool :=
  ombBool ℓ (fun i => norBool m (blockSlice hm w i))

/-- Two-party Equality Decision List `EDL_{ℓ, m}`: returns the parity of the largest block index
`i < ℓ` where Alice and Bob hold equal `m`-bit blocks `x i = y i`, or `false` if all blocks differ. -/
def edlFn (ℓ m : ℕ) (x y : Fin ℓ → Fin m → Bool) : Bool :=
  ombBool ℓ (fun i => decide (x i = y i))

/-- Exact XOR representation of `edlFn`: `edlFn ℓ m x y = edlWord ℓ m hm (x' ⊕ y')`. -/
theorem edlFn_eq_edlWord_xor {ℓ m : ℕ} (hm : 0 < m) (x y : Fin ℓ → Fin m → Bool) :
    edlFn ℓ m x y =
      edlWord ℓ m hm (fun q => xor (flattenBlocks hm x q) (flattenBlocks hm y q)) := by
  dsimp only [edlFn, edlWord]
  congr 1
  funext i
  rw [Bool.eq_iff_iff, decide_eq_true_eq, norBool_eq_true_iff]
  constructor
  · intro hxy
    funext j
    simp [blockSlice, flattenBlocks, hxy]
  · intro h0
    funext j
    have hj := congrFun h0 j
    simp only [blockSlice, flattenBlocks, Equiv.symm_apply_apply] at hj
    cases hx : x i j <;> cases hy : y i j <;> simp_all

/-- Concrete `decide`-verified witness on `EDL_{3, 2}` checking all-unequal (`false`),
odd-max-match `i = 1` (`true`), even-max-match `i = 2` (`false`), and even-max-match `i = 0` (`false`). -/
theorem edl32_witness :
    edlFn 3 2 (fun _ _ => false) (fun _ _ => true) = false ∧
    edlFn 3 2 (fun i _ => decide (i.val = 1))
      (fun i j => if i.val = 1 then true else decide (j.val = 0)) = true ∧
    edlFn 3 2 (fun _ _ => false) (fun _ _ => false) = false ∧
    edlFn 3 2 (fun i _ => decide (i.val = 0))
      (fun i j => if i.val = 0 then true else decide (j.val = 0)) = false := by
  decide

/-! ## Section 2: XOR Matrix Spectrum & Hahn–Banach Sign-Rank Duality -/

/-- Parseval identity in finite dot-product form for Walsh transforms on `Fin N → Bool`. -/
private theorem walsh_dotProduct_parseval {N : ℕ} (u : (Fin N → Bool) → ℝ) :
    (∑ S : Finset (Fin N), (∑ x : Fin N → Bool, u x * walshChi S x) ^ 2) =
      ((2 ^ N : ℕ) : ℝ) * dotProduct u u := by
  have h1 := parseval_identity u
  have heq : (∑ S : Finset (Fin N), fourierCoeff u S ^ 2) =
      (((2 ^ N : ℕ) : ℝ)⁻¹) ^ 2 *
        ∑ S : Finset (Fin N), (∑ x : Fin N → Bool, u x * walshChi S x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [fourierCoeff]; ring
  rw [heq] at h1
  have hne : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp only [dotProduct]
  simp_rw [sq] at h1 ⊢
  field_simp [hne] at h1 ⊢
  linarith

/-- **Operator Norm Bound for Any Real XOR Matrix (`xorMatrix_opNorm_le`):**
For any `ψ : (Fin N → Bool) → ℝ`, the XOR matrix `Ψ(x, y) := ψ(x ⊕ y)` has operator norm
`‖Ψ‖_op ≤ S_op` whenever `|∑ w, ψ w * χ_S w| ≤ S_op` for every `S : Finset (Fin N)`. -/
theorem xorMatrix_opNorm_le {N : ℕ} (ψ : (Fin N → Bool) → ℝ) {S_op : ℝ} (hS_nn : 0 ≤ S_op)
    (hspec : ∀ S : Finset (Fin N), |∑ w : Fin N → Bool, ψ w * walshChi S w| ≤ S_op) :
    HasOpNormLe (fun x y : Fin N → Bool => ψ (fun i => xor (x i) (y i))) S_op := by
  intro u v
  let Ψ : Matrix (Fin N → Bool) (Fin N → Bool) ℝ := fun x y => ψ (fun i => xor (x i) (y i))
  have hexp : dotProduct u (Ψ *ᵥ v) =
      ∑ S : Finset (Fin N), fourierCoeff ψ S *
        ((∑ x : Fin N → Bool, u x * walshChi S x) * (∑ y : Fin N → Bool, v y * walshChi S y)) := by
    have hpt : ∀ x y : Fin N → Bool, ψ (fun i => xor (x i) (y i)) =
        ∑ S : Finset (Fin N), fourierCoeff ψ S * (walshChi S x * walshChi S y) := fun x y => by
      rw [fourier_expansion ψ (fun i => xor (x i) (y i))]
      exact Finset.sum_congr rfl fun S _ => by rw [walshChi_xor]
    dsimp only [dotProduct, Matrix.mulVec, Ψ]
    calc
      ∑ x, u x * ∑ y, ψ (fun i => xor (x i) (y i)) * v y
        = ∑ x, ∑ y, ∑ S : Finset (Fin N),
            fourierCoeff ψ S * ((u x * walshChi S x) * (v y * walshChi S y)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hpt x y, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun S _ => by ring
      _ = ∑ x, ∑ S : Finset (Fin N), ∑ y,
            fourierCoeff ψ S * ((u x * walshChi S x) * (v y * walshChi S y)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ S : Finset (Fin N), ∑ x, ∑ y,
            fourierCoeff ψ S * ((u x * walshChi S x) * (v y * walshChi S y)) := Finset.sum_comm
      _ = ∑ S : Finset (Fin N), fourierCoeff ψ S *
            ((∑ x, u x * walshChi S x) * (∑ y, v y * walshChi S y)) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hexp]
  let a : Finset (Fin N) → ℝ := fun S => |∑ x : Fin N → Bool, u x * walshChi S x|
  let b : Finset (Fin N) → ℝ := fun S => |∑ y : Fin N → Bool, v y * walshChi S y|
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Finset (Fin N))) a b
  have ha_sq : (∑ S : Finset (Fin N), a S ^ 2) = ((2 ^ N : ℕ) : ℝ) * dotProduct u u := by
    simp only [a, sq_abs]; exact walsh_dotProduct_parseval u
  have hb_sq : (∑ S : Finset (Fin N), b S ^ 2) = ((2 ^ N : ℕ) : ℝ) * dotProduct v v := by
    simp only [b, sq_abs]; exact walsh_dotProduct_parseval v
  rw [ha_sq, hb_sq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hcs
  have hS_scale : ∀ S : Finset (Fin N), |fourierCoeff ψ S| ≤ S_op / ((2 ^ N : ℕ) : ℝ) := fun S => by
    rw [fourierCoeff, abs_mul, abs_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hspec S) (by positivity)
  have h2sq : Real.sqrt ((2 ^ N : ℕ) : ℝ) * Real.sqrt ((2 ^ N : ℕ) : ℝ) = ((2 ^ N : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hpos : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    |∑ S : Finset (Fin N), fourierCoeff ψ S *
        ((∑ x, u x * walshChi S x) * (∑ y, v y * walshChi S y))|
      ≤ ∑ S : Finset (Fin N), |fourierCoeff ψ S *
          ((∑ x, u x * walshChi S x) * (∑ y, v y * walshChi S y))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S : Finset (Fin N), (S_op / ((2 ^ N : ℕ) : ℝ)) * (a S * b S) := by
          refine Finset.sum_le_sum fun S _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hS_scale S) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (S_op / ((2 ^ N : ℕ) : ℝ)) * ∑ S : Finset (Fin N), a S * b S := (Finset.mul_sum _ _ _).symm
    _ ≤ (S_op / ((2 ^ N : ℕ) : ℝ)) *
          ((Real.sqrt ((2 ^ N : ℕ) : ℝ) * Real.sqrt (dotProduct u u)) *
            (Real.sqrt ((2 ^ N : ℕ) : ℝ) * Real.sqrt (dotProduct v v))) :=
          mul_le_mul_of_nonneg_left hcs (div_nonneg hS_nn (by positivity))
    _ = (S_op / ((2 ^ N : ℕ) : ℝ)) *
          ((Real.sqrt ((2 ^ N : ℕ) : ℝ) * Real.sqrt ((2 ^ N : ℕ) : ℝ)) *
            (Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v))) := by ring
    _ = S_op * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
          rw [h2sq]; field_simp [hpos]

private theorem strongDual_pi_apply_cm {α : Type} [Fintype α] [DecidableEq α]
    (L : StrongDual ℝ (α → ℝ)) (g : α → ℝ) :
    L g = ∑ x : α, L (Pi.single x 1) * g x := by
  have hg : g = ∑ x : α, g x • Pi.single x (1 : ℝ) := by
    ext y; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hg]
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- **XOR Hahn–Banach Sign-Rank Duality (`xor_signRank_lb_of_l1_expectation_bound`):**
Let `f : (Fin N → Bool) → Bool` and let `M(x, y) = sgn(f(x ⊕ y))`. If every `Q : (Fin N → Bool) → ℝ`
that agrees in sign with `sgnFn f` everywhere (`∀ w, 0 ≤ sgn (f w) * Q w`) and has Fourier `ℓ₁`
norm `∑ S, |fourierCoeff Q S| ≤ 1` satisfies `2^{-N} ∑ w, |Q w| ≤ C` (`0 < C`), then for every
`0 < B < C⁻¹`, `B ≤ (signRank (sgnMatrix (fun x y => f (x ⊕ y))) : ℝ)` — proved via Hahn–Banach
separation (`geometric_hahn_banach_compact_closed`) and `RS10ForsterSignRankCore.rs10_theorem_2_1_signRank_lb`. -/
theorem xor_signRank_lb_of_l1_expectation_bound {N : ℕ} (f : (Fin N → Bool) → Bool)
    {C B : ℝ} (hC : 0 < C) (hB_pos : 0 < B) (hBC : B < C⁻¹)
    (hdual : ∀ Q : (Fin N → Bool) → ℝ,
      (∀ w, 0 ≤ sgn (f w) * Q w) →
      (∑ S : Finset (Fin N), |fourierCoeff Q S|) ≤ 1 →
      ((2 ^ N : ℕ) : ℝ)⁻¹ * ∑ w : Fin N → Bool, |Q w| ≤ C) :
    B ≤ (signRank (sgnMatrix (fun x y : Fin N → Bool => f (fun i => xor (x i) (y i)))) : ℝ) := by
  let W := Fin N → Bool
  let E := W → ℝ
  let S_idx := Finset (Fin N)
  let I_box : Set (S_idx → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  let synth : (S_idx → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c w => ((2 ^ N : ℕ) : ℝ)⁻¹ * ∑ S : S_idx, c S * walshChi S w
      map_add' := fun c₁ c₂ => funext fun w => by
        dsimp [Pi.add_apply]
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib, mul_add]
        rfl
      map_smul' := fun a c => funext fun w => by
        change ((2 ^ N : ℕ) : ℝ)⁻¹ * ∑ S : S_idx, (a * c S) * walshChi S w =
          a * (((2 ^ N : ℕ) : ℝ)⁻¹ * ∑ S : S_idx, c S * walshChi S w)
        simp_rw [mul_assoc, ← Finset.mul_sum]; ring }
  have hsynth_cont : Continuous synth :=
    continuous_pi fun _ => continuous_const.mul
      (continuous_finsetSum _ fun S _ => (continuous_apply S).mul continuous_const)
  let B_set : Set E := synth '' I_box
  have hB_conv : Convex ℝ B_set := (convex_pi fun _ _ => convex_Icc (-1 : ℝ) 1).linear_image synth
  have hB_comp : IsCompact B_set := (isCompact_univ_pi fun _ => isCompact_Icc).image hsynth_cont
  have h0_in_B : (0 : E) ∈ B_set :=
    ⟨0, fun _ _ => by simp, funext fun w => by
      change ((2 ^ N : ℕ) : ℝ)⁻¹ * ∑ S : S_idx, (0 : ℝ) * walshChi S w = 0
      simp⟩
  let ε : ℝ := B / ((2 ^ N : ℕ) : ℝ)
  have hε_pos : 0 < ε := div_pos hB_pos (by positivity)
  let Φ : E →ₗ[ℝ] E :=
    { toFun := fun ψ w => sgn (f w) * ψ w
      map_add' := fun ψ₁ ψ₂ => funext fun w => mul_add _ _ _
      map_smul' := fun a ψ => funext fun w => by
        change sgn (f w) * (a * ψ w) = a * (sgn (f w) * ψ w); ring }
  let K_set : Set E := Φ '' B_set
  have hK_conv : Convex ℝ K_set := hB_conv.linear_image Φ
  have hK_comp : IsCompact K_set :=
    hB_comp.image (continuous_pi fun w => continuous_const.mul (continuous_apply w))
  have h0_in_K : (0 : E) ∈ K_set := ⟨0, h0_in_B, funext fun w => mul_zero _⟩
  let A_set : Set E := { φ : E | ∀ w : W, ε ≤ φ w }
  have hA_conv : Convex ℝ A_set := fun φ₁ h₁ φ₂ h₂ a b ha hb hab w => by
    have h1 := mul_le_mul_of_nonneg_left (h₁ w) ha
    have h2 := mul_le_mul_of_nonneg_left (h₂ w) hb
    change ε ≤ a * φ₁ w + b * φ₂ w; nlinarith
  have hA_closed : IsClosed A_set := by
    rw [show A_set = ⋂ w : W, { φ : E | ε ≤ φ w } by ext φ; simp [A_set]]
    exact isClosed_iInter fun w => isClosed_le continuous_const (continuous_apply w)
  have hinter : ¬ Disjoint K_set A_set := by
    intro hdisj
    obtain ⟨L, u, v, hLK, huv, hLA⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hA_conv hA_closed hdisj
    let μ : W → ℝ := fun w => L (Pi.single w 1)
    have hv_pos : 0 < v := lt_trans (by simpa using hLK 0 h0_in_K) huv
    have hμ_nn : ∀ w : W, 0 ≤ μ w := fun w => by
      by_contra hneg
      have hμ_lt : μ w < 0 := lt_of_not_ge hneg
      have hμ_ne : μ w ≠ 0 := ne_of_lt hμ_lt
      let t : ℝ := (ε * (∑ x : W, μ x) - (v - 1)) / (-μ w)
      let φt : E := fun x => if x = w then ε + max t 0 else ε
      have hφt_A : φt ∈ A_set := fun x => by
        dsimp only [φt]
        by_cases hxw : x = w
        · simp [hxw]
        · simp [hxw]
      have hLt_gt := hLA φt hφt_A
      have hLt_val : L φt = ε * (∑ x : W, μ x) + max t 0 * μ w := by
        rw [strongDual_pi_apply_cm L φt]
        have hterm : ∀ x : W, μ x * φt x = μ x * ε + (if x = w then max t 0 * μ x else 0) :=
          fun x => by dsimp only [φt, μ]; split_ifs <;> ring
        change (∑ x : W, μ x * φt x) = _
        rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib, ← Finset.sum_mul,
          Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      have hmul_le : max t 0 * μ w ≤ t * μ w :=
        mul_le_mul_of_nonpos_right (le_max_left t 0) (le_of_lt hμ_lt)
      have ht_eq : t * μ w = v - 1 - ε * (∑ x : W, μ x) := by
        dsimp only [t]; field_simp [hμ_ne]; ring
      linarith
    have hL_eps : v < ε * ∑ w : W, μ w := by
      have h1 := hLA (fun _ : W => ε) (fun _ => le_rfl)
      rw [strongDual_pi_apply_cm L (fun _ => ε)] at h1
      have hrew : (∑ x : W, L (Pi.single x 1) * ε) = ε * ∑ w : W, μ w := by
        rw [← Finset.sum_mul, mul_comm]
      linarith
    have hsum_μ_pos : 0 < ∑ w : W, μ w :=
      pos_of_mul_pos_right (lt_trans hv_pos hL_eps) (le_of_lt hε_pos)
    let Mtot : ℝ := ∑ w : W, μ w
    let Q : W → ℝ := fun w => (((2 ^ N : ℕ) : ℝ) / Mtot) * μ w * sgn (f w)
    have hQ_sign : ∀ w : W, 0 ≤ sgn (f w) * Q w := fun w => by
      have hrew : sgn (f w) * Q w = (((2 ^ N : ℕ) : ℝ) / Mtot) * μ w * (sgn (f w) * sgn (f w)) := by
        dsimp only [Q]; ring
      rw [hrew, sgn_mul_self, mul_one]
      exact mul_nonneg (div_nonneg (by positivity) (le_of_lt hsum_μ_pos)) (hμ_nn w)
    have hQ_avg_abs : ((2 ^ N : ℕ) : ℝ)⁻¹ * ∑ w : W, |Q w| = 1 := by
      have hterm : ∀ w : W, |Q w| = (((2 ^ N : ℕ) : ℝ) / Mtot) * μ w := fun w => by
        dsimp only [Q]
        rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (by positivity) (le_of_lt hsum_μ_pos)),
          abs_of_nonneg (hμ_nn w), abs_sgn, mul_one]
      simp_rw [hterm, ← Finset.mul_sum]
      change ((2 ^ N : ℕ) : ℝ)⁻¹ * ((((2 ^ N : ℕ) : ℝ) / Mtot) * Mtot) = 1
      have h2N_ne : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
      have hM_ne : Mtot ≠ 0 := ne_of_gt hsum_μ_pos
      field_simp [h2N_ne, hM_ne]
    let σ : S_idx → ℝ := fun S => if 0 ≤ fourierCoeff Q S then 1 else -1
    have hσ_box : σ ∈ I_box := fun S _ => by dsimp only [σ]; split_ifs <;> simp
    let ψ_σ : E := synth σ
    have hL_lt_v : L (Φ ψ_σ) < v := lt_trans (hLK (Φ ψ_σ) ⟨ψ_σ, ⟨σ, hσ_box, rfl⟩, rfl⟩) huv
    have hL_eval : L (Φ ψ_σ) = (Mtot / ((2 ^ N : ℕ) : ℝ)) * ∑ S : S_idx, |fourierCoeff Q S| := by
      rw [strongDual_pi_apply_cm L (Φ ψ_σ)]
      have h2N_ne : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
      have hM_ne : Mtot ≠ 0 := ne_of_gt hsum_μ_pos
      have hterm : ∀ w : W, μ w * (Φ ψ_σ w) = ∑ S : S_idx, (Mtot / ((2 ^ N : ℕ) : ℝ)) * σ S *
          (((2 ^ N : ℕ) : ℝ)⁻¹ * (Q w * walshChi S w)) := fun w => by
        change μ w * (sgn (f w) * (((2 ^ N : ℕ) : ℝ)⁻¹ * ∑ S : S_idx, σ S * walshChi S w)) = _
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        dsimp only [Q]
        field_simp [h2N_ne, hM_ne]
      calc ∑ w : W, μ w * Φ ψ_σ w
          = ∑ w : W, ∑ S : S_idx, (Mtot / ((2 ^ N : ℕ) : ℝ)) * σ S *
              (((2 ^ N : ℕ) : ℝ)⁻¹ * (Q w * walshChi S w)) := Finset.sum_congr rfl fun w _ => hterm w
        _ = ∑ S : S_idx, (Mtot / ((2 ^ N : ℕ) : ℝ)) * (σ S * fourierCoeff Q S) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun S _ => by
                rw [← Finset.mul_sum, ← Finset.mul_sum, fourierCoeff]; ring
        _ = (Mtot / ((2 ^ N : ℕ) : ℝ)) * ∑ S : S_idx, |fourierCoeff Q S| := by
              rw [← Finset.mul_sum]
              refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
              dsimp only [σ]
              split_ifs with h0
              · rw [one_mul, abs_of_nonneg h0]
              · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
    have hL_fourier : (Mtot / ((2 ^ N : ℕ) : ℝ)) * ∑ S : S_idx, |fourierCoeff Q S| < ε * Mtot := by
      have h1 : L (Φ ψ_σ) < ε * Mtot := lt_trans hL_lt_v hL_eps
      rwa [hL_eval] at h1
    have hsum_F_lt : (∑ S : S_idx, |fourierCoeff Q S|) < B := by
      have h2N_pos : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
      have hmul : (∑ S : S_idx, |fourierCoeff Q S|) * (Mtot / ((2 ^ N : ℕ) : ℝ)) <
          B * (Mtot / ((2 ^ N : ℕ) : ℝ)) := by
        calc (∑ S : S_idx, |fourierCoeff Q S|) * (Mtot / ((2 ^ N : ℕ) : ℝ))
            = (Mtot / ((2 ^ N : ℕ) : ℝ)) * ∑ S : S_idx, |fourierCoeff Q S| := by ring
          _ < ε * Mtot := hL_fourier
          _ = B * (Mtot / ((2 ^ N : ℕ) : ℝ)) := by dsimp only [ε]; ring
      exact lt_of_mul_lt_mul_right hmul (div_pos hsum_μ_pos h2N_pos).le
    have hsum_F_pos : 0 < ∑ S : S_idx, |fourierCoeff Q S| := by
      by_contra hle
      have h0 : ∑ S : S_idx, |fourierCoeff Q S| = 0 :=
        le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hS0 : ∀ S : S_idx, fourierCoeff Q S = 0 := fun S =>
        abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h0
          S (Finset.mem_univ S))
      have hQ0 : ∀ w : W, Q w = 0 := fun w => by rw [fourier_expansion Q w]; simp [hS0]
      have hbad : ((2 ^ N : ℕ) : ℝ)⁻¹ * ∑ w : W, |Q w| = 0 := by simp [hQ0]
      linarith [hQ_avg_abs]
    let F1 : ℝ := ∑ S : S_idx, |fourierCoeff Q S|
    let Q0 : W → ℝ := fun w => (1 / F1) * Q w
    have hQ0_sign : ∀ w : W, 0 ≤ sgn (f w) * Q0 w := fun w => by
      have hrew : sgn (f w) * Q0 w = (1 / F1) * (sgn (f w) * Q w) := by dsimp only [Q0]; ring
      rw [hrew]; exact mul_nonneg (one_div_nonneg.mpr (le_of_lt hsum_F_pos)) (hQ_sign w)
    have hQ0_l1 : (∑ S : S_idx, |fourierCoeff Q0 S|) ≤ 1 := by
      have hfc : ∀ S : S_idx, |fourierCoeff Q0 S| = (1 / F1) * |fourierCoeff Q S| := fun S => by
        change |fourierCoeff ((1 / F1) • Q) S| = _
        rw [fourierCoeff_smul (1 / F1) Q S, abs_mul,
          abs_of_nonneg (one_div_nonneg.mpr (le_of_lt hsum_F_pos))]
      rw [Finset.sum_congr rfl fun S _ => hfc S, ← Finset.mul_sum]
      change (1 / F1) * F1 ≤ 1
      rw [one_div_mul_cancel (ne_of_gt hsum_F_pos)]
    have hQ0_avg := hdual Q0 hQ0_sign hQ0_l1
    have hQ0_eq : ((2 ^ N : ℕ) : ℝ)⁻¹ * ∑ w : W, |Q0 w| = 1 / F1 := by
      have hterm : ∀ w : W, |Q0 w| = (1 / F1) * |Q w| := fun w => by
        dsimp only [Q0]; rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (le_of_lt hsum_F_pos))]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [mul_left_comm, hQ_avg_abs, mul_one]
    have hCF1 : C⁻¹ ≤ F1 := by
      have h1 : F1⁻¹ ≤ C := by rw [← one_div, ← hQ0_eq]; exact hQ0_avg
      exact (inv_le_comm₀ hC hsum_F_pos).mpr h1
    linarith [hsum_F_lt, hBC, hCF1]
  rw [Set.not_disjoint_iff] at hinter
  obtain ⟨φ, ⟨ψ, ⟨c, hc_box, rfl⟩, rfl⟩, hφ_A⟩ := hinter
  let ψw : W → ℝ := synth c
  let Ψ : Matrix W W ℝ := fun x y => ψw (fun i => xor (x i) (y i))
  have hspec : ∀ S : S_idx, |∑ w : W, ψw w * walshChi S w| ≤ 1 := fun S => by
    have h1 : (∑ w : W, ψw w * walshChi S w) =
        ∑ T : S_idx, (((2 ^ N : ℕ) : ℝ)⁻¹ * c T) * ∑ w : W, walshChi T w * walshChi S w := by
      have hpt : ∀ w : W, ψw w * walshChi S w =
          ∑ T : S_idx, (((2 ^ N : ℕ) : ℝ)⁻¹ * c T) * (walshChi T w * walshChi S w) := fun w => by
        change (((2 ^ N : ℕ) : ℝ)⁻¹ * ∑ T : S_idx, c T * walshChi T w) * walshChi S w = _
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun T _ => by ring
      simp_rw [hpt]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
    have hT : ∀ T : S_idx, (((2 ^ N : ℕ) : ℝ)⁻¹ * c T) *
        (∑ w : W, walshChi T w * walshChi S w) = if T = S then c S else 0 := fun T => by
      rw [sum_walshChi_mul T S]
      split_ifs with hTS
      · subst hTS
        have hne : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]; push_cast; ring
      · simp
    have hsum_eq : (∑ w : W, ψw w * walshChi S w) = c S := by
      rw [h1]
      simp only [hT, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_eq]
    exact abs_le.mpr (hc_box S (Set.mem_univ S))
  have hOp : HasOpNormLe Ψ 1 := xorMatrix_opNorm_le ψw zero_le_one hspec
  let M : Matrix W W ℝ := sgnMatrix (fun x y => f (fun i => xor (x i) (y i)))
  have hSmooth : ∀ p : W × W, p ∉ (∅ : Finset (W × W)) → ε ≤ M p.1 p.2 * Ψ p.1 p.2 :=
    fun p _ => hφ_A (fun i => xor (p.1 i) (p.2 i))
  have hrs := (rs10_theorem_2_1_signRank_lb (isSignMatrix_sgnMatrix _)
    Ψ ∅ ε 1 hε_pos zero_le_one hSmooth hOp).2.2 rfl
  have hcard : (Fintype.card W : ℝ) = ((2 ^ N : ℕ) : ℝ) := by simp [W]
  rw [hcard, Real.sqrt_mul_self (by positivity), mul_one] at hrs
  have hne : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  change B / ((2 ^ N : ℕ) : ℝ) * ((2 ^ N : ℕ) : ℝ) ≤ _ at hrs
  rwa [div_mul_cancel₀ B hne] at hrs

/-! ## Section 3: Pair-Subset Restriction & `2^{Ω(n^{1/4})}` Sign-Rank Lower Bound -/

/-- Canonical fiber of `m`-bit vectors `v : Fin m → Bool` realizing `norBool m v = b`. -/
def goodBlock (m : ℕ) (b : Bool) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun v => norBool m v = b

/-- Cardinality of `goodBlock m true` is `1` (the unique all-`false` vector). -/
theorem card_goodBlock_true (m : ℕ) : (goodBlock m true).card = 1 := by
  have heq : goodBlock m true = {fun _ => false} := by
    ext v
    simp only [goodBlock, Finset.mem_filter, Finset.mem_univ, true_and, norBool_eq_true_iff,
      Finset.mem_singleton]
  rw [heq, Finset.card_singleton]

/-- Cardinality of `goodBlock m false` is `2^m - 1`. -/
theorem card_goodBlock_false (m : ℕ) : (goodBlock m false).card = 2 ^ m - 1 := by
  have hsum : (goodBlock m true).card + (goodBlock m false).card =
      (Finset.univ : Finset (Fin m → Bool)).card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun v : Fin m → Bool => norBool m v = true)
    have hnot : (Finset.univ.filter fun v : Fin m → Bool => ¬ norBool m v = true) =
        goodBlock m false := by
      ext v
      simp [goodBlock]
    rwa [hnot] at hpart
  have huniv : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
  rw [card_goodBlock_true, huniv] at hsum
  omega

/-- Single-block expectation of `walshChi S_i` over `goodBlock m b`. -/
theorem sum_walshChi_goodBlock {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin m)) (b : Bool) :
    ((goodBlock m b).card : ℝ)⁻¹ * (∑ v ∈ goodBlock m b, walshChi S v) =
      if S = ∅ then 1 else if b then 1 else -(((2 ^ m - 1 : ℕ) : ℝ)⁻¹) := by
  have hm2 : 1 ≤ 2 ^ m - 1 := by
    have hp : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  cases b with
  | true =>
      have heq : goodBlock m true = {fun _ => false} := by
        ext v
        simp only [goodBlock, Finset.mem_filter, Finset.mem_univ, true_and, norBool_eq_true_iff,
          Finset.mem_singleton]
      have hw0 : walshChi S (fun _ => false) = 1 := by
        dsimp only [walshChi]
        exact Finset.prod_eq_one fun _ _ => rfl
      rw [heq, Finset.sum_singleton, hw0, Finset.card_singleton]
      simp
  | false =>
      have hcard_pos : (0 : ℝ) < ((goodBlock m false).card : ℝ) := by
        rw [card_goodBlock_false]
        exact_mod_cast hm2
      by_cases hS : S = ∅
      · subst hS
        have hsum : (∑ _v ∈ goodBlock m false, walshChi ∅ _v) = ((goodBlock m false).card : ℝ) := by
          simp [walshChi]
        rw [hsum, inv_mul_cancel₀ (ne_of_gt hcard_pos)]
        simp
      · have hsplit : (∑ v : Fin m → Bool, walshChi S v) =
            (∑ v ∈ goodBlock m true, walshChi S v) + (∑ v ∈ goodBlock m false, walshChi S v) := by
          have hdisj : Disjoint (goodBlock m true) (goodBlock m false) := by
            rw [Finset.disjoint_left]
            intro v h1 h2
            simp only [goodBlock, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            rw [h1] at h2
            cases h2
          have hunion : goodBlock m true ∪ goodBlock m false = Finset.univ := by
            ext v
            simp only [Finset.mem_union, goodBlock, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]
            cases norBool m v <;> simp
          rw [← hunion, Finset.sum_union hdisj]
        have htot : (∑ v : Fin m → Bool, walshChi S v) = 0 := by
          rw [sum_walshChi]
          simp [hS]
        have htrue_sum : (∑ v ∈ goodBlock m true, walshChi S v) = 1 := by
          have heq : goodBlock m true = {fun _ => false} := by
            ext v
            simp only [goodBlock, Finset.mem_filter, Finset.mem_univ, true_and, norBool_eq_true_iff,
              Finset.mem_singleton]
          rw [heq, Finset.sum_singleton]
          dsimp only [walshChi]
          exact Finset.prod_eq_one fun _ _ => rfl
        have hfalse_sum : (∑ v ∈ goodBlock m false, walshChi S v) = -1 := by linarith
        rw [hfalse_sum, card_goodBlock_false]
        simp [hS]

/-- Block-support projection of `S ⊆ Fin (ℓ * m)` onto `Fin ℓ`. -/
def blockSupport {ℓ m : ℕ} (hm : 0 < m) (S : Finset (Fin (ℓ * m))) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i : Fin ℓ => ∃ j : Fin m, blockIdxEquiv ℓ m hm (i, j) ∈ S

/-- Inner slice `S_i ⊆ Fin m` of `S ⊆ Fin (ℓ * m)` inside block `i`. -/
def blockSliceSet {ℓ m : ℕ} (hm : 0 < m) (S : Finset (Fin (ℓ * m))) (i : Fin ℓ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => blockIdxEquiv ℓ m hm (i, j) ∈ S

private theorem blockSliceSet_ne_empty_iff {ℓ m : ℕ} (hm : 0 < m) (S : Finset (Fin (ℓ * m)))
    (i : Fin ℓ) :
    blockSliceSet hm S i ≠ ∅ ↔ i ∈ blockSupport hm S := by
  rw [← Finset.nonempty_iff_ne_empty]
  simp [Finset.Nonempty, blockSliceSet, blockSupport]

private theorem walshChi_blockFlatten_eq {ℓ m : ℕ} (hm : 0 < m) (S : Finset (Fin (ℓ * m)))
    (u : Fin ℓ → Fin m → Bool) :
    walshChi S (flattenBlocks hm u) = ∏ i : Fin ℓ, walshChi (blockSliceSet hm S i) (u i) := by
  have hL : walshChi S (flattenBlocks hm u) =
      ∏ q : Fin (ℓ * m), if q ∈ S then sgn (flattenBlocks hm u q) else 1 := by
    conv_lhs => rw [walshChi, ← Finset.univ_inter S, ← Finset.prod_ite_mem]
  have hR : (∏ i : Fin ℓ, walshChi (blockSliceSet hm S i) (u i)) =
      ∏ i : Fin ℓ, ∏ j : Fin m,
        if blockIdxEquiv ℓ m hm (i, j) ∈ S then sgn (u i j) else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    conv_lhs => rw [walshChi, ← Finset.univ_inter (blockSliceSet hm S i), ← Finset.prod_ite_mem]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [blockSliceSet]
  rw [hL, hR, ← Fintype.prod_equiv (blockIdxEquiv ℓ m hm)
    (fun p : Fin ℓ × Fin m => if blockIdxEquiv ℓ m hm p ∈ S then sgn (u p.1 p.2) else 1)
    (fun q : Fin (ℓ * m) => if q ∈ S then sgn (flattenBlocks hm u q) else 1)
    (fun p => by simp [flattenBlocks]), Fintype.prod_prod_type]

/-- Word fiber `edlFiber ℓ m hm z`: all `w : Fin (ℓ * m) → Bool` with block indicators `z`. -/
def edlFiber (ℓ m : ℕ) (hm : 0 < m) (z : Fin ℓ → Bool) : Finset (Fin (ℓ * m) → Bool) :=
  Finset.univ.filter fun w => (fun i => norBool m (blockSlice hm w i)) = z

/-- `edlFiber ℓ m hm z` is nonempty whenever `1 ≤ m`. -/
theorem edlFiber_nonempty {ℓ m : ℕ} (hm : 1 ≤ m) (z : Fin ℓ → Bool) :
    (edlFiber ℓ m hm z).Nonempty := by
  have hvF : norBool m (fun _ => false) = true := (norBool_eq_true_iff _).mpr rfl
  have hvT : norBool m (fun _ => true) = false := by
    rw [norBool, decide_eq_false_iff_not]
    exact fun hall => by have := hall ⟨0, hm⟩; simp at this
  let u : Fin ℓ → Fin m → Bool := fun i => if z i then (fun _ => false) else (fun _ => true)
  refine ⟨flattenBlocks hm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩⟩
  have hslice : blockSlice hm (flattenBlocks hm u) i = u i := funext fun j => by
    simp [blockSlice, flattenBlocks]
  rw [hslice]
  cases hzi : z i <;> simp [u, hzi, hvF, hvT]

/-- Shared bijection between `edlFiber ℓ m hm z` and `Fintype.piFinset (fun i => goodBlock m (z i))`. -/
private theorem edlFiber_pi_sum_and_card {ℓ m : ℕ} (hm : 1 ≤ m) (z : Fin ℓ → Bool)
    (g : (Fin (ℓ * m) → Bool) → ℝ) :
    (∑ w ∈ edlFiber ℓ m hm z, g w) =
        ∑ u ∈ Fintype.piFinset (fun i : Fin ℓ => goodBlock m (z i)), g (flattenBlocks hm u) ∧
    (edlFiber ℓ m hm z).card = ∏ i : Fin ℓ, (goodBlock m (z i)).card := by
  let e := blockWordEquiv ℓ m hm
  let piF := Fintype.piFinset fun i : Fin ℓ => goodBlock m (z i)
  have hfwd : ∀ w ∈ edlFiber ℓ m hm z, e.symm w ∈ piF := fun w hw =>
    Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun (Finset.mem_filter.mp hw).2 i⟩
  have hbwd : ∀ u ∈ piF, e u ∈ edlFiber ℓ m hm z := fun u hu => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩
    have hslice : blockSlice hm (flattenBlocks hm u) i = u i := funext fun j => by
      simp [blockSlice, flattenBlocks]
    change norBool m (blockSlice hm (flattenBlocks hm u) i) = z i
    rw [hslice]
    exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu i)).2
  constructor
  · refine Finset.sum_bij (fun w _ => e.symm w) hfwd (fun _ _ _ _ h => e.symm.injective h)
      (fun u hu => ⟨e u, hbwd u hu, e.symm_apply_apply u⟩) (fun w _ => ?_)
    change g w = g (e (e.symm w)); rw [e.apply_symm_apply w]
  · rw [show (edlFiber ℓ m hm z).card = piF.card from
      Finset.card_bij (fun w _ => e.symm w) hfwd (fun _ _ _ _ h => e.symm.injective h)
        (fun u hu => ⟨e u, hbwd u hu, e.symm_apply_apply u⟩),
      Fintype.card_piFinset]

/-- Exact block-averaged Fourier formula on `edlFiber ℓ m hm z`: for any `S`, averaging `walshChi S`
over `edlFiber ℓ m hm z` gives `∏ i ∈ blockSupport hm S, (if z i then 1 else -(2^m - 1)⁻¹)`. -/
theorem avg_walshChi_edlFiber {ℓ m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (ℓ * m)))
    (z : Fin ℓ → Bool) :
    ((edlFiber ℓ m hm z).card : ℝ)⁻¹ * (∑ w ∈ edlFiber ℓ m hm z, walshChi S w) =
      ∏ i ∈ blockSupport hm S,
        if z i then (1 : ℝ) else -(((2 ^ m - 1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨hsum_eq, hcard_eq⟩ := edlFiber_pi_sum_and_card hm z (walshChi S)
  rw [hsum_eq, hcard_eq]
  simp_rw [walshChi_blockFlatten_eq hm S]
  rw [← Finset.prod_univ_sum (fun i : Fin ℓ => goodBlock m (z i))
      (fun i v => walshChi (blockSliceSet hm S i) v),
    Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  have hfac : ∀ i : Fin ℓ,
      ((goodBlock m (z i)).card : ℝ)⁻¹ * ∑ v ∈ goodBlock m (z i), walshChi (blockSliceSet hm S i) v =
        if i ∈ blockSupport hm S then
          (if z i then (1 : ℝ) else -(((2 ^ m - 1 : ℕ) : ℝ)⁻¹)) else 1 := fun i => by
    rw [sum_walshChi_goodBlock hm (blockSliceSet hm S i) (z i)]
    by_cases him : i ∈ blockSupport hm S
    · have hne : blockSliceSet hm S i ≠ ∅ := (blockSliceSet_ne_empty_iff hm S i).mpr him
      simp [him, hne]
    · have heq : blockSliceSet hm S i = ∅ := by
        by_contra hne; exact him ((blockSliceSet_ne_empty_iff hm S i).mp hne)
      simp [him, heq]
  rw [Finset.prod_congr rfl fun i _ => hfac i]
  have hp := Finset.prod_ite_mem (Finset.univ : Finset (Fin ℓ)) (blockSupport hm S)
    (fun i => if z i then (1 : ℝ) else -(((2 ^ m - 1 : ℕ) : ℝ)⁻¹))
  rw [Finset.univ_inter] at hp
  exact hp

/-- Exact block average of `Q : (Fin (ℓ * m) → Bool) → ℝ` over `edlFiber ℓ m hm z`. -/
noncomputable def blockAvg {ℓ m : ℕ} (hm : 0 < m) (Q : (Fin (ℓ * m) → Bool) → ℝ)
    (z : Fin ℓ → Bool) : ℝ :=
  ((edlFiber ℓ m hm z).card : ℝ)⁻¹ * ∑ w ∈ edlFiber ℓ m hm z, Q w

/-- Exact `{1, -δ}` expansion of `blockAvg hm Q z`, with `ℓ₁`-bounded coefficients `b_T`. -/
theorem blockAvg_fourier_expansion {ℓ m : ℕ} (hm : 1 ≤ m) (Q : (Fin (ℓ * m) → Bool) → ℝ) :
    let δ : ℝ := (((2 ^ m - 1 : ℕ) : ℝ)⁻¹)
    ∃ b : Finset (Fin ℓ) → ℝ,
      (∑ T : Finset (Fin ℓ), |b T|) ≤ (∑ S : Finset (Fin (ℓ * m)), |fourierCoeff Q S|) ∧
      ∀ z : Fin ℓ → Bool,
        blockAvg hm Q z = ∑ T : Finset (Fin ℓ), b T * ∏ i ∈ T, (if z i then (1 : ℝ) else -δ) := by
  intro δ
  let b : Finset (Fin ℓ) → ℝ := fun T =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (ℓ * m)) => blockSupport hm S = T),
      fourierCoeff Q S
  refine ⟨b, ?_, fun z => ?_⟩
  · calc
      ∑ T : Finset (Fin ℓ), |b T|
        ≤ ∑ T : Finset (Fin ℓ),
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (ℓ * m)) => blockSupport hm S = T),
              |fourierCoeff Q S| :=
            Finset.sum_le_sum fun T _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S : Finset (Fin (ℓ * m)), |fourierCoeff Q S| :=
            Finset.sum_fiberwise (Finset.univ : Finset (Finset (Fin (ℓ * m))))
              (fun S => blockSupport hm S) (fun S => |fourierCoeff Q S|)
  · have hQ_exp : ∑ w ∈ edlFiber ℓ m hm z, Q w =
        ∑ S : Finset (Fin (ℓ * m)),
          fourierCoeff Q S * ∑ w ∈ edlFiber ℓ m hm z, walshChi S w := by
      simp_rw [fourier_expansion Q]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
    dsimp only [blockAvg]
    rw [hQ_exp, Finset.mul_sum]
    have hterm : ∀ S : Finset (Fin (ℓ * m)),
        ((edlFiber ℓ m hm z).card : ℝ)⁻¹ *
            (fourierCoeff Q S * ∑ w ∈ edlFiber ℓ m hm z, walshChi S w) =
          fourierCoeff Q S * ∏ i ∈ blockSupport hm S, (if z i then (1 : ℝ) else -δ) := fun S => by
      rw [mul_left_comm, avg_walshChi_edlFiber hm S z]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Finset (Fin (ℓ * m))))
      (fun S => blockSupport hm S)
      (fun S => fourierCoeff Q S * ∏ i ∈ blockSupport hm S, (if z i then (1 : ℝ) else -δ))]
    refine Finset.sum_congr rfl fun T _ => ?_
    dsimp only [b]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]

/-- Sign agreement on `edlWord` passes down to `blockAvg` on `ombBool`. -/
theorem blockAvg_sign_agree {ℓ m : ℕ} (hm : 1 ≤ m) (Q : (Fin (ℓ * m) → Bool) → ℝ)
    (hsign : ∀ w, 0 ≤ sgn (edlWord ℓ m hm w) * Q w) (z : Fin ℓ → Bool) :
    0 ≤ sgn (ombBool ℓ z) * blockAvg hm Q z := by
  dsimp only [blockAvg]
  have h1 : sgn (ombBool ℓ z) * (((edlFiber ℓ m hm z).card : ℝ)⁻¹ * ∑ w ∈ edlFiber ℓ m hm z, Q w) =
      ((edlFiber ℓ m hm z).card : ℝ)⁻¹ *
        ∑ w ∈ edlFiber ℓ m hm z, sgn (edlWord ℓ m hm w) * Q w := by
    rw [mul_left_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun w hw => ?_)
    have heq : (fun i => norBool m (blockSlice hm w i)) = z := (Finset.mem_filter.mp hw).2
    dsimp only [edlWord]; rw [heq]
  rw [h1]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => hsign w)

/-- Relating `2^{-(ℓ m)} ∑ w |Q w|` to `blockAvg hm Q (fun _ => false) + ℓ / 2^m`. -/
theorem l1_expectation_le_blockAvg_zero {ℓ m : ℕ} (hm : 1 ≤ m) (Q : (Fin (ℓ * m) → Bool) → ℝ)
    (hsign : ∀ w, 0 ≤ sgn (edlWord ℓ m hm w) * Q w)
    (hl1 : (∑ S : Finset (Fin (ℓ * m)), |fourierCoeff Q S|) ≤ 1) :
    ((2 ^ (ℓ * m) : ℕ) : ℝ)⁻¹ * ∑ w : Fin (ℓ * m) → Bool, |Q w| ≤
      blockAvg hm Q (fun _ => false) + (ℓ : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
  let F0 := edlFiber ℓ m hm (fun _ => false)
  let Fc := Finset.univ \ F0
  have hsplit : (∑ w : Fin (ℓ * m) → Bool, |Q w|) = (∑ w ∈ F0, |Q w|) + (∑ w ∈ Fc, |Q w|) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hF0_eq : (∑ w ∈ F0, |Q w|) = ∑ w ∈ F0, Q w := Finset.sum_congr rfl fun w hw => by
    have hz : edlWord ℓ m hm w = false := by
      dsimp only [edlWord]; rw [(Finset.mem_filter.mp hw).2, ombBool_all_false]
    have hs := hsign w
    rw [hz, show sgn false = 1 by rfl, one_mul] at hs
    exact abs_of_nonneg hs
  have hQ_pt : ∀ w, |Q w| ≤ 1 := fun w => by
    rw [fourier_expansion Q w]
    calc |∑ S, fourierCoeff Q S * walshChi S w|
        ≤ ∑ S, |fourierCoeff Q S * walshChi S w| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S, |fourierCoeff Q S| :=
            Finset.sum_congr rfl fun S _ => by rw [abs_mul, abs_walshChi, mul_one]
      _ ≤ 1 := hl1
  have hFc_card : Fc.card * 2 ^ m ≤ ℓ * 2 ^ (ℓ * m) := by
    let hitSet : Fin ℓ → Finset (Fin (ℓ * m) → Bool) := fun i =>
      Finset.univ.filter fun w => norBool m (blockSlice hm w i) = true
    have hFc_sub : Fc ⊆ Finset.univ.biUnion hitSet := fun w hw => by
      have hnot : w ∉ F0 := (Finset.mem_sdiff.mp hw).2
      have hne : (fun i => norBool m (blockSlice hm w i)) ≠ fun _ => false :=
        fun heq => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      have hex : ∃ i : Fin ℓ, norBool m (blockSlice hm w i) = true := by
        by_contra hall; push Not at hall
        exact hne (funext fun i => Bool.eq_false_iff.mpr (hall i))
      obtain ⟨i, hi⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hhit_card : ∀ i : Fin ℓ, (hitSet i).card * 2 ^ m = 2 ^ (ℓ * m) := fun i => by
      let e := blockWordEquiv ℓ m hm
      let rest : Finset (Fin ℓ → Fin m → Bool) :=
        Fintype.piFinset fun j : Fin ℓ => if j = i then goodBlock m true else Finset.univ
      have hbij : (hitSet i).card = rest.card := by
        refine Finset.card_bij (fun w _ => e.symm w)
          (fun w hw => Fintype.mem_piFinset.mpr fun j => by
            split_ifs with hji
            · subst hji; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
            · exact Finset.mem_univ _)
          (fun _ _ _ _ h => e.symm.injective h)
          (fun u hu => ⟨e u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hui := Fintype.mem_piFinset.mp hu i
            simp only [↓reduceIte] at hui
            have hslice : blockSlice hm (e u) i = u i := funext fun j => by
              simp [e, blockWordEquiv, blockSlice, flattenBlocks]
            change norBool m (blockSlice hm (e u) i) = true
            rw [hslice]; exact (Finset.mem_filter.mp hui).2⟩, e.symm_apply_apply u⟩)
      rw [hbij, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, card_goodBlock_true, one_mul]
      have hrest_eq : (∏ j ∈ Finset.univ.erase i, (if j = i then goodBlock m true else Finset.univ).card) =
          ∏ _j ∈ Finset.univ.erase i, (Finset.univ : Finset (Fin m → Bool)).card :=
        Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      have hcard_f : (Finset.univ.erase i : Finset (Fin ℓ)).card = ℓ - 1 := by simp
      rw [hrest_eq, Finset.prod_const, hcard_f, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, ← pow_mul, ← pow_add,
        show m * (ℓ - 1) + m = ℓ * m by
          rcases ℓ with _ | ℓ'; · exact Fin.elim0 i
          · rw [Nat.succ_sub_one, Nat.mul_comm, Nat.succ_mul, Nat.mul_comm]]
    calc Fc.card * 2 ^ m
        ≤ (Finset.univ.biUnion hitSet).card * 2 ^ m :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hFc_sub)
      _ ≤ (∑ i : Fin ℓ, (hitSet i).card) * 2 ^ m := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ i : Fin ℓ, (hitSet i).card * 2 ^ m := Finset.sum_mul _ _ _
      _ = ∑ _i : Fin ℓ, 2 ^ (ℓ * m) := Finset.sum_congr rfl fun i _ => hhit_card i
      _ = ℓ * 2 ^ (ℓ * m) := by simp
  have hF0_card_pos : 0 < F0.card := Finset.card_pos.mpr (edlFiber_nonempty hm (fun _ => false))
  have hF0_card_le : F0.card ≤ 2 ^ (ℓ * m) :=
    (Finset.card_le_card (Finset.subset_univ F0)).trans (by simp)
  have hpart1 : ((2 ^ (ℓ * m) : ℕ) : ℝ)⁻¹ * ∑ w ∈ F0, |Q w| ≤ blockAvg hm Q (fun _ => false) := by
    rw [hF0_eq]
    have hrew : (∑ w ∈ F0, Q w) = (F0.card : ℝ) * blockAvg hm Q (fun _ => false) := by
      change (∑ w ∈ F0, Q w) = (F0.card : ℝ) * ((F0.card : ℝ)⁻¹ * ∑ w ∈ F0, Q w)
      have hne : (F0.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hF0_card_pos)
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hrew, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have havg_nn : 0 ≤ blockAvg hm Q (fun _ => false) := by
      have h0 := blockAvg_sign_agree hm Q hsign (fun _ => false)
      rwa [ombBool_all_false, show sgn false = 1 by rfl, one_mul] at h0
    have hcast : (F0.card : ℝ) ≤ ((2 ^ (ℓ * m) : ℕ) : ℝ) := by exact_mod_cast hF0_card_le
    nlinarith
  have hpart2 : ((2 ^ (ℓ * m) : ℕ) : ℝ)⁻¹ * ∑ w ∈ Fc, |Q w| ≤ (ℓ : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
    have hsum_le : (∑ w ∈ Fc, |Q w|) ≤ (Fc.card : ℝ) :=
      (Finset.sum_le_sum fun w _ => hQ_pt w).trans (by simp)
    have hcard_r : (Fc.card : ℝ) * ((2 ^ m : ℕ) : ℝ) ≤ (ℓ : ℝ) * ((2 ^ (ℓ * m) : ℕ) : ℝ) := by
      exact_mod_cast hFc_card
    calc ((2 ^ (ℓ * m) : ℕ) : ℝ)⁻¹ * ∑ w ∈ Fc, |Q w|
        ≤ ((2 ^ (ℓ * m) : ℕ) : ℝ)⁻¹ * (Fc.card : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (Fc.card : ℝ) / ((2 ^ (ℓ * m) : ℕ) : ℝ) := inv_mul_eq_div _ _
      _ ≤ (ℓ : ℝ) / ((2 ^ m : ℕ) : ℝ) := (div_le_div_iff₀ (by positivity) (by positivity)).mpr hcard_r
  rw [hsplit, mul_add]
  linarith

/-! #### Pair-Subset Counting & Parity-Preserving Random Restriction `U'` -/

private theorem div_lt_of_lt_mul' {a b v : ℕ} (hv : v < a * b) : v / b < a :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hv (Nat.mul_comm a b))

private theorem div_two_lt_of_lt_two_mul {L v : ℕ} (hv : v < 2 * L) : v / 2 < L := by
  omega

/-- Left member `2 * j` of pair `j : Fin L` in `Fin (2 * L)`. -/
private def pairEven {L : ℕ} (j : Fin L) : Fin (2 * L) :=
  ⟨2 * j.val, by have hj := j.isLt; omega⟩

/-- Right member `2 * j + 1` of pair `j : Fin L` in `Fin (2 * L)`. -/
private def pairOdd {L : ℕ} (j : Fin L) : Fin (2 * L) :=
  ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩

/-- Set of pair indices `j : Fin L` hit by `T ⊆ Fin (2 * L)`. -/
def pairsOf {L : ℕ} (T : Finset (Fin (2 * L))) : Finset (Fin L) :=
  Finset.univ.filter fun j : Fin L => pairEven j ∈ T ∨ pairOdd j ∈ T

/-- Expanded coordinate set `Uset U' ⊆ Fin (2 * L)` corresponding to a pair subset `U' ⊆ Fin L`. -/
def Uset {L : ℕ} (U' : Finset (Fin L)) : Finset (Fin (2 * L)) :=
  Finset.univ.filter fun i : Fin (2 * L) =>
    (⟨i.val / 2, div_two_lt_of_lt_two_mul i.isLt⟩ : Fin L) ∈ U'

private theorem two_mul_add_mod_lt {L c k : ℕ} (hc : c < L) : 2 * c + k % 2 < 2 * L := by
  have hk := Nat.mod_lt k (by decide : 0 < 2)
  omega

/-- Cardinality of `(T ∩ Uset U')` is at most `2 * (pairsOf T ∩ U').card`. -/
theorem card_inter_Uset_le {L : ℕ} (T : Finset (Fin (2 * L))) (U' : Finset (Fin L)) :
    (T ∩ Uset U').card ≤ 2 * (pairsOf T ∩ U').card := by
  let f : Fin (2 * L) → Fin L := fun i =>
    ⟨i.val / 2, div_two_lt_of_lt_two_mul i.isLt⟩
  have hsub : T ∩ Uset U' ⊆ (pairsOf T ∩ U').biUnion fun j =>
      {pairEven j, pairOdd j} := fun i hi => by
    obtain ⟨hiT, hiU⟩ := Finset.mem_inter.mp hi
    have hmemU' : f i ∈ U' := (Finset.mem_filter.mp hiU).2
    have hmemP : f i ∈ pairsOf T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
      · left
        have heq0 : pairEven (f i) = i := Fin.ext (by change 2 * (i.val / 2) = i.val; omega)
        rwa [heq0]
      · right
        have heq1 : pairOdd (f i) = i := Fin.ext (by change 2 * (i.val / 2) + 1 = i.val; omega)
        rwa [heq1]
    refine Finset.mem_biUnion.mpr ⟨f i, Finset.mem_inter.mpr ⟨hmemP, hmemU'⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    change i.val = 2 * (i.val / 2) ∨ i.val = 2 * (i.val / 2) + 1; omega
  calc (T ∩ Uset U').card
      ≤ ((pairsOf T ∩ U').biUnion fun j => {pairEven j, pairOdd j}).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ _j ∈ pairsOf T ∩ U', 2 :=
          Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun j _ => (Finset.card_insert_le _ _).trans (by simp))
    _ = 2 * (pairsOf T ∩ U').card := by simp [mul_comm]

/-- Cardinality of `(pairsOf T \ U')` is at most `(T \ Uset U').card`. -/
theorem card_pairsOf_sdiff_le {L : ℕ} (T : Finset (Fin (2 * L))) (U' : Finset (Fin L)) :
    (pairsOf T \ U').card ≤ (T \ Uset U').card := by
  let f : Fin (2 * L) → Fin L := fun i =>
    ⟨i.val / 2, div_two_lt_of_lt_two_mul i.isLt⟩
  have hsub : pairsOf T \ U' ⊆ (T \ Uset U').image f := fun j hj => by
    obtain ⟨hjP, hjU⟩ := Finset.mem_sdiff.mp hj
    rcases (Finset.mem_filter.mp hjP).2 with h0 | h1
    · refine Finset.mem_image.mpr ⟨pairEven j, Finset.mem_sdiff.mpr ⟨h0, fun hm => hjU ?_⟩, ?_⟩
      · have hmf : f (pairEven j) ∈ U' := (Finset.mem_filter.mp hm).2
        have heqf : f (pairEven j) = j :=
          Fin.ext (by change (2 * j.val) / 2 = j.val; omega)
        rwa [heqf] at hmf
      · exact Fin.ext (by change (2 * j.val) / 2 = j.val; omega)
    · refine Finset.mem_image.mpr ⟨pairOdd j, Finset.mem_sdiff.mpr ⟨h1, fun hm => hjU ?_⟩, ?_⟩
      · have hmf : f (pairOdd j) ∈ U' := (Finset.mem_filter.mp hm).2
        have heqf : f (pairOdd j) = j :=
          Fin.ext (by change (2 * j.val + 1) / 2 = j.val; omega)
        rwa [heqf] at hmf
      · exact Fin.ext (by change (2 * j.val + 1) / 2 = j.val; omega)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem card_powersetCard_superset {L u' : ℕ} (A : Finset (Fin L)) :
    ((Finset.powersetCard u' (Finset.univ : Finset (Fin L))).filter fun U' => A ⊆ U').card =
      if u' < A.card then 0 else Nat.choose (L - A.card) (u' - A.card) := by
  by_cases hlt : u' < A.card
  · simp only [hlt, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro U' hU' hAU
    have := (Finset.mem_powersetCard.mp hU').2
    have := Finset.card_le_card hAU
    omega
  · simp only [hlt, ↓reduceIte]
    have hbij : ((Finset.powersetCard u' (Finset.univ : Finset (Fin L))).filter fun U' => A ⊆ U').card =
        (Finset.powersetCard (u' - A.card) (Finset.univ \ A)).card := by
      refine Finset.card_bij (fun U' _ => U' \ A) ?_ ?_ ?_
      · intro U' hU'
        obtain ⟨hU_pc, hAU⟩ := Finset.mem_filter.mp hU'
        rw [Finset.mem_powersetCard] at hU_pc ⊢
        refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
        rw [Finset.card_sdiff_of_subset hAU, hU_pc.2]
      · intro U₁ h₁ U₂ h₂ heq
        rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).2,
          ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).2, heq]
      · intro B hB
        rw [Finset.mem_powersetCard] at hB
        have hdisj : Disjoint B A := Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hB.1 hx)).2
        refine ⟨B ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
        rw [Finset.card_union_of_disjoint hdisj, hB.2]; omega
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin]

private theorem sixteen_pow_mul_choose_le {u' : ℕ} :
    ∀ q : ℕ, q ≤ u' → 16 ^ q * Nat.choose (16 * u' - q) (u' - q) ≤ Nat.choose (16 * u') u'
  | 0, _ => by simp
  | q + 1, hqu => by
      have ih := sixteen_pow_mul_choose_le q (Nat.le_of_succ_le hqu)
      have hpos : 0 < u' - q := by omega
      have h16_le : 16 * (u' - q) ≤ 16 * u' - q := by omega
      have hstep_id : (u' - q) * Nat.choose (16 * u' - q) (u' - q) =
          (16 * u' - q) * Nat.choose (16 * u' - (q + 1)) (u' - (q + 1)) := by
        have hL_eq : 16 * u' - q = (16 * u' - (q + 1)) + 1 := by omega
        have hu_eq : u' - q = (u' - (q + 1)) + 1 := by omega
        calc (u' - q) * Nat.choose (16 * u' - q) (u' - q)
            = Nat.choose ((16 * u' - (q + 1)) + 1) ((u' - (q + 1)) + 1) *
                ((u' - (q + 1)) + 1) := by rw [hL_eq, hu_eq]; ring
          _ = ((16 * u' - (q + 1)) + 1) *
                Nat.choose (16 * u' - (q + 1)) (u' - (q + 1)) :=
                (Nat.add_one_mul_choose_eq _ _).symm
          _ = (16 * u' - q) * Nat.choose (16 * u' - (q + 1)) (u' - (q + 1)) := by rw [hL_eq]
      have hmul : 16 * Nat.choose (16 * u' - (q + 1)) (u' - (q + 1)) ≤
          Nat.choose (16 * u' - q) (u' - q) := by
        apply Nat.le_of_mul_le_mul_left _ hpos
        calc (u' - q) * (16 * Nat.choose (16 * u' - (q + 1)) (u' - (q + 1)))
            = (16 * (u' - q)) * Nat.choose (16 * u' - (q + 1)) (u' - (q + 1)) := by ring
          _ ≤ (16 * u' - q) * Nat.choose (16 * u' - (q + 1)) (u' - (q + 1)) :=
              Nat.mul_le_mul_right _ h16_le
          _ = (u' - q) * Nat.choose (16 * u' - q) (u' - q) := hstep_id.symm
      rw [pow_succ]
      calc 16 ^ q * 16 * Nat.choose (16 * u' - (q + 1)) (u' - (q + 1))
          = 16 ^ q * (16 * Nat.choose (16 * u' - (q + 1)) (u' - (q + 1))) := by ring
        _ ≤ 16 ^ q * Nat.choose (16 * u' - q) (u' - q) := Nat.mul_le_mul_left _ hmul
        _ ≤ Nat.choose (16 * u') u' := ih

/-- Bad pair-subset predicate for `T ⊆ Fin (2 * L)`: `(T ∩ U).card > d ∧ (T \ U).card < t`. -/
def badPairEvent (L t d : ℕ) (T : Finset (Fin (2 * L))) (U' : Finset (Fin L)) : Bool :=
  decide (d < (T ∩ Uset U').card ∧ (T \ Uset U').card < t)

/-- **Pure-`ℕ` Random Pair-Subset Counting Bound (`bad_pairSubset_count_le`):**
For `d = 6 * t` and `L = 16 * u'`, at most a `2^{-5 t}` fraction of `u'`-subsets `U' ⊆ Fin L`
satisfy `badPairEvent L t d T U' = true`. -/
theorem bad_pairSubset_count_le {u' t : ℕ} (ht : 1 ≤ t) (T : Finset (Fin (2 * (16 * u')))) :
    let L := 16 * u'
    let d := 6 * t
    let Ω := Finset.powersetCard u' (Finset.univ : Finset (Fin L))
    (Ω.filter fun U' => badPairEvent L t d T U' = true).card * 2 ^ (5 * t) ≤
      Nat.choose L u' := by
  intro L d Ω
  let S : Finset (Fin L) := pairsOf T
  by_cases hS_lo : S.card ≤ 3 * t
  · have hzero : (Ω.filter fun U' => badPairEvent L t d T U' = true).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro U' _ hbad
      rw [badPairEvent, decide_eq_true_eq] at hbad
      have h1 : (T ∩ Uset U').card ≤ 2 * (S ∩ U').card := card_inter_Uset_le T U'
      have h2 : (S ∩ U').card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      dsimp only [d] at hbad; omega
    rw [hzero, zero_mul]; exact Nat.zero_le _
  · have hS_gt : 3 * t + 1 ≤ S.card := by omega
    let q : ℕ := S.card - (t - 1)
    by_cases hq_hi : u' < q
    · have hzero : (Ω.filter fun U' => badPairEvent L t d T U' = true).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro U' hU' hbad
        rw [badPairEvent, decide_eq_true_eq] at hbad
        have hU'_card : U'.card = u' := (Finset.mem_powersetCard.mp hU').2
        have hsd : (S \ U').card ≤ (T \ Uset U').card := card_pairsOf_sdiff_le T U'
        have hsplit := Finset.card_inter_add_card_sdiff S U'
        have hinter_le : (S ∩ U').card ≤ U'.card := Finset.card_le_card Finset.inter_subset_right
        dsimp only [q] at hq_hi; omega
      rw [hzero, zero_mul]; exact Nat.zero_le _
    · have hqu : q ≤ u' := Nat.le_of_not_lt hq_hi
      have hsub : Ω.filter (fun U' => badPairEvent L t d T U' = true) ⊆
          (S.powersetCard q).biUnion fun A => Ω.filter (fun U' => A ⊆ U') := fun U' hU' => by
        obtain ⟨hU_mem, hbad⟩ := Finset.mem_filter.mp hU'
        rw [badPairEvent, decide_eq_true_eq] at hbad
        have hsd : (S \ U').card ≤ (T \ Uset U').card := card_pairsOf_sdiff_le T U'
        have hsplit := Finset.card_inter_add_card_sdiff S U'
        have hle_inter : q ≤ (S ∩ U').card := by dsimp only [q]; omega
        obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hle_inter
        exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr
          ⟨hAsub.trans Finset.inter_subset_left, hAcard⟩,
          Finset.mem_filter.mpr ⟨hU_mem, hAsub.trans Finset.inter_subset_right⟩⟩
      have hcard_le : (Ω.filter fun U' => badPairEvent L t d T U' = true).card ≤
          Nat.choose S.card q * Nat.choose (L - q) (u' - q) := calc
        (Ω.filter fun U' => badPairEvent L t d T U' = true).card
          ≤ ((S.powersetCard q).biUnion fun A => Ω.filter fun U' => A ⊆ U').card :=
              Finset.card_le_card hsub
        _ ≤ ∑ A ∈ S.powersetCard q, (Ω.filter fun U' => A ⊆ U').card := Finset.card_biUnion_le
        _ = ∑ _A ∈ S.powersetCard q, Nat.choose (L - q) (u' - q) :=
              Finset.sum_congr rfl fun A hA => by
                rw [card_powersetCard_superset, (Finset.mem_powersetCard.mp hA).2]
                simp [not_lt.mpr hqu]
        _ = Nat.choose S.card q * Nat.choose (L - q) (u' - q) := by simp [Finset.card_powersetCard]
      have hbin_pow : Nat.choose S.card q ≤ 2 ^ S.card := by
        have hle : S.powersetCard q ⊆ S.powerset :=
          fun _ hA => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hA).1
        have hc := Finset.card_le_card hle
        simpa [Finset.card_powersetCard, Finset.card_powerset] using hc
      have hexp : S.card + 5 * t ≤ 4 * q := by dsimp only [q]; omega
      calc (Ω.filter fun U' => badPairEvent L t d T U' = true).card * 2 ^ (5 * t)
          ≤ (Nat.choose S.card q * Nat.choose (L - q) (u' - q)) * 2 ^ (5 * t) :=
              Nat.mul_le_mul_right _ hcard_le
        _ ≤ (2 ^ S.card * Nat.choose (L - q) (u' - q)) * 2 ^ (5 * t) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbin_pow)
        _ = 2 ^ (S.card + 5 * t) * Nat.choose (L - q) (u' - q) := by rw [Nat.pow_add]; ring
        _ ≤ 2 ^ (4 * q) * Nat.choose (L - q) (u' - q) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp)
        _ = 16 ^ q * Nat.choose (16 * u' - q) (u' - q) := by
              rw [Nat.pow_mul, show (2 ^ 4 : ℕ) = 16 by decide]
        _ ≤ Nat.choose L u' := sixteen_pow_mul_choose_le q hqu

/-- Existence of a good pair-subset `U' ⊆ Fin L` of size `u'` for any nonnegative weights `w T`. -/
theorem exists_good_pairSubset {u' t : ℕ} (ht : 1 ≤ t)
    (w : Finset (Fin (2 * (16 * u'))) → ℝ) (hw_nn : ∀ T, 0 ≤ w T) (hw_sum : (∑ T, w T) ≤ 1) :
    let L := 16 * u'
    let d := 6 * t
    ∃ U' ∈ Finset.powersetCard u' (Finset.univ : Finset (Fin L)),
      (∑ T ∈ Finset.univ.filter (fun T => badPairEvent L t d T U' = true), w T) ≤
        ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹ := by
  intro L d
  let Ω := Finset.powersetCard u' (Finset.univ : Finset (Fin L))
  have huL : u' ≤ L := by dsimp only [L]; omega
  have hΩ_card : Ω.card = Nat.choose L u' := by simp [Ω, L]
  have hΩ_ne : Ω.Nonempty := Finset.card_pos.mp (by rw [hΩ_card]; exact Nat.choose_pos huL)
  have hswap : (∑ U' ∈ Ω, ∑ T ∈ Finset.univ.filter (fun T => badPairEvent L t d T U' = true), w T) =
      ∑ T : Finset (Fin (2 * L)), ((Ω.filter fun U' => badPairEvent L t d T U' = true).card : ℝ) * w T := by
    have h1 : ∀ U' : Finset (Fin L),
        (∑ T ∈ Finset.univ.filter (fun T => badPairEvent L t d T U' = true), w T) =
          ∑ T : Finset (Fin (2 * L)), if badPairEvent L t d T U' = true then w T else 0 :=
      fun _ => Finset.sum_filter _ _
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hterm : ∀ T : Finset (Fin (2 * L)),
      ((Ω.filter fun U' => badPairEvent L t d T U' = true).card : ℝ) * w T ≤
        ((Ω.card : ℝ) * ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹) * w T := fun T => by
    refine mul_le_mul_of_nonneg_right ?_ (hw_nn T)
    have hnat := bad_pairSubset_count_le (u' := u') ht T
    have hr : ((Ω.filter fun U' => badPairEvent L t d T U' = true).card : ℝ) *
        ((2 ^ (5 * t) : ℕ) : ℝ) ≤ (Ω.card : ℝ) := by rw [hΩ_card]; exact_mod_cast hnat
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact hr
  have hdouble : (∑ U' ∈ Ω, ∑ T ∈ Finset.univ.filter (fun T => badPairEvent L t d T U' = true), w T) ≤
      (Ω.card : ℝ) * ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹ := by
    rw [hswap]
    calc ∑ T : Finset (Fin (2 * L)),
          ((Ω.filter fun U' => badPairEvent L t d T U' = true).card : ℝ) * w T
        ≤ ∑ T : Finset (Fin (2 * L)), ((Ω.card : ℝ) * ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹) * w T :=
            Finset.sum_le_sum fun T _ => hterm T
      _ = ((Ω.card : ℝ) * ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹) * ∑ T : Finset (Fin (2 * L)), w T :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (Ω.card : ℝ) * ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹ := mul_le_of_le_one_right (by positivity) hw_sum
  exact Finset.exists_le_of_sum_le hΩ_ne
    (by simpa [Ω, L, Finset.sum_const, nsmul_eq_mul] using hdouble)

/-! #### Order- and Parity-Preserving Lifting on `Uset U'` & Additive-Error Beigel Step -/

/-- Order- and parity-preserving embedding `Fin (2 * u') → Fin (2 * L)` enumerating `Uset U'`. -/
private def pairEmbed {L u' : ℕ} (U' : Finset (Fin L)) (hcard : U'.card = u') :
    Fin (2 * u') → Fin (2 * L) :=
  fun k =>
    let j := U'.orderEmbOfFin hcard ⟨k.val / 2, div_two_lt_of_lt_two_mul k.isLt⟩
    ⟨2 * j.val + k.val % 2, by have hj := j.isLt; omega⟩

private theorem pairEmbed_injective {L u' : ℕ} (U' : Finset (Fin L)) (hcard : U'.card = u') :
    Function.Injective (pairEmbed U' hcard) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  dsimp only [pairEmbed] at hv
  have hdiv : (U'.orderEmbOfFin hcard ⟨a.val / 2, div_two_lt_of_lt_two_mul a.isLt⟩).val =
      (U'.orderEmbOfFin hcard ⟨b.val / 2, div_two_lt_of_lt_two_mul b.isLt⟩).val := by omega
  have hj := (U'.orderEmbOfFin hcard).injective (Fin.ext hdiv)
  have hdiv_eq : a.val / 2 = b.val / 2 := congrArg Fin.val hj
  ext; omega

private theorem pairEmbed_mem_Uset {L u' : ℕ} (U' : Finset (Fin L)) (hcard : U'.card = u')
    (k : Fin (2 * u')) : pairEmbed U' hcard k ∈ Uset U' := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  dsimp only [pairEmbed]
  have hk_lt : (U'.orderEmbOfFin hcard ⟨k.val / 2, div_two_lt_of_lt_two_mul k.isLt⟩).val < L :=
    (U'.orderEmbOfFin hcard ⟨k.val / 2, div_two_lt_of_lt_two_mul k.isLt⟩).isLt
  have hkm : k.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have heq : (⟨(2 * (U'.orderEmbOfFin hcard ⟨k.val / 2, div_two_lt_of_lt_two_mul k.isLt⟩).val +
      k.val % 2) / 2, div_two_lt_of_lt_two_mul (two_mul_add_mod_lt hk_lt)⟩ : Fin L) =
      U'.orderEmbOfFin hcard ⟨k.val / 2, div_two_lt_of_lt_two_mul k.isLt⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [heq]
  exact Finset.orderEmbOfFin_mem U' hcard ⟨k.val / 2, div_two_lt_of_lt_two_mul k.isLt⟩

private theorem pairEmbed_surj_Uset {L u' : ℕ} (U' : Finset (Fin L)) (hcard : U'.card = u')
    {i : Fin (2 * L)} (hi : i ∈ Uset U') :
    ∃ k : Fin (2 * u'), pairEmbed U' hcard k = i := by
  have hiU : (⟨i.val / 2, div_two_lt_of_lt_two_mul i.isLt⟩ : Fin L) ∈ U' := (Finset.mem_filter.mp hi).2
  have hmem : (⟨i.val / 2, div_two_lt_of_lt_two_mul i.isLt⟩ : Fin L) ∈ Set.range (U'.orderEmbOfFin hcard) := by
    rw [Finset.range_orderEmbOfFin U' hcard]; exact hiU
  obtain ⟨j, hj⟩ := hmem
  have him : i.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have hk_lt : 2 * j.val + i.val % 2 < 2 * u' := two_mul_add_mod_lt j.isLt
  refine ⟨⟨2 * j.val + i.val % 2, hk_lt⟩, Fin.ext ?_⟩
  dsimp only [pairEmbed]
  have hfin : (⟨(2 * j.val + i.val % 2) / 2, div_two_lt_of_lt_two_mul hk_lt⟩ : Fin u') = j := by
    apply Fin.ext; dsimp only; omega
  have hjv : (U'.orderEmbOfFin hcard j).val = i.val / 2 := congrArg Fin.val hj
  rw [hfin, hjv]; omega

private theorem pairEmbed_strictMono {L u' : ℕ} (U' : Finset (Fin L)) (hcard : U'.card = u') :
    StrictMono fun k : Fin (2 * u') => (pairEmbed U' hcard k).val := fun a b hab => by
  dsimp only [pairEmbed]
  by_cases hd : a.val / 2 = b.val / 2
  · have hlt : a.val % 2 < b.val % 2 := by omega
    have hj_eq : (⟨a.val / 2, div_two_lt_of_lt_two_mul a.isLt⟩ : Fin u') =
        ⟨b.val / 2, div_two_lt_of_lt_two_mul b.isLt⟩ := Fin.ext hd
    rw [hj_eq]; omega
  · have hdl : (⟨a.val / 2, div_two_lt_of_lt_two_mul a.isLt⟩ : Fin u') <
        ⟨b.val / 2, div_two_lt_of_lt_two_mul b.isLt⟩ := show a.val / 2 < b.val / 2 by omega
    have hlt_n : (U'.orderEmbOfFin hcard ⟨a.val / 2, div_two_lt_of_lt_two_mul a.isLt⟩).val <
        (U'.orderEmbOfFin hcard ⟨b.val / 2, div_two_lt_of_lt_two_mul b.isLt⟩).val :=
      (U'.orderEmbOfFin hcard).strictMono hdl
    omega

-- Lift `z : Fin (2 * u') → Bool` into `Fin (2 * L) → Bool` by setting coordinates outside
-- `Uset U'` to `false`.
private noncomputable def liftPair {L u' : ℕ} (U' : Finset (Fin L)) (hcard : U'.card = u')
    (z : Fin (2 * u') → Bool) : Fin (2 * L) → Bool := by
  classical
  exact fun i => if h : ∃ k : Fin (2 * u'), pairEmbed U' hcard k = i then
    z (Classical.choose h) else false

private theorem liftPair_apply_pairEmbed {L u' : ℕ} (U' : Finset (Fin L)) (hcard : U'.card = u')
    (z : Fin (2 * u') → Bool) (k : Fin (2 * u')) :
    liftPair U' hcard z (pairEmbed U' hcard k) = z k := by
  classical
  dsimp only [liftPair]
  have hex : ∃ k', pairEmbed U' hcard k' = pairEmbed U' hcard k := ⟨k, rfl⟩
  simp only [hex, ↓reduceDIte]
  rw [pairEmbed_injective U' hcard (Classical.choose_spec hex)]

private theorem liftPair_apply_not_mem {L u' : ℕ} (U' : Finset (Fin L)) (hcard : U'.card = u')
    (z : Fin (2 * u') → Bool) {i : Fin (2 * L)} (hi : i ∉ Uset U') :
    liftPair U' hcard z i = false := by
  classical
  dsimp only [liftPair]
  have hno : ¬ ∃ k : Fin (2 * u'), pairEmbed U' hcard k = i := by
    rintro ⟨k, rfl⟩
    exact hi (pairEmbed_mem_Uset U' hcard k)
  simp [hno]

private theorem ombBool_liftPair {L u' : ℕ} (U' : Finset (Fin L)) (hcard : U'.card = u')
    (z : Fin (2 * u') → Bool) :
    ombBool (2 * L) (liftPair U' hcard z) = ombBool (2 * u') z := by
  classical
  by_cases hall : ∀ k : Fin (2 * u'), z k = false
  · have hzl : liftPair U' hcard z = fun _ => false := by
      funext i
      dsimp only [liftPair]
      split_ifs with h
      · exact hall _
      · rfl
    have hz : z = fun _ => false := funext hall
    rw [hzl, hz, ombBool_all_false, ombBool_all_false]
  · push Not at hall
    let T : Finset (Fin (2 * u')) := Finset.univ.filter fun k => z k = true
    have hTne : T.Nonempty := by
      obtain ⟨k, hk⟩ := hall
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases h : z k <;> simp_all⟩⟩
    let kmax : Fin (2 * u') := T.max' hTne
    have hk_true : z kmax = true := (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
    have hk_max : ∀ k : Fin (2 * u'), kmax.val < k.val → z k = false := by
      intro k hk
      by_contra hne
      have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases h : z k <;> simp_all⟩
      exact absurd hk (not_lt.mpr (Finset.le_max' T k hkT))
    have hl_true : liftPair U' hcard z (pairEmbed U' hcard kmax) = true := by
      rw [liftPair_apply_pairEmbed]
      exact hk_true
    have hl_max : ∀ i : Fin (2 * L), (pairEmbed U' hcard kmax).val < i.val →
        liftPair U' hcard z i = false := by
      intro i hi
      dsimp only [liftPair]
      split_ifs with hex
      · set k := Classical.choose hex
        have hki : pairEmbed U' hcard k = i := Classical.choose_spec hex
        have hgt : kmax < k := by
          by_contra hle
          have hk_le : k ≤ kmax := le_of_not_gt hle
          have := (pairEmbed_strictMono U' hcard).monotone hk_le
          rw [hki] at this
          omega
        exact hk_max k hgt
      · rfl
    rw [ombBool_eq_of_max _ _ hl_true hl_max, ombBool_eq_of_max z kmax hk_true hk_max]
    have hpar : (pairEmbed U' hcard kmax).val % 2 = kmax.val % 2 := by
      dsimp only [pairEmbed]; omega
    rw [hpar]

/-- **Additive-Error Beigel Step Amplification (`beigel_omb_approx_weight_degree_lb`):**
Suppose `P ∈ polySubmodule u d` (`d ≥ 1`, `u ≥ 32 * d^2 * r`, `η > 0`) satisfies `|P z| ≤ B`
everywhere and `sgn(OMB_u z) · P z ≥ -η` for all `z`. Then `P(0^u) ≤ 4 * η + B / 3^r`. -/
theorem beigel_omb_approx_weight_degree_lb {u d r : ℕ} (hd : 1 ≤ d)
    (hu : 32 * d ^ 2 * r ≤ u) {η B : ℝ} (hη : 0 < η) (_hB : 0 ≤ B)
    {P : (Fin u → Bool) → ℝ} (hP : P ∈ polySubmodule u d)
    (hbd : ∀ z, |P z| ≤ B)
    (hsign : ∀ z, -η ≤ sgn (ombBool u z) * P z) :
    P (fun _ => false) ≤ 4 * η + B / (3 : ℝ) ^ r := by
  let b : ℕ := 16 * d ^ 2
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have h2rb : 2 * r * b ≤ u := by dsimp only [b]; linarith
  by_cases hA0 : P (fun _ => false) ≤ 4 * η
  · exact hA0.trans (le_add_of_nonneg_right (by positivity))
  · have hA0_gt : 4 * η < P (fun _ => false) := lt_of_not_ge hA0
    have hind : ∀ k : ℕ, k ≤ r →
        ∃ z : Fin u → Bool,
          (∀ i : Fin u, 2 * k * b ≤ i.val → z i = false) ∧
          ombBool u z = decide (k % 2 = 1) ∧
          (4 * η + (3 : ℝ) ^ k * (P (fun _ => false) - 4 * η) ≤
            if k % 2 = 1 then -P z else P z) := by
      intro k
      induction k with
      | zero =>
          intro _
          refine ⟨fun _ => false, fun _ _ => rfl, by simp [ombBool_all_false], ?_⟩
          simp
      | succ k ih =>
          intro hk1
          obtain ⟨z, hz_supp, _, hz_mag⟩ := ih (Nat.le_of_succ_le hk1)
          have h2kb : 2 * (k + 1) * b ≤ u :=
            le_trans (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hk1)) h2rb
          let par : ℕ := (k + 1) % 2
          let idx : Fin b ↪ Fin u :=
            ⟨fun j => ⟨2 * k * b + 2 * j.val + par, by
              have hj := j.isLt
              have hpar_le : par ≤ 1 := by dsimp only [par]; omega
              have heq : 2 * k * b + 2 * b = 2 * (k + 1) * b := by ring
              omega⟩,
             fun a c hac => Fin.ext (by
              have hv := congrArg Fin.val hac; dsimp only at hv; omega)⟩
          have hidx_val : ∀ j : Fin b, (idx j).val = 2 * k * b + 2 * j.val + par := fun _ => rfl
          let patch : (Fin b → Bool) → Fin u → Bool := fun y i =>
            if h : ∃ j : Fin b, idx j = i then y (Classical.choose h) else z i
          have hpatch_zero : patch (fun _ => false) = z := by
            funext i
            dsimp only [patch]
            split_ifs with h
            · obtain ⟨j, rfl⟩ := h
              exact (hz_supp (idx j) (by rw [hidx_val]; omega)).symm
            · rfl
          have hpatch_supp : ∀ y : Fin b → Bool, ∀ i : Fin u,
              2 * (k + 1) * b ≤ i.val → patch y i = false := by
            intro y i hi
            dsimp only [patch]
            have hno : ¬ ∃ j : Fin b, idx j = i := by
              rintro ⟨j, rfl⟩
              have hj := j.isLt
              have hv := hidx_val j
              have hpar_le : par ≤ 1 := by dsimp only [par]; omega
              have heq : 2 * k * b + 2 * b = 2 * (k + 1) * b := by ring
              omega
            simp only [hno, ↓reduceDIte]
            have h2le : 2 * k * b ≤ 2 * (k + 1) * b :=
              Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 (Nat.le_succ k))
            exact hz_supp i (le_trans h2le hi)
          have hpatch_omb : ∀ y : Fin b → Bool, 1 ≤ hammingWeight y →
              ombBool u (patch y) = decide (par = 1) := by
            intro y hy
            have hne : (Finset.univ.filter fun j : Fin b => y j = true).Nonempty :=
              Finset.card_pos.mp hy
            let jmax : Fin b := (Finset.univ.filter fun j : Fin b => y j = true).max' hne
            have hjmax_true : y jmax = true :=
              (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
            have hpat_j : patch y (idx jmax) = true := by
              dsimp only [patch]
              have hex : ∃ j : Fin b, idx j = idx jmax := ⟨jmax, rfl⟩
              simp only [hex, ↓reduceDIte]
              rw [idx.injective (Classical.choose_spec hex)]
              exact hjmax_true
            have hpat_max : ∀ i : Fin u, (idx jmax).val < i.val → patch y i = false := by
              intro i hi
              dsimp only [patch]
              split_ifs with hex
              · set j' : Fin b := Classical.choose hex
                have hj'_eq : idx j' = i := Classical.choose_spec hex
                have hjgt : jmax.val < j'.val := by
                  rw [← hj'_eq, hidx_val, hidx_val] at hi; omega
                by_contra hnt
                have hyj' : y j' = true := by cases hv : y j' <;> simp_all
                have hj'T : j' ∈ Finset.univ.filter fun j : Fin b => y j = true :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj'⟩
                have hle : j' ≤ jmax := Finset.le_max' _ j' hj'T
                exact absurd hjgt (not_lt.mpr hle)
              · exact hz_supp i (by have := hidx_val jmax; omega)
            rw [ombBool_eq_of_max (patch y) (idx jmax) hpat_j hpat_max, hidx_val]
            have hmod : (2 * k * b + 2 * jmax.val + par) % 2 = par := by
              have hpar_lt : par < 2 := Nat.mod_lt _ (by decide)
              rw [Nat.mul_assoc 2 k b]; omega
            rw [hmod]
          let Ak : ℝ := if k % 2 = 1 then -P z else P z
          have hAk_gt : 4 * η < Ak := by
            have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ k * (P (fun _ => false) - 4 * η) :=
              mul_pos (by positivity) (sub_pos.mpr hA0_gt)
            dsimp only [Ak]
            linarith
          have step_q : ∀ {q : (Fin b → Bool) → ℝ},
              q ∈ polySubmodule b d →
              q (fun _ => false) = -Ak →
              (∀ y : Fin b → Bool, 1 ≤ hammingWeight y → -η ≤ q y) →
              ∃ y_star : Fin b → Bool, 1 ≤ hammingWeight y_star ∧ 3 * Ak - 8 * η ≤ q y_star := by
            intro q hq_mem hq0 hq_lo
            let qTil : (Fin b → Bool) → ℝ := fun y => q y + 2 * η
            have hqTil_mem : qTil ∈ polySubmodule b d :=
              Submodule.add_mem _ hq_mem (const_mem_polySubmodule _)
            obtain ⟨Q, hQdeg, hQavg⟩ := single_symmetrize_exists hqTil_mem
            have hQ0 : Q.eval 0 = -(Ak - 2 * η) := by
              have h0 := hQavg 0 (Nat.zero_le b)
              have hfilt : (Finset.univ.filter fun y : Fin b → Bool => hammingWeight y = 0) =
                  {fun _ => false} := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · intro hw
                  funext j
                  by_contra hne
                  have hjT : j ∈ Finset.univ.filter fun i : Fin b => y i = true :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hv : y j <;> simp_all⟩
                  have hpos_card : 0 < hammingWeight y := Finset.card_pos.mpr ⟨j, hjT⟩
                  omega
                · rintro rfl
                  dsimp only [hammingWeight]; simp
              rw [hfilt, Finset.sum_singleton] at h0
              simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero] at h0
              dsimp only [qTil] at h0
              rw [hq0] at h0
              linarith
            let Ypos : Finset (Fin b → Bool) := Finset.univ.filter fun y => 1 ≤ hammingWeight y
            have hYne : Ypos.Nonempty := by
              refine ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              dsimp only [hammingWeight]
              have hcard : (Finset.univ.filter fun _ : Fin b => (true : Bool) = true).card = b := by simp
              rw [hcard]; exact Nat.succ_le_of_lt hb_pos
            have himg_ne : (Ypos.image qTil).Nonempty := Finset.image_nonempty.mpr hYne
            let M_max : ℝ := (Ypos.image qTil).max' himg_ne
            obtain ⟨y_star, hy_star_mem, hy_star_eq⟩ :=
              Finset.mem_image.mp (Finset.max'_mem (Ypos.image qTil) himg_ne)
            have hM_nonneg : 0 ≤ M_max := by
              have hy1 := hq_lo y_star (Finset.mem_filter.mp hy_star_mem).2
              dsimp only [qTil] at hy_star_eq
              linarith
            have hQpos : ∀ t : ℕ, 1 ≤ t → t ≤ 16 * d ^ 2 →
                0 < Q.eval (t : ℝ) ∧ Q.eval (t : ℝ) ≤ M_max := by
              intro t ht1 htb
              change t ≤ b at htb
              have havg := hQavg t htb
              let Ft := Finset.univ.filter fun y : Fin b → Bool => hammingWeight y = t
              have hch_pos : (0 : ℝ) < (Nat.choose b t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htb)
              have hFt_card : Ft.card = Nat.choose b t := by
                let e : (Fin b → Bool) ≃ Finset (Fin b) :=
                  { toFun := fun y => Finset.univ.filter fun j => y j = true
                    invFun := fun S j => decide (j ∈ S)
                    left_inv := fun y => funext fun j => by cases hv : y j <;> simp [hv]
                    right_inv := fun S => by ext j; simp }
                have hbij : Ft.card = (Finset.powersetCard t (Finset.univ : Finset (Fin b))).card := by
                  refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
                  · intro y hy
                    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
                  · intro a' _ b' _ h; exact e.injective h
                  · intro S hS
                    refine ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply S⟩
                    have : (Finset.univ.filter fun j : Fin b => e.symm S j = true) = S := by
                      ext j; simp [e]
                    dsimp only [hammingWeight]; rw [this]
                    exact (Finset.mem_powersetCard.mp hS).2
                rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
              have hFt_ne : Ft.Nonempty := Finset.card_pos.mp (hFt_card.symm ▸ Nat.choose_pos htb)
              have hlo : ∀ y ∈ Ft, 0 < qTil y := fun y hy => by
                have hwt : 1 ≤ hammingWeight y := by rw [(Finset.mem_filter.mp hy).2]; exact ht1
                dsimp only [qTil]
                linarith [hq_lo y hwt]
              have hhi : ∀ y ∈ Ft, qTil y ≤ M_max := fun y hy => by
                have hyY : y ∈ Ypos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rw [(Finset.mem_filter.mp hy).2]; exact ht1⟩
                exact Finset.le_max' (Ypos.image qTil) _ (Finset.mem_image_of_mem qTil hyY)
              constructor
              · have hsum_pos : 0 < ∑ y ∈ Ft, qTil y := Finset.sum_pos hlo hFt_ne
                rw [← havg] at hsum_pos
                exact pos_of_mul_pos_right hsum_pos (le_of_lt hch_pos)
              · have hsum_le : (∑ y ∈ Ft, qTil y) ≤ (Nat.choose b t : ℝ) * M_max := by
                  calc
                    (∑ y ∈ Ft, qTil y) ≤ ∑ _y ∈ Ft, M_max := Finset.sum_le_sum hhi
                    _ = (Ft.card : ℝ) * M_max := by simp
                    _ = (Nat.choose b t : ℝ) * M_max := by rw [hFt_card]
                rw [← havg] at hsum_le
                exact le_of_mul_le_mul_left hsum_le hch_pos
            have hA_sub_pos : 0 < Ak - 2 * η := by linarith
            have hamp := beigel_univariate_step_amp hd hQdeg hA_sub_pos hM_nonneg hQ0 hQpos
            refine ⟨y_star, (Finset.mem_filter.mp hy_star_mem).2, ?_⟩
            dsimp only [qTil] at hy_star_eq
            linarith
          by_cases hk_odd : k % 2 = 1
          · have hpar0 : par = 0 := by dsimp only [par]; omega
            have hk1_even : ¬ (k + 1) % 2 = 1 := by omega
            have hAk_eq : Ak = -P z := by dsimp only [Ak]; simp [hk_odd]
            let q : (Fin b → Bool) → ℝ := fun y => P (patch y)
            have hq_mem : q ∈ polySubmodule b d := patch_block_mem_polySubmodule z idx hP
            have hq0 : q (fun _ => false) = -Ak := by simp [q, hpatch_zero, hAk_eq]
            have hq_lo : ∀ y : Fin b → Bool, 1 ≤ hammingWeight y → -η ≤ q y := fun y hy => by
              have hf : ombBool u (patch y) = false := by rw [hpatch_omb y hy, hpar0]; decide
              have hs := hsign (patch y)
              rw [hf, show sgn false = 1 by rfl, one_mul] at hs
              exact hs
            obtain ⟨y_star, hy_wt, hy_amp⟩ := step_q hq_mem hq0 hq_lo
            refine ⟨patch y_star, hpatch_supp y_star, ?_, ?_⟩
            · rw [hpatch_omb y_star hy_wt, hpar0]; simp [hk1_even]
            · simp only [hk1_even, ↓reduceIte]
              dsimp only [q] at hy_amp
              have hk_le : 4 * η + (3 : ℝ) ^ k * (P (fun _ => false) - 4 * η) ≤ Ak := by
                simpa [Ak, hk_odd] using hz_mag
              rw [pow_succ']
              linarith
          · have hpar1 : par = 1 := by dsimp only [par]; omega
            have hk1_odd : (k + 1) % 2 = 1 := by omega
            have hAk_eq : Ak = P z := by dsimp only [Ak]; simp [hk_odd]
            let q : (Fin b → Bool) → ℝ := fun y => -P (patch y)
            have hq_mem : q ∈ polySubmodule b d :=
              Submodule.neg_mem _ (patch_block_mem_polySubmodule z idx hP)
            have hq0 : q (fun _ => false) = -Ak := by simp [q, hpatch_zero, hAk_eq]
            have hq_lo : ∀ y : Fin b → Bool, 1 ≤ hammingWeight y → -η ≤ q y := fun y hy => by
              have ht : ombBool u (patch y) = true := by rw [hpatch_omb y hy, hpar1]; decide
              have hs := hsign (patch y)
              rw [ht, show sgn true = -1 by rfl, neg_one_mul] at hs
              exact hs
            obtain ⟨y_star, hy_wt, hy_amp⟩ := step_q hq_mem hq0 hq_lo
            refine ⟨patch y_star, hpatch_supp y_star, ?_, ?_⟩
            · rw [hpatch_omb y_star hy_wt, hpar1]; simp [hk1_odd]
            · simp only [hk1_odd, ↓reduceIte]
              dsimp only [q] at hy_amp
              have hk_le : 4 * η + (3 : ℝ) ^ k * (P (fun _ => false) - 4 * η) ≤ Ak := by
                simpa [Ak, hk_odd] using hz_mag
              rw [pow_succ']
              linarith
    obtain ⟨z, _, _, hz_mag⟩ := hind r le_rfl
    have hz_abs : (if r % 2 = 1 then -P z else P z) ≤ B := by
      split_ifs
      · exact (neg_le_abs (P z)).trans (hbd z)
      · exact (le_abs_self (P z)).trans (hbd z)
    have hpow : (3 : ℝ) ^ r * (P (fun _ => false) - 4 * η) ≤ B := by linarith
    have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
    have hdiv := (le_div_iff₀ hpow_pos).mpr (by linarith : (P (fun _ => false) - 4 * η) * (3 : ℝ) ^ r ≤ B)
    linarith

private theorem prod_bool_indicator_mem_polySubmodule {u : ℕ} (S : Finset (Fin u)) (c0 c1 : ℝ) :
    (fun z : Fin u → Bool => ∏ k ∈ S, (if z k then c1 else c0)) ∈ polySubmodule u S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty]
      exact const_mem_polySubmodule 1
  | @insert k S hk ih =>
      have hfac : (fun z : Fin u → Bool => if z k then c1 else c0) ∈ polySubmodule u 1 := by
        have heq : (fun z : Fin u → Bool => if z k then c1 else c0) =
            (c1 - c0) • mlMonomial ({k} : Finset (Fin u)) + c0 • mlMonomial (∅ : Finset (Fin u)) := by
          funext z
          cases h : z k <;> simp [mlMonomial, h]
        rw [heq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (mlMonomial_mem_polySubmodule (by simp)))
          (Submodule.smul_mem _ _ (mlMonomial_mem_polySubmodule (by simp)))
      have heq_prod : (fun z : Fin u → Bool => ∏ j ∈ insert k S, (if z j then c1 else c0)) =
          fun z : Fin u → Bool => (if z k then c1 else c0) * ∏ j ∈ S, (if z j then c1 else c0) := by
        funext z
        exact Finset.prod_insert hk
      rw [heq_prod, Finset.card_insert_of_notMem hk, Nat.add_comm]
      exact mul_mem_polySubmodule hfac ih

/-- Explicit Chattopadhyay–Mande parameter choice: block count `cmEll t = 18432 * t^3`, factored
definitionally as `2 * (16 * (576 * t^3))` to avoid `Fin` transport casts. -/
def cmEll (t : ℕ) : ℕ := 2 * (16 * (576 * t ^ 3))

/-- Exact numeric identity `cmEll t = 18432 * t^3`. -/
theorem cmEll_eq (t : ℕ) : cmEll t = 18432 * t ^ 3 := by
  dsimp only [cmEll]; ring

/-- Explicit Chattopadhyay–Mande parameter choice: block bit-width `cmWidth t = 3 * t + 20`. -/
def cmWidth (t : ℕ) : ℕ := 3 * t + 20

/-- Per-party input bit-length `cmBits t = cmEll t * cmWidth t ≤ 423936 * t^4`. -/
def cmBits (t : ℕ) : ℕ := cmEll t * cmWidth t

/-- Quartic input-length bound `cmBits t ≤ 423936 * t ^ 4` for `1 ≤ t`. -/
theorem cmBits_le {t : ℕ} (ht : 1 ≤ t) : cmBits t ≤ 423936 * t ^ 4 := by
  rw [cmBits, cmEll_eq]
  have hw : cmWidth t ≤ 23 * t := by dsimp only [cmWidth]; omega
  calc 18432 * t ^ 3 * cmWidth t ≤ 18432 * t ^ 3 * (23 * t) := Nat.mul_le_mul_left _ hw
    _ = 423936 * t ^ 4 := by ring

/-- **Chattopadhyay–Mande Unrestricted-Degree `L¹` Expectation Bound (`edl_l1_expectation_le`):**
For every `t ≥ 1`, any `Q : (Fin (cmBits t) → Bool) → ℝ` satisfying `0 ≤ sgn(edlWord Q) * Q`
everywhere and `∑ S, |fourierCoeff Q S| ≤ 1` satisfies
`2^{-cmBits t} ∑ |Q| ≤ 5 * (δ^t + 2^{-5t}) + 3^{-t} + cmEll t / 2^{cmWidth t}`. -/
theorem edl_l1_expectation_le {t : ℕ} (ht : 1 ≤ t) (Q : (Fin (cmBits t) → Bool) → ℝ)
    (hsign : ∀ w, 0 ≤ sgn (edlWord (cmEll t) (cmWidth t) (by dsimp only [cmWidth]; omega) w) * Q w)
    (hl1 : (∑ S : Finset (Fin (cmBits t)), |fourierCoeff Q S|) ≤ 1) :
    let δ : ℝ := (((2 ^ cmWidth t - 1 : ℕ) : ℝ)⁻¹)
    ((2 ^ cmBits t : ℕ) : ℝ)⁻¹ * ∑ w : Fin (cmBits t) → Bool, |Q w| ≤
      5 * (δ ^ t + ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹) + ((3 : ℝ) ^ t)⁻¹ +
        (cmEll t : ℝ) / ((2 ^ cmWidth t : ℕ) : ℝ) := by
  intro δ
  have hm : 1 ≤ cmWidth t := by dsimp only [cmWidth]; omega
  let m := cmWidth t
  let u' : ℕ := 576 * t ^ 3
  let L : ℕ := 16 * u'
  let d : ℕ := 6 * t
  let u : ℕ := 2 * u'
  have hu_eq : 32 * d ^ 2 * t ≤ u := by dsimp only [d, u, u']; nlinarith
  obtain ⟨b, hb_l1, hb_eq⟩ := blockAvg_fourier_expansion (hm := hm) Q
  have hb_sum : (∑ T : Finset (Fin (2 * L)), |b T|) ≤ 1 := hb_l1.trans hl1
  obtain ⟨U', hU'_mem, hU'_bad⟩ :=
    exists_good_pairSubset (u' := u') ht (fun T => |b T|) (fun _ => abs_nonneg _) hb_sum
  have hU'_card : U'.card = u' := (Finset.mem_powersetCard.mp hU'_mem).2
  let kept : Finset (Finset (Fin (2 * L))) := Finset.univ.filter fun T => (T ∩ Uset U').card ≤ d
  let PU : (Fin u → Bool) → ℝ := fun z =>
    ∑ T ∈ kept, b T * (-δ) ^ (T \ Uset U').card *
      ∏ k ∈ Finset.univ.filter (fun k : Fin u => pairEmbed U' hU'_card k ∈ T),
        (if z k then (1 : ℝ) else -δ)
  have hPU_mem : PU ∈ polySubmodule u d := by
    have hterm_eq : PU = ∑ T ∈ kept, (b T * (-δ) ^ (T \ Uset U').card) •
        fun z : Fin u → Bool =>
          ∏ k ∈ Finset.univ.filter (fun k : Fin u => pairEmbed U' hU'_card k ∈ T),
            (if z k then (1 : ℝ) else -δ) := by
      ext z; simp [PU, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hterm_eq]
    refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ ?_
    let preT := Finset.univ.filter fun k : Fin u => pairEmbed U' hU'_card k ∈ T
    have hpre_card : preT.card ≤ d := by
      have hsub : preT.image (pairEmbed U' hU'_card) ⊆ T ∩ Uset U' := fun i hi => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hk).2, pairEmbed_mem_Uset U' hU'_card k⟩
      rw [← Finset.card_image_of_injective preT (pairEmbed_injective U' hU'_card)]
      exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hT).2
    exact polySubmodule_mono hpre_card (prod_bool_indicator_mem_polySubmodule preT (-δ) 1)
  have hm1 : 1 ≤ 2 ^ m - 1 := by
    have hp : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  have hδ_pos : 0 < δ := inv_pos.mpr (by exact_mod_cast hm1)
  have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm1)
  have hprod_le1 : ∀ (S : Finset (Fin u)) (z : Fin u → Bool),
      |∏ k ∈ S, (if z k then (1 : ℝ) else -δ)| ≤ 1 := fun S z => by
    rw [Finset.abs_prod]
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : |(if z a then (1 : ℝ) else -δ)| ≤ 1 := by
          cases z a <;> simp [abs_of_pos hδ_pos, hδ_le1]
        have hih_nn : 0 ≤ ∏ x ∈ s, |if z x then (1 : ℝ) else -δ| :=
          Finset.prod_nonneg fun _ _ => abs_nonneg _
        calc |(if z a then (1 : ℝ) else -δ)| * ∏ x ∈ s, |if z x then (1 : ℝ) else -δ|
            ≤ 1 * 1 := mul_le_mul ha1 ih hih_nn zero_le_one
          _ = 1 := one_mul 1
  have hPU_bd : ∀ z : Fin u → Bool, |PU z| ≤ 1 := fun z => by
    dsimp only [PU]
    calc |∑ T ∈ kept, b T * (-δ) ^ (T \ Uset U').card *
          ∏ k ∈ Finset.univ.filter (fun k : Fin u => pairEmbed U' hU'_card k ∈ T),
            (if z k then (1 : ℝ) else -δ)|
        ≤ ∑ T ∈ kept, |b T * (-δ) ^ (T \ Uset U').card *
            ∏ k ∈ Finset.univ.filter (fun k : Fin u => pairEmbed U' hU'_card k ∈ T),
              (if z k then (1 : ℝ) else -δ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T ∈ kept, |b T| := Finset.sum_le_sum fun T _ => by
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hδ_pos]
            have hp := hprod_le1 (Finset.univ.filter fun k : Fin u => pairEmbed U' hU'_card k ∈ T) z
            have hpow_le : δ ^ (T \ Uset U').card ≤ 1 := pow_le_one₀ (le_of_lt hδ_pos) hδ_le1
            calc |b T| * δ ^ (T \ Uset U').card *
                  |∏ k ∈ Finset.univ.filter (fun k : Fin u => pairEmbed U' hU'_card k ∈ T),
                    (if z k then (1 : ℝ) else -δ)|
                ≤ |b T| * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)) hp
                    (abs_nonneg _) (by positivity)
              _ = |b T| := by ring
      _ ≤ ∑ T : Finset (Fin (2 * L)), |b T| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
      _ ≤ 1 := hb_sum
  let η : ℝ := δ ^ t + ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹
  have hη_pos : 0 < η := add_pos (pow_pos hδ_pos t)
    (inv_pos.mpr (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (5 * t))))
  have hdiff_le : ∀ z : Fin u → Bool, |blockAvg hm Q (liftPair U' hU'_card z) - PU z| ≤ η := fun z => by
    let lz := liftPair U' hU'_card z
    have hsplit_T : ∀ T : Finset (Fin (2 * L)), (∏ i ∈ T, (if lz i then (1 : ℝ) else -δ)) =
        (-δ) ^ (T \ Uset U').card *
          ∏ k ∈ Finset.univ.filter (fun k : Fin u => pairEmbed U' hU'_card k ∈ T),
            (if z k then (1 : ℝ) else -δ) := fun T => by
      conv_lhs => rw [← Finset.sdiff_union_inter T (Uset U'),
        Finset.prod_union (Finset.disjoint_sdiff_inter T (Uset U'))]
      congr 1
      · have hconst : ∀ i ∈ T \ Uset U', (if lz i then (1 : ℝ) else -δ) = -δ := fun i hi => by
          have hn := liftPair_apply_not_mem U' hU'_card z (Finset.mem_sdiff.mp hi).2
          change (if liftPair U' hU'_card z i then (1 : ℝ) else -δ) = -δ
          simp [hn]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      · refine Finset.prod_bij (fun i hi =>
            Classical.choose (pairEmbed_surj_Uset U' hU'_card (Finset.mem_inter.mp hi).2))
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Classical.choose_spec (pairEmbed_surj_Uset U' hU'_card (Finset.mem_inter.mp hi).2)]
            exact (Finset.mem_inter.mp hi).1⟩)
          (fun i₁ hi₁ i₂ hi₂ h => by
            have h1 := Classical.choose_spec (pairEmbed_surj_Uset U' hU'_card (Finset.mem_inter.mp hi₁).2)
            have h2 := Classical.choose_spec (pairEmbed_surj_Uset U' hU'_card (Finset.mem_inter.mp hi₂).2)
            rw [← h1, ← h2, h])
          (fun k hk => ⟨pairEmbed U' hU'_card k,
            Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hk).2, pairEmbed_mem_Uset U' hU'_card k⟩,
            pairEmbed_injective U' hU'_card (Classical.choose_spec
              (pairEmbed_surj_Uset U' hU'_card (pairEmbed_mem_Uset U' hU'_card k)))⟩)
          (fun i hi => by
            have heq := Classical.choose_spec (pairEmbed_surj_Uset U' hU'_card (Finset.mem_inter.mp hi).2)
            have hlp := liftPair_apply_pairEmbed U' hU'_card z
              (Classical.choose (pairEmbed_surj_Uset U' hU'_card (Finset.mem_inter.mp hi).2))
            rw [heq] at hlp
            change (if liftPair U' hU'_card z i then (1 : ℝ) else -δ) = _
            simp [hlp])
    rw [hb_eq lz]
    change |(∑ T : Finset (Fin (2 * L)), b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ)) - PU z| ≤ η
    let dropped := Finset.univ.filter fun T : Finset (Fin (2 * L)) => ¬ (T ∩ Uset U').card ≤ d
    have hkept_eq : PU z = ∑ T ∈ kept, b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ) :=
      Finset.sum_congr rfl fun T _ => by rw [hsplit_T T, mul_assoc]
    have hfull := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun T : Finset (Fin (2 * L)) => (T ∩ Uset U').card ≤ d)
      (f := fun T => b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ))
    have hdiff_eq : (∑ T : Finset (Fin (2 * L)), b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ)) - PU z =
        ∑ T ∈ dropped, b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ) := by
      rw [hkept_eq]; linarith [hfull]
    rw [hdiff_eq]
    let tailGood := dropped.filter fun T => t ≤ (T \ Uset U').card
    let badSet := Finset.univ.filter fun T : Finset (Fin (2 * L)) => badPairEvent L t d T U' = true
    have hsub_union : dropped ⊆ tailGood ∪ badSet := fun T hT => by
      by_cases ht_ge : t ≤ (T \ Uset U').card
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, ht_ge⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [badPairEvent, Nat.lt_of_not_le (Finset.mem_filter.mp hT).2, Nat.lt_of_not_ge ht_ge]⟩)
    have hpt_bd : ∀ T : Finset (Fin (2 * L)),
        |b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ)| ≤ |b T| * δ ^ (T \ Uset U').card := fun T => by
      rw [hsplit_T T, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hδ_pos]
      have hp := hprod_le1 (Finset.univ.filter fun k : Fin u => pairEmbed U' hU'_card k ∈ T) z
      calc |b T| * (δ ^ (T \ Uset U').card *
            |∏ k ∈ Finset.univ.filter (fun k : Fin u => pairEmbed U' hU'_card k ∈ T),
              (if z k then (1 : ℝ) else -δ)|)
          ≤ |b T| * (δ ^ (T \ Uset U').card * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hp (pow_nonneg (le_of_lt hδ_pos) _)) (abs_nonneg _)
        _ = |b T| * δ ^ (T \ Uset U').card := by ring
    calc |∑ T ∈ dropped, b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ)|
        ≤ ∑ T ∈ dropped, |b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T ∈ tailGood ∪ badSet, |b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ => abs_nonneg _
      _ ≤ (∑ T ∈ tailGood, |b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ)|) +
            (∑ T ∈ badSet, |b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ)|) := by
            have hu := Finset.sum_union_inter (s₁ := tailGood) (s₂ := badSet)
              (f := fun T => |b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ)|)
            have hi_nn : 0 ≤ ∑ T ∈ tailGood ∩ badSet,
                |b T * ∏ i ∈ T, (if lz i then (1 : ℝ) else -δ)| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith
      _ ≤ (∑ T ∈ tailGood, |b T| * δ ^ t) + (∑ T ∈ badSet, |b T|) := add_le_add
            (Finset.sum_le_sum fun T hT => (hpt_bd T).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (le_of_lt hδ_pos) hδ_le1 (Finset.mem_filter.mp hT).2) (abs_nonneg _)))
            (Finset.sum_le_sum fun T _ => (hpt_bd T).trans (mul_le_of_le_one_right (abs_nonneg _)
              (pow_le_one₀ (le_of_lt hδ_pos) hδ_le1)))
      _ ≤ δ ^ t + ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹ := add_le_add (by
            rw [← Finset.sum_mul]
            exact mul_le_of_le_one_left (pow_nonneg (le_of_lt hδ_pos) t)
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _).trans hb_sum))
            hU'_bad
  have hPU_sign : ∀ z : Fin u → Bool, -η ≤ sgn (ombBool u z) * PU z := fun z => by
    have hs := blockAvg_sign_agree hm Q hsign (liftPair U' hU'_card z)
    change 0 ≤ sgn (ombBool (2 * L) (liftPair U' hU'_card z)) *
      blockAvg hm Q (liftPair U' hU'_card z) at hs
    rw [ombBool_liftPair U' hU'_card z] at hs
    have hmul : |sgn (ombBool u z) * (blockAvg hm Q (liftPair U' hU'_card z) - PU z)| ≤ η := by
      rw [abs_mul, abs_sgn, one_mul]; exact hdiff_le z
    linarith [(abs_le.mp hmul).2]
  have hbeig := beigel_omb_approx_weight_degree_lb (by dsimp only [d]; omega) hu_eq hη_pos
    zero_le_one hPU_mem hPU_bd hPU_sign
  have h0_lift : liftPair U' hU'_card (fun _ => false) = (fun _ : Fin (cmEll t) => false) :=
    funext fun j => by dsimp only [liftPair]; split_ifs <;> rfl
  have h0_avg : blockAvg hm Q (fun _ => false) ≤ PU (fun _ => false) + η := by
    have hd0 := hdiff_le (fun _ => false)
    rw [h0_lift] at hd0
    linarith [(abs_le.mp hd0).2]
  have hl1_avg := l1_expectation_le_blockAvg_zero hm Q hsign hl1
  change ((2 ^ cmBits t : ℕ) : ℝ)⁻¹ * ∑ w : Fin (cmBits t) → Bool, |Q w| ≤
    blockAvg hm Q (fun _ => false) + (cmEll t : ℝ) / ((2 ^ cmWidth t : ℕ) : ℝ) at hl1_avg
  rw [one_div] at hbeig
  dsimp only [η] at hbeig h0_avg
  linarith

private theorem ell_ratio_le_two_pow :
    ∀ t : ℕ, 3 ≤ t → 12 * cmEll t ≤ 2 ^ (2 * t + 20)
  | 3, _ => by rw [cmEll_eq]; norm_num
  | t + 1, ht => by
      by_cases ht2 : t = 2
      · subst ht2; rw [cmEll_eq]; norm_num
      · have ht3 : 3 ≤ t := by omega
        have ih := ell_ratio_le_two_pow t ht3
        have h3t : 3 * t ^ 2 ≤ t ^ 3 := by
          rw [show t ^ 3 = t * t ^ 2 by ring]; exact Nat.mul_le_mul_right _ ht3
        have h3t1 : 3 * t + 1 ≤ 2 * t ^ 2 := by nlinarith
        have hcube : (t + 1) ^ 3 ≤ 4 * t ^ 3 := by
          calc (t + 1) ^ 3 = t ^ 3 + 3 * t ^ 2 + (3 * t + 1) := by ring
            _ ≤ t ^ 3 + t ^ 3 + 2 * t ^ 2 := by omega
            _ ≤ t ^ 3 + t ^ 3 + 2 * t ^ 3 := by nlinarith
            _ = 4 * t ^ 3 := by ring
        have hcm : cmEll (t + 1) ≤ 4 * cmEll t := by
          rw [cmEll_eq, cmEll_eq, show 4 * (18432 * t ^ 3) = 18432 * (4 * t ^ 3) by ring]
          exact Nat.mul_le_mul_left _ hcube
        have hexp : 2 ^ (2 * (t + 1) + 20) = 4 * 2 ^ (2 * t + 20) := by
          rw [show 2 * (t + 1) + 20 = (2 * t + 20) + 2 by omega, Nat.pow_add]; ring
        rw [hexp]; omega

private theorem cm_tail_t1_aux {δ E : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ (4000000 : ℝ)⁻¹)
    (hE : E ≤ 18432 / 8000000) :
    (2 : ℝ) ^ 1 * (5 * (δ ^ 1 + (32 : ℝ)⁻¹) + ((3 : ℝ) ^ 1)⁻¹ + E) < 1 := by
  norm_num; linarith

private theorem cm_tail_t2_aux {δ E : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ (1000 : ℝ)⁻¹)
    (hE : E ≤ 147456 / 64000000) :
    (2 : ℝ) ^ 2 * (5 * (δ ^ 2 + (1024 : ℝ)⁻¹) + ((3 : ℝ) ^ 2)⁻¹ + E) < 1 := by
  have hsq : δ ^ 2 ≤ ((1000 : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ hδ0 hδ2 2
  norm_num; linarith

private theorem cm_tail_t3_aux {t : ℕ} (ht3 : 3 ≤ t) {δ E : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (60 : ℝ)⁻¹) (hE : 12 * E * (2 : ℝ) ^ t ≤ 1) :
    (2 : ℝ) ^ t * (5 * (δ ^ t + ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹) + ((3 : ℝ) ^ t)⁻¹ + E) < 1 := by
  have ht1_le : (2 : ℝ) ^ t * (5 * δ ^ t) ≤ 1 / 12 := by
    have hpow : (2 * δ) ^ t ≤ (1 / 30 : ℝ) ^ 3 := calc
      (2 * δ) ^ t ≤ (2 * (60 : ℝ)⁻¹) ^ t := pow_le_pow_left₀ (by positivity) (by linarith) t
      _ = (1 / 30 : ℝ) ^ t := by norm_num
      _ ≤ (1 / 30 : ℝ) ^ 3 := pow_le_pow_of_le_one (by positivity) (by norm_num) ht3
    calc (2 : ℝ) ^ t * (5 * δ ^ t) = 5 * (2 * δ) ^ t := by rw [mul_pow]; ring
      _ ≤ 5 * (1 / 30 : ℝ) ^ 3 := by linarith
      _ ≤ 1 / 12 := by norm_num
  have ht2_le : (2 : ℝ) ^ t * (5 * ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹) ≤ 1 / 12 := by
    have hmul : (2 : ℝ) ^ t * ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹ = ((2 ^ (4 * t) : ℕ) : ℝ)⁻¹ := by
      have hpow : (2 : ℝ) ^ (5 * t) = (2 : ℝ) ^ t * (2 : ℝ) ^ (4 * t) := by
        rw [← pow_add, show t + 4 * t = 5 * t by omega]
      push_cast; rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hinv : ((2 ^ (4 * t) : ℕ) : ℝ)⁻¹ ≤ ((2 ^ 12 : ℕ) : ℝ)⁻¹ := inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 12 ≤ 4 * t))
    rw [show (2 : ℝ) ^ t * (5 * ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹) =
        5 * ((2 : ℝ) ^ t * ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹) by ring, hmul]
    push_cast at hinv ⊢
    norm_num at hinv
    linarith
  have ht3_le : (2 : ℝ) ^ t * ((3 : ℝ) ^ t)⁻¹ ≤ 8 / 27 := by
    rw [show (2 : ℝ) ^ t * ((3 : ℝ) ^ t)⁻¹ = (2 / 3 : ℝ) ^ t by rw [div_pow, inv_eq_one_div, mul_one_div]]
    calc (2 / 3 : ℝ) ^ t ≤ (2 / 3 : ℝ) ^ 3 := pow_le_pow_of_le_one (by positivity) (by norm_num) ht3
      _ = 8 / 27 := by norm_num
  have ht4_le : (2 : ℝ) ^ t * E ≤ 1 / 12 := by linarith
  have h13 : (1 / 12 : ℝ) + 1 / 12 + 8 / 27 + 1 / 12 < 1 := by norm_num
  linarith [ht1_le, ht2_le, ht3_le, ht4_le, h13]

private theorem cm_tail_mul_pow_lt_one {t : ℕ} (ht : 1 ≤ t) :
    let δ : ℝ := (((2 ^ cmWidth t - 1 : ℕ) : ℝ)⁻¹)
    (2 : ℝ) ^ t * (5 * (δ ^ t + ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹) + ((3 : ℝ) ^ t)⁻¹ +
      (cmEll t : ℝ) / ((2 ^ cmWidth t : ℕ) : ℝ)) < 1 := by
  intro δ
  have hm : 2 ^ (3 * t + 19) ≤ 2 ^ cmWidth t - 1 := by
    have hcm_eq : cmWidth t = (3 * t + 19) + 1 := rfl
    have hp : 2 ^ cmWidth t = 2 * 2 ^ (3 * t + 19) := by rw [hcm_eq, Nat.pow_succ']
    have hpos : 1 ≤ 2 ^ (3 * t + 19) := Nat.one_le_two_pow
    omega
  have hδ_le : δ ≤ ((2 ^ (3 * t + 19) : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast hm)
  have hδ_pos : 0 < δ :=
    inv_pos.mpr (by exact_mod_cast (Nat.one_le_two_pow.trans hm))
  by_cases ht1 : t = 1
  · subst ht1
    have h222 : 4000000 ≤ 2 ^ (3 * 1 + 19) := by
      have : 4000000 ≤ (2 ^ 11) ^ 2 := by norm_num
      rwa [← pow_mul] at this
    have hδ1 : δ ≤ (4000000 : ℝ)⁻¹ := hδ_le.trans (inv_anti₀ (by positivity) (by exact_mod_cast h222))
    have h223 : 8000000 ≤ 2 ^ cmWidth 1 := by
      have : 8000000 ≤ 2 * (2 ^ 11) ^ 2 := by norm_num
      have hpow : 2 * (2 ^ 11) ^ 2 = 2 ^ cmWidth 1 := by rw [← pow_mul, ← Nat.pow_succ']; rfl
      omega
    have hell1 : (cmEll 1 : ℝ) / ((2 ^ cmWidth 1 : ℕ) : ℝ) ≤ 18432 / 8000000 := by
      rw [cmEll_eq]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h223)
    have h5t : ((2 ^ (5 * 1) : ℕ) : ℝ) = 32 := by norm_num
    rw [h5t]
    exact cm_tail_t1_aux (le_of_lt hδ_pos) hδ1 hell1
  · by_cases ht2 : t = 2
    · subst ht2
      have h225 : 1000 ≤ 2 ^ (3 * 2 + 19) :=
        (by norm_num : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hδ2 : δ ≤ (1000 : ℝ)⁻¹ := hδ_le.trans (inv_anti₀ (by positivity) (by exact_mod_cast h225))
      have h226 : 64000000 ≤ 2 ^ cmWidth 2 := by
        have : 64000000 ≤ (2 ^ 13) ^ 2 := by norm_num
        rwa [← pow_mul] at this
      have hell2 : (cmEll 2 : ℝ) / ((2 ^ cmWidth 2 : ℕ) : ℝ) ≤ 147456 / 64000000 := by
        rw [cmEll_eq]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h226)
      have h10 : ((2 ^ (5 * 2) : ℕ) : ℝ) = 1024 := by norm_num
      rw [h10]
      exact cm_tail_t2_aux (le_of_lt hδ_pos) hδ2 hell2
    · have ht3 : 3 ≤ t := by omega
      have hδ_tiny : δ ≤ (60 : ℝ)⁻¹ :=
        hδ_le.trans (inv_anti₀ (by positivity) (by exact_mod_cast
          ((by decide : 60 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right (by decide) (by omega : 6 ≤ 3 * t + 19)))))
      have hmul_cm : 12 * ((cmEll t : ℝ) / ((2 ^ cmWidth t : ℕ) : ℝ)) * (2 : ℝ) ^ t ≤ 1 := by
        have hmul : 12 * cmEll t * 2 ^ t ≤ 2 ^ cmWidth t := calc
          12 * cmEll t * 2 ^ t ≤ 2 ^ (2 * t + 20) * 2 ^ t :=
              Nat.mul_le_mul_right _ (ell_ratio_le_two_pow t ht3)
          _ = 2 ^ cmWidth t := by rw [← Nat.pow_add]; congr 1; dsimp only [cmWidth]; omega
        have hr : (12 : ℝ) * (cmEll t : ℝ) * (2 : ℝ) ^ t ≤ ((2 ^ cmWidth t : ℕ) : ℝ) := by exact_mod_cast hmul
        calc 12 * ((cmEll t : ℝ) / ((2 ^ cmWidth t : ℕ) : ℝ)) * (2 : ℝ) ^ t
            = (12 * (cmEll t : ℝ) * (2 : ℝ) ^ t) / ((2 ^ cmWidth t : ℕ) : ℝ) := by ring
          _ ≤ 1 := (div_le_one (by positivity)).mpr hr
      exact cm_tail_t3_aux ht3 (le_of_lt hδ_pos) hδ_tiny hmul_cm

/-- **Chattopadhyay–Mande Exponential Sign-Rank Lower Bound (`edl_signRank_exp_lb`):**
For every `t ≥ 1`, the Equality Decision List `edlFn (cmEll t) (cmWidth t)` on `cmBits t ≤ 423936 * t^4`
bits per party satisfies `2 ^ t ≤ signRank (sgnMatrix (edlFn (cmEll t) (cmWidth t)))`, yielding
`sr(EDL_N) ≥ 2^{Ω(N^{1/4})}`. -/
theorem edl_signRank_exp_lb {t : ℕ} (ht : 1 ≤ t) :
    cmBits t ≤ 423936 * t ^ 4 ∧
    (2 ^ t : ℕ) ≤ signRank (sgnMatrix (edlFn (cmEll t) (cmWidth t))) := by
  refine ⟨cmBits_le ht, ?_⟩
  have hm_pos : 0 < cmWidth t := by dsimp only [cmWidth]; omega
  let δ : ℝ := (((2 ^ cmWidth t - 1 : ℕ) : ℝ)⁻¹)
  let C : ℝ := 5 * (δ ^ t + ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹) + ((3 : ℝ) ^ t)⁻¹ +
    (cmEll t : ℝ) / ((2 ^ cmWidth t : ℕ) : ℝ)
  have hm1 : 1 ≤ 2 ^ cmWidth t - 1 := by
    have hp : 2 ^ 1 ≤ 2 ^ cmWidth t := Nat.pow_le_pow_right (by decide) hm_pos
    omega
  have hδ_pos : 0 < δ := inv_pos.mpr (by exact_mod_cast hm1)
  have hpow3_pos : (0 : ℝ) < ((3 : ℝ) ^ t)⁻¹ := inv_pos.mpr (pow_pos (by norm_num) t)
  have hpow2_pos : (0 : ℝ) < ((2 ^ (5 * t) : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (5 * t)))
  have hcm_nn : 0 ≤ (cmEll t : ℝ) / ((2 ^ cmWidth t : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hC_pos : 0 < C := by
    dsimp only [C]
    have h1 := pow_pos hδ_pos t
    linarith
  have hBC : ((2 ^ t : ℕ) : ℝ) < C⁻¹ := by
    have hlt := cm_tail_mul_pow_lt_one ht
    rw [inv_eq_one_div, lt_div_iff₀ hC_pos]
    change ((2 ^ t : ℕ) : ℝ) * C < 1
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hlt
  have hword_lb : ((2 ^ t : ℕ) : ℝ) ≤
      (signRank (sgnMatrix (fun x y : Fin (cmBits t) → Bool =>
        edlWord (cmEll t) (cmWidth t) hm_pos (fun i => xor (x i) (y i)))) : ℝ) :=
    xor_signRank_lb_of_l1_expectation_bound (edlWord (cmEll t) (cmWidth t) hm_pos)
      hC_pos (by positivity) hBC (fun Q hQ_sign hQ_l1 => edl_l1_expectation_le ht Q hQ_sign hQ_l1)
  let e := blockWordEquiv (cmEll t) (cmWidth t) hm_pos
  let f1 := fun x y : Fin (cmBits t) → Bool => edlWord (cmEll t) (cmWidth t) hm_pos (fun i => xor (x i) (y i))
  let f2 := edlFn (cmEll t) (cmWidth t)
  have hsr_le : signRank (sgnMatrix f1) ≤ signRank (sgnMatrix f2) := by
    rw [signRank_le_iff (isSignMatrix_sgnMatrix f1)]
    obtain ⟨u, v, huv⟩ := signRank_spec (isSignMatrix_sgnMatrix f2)
    refine ⟨fun x => u (e.symm x), fun y => v (e.symm y), fun x y => ?_⟩
    have hfeq : f1 x y = f2 (e.symm x) (e.symm y) := by
      dsimp only [f1, f2]; rw [edlFn_eq_edlWord_xor hm_pos]
      congr 1; funext q
      have hx : e (e.symm x) = x := e.apply_symm_apply x
      have hy : e (e.symm y) = y := e.apply_symm_apply y
      change xor (x q) (y q) = xor (e (e.symm x) q) (e (e.symm y) q)
      rw [hx, hy]
    have h := huv (e.symm x) (e.symm y)
    dsimp only [sgnMatrix] at h ⊢
    rwa [← hfeq] at h
  exact (by exact_mod_cast hword_lb : 2 ^ t ≤ signRank (sgnMatrix f1)).trans hsr_le

/-! ## Section 4: `THR ∘ MAJ ⊊ THR ∘ THR` Depth-2 Threshold Separation -/

/-- Depth-2 `THR ∘ THR` circuit over `n` Boolean inputs: `s` arbitrary-integer-weight `LTFGate`s
feeding one arbitrary-integer-weight top `LTFGate`. -/
structure Depth2ThrThrCircuit (n : ℕ) where
  -- Number of bottom threshold gates.
  s : ℕ
  -- Bottom linear threshold gates over `Fin n`.
  bottom : Fin s → LTFGate n
  -- Top linear threshold gate over the `s` bottom gate outputs.
  top : LTFGate s

/-- Evaluate a `Depth2ThrThrCircuit` on a Boolean vector `w : Fin n → Bool`. -/
def Depth2ThrThrCircuit.eval {n : ℕ} (C : Depth2ThrThrCircuit n) (w : Fin n → Bool) : Bool :=
  C.top.eval (fun j => (C.bottom j).eval w)

/-- Depth-2 `THR ∘ MAJ` circuit over `n` Boolean inputs: `s` bottom `LTFGate`s with `L¹` weight sum
at most `W`, combined by an arbitrary real-weighted top linear threshold gate. -/
structure Depth2ThrMajCircuit (n W : ℕ) where
  -- Number of bottom bounded-weight majority/threshold gates.
  s : ℕ
  -- Bottom bounded-weight threshold gates.
  bottom : Fin s → LTFGate n
  -- Weight bound `weightSum ≤ W` on every bottom gate.
  weight_le : ∀ j : Fin s, (bottom j).weightSum ≤ W
  -- Arbitrary real weights of the top threshold gate.
  topW : Fin s → ℝ
  -- Arbitrary real threshold of the top gate.
  topTheta : ℝ

/-- Evaluate a `Depth2ThrMajCircuit` (`true` iff `topTheta ≤ ∑ j, topW j * [(bottom j).eval w]`). -/
noncomputable def Depth2ThrMajCircuit.eval {n W : ℕ} (C : Depth2ThrMajCircuit n W)
    (w : Fin n → Bool) : Bool := by
  classical
  exact decide (C.topTheta ≤ ∑ j : Fin C.s, C.topW j * if (C.bottom j).eval w then (1 : ℝ) else 0)

/-- Split input `Fin (2 * N) → Bool` holding Alice's `x : Fin N → Bool` on `0..N-1` and Bob's
`y : Fin N → Bool` on `N..2N-1`. -/
def joinTwoParty {N : ℕ} (x y : Fin N → Bool) : Fin (2 * N) → Bool :=
  fun p => if h : p.val < N then x ⟨p.val, h⟩ else y ⟨p.val - N, by omega⟩

private theorem joinTwoParty_left {N : ℕ} (x y : Fin N → Bool) (q : Fin N) :
    joinTwoParty x y ⟨q.val, by omega⟩ = x q := by
  simp [joinTwoParty, q.isLt]

private theorem joinTwoParty_right {N : ℕ} (x y : Fin N → Bool) (q : Fin N) :
    joinTwoParty x y ⟨N + q.val, by omega⟩ = y q := by
  have hn : ¬ (N + q.val < N) := by omega
  simp [joinTwoParty, hn]

private theorem intSum_finRange_eq {k : ℕ} (f : Fin k → ℤ) :
    intSum (List.finRange k) f = ∑ j : Fin k, f j := by
  have hc : ∀ l : List (Fin k), intSum l f = (l.map f).sum := fun l => by
    induction l with | nil => rfl | cons _ _ ih => simp [ih]
  rw [hc, ← List.sum_toFinset _ (List.nodup_finRange k)]
  congr 1; ext j; simp

private theorem natSum_finRange_eq {k : ℕ} (f : Fin k → ℕ) :
    natSum (List.finRange k) f = ∑ j : Fin k, f j := by
  have hc : ∀ l : List (Fin k), natSum l f = (l.map f).sum := fun l => by
    induction l with | nil => rfl | cons _ _ ih => simp [ih]
  rw [hc, ← List.sum_toFinset _ (List.nodup_finRange k)]
  congr 1; ext j; simp

private def twoPartySplitEquiv (N : ℕ) : (Fin N ⊕ Fin N) ≃ Fin (2 * N) where
  toFun := Sum.elim (fun q => ⟨q.val, by omega⟩) (fun q => ⟨N + q.val, by omega⟩)
  invFun p := if hp : p.val < N then Sum.inl ⟨p.val, hp⟩ else Sum.inr ⟨p.val - N, by omega⟩
  left_inv s := by cases s <;> simp
  right_inv p := by
    by_cases hp : p.val < N
    · simp only [hp, ↓reduceDIte, Sum.elim_inl]
    · simp only [hp, ↓reduceDIte, Sum.elim_inr]; ext; dsimp only; omega

private theorem geom_sum_two_int (m : ℕ) : ∑ k ∈ Finset.range m, (2 : ℤ) ^ k = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem bool_binary_eq_iff (m : ℕ) (u v : Fin m → Bool) :
    (∑ j : Fin m, (2 : ℤ) ^ j.val * (if u j then 1 else 0)) =
        (∑ j : Fin m, (2 : ℤ) ^ j.val * (if v j then 1 else 0)) ↔ u = v := by
  constructor
  · induction m with
    | zero => intro _ ; funext j; exact Fin.elim0 j
    | succ m ih =>
        intro h
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
        simp only [Fin.val_castSucc, Fin.val_last] at h
        have hle_bin (w : Fin (m + 1) → Bool) :
            (∑ k : Fin m, (2 : ℤ) ^ k.val * (if w k.castSucc then 1 else 0)) ≤ 2 ^ m - 1 := by
          calc ∑ k : Fin m, (2 : ℤ) ^ k.val * (if w k.castSucc then 1 else 0)
              ≤ ∑ k : Fin m, (2 : ℤ) ^ k.val := Finset.sum_le_sum fun k _ => by
                  cases w k.castSucc <;> simp
            _ = ∑ k ∈ Finset.range m, (2 : ℤ) ^ k := Fin.sum_univ_eq_sum_range (fun k : ℕ => (2 : ℤ) ^ k) m
            _ = 2 ^ m - 1 := geom_sum_two_int m
        have hnn (w : Fin (m + 1) → Bool) :
            0 ≤ ∑ k : Fin m, (2 : ℤ) ^ k.val * (if w k.castSucc then 1 else 0) :=
          Finset.sum_nonneg fun k _ => by cases w k.castSucc <;> simp
        have hle_u := hle_bin u
        have hle_v := hle_bin v
        have hnn_u := hnn u
        have hnn_v := hnn v
        have h2p : (0 : ℤ) < 2 ^ m := by positivity
        have hlast_eq : u (Fin.last m) = v (Fin.last m) := by
          cases hu : u (Fin.last m) <;> cases hv : v (Fin.last m)
          · rfl
          · exfalso
            simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, add_zero] at h
            omega
          · exfalso
            simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, add_zero] at h
            omega
          · rfl
        have hpre : (∑ k : Fin m, (2 : ℤ) ^ k.val * (if u k.castSucc then 1 else 0)) =
            ∑ k : Fin m, (2 : ℤ) ^ k.val * (if v k.castSucc then 1 else 0) := by
          simp only [hlast_eq] at h
          omega
        have hsub_eq := ih (fun k => u k.castSucc) (fun k => v k.castSucc) hpre
        funext j
        by_cases hj : j = Fin.last m
        · subst hj; exact hlast_eq
        · have hj_lt : j.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun he => hj (Fin.ext he))
          exact congrFun hsub_eq ⟨j.val, hj_lt⟩
  · rintro rfl; rfl

/-- Explicit bottom comparison gate for block `i` in `EDL_{ℓ, m}` (`A_i - B_i ≥ 0` or `B_i - A_i ≥ 0`). -/
def edlCmpGate (ℓ m : ℕ) (hm : 0 < m) (i : Fin ℓ) (dir : Bool) : LTFGate (2 * (ℓ * m)) where
  weights := fun p =>
    let N := ℓ * m
    if hp : p.val < N then
      let q := (blockIdxEquiv ℓ m hm).symm ⟨p.val, hp⟩
      if q.1 = i then (if dir then (2 : ℤ) ^ q.2.val else -((2 : ℤ) ^ q.2.val)) else 0
    else
      let q := (blockIdxEquiv ℓ m hm).symm ⟨p.val - N, by omega⟩
      if q.1 = i then (if dir then -((2 : ℤ) ^ q.2.val) else (2 : ℤ) ^ q.2.val) else 0
  threshold := 0

private theorem edlCmpGate_eval {ℓ m : ℕ} (hm : 0 < m) (i : Fin ℓ) (dir : Bool)
    (x y : Fin ℓ → Fin m → Bool) :
    let valA := ∑ j : Fin m, (2 : ℤ) ^ j.val * (if x i j then 1 else 0)
    let valB := ∑ j : Fin m, (2 : ℤ) ^ j.val * (if y i j then 1 else 0)
    (edlCmpGate ℓ m hm i dir).eval (joinTwoParty (flattenBlocks hm x) (flattenBlocks hm y)) =
      decide (0 ≤ if dir then valA - valB else valB - valA) := by
  intro valA valB
  let N := ℓ * m
  let w := joinTwoParty (flattenBlocks hm x) (flattenBlocks hm y)
  let fsum : Fin (2 * N) → ℤ := fun p => if w p then (edlCmpGate ℓ m hm i dir).weights p else 0
  have hsplit2 : (∑ p : Fin (2 * N), fsum p) =
      (∑ q : Fin N, fsum ⟨q.val, by omega⟩) + (∑ q : Fin N, fsum ⟨N + q.val, by omega⟩) := by
    rw [← Fintype.sum_equiv (twoPartySplitEquiv N) (fun s => fsum (twoPartySplitEquiv N s)) fsum
        (fun _ => rfl), Fintype.sum_sum_type]
    rfl
  have hL : (∑ q : Fin N, fsum ⟨q.val, by omega⟩) = if dir then valA else -valA := by
    have hre : (∑ q : Fin N, fsum ⟨q.val, by omega⟩) =
        ∑ p : Fin ℓ × Fin m, fsum ⟨(blockIdxEquiv ℓ m hm p).val, by omega⟩ :=
      (Fintype.sum_equiv (blockIdxEquiv ℓ m hm)
        (fun p => fsum ⟨(blockIdxEquiv ℓ m hm p).val, by omega⟩)
        (fun q => fsum ⟨q.val, by omega⟩) (fun _ => rfl)).symm
    rw [hre, Fintype.sum_prod_type]
    have hblk : ∀ i' : Fin ℓ, (∑ j : Fin m, fsum ⟨(blockIdxEquiv ℓ m hm (i', j)).val, by omega⟩) =
        if i' = i then (if dir then valA else -valA) else 0 := fun i' => by
      by_cases hi : i' = i
      · subst hi
        have hterm : ∀ j : Fin m, fsum ⟨(blockIdxEquiv ℓ m hm (i', j)).val, by omega⟩ =
            if dir then (2 : ℤ) ^ j.val * (if x i' j then 1 else 0)
            else -((2 : ℤ) ^ j.val * (if x i' j then 1 else 0)) := fun j => by
          have hw_eq : w ⟨(blockIdxEquiv ℓ m hm (i', j)).val, by omega⟩ = x i' j := by
            dsimp only [w]
            rw [joinTwoParty_left]
            simp [flattenBlocks]
          dsimp only [fsum]
          simp only [hw_eq]
          dsimp only [edlCmpGate]
          simp only [(blockIdxEquiv ℓ m hm (i', j)).isLt, ↓reduceDIte, Fin.eta,
            Equiv.symm_apply_apply, ↓reduceIte]
          cases dir <;> cases x i' j <;> simp
        simp only [↓reduceIte, hterm]
        cases dir <;> simp [valA, Finset.sum_neg_distrib]
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ => by
          dsimp only [fsum, edlCmpGate]; simp [(blockIdxEquiv ℓ m hm (i', j)).isLt, hi]
    simp [hblk]
  have hR : (∑ q : Fin N, fsum ⟨N + q.val, by omega⟩) = if dir then -valB else valB := by
    have hre : (∑ q : Fin N, fsum ⟨N + q.val, by omega⟩) =
        ∑ p : Fin ℓ × Fin m, fsum ⟨N + (blockIdxEquiv ℓ m hm p).val, by omega⟩ :=
      (Fintype.sum_equiv (blockIdxEquiv ℓ m hm)
        (fun p => fsum ⟨N + (blockIdxEquiv ℓ m hm p).val, by omega⟩)
        (fun q => fsum ⟨N + q.val, by omega⟩) (fun _ => rfl)).symm
    rw [hre, Fintype.sum_prod_type]
    have hblk : ∀ i' : Fin ℓ, (∑ j : Fin m, fsum ⟨N + (blockIdxEquiv ℓ m hm (i', j)).val, by omega⟩) =
        if i' = i then (if dir then -valB else valB) else 0 := fun i' => by
      by_cases hi : i' = i
      · subst hi
        have hterm : ∀ j : Fin m, fsum ⟨N + (blockIdxEquiv ℓ m hm (i', j)).val, by omega⟩ =
            if dir then -((2 : ℤ) ^ j.val * (if y i' j then 1 else 0))
            else (2 : ℤ) ^ j.val * (if y i' j then 1 else 0) := fun j => by
          have hw_eq : w ⟨N + (blockIdxEquiv ℓ m hm (i', j)).val, by omega⟩ = y i' j := by
            dsimp only [w]
            rw [joinTwoParty_right]
            simp [flattenBlocks]
          dsimp only [fsum]
          simp only [hw_eq]
          have hge : ¬ ℓ * m + (blockIdxEquiv ℓ m hm (i', j)).val < ℓ * m := by omega
          have hsub : (⟨ℓ * m + (blockIdxEquiv ℓ m hm (i', j)).val - ℓ * m, by omega⟩ :
              Fin (ℓ * m)) = blockIdxEquiv ℓ m hm (i', j) := by ext; simp
          dsimp only [edlCmpGate, N]
          simp only [hge, ↓reduceDIte, hsub, Equiv.symm_apply_apply, ↓reduceIte]
          cases dir <;> cases y i' j <;> simp
        simp only [↓reduceIte, hterm]
        cases dir <;> simp [valB, Finset.sum_neg_distrib]
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ => by
          have hw0 : (edlCmpGate ℓ m hm i dir).weights
              ⟨N + (blockIdxEquiv ℓ m hm (i', j)).val, by omega⟩ = 0 := by
            have hge : ¬ ℓ * m + (blockIdxEquiv ℓ m hm (i', j)).val < ℓ * m := by omega
            have hsub : (⟨ℓ * m + (blockIdxEquiv ℓ m hm (i', j)).val - ℓ * m, by omega⟩ :
                Fin (ℓ * m)) = blockIdxEquiv ℓ m hm (i', j) := by ext; simp
            dsimp only [edlCmpGate, N]
            simp only [hge, ↓reduceDIte, hsub, Equiv.symm_apply_apply, hi, ↓reduceIte]
          dsimp only [fsum]
          rw [hw0, ite_self]
    simp [hblk]
  have hsum_split : (edlCmpGate ℓ m hm i dir).weightedSum w =
      if dir then valA - valB else valB - valA := by
    dsimp only [LTFGate.weightedSum]
    rw [intSum_finRange_eq]
    change (∑ p : Fin (2 * N), fsum p) = _
    rw [hsplit2, hL, hR]
    cases dir <;> simp <;> ring
  dsimp only [LTFGate.eval]
  rw [hsum_split]
  rfl

/-- Explicit `2 ℓ`-bottom-gate `Depth2ThrThrCircuit` computing `edlFn ℓ m` (`2 ℓ + 1` threshold gates
total, linear in `N = ℓ * m`). -/
def edlThrThrCircuit (ℓ m : ℕ) (hm : 0 < m) : Depth2ThrThrCircuit (2 * (ℓ * m)) where
  s := 2 * ℓ
  bottom := fun k => edlCmpGate ℓ m hm ⟨k.val / 2, by omega⟩ (decide (k.val % 2 = 0))
  top :=
    { weights := fun k =>
        let i := k.val / 2
        if i % 2 = 1 then (2 : ℤ) ^ i else -((2 : ℤ) ^ i)
      threshold := 1 + ∑ i : Fin ℓ, if i.val % 2 = 1 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ i.val) }

/-- **`EDL_{ℓ, m} ∈ THR ∘ THR` (`edl_in_thr_of_thr`):**
For every `ℓ` and `m ≥ 1`, `edlThrThrCircuit ℓ m hm` has `2 * ℓ` bottom gates and computes `edlFn ℓ m`. -/
theorem edl_in_thr_of_thr (ℓ m : ℕ) (hm : 0 < m) (x y : Fin ℓ → Fin m → Bool) :
    (edlThrThrCircuit ℓ m hm).s = 2 * ℓ ∧
    (edlThrThrCircuit ℓ m hm).eval (joinTwoParty (flattenBlocks hm x) (flattenBlocks hm y)) =
      edlFn ℓ m x y := by
  refine ⟨rfl, ?_⟩
  let w := joinTwoParty (flattenBlocks hm x) (flattenBlocks hm y)
  let ow : Fin ℓ → ℤ := fun i => if i.val % 2 = 1 then (2 : ℤ) ^ i.val else -((2 : ℤ) ^ i.val)
  let heqv : (Fin ℓ × Fin 2) ≃ Fin (2 * ℓ) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun p => by ext <;> dsimp only <;> omega
      right_inv := fun k => by ext; dsimp only; omega }
  have hsum_top : (edlThrThrCircuit ℓ m hm).top.weightedSum
      (fun j => ((edlThrThrCircuit ℓ m hm).bottom j).eval w) =
      (∑ i : Fin ℓ, ow i * (if x i = y i then (1 : ℤ) else 0)) + ∑ i : Fin ℓ, ow i := by
    dsimp only [LTFGate.weightedSum]
    rw [intSum_finRange_eq]
    change (∑ j : Fin (2 * ℓ),
        if ((edlThrThrCircuit ℓ m hm).bottom j).eval w then
          (edlThrThrCircuit ℓ m hm).top.weights j else 0) = _
    have hre : (∑ j : Fin (2 * ℓ),
        if ((edlThrThrCircuit ℓ m hm).bottom j).eval w then
          (edlThrThrCircuit ℓ m hm).top.weights j else 0) =
        ∑ p : Fin ℓ × Fin 2,
          if ((edlThrThrCircuit ℓ m hm).bottom (heqv p)).eval w then
            (edlThrThrCircuit ℓ m hm).top.weights (heqv p) else 0 :=
      (Fintype.sum_equiv heqv _ _ (fun _ => rfl)).symm
    rw [hre, Fintype.sum_prod_type]
    have hpair : ∀ i : Fin ℓ,
        (∑ b : Fin 2, if ((edlThrThrCircuit ℓ m hm).bottom (heqv (i, b))).eval w then
          (edlThrThrCircuit ℓ m hm).top.weights (heqv (i, b)) else 0) =
        ow i * (if x i = y i then (1 : ℤ) else 0) + ow i := fun i => by
      rw [Fin.sum_univ_two]
      have hk0_div : (heqv (i, 0)).val / 2 = i.val := by
        change (2 * i.val + (0 : Fin 2).val) / 2 = i.val; omega
      have hk0_mod : (heqv (i, 0)).val % 2 = 0 := by
        change (2 * i.val + (0 : Fin 2).val) % 2 = 0; omega
      have hk1_div : (heqv (i, 1)).val / 2 = i.val := by
        change (2 * i.val + (1 : Fin 2).val) / 2 = i.val; omega
      have hk1_mod : (heqv (i, 1)).val % 2 = 1 := by
        change (2 * i.val + (1 : Fin 2).val) % 2 = 1; omega
      have hwt0 : (edlThrThrCircuit ℓ m hm).top.weights (heqv (i, 0)) = ow i := by
        dsimp only [edlThrThrCircuit, ow]; simp [hk0_div]
      have hwt1 : (edlThrThrCircuit ℓ m hm).top.weights (heqv (i, 1)) = ow i := by
        dsimp only [edlThrThrCircuit, ow]; simp [hk1_div]
      have hb0 : ((edlThrThrCircuit ℓ m hm).bottom (heqv (i, 0))).eval w =
          decide (0 ≤ (∑ j : Fin m, (2 : ℤ) ^ j.val * (if x i j then 1 else 0)) -
            (∑ j : Fin m, (2 : ℤ) ^ j.val * (if y i j then 1 else 0))) := by
        dsimp only [edlThrThrCircuit]
        rw [show (⟨(heqv (i, 0)).val / 2, by omega⟩ : Fin ℓ) = i from Fin.ext hk0_div,
          show decide ((heqv (i, 0)).val % 2 = 0) = true by simp [hk0_mod]]
        simpa using edlCmpGate_eval hm i true x y
      have hb1 : ((edlThrThrCircuit ℓ m hm).bottom (heqv (i, 1))).eval w =
          decide (0 ≤ (∑ j : Fin m, (2 : ℤ) ^ j.val * (if y i j then 1 else 0)) -
            (∑ j : Fin m, (2 : ℤ) ^ j.val * (if x i j then 1 else 0))) := by
        dsimp only [edlThrThrCircuit]
        rw [show (⟨(heqv (i, 1)).val / 2, by omega⟩ : Fin ℓ) = i from Fin.ext hk1_div,
          show decide ((heqv (i, 1)).val % 2 = 0) = false by simp [hk1_mod]]
        simpa using edlCmpGate_eval hm i false x y
      rw [hwt0, hwt1, hb0, hb1]
      have hiff := bool_binary_eq_iff m (x i) (y i)
      by_cases hxy : x i = y i
      · simp [hxy]
      · have hne : (∑ j : Fin m, (2 : ℤ) ^ j.val * (if x i j then 1 else 0)) ≠
            (∑ j : Fin m, (2 : ℤ) ^ j.val * (if y i j then 1 else 0)) := fun h => hxy (hiff.mp h)
        simp only [mul_ite, mul_one, mul_zero, Int.sub_nonneg] at hne ⊢
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : ¬ ((∑ j : Fin m, if y i j = true then (2 : ℤ) ^ j.val else 0) ≤
              ∑ j : Fin m, if x i j = true then (2 : ℤ) ^ j.val else 0) := not_le.mpr hlt
          have h2 : (∑ j : Fin m, if x i j = true then (2 : ℤ) ^ j.val else 0) ≤
              ∑ j : Fin m, if y i j = true then (2 : ℤ) ^ j.val else 0 := le_of_lt hlt
          simp [hxy, h1, h2]
        · have h1 : (∑ j : Fin m, if y i j = true then (2 : ℤ) ^ j.val else 0) ≤
              ∑ j : Fin m, if x i j = true then (2 : ℤ) ^ j.val else 0 := le_of_lt hgt
          have h2 : ¬ ((∑ j : Fin m, if x i j = true then (2 : ℤ) ^ j.val else 0) ≤
              ∑ j : Fin m, if y i j = true then (2 : ℤ) ^ j.val else 0) := not_le.mpr hgt
          simp [hxy, h1, h2]
    simp_rw [hpair, Finset.sum_add_distrib]
  change decide ((edlThrThrCircuit ℓ m hm).top.threshold ≤
      (edlThrThrCircuit ℓ m hm).top.weightedSum (fun j => ((edlThrThrCircuit ℓ m hm).bottom j).eval w)) =
    edlFn ℓ m x y
  rw [hsum_top]
  change decide ((1 + ∑ i : Fin ℓ, ow i) ≤
      (∑ i : Fin ℓ, ow i * (if x i = y i then (1 : ℤ) else 0)) + ∑ i : Fin ℓ, ow i) = edlFn ℓ m x y
  have heq_dec : decide ((1 + ∑ i : Fin ℓ, ow i) ≤
      (∑ i : Fin ℓ, ow i * (if x i = y i then (1 : ℤ) else 0)) + ∑ i : Fin ℓ, ow i) =
      decide (1 ≤ ∑ i : Fin ℓ, ow i * (if x i = y i then (1 : ℤ) else 0)) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  rw [heq_dec]
  have homb := (omb_thr1_exp_weight_ub ℓ).2 (fun i => decide (x i = y i))
  dsimp only [ombExpThr1, IntPerceptron.eval, IntPerceptron.linForm] at homb
  dsimp only [edlFn]
  rw [← homb]
  refine congrArg (fun z : ℤ => decide (1 ≤ z)) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : x i = y i <;> simp [h, ow, PerceptronTerm.eval, PerceptronLit.eval, boolToInt]

/-- **Sign-Rank Upper Bound for Bounded-Weight `THR ∘ MAJ` (`thr_of_maj_signRank_le`):**
Any `Depth2ThrMajCircuit (2 * N) W` with `s` bottom gates of weight sum `≤ W` computing `F`
compiles to a `ThrOfRects` of size `s * (2 * W + 1)`, so `signRank (sgnMatrix F) ≤ s * (2 * W + 1) + 1`. -/
theorem thr_of_maj_signRank_le {N W : ℕ} (C : Depth2ThrMajCircuit (2 * N) W)
    (F : (Fin N → Bool) → (Fin N → Bool) → Bool)
    (hC : ∀ x y : Fin N → Bool, C.eval (joinTwoParty x y) = F x y) :
    signRank (sgnMatrix F) ≤ C.s * (2 * W + 1) + 1 := by
  let K := 2 * W + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  let rowSum (g : LTFGate (2 * N)) (x : Fin N → Bool) : ℤ :=
    intSum (List.finRange N) fun q => if x q then g.weights ⟨q.val, by omega⟩ else 0
  let colSum (g : LTFGate (2 * N)) (y : Fin N → Bool) : ℤ :=
    intSum (List.finRange N) fun q => if y q then g.weights ⟨N + q.val, by omega⟩ else 0
  have hsplit : ∀ (g : LTFGate (2 * N)) (x y : Fin N → Bool),
      g.weightedSum (joinTwoParty x y) = rowSum g x + colSum g y := fun g x y => by
    dsimp only [LTFGate.weightedSum, rowSum, colSum]
    rw [intSum_finRange_eq, intSum_finRange_eq, intSum_finRange_eq,
      ← Fintype.sum_equiv (twoPartySplitEquiv N)
        (fun s => if joinTwoParty x y (twoPartySplitEquiv N s) then
          g.weights (twoPartySplitEquiv N s) else 0)
        (fun p => if joinTwoParty x y p then g.weights p else 0) (fun _ => rfl),
      Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun q _ => by simp [twoPartySplitEquiv, joinTwoParty_left]
    · exact Finset.sum_congr rfl fun q _ => by simp [twoPartySplitEquiv, joinTwoParty_right]
  have hrow_bd : ∀ (j : Fin C.s) (x : Fin N → Bool),
      -(W : ℤ) ≤ rowSum (C.bottom j) x ∧ rowSum (C.bottom j) x ≤ (W : ℤ) := fun j x => by
    have hgW : (C.bottom j).weightSum ≤ W := C.weight_le j
    have hws : (C.bottom j).weightSum = ∑ p : Fin (2 * N), ((C.bottom j).weights p).natAbs := by
      dsimp only [LTFGate.weightSum]; exact natSum_finRange_eq _
    have habs : |rowSum (C.bottom j) x| ≤ ((C.bottom j).weightSum : ℤ) := by
      dsimp only [rowSum]; rw [intSum_finRange_eq]
      calc |∑ q : Fin N, if x q then (C.bottom j).weights ⟨q.val, by omega⟩ else 0|
          ≤ ∑ q : Fin N, |if x q then (C.bottom j).weights ⟨q.val, by omega⟩ else 0| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q : Fin N, (((C.bottom j).weights ⟨q.val, by omega⟩).natAbs : ℤ) :=
              Finset.sum_le_sum fun q _ => by cases x q <;> simp
        _ ≤ ∑ p : Fin (2 * N), (((C.bottom j).weights p).natAbs : ℤ) := by
              let colW := ∑ q : Fin N, (((C.bottom j).weights ⟨N + q.val, by omega⟩).natAbs : ℤ)
              have hsp : (∑ p : Fin (2 * N), (((C.bottom j).weights p).natAbs : ℤ)) =
                  (∑ q : Fin N, (((C.bottom j).weights ⟨q.val, by omega⟩).natAbs : ℤ)) + colW := by
                rw [← Fintype.sum_equiv (twoPartySplitEquiv N)
                  (fun s => (((C.bottom j).weights (twoPartySplitEquiv N s)).natAbs : ℤ))
                  (fun p => (((C.bottom j).weights p).natAbs : ℤ)) (fun _ => rfl),
                  Fintype.sum_sum_type]
                rfl
              have hnn : 0 ≤ colW := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
              omega
        _ = ((C.bottom j).weightSum : ℤ) := by rw [hws]; push_cast; rfl
    have hlo := (abs_le.mp habs).1
    have hhi := (abs_le.mp habs).2
    omega
  let R : ThrOfRects (Fin N → Bool) (Fin N → Bool) (C.s * K) :=
    { A := fun q x =>
        let j : Fin C.s := ⟨q.val / K, div_lt_of_lt_mul' q.isLt⟩
        decide (rowSum (C.bottom j) x = ((q.val % K : ℕ) : ℤ) - (W : ℤ))
      B := fun q y =>
        let j : Fin C.s := ⟨q.val / K, div_lt_of_lt_mul' q.isLt⟩
        decide ((C.bottom j).threshold ≤ (((q.val % K : ℕ) : ℤ) - (W : ℤ)) + colSum (C.bottom j) y)
      w := fun q => C.topW ⟨q.val / K, div_lt_of_lt_mul' q.isLt⟩
      θ := C.topTheta }
  have hR_comp : R.Computes F := by
    intro x y
    let e : Fin C.s × Fin K ≃ Fin (C.s * K) :=
      { toFun := fun p => ⟨p.1.val * K + p.2.val, by
          calc p.1.val * K + p.2.val < p.1.val * K + K := Nat.add_lt_add_left p.2.isLt _
            _ = (p.1.val + 1) * K := (Nat.succ_mul _ _).symm
            _ ≤ C.s * K := Nat.mul_le_mul_right K p.1.isLt⟩
        invFun := fun q =>
          (⟨q.val / K, div_lt_of_lt_mul' q.isLt⟩,
           ⟨q.val % K, Nat.mod_lt _ hK_pos⟩)
        left_inv := fun p => by
          ext
          · dsimp only; rw [Nat.mul_comm p.1.val K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
          · dsimp only; rw [Nat.mul_comm p.1.val K, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
        right_inv := fun q => by apply Fin.ext; dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod q.val K }
    have hlin : R.linForm x y =
        ∑ j : Fin C.s, C.topW j * if (C.bottom j).eval (joinTwoParty x y) then (1 : ℝ) else 0 := by
      dsimp only [ThrOfRects.linForm]
      have hre : (∑ q : Fin (C.s * K), R.w q * if R.A q x && R.B q y then (1 : ℝ) else 0) =
          ∑ p : Fin C.s × Fin K, R.w (e p) * if R.A (e p) x && R.B (e p) y then (1 : ℝ) else 0 :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      rw [hre, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨hlo, hhi⟩ := hrow_bd j x
      let t0_val : ℕ := (rowSum (C.bottom j) x + (W : ℤ)).toNat
      have ht0_lt : t0_val < K := by dsimp only [t0_val, K]; omega
      let t0 : Fin K := ⟨t0_val, ht0_lt⟩
      have ht0_eq : rowSum (C.bottom j) x = (t0.val : ℤ) - (W : ℤ) := by dsimp only [t0, t0_val]; omega
      have hdiv_eq : ∀ t : Fin K, (e (j, t)).val / K = j.val := fun t => by
        dsimp only [e, Equiv.coe_fn_mk]
        rw [Nat.mul_comm j.val K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
      have hmod_eq : ∀ t : Fin K, (e (j, t)).val % K = t.val := fun t => by
        dsimp only [e, Equiv.coe_fn_mk]
        rw [Nat.mul_comm j.val K, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      rw [Finset.sum_eq_single t0]
      · have hj_fin : (⟨(e (j, t0)).val / K, div_lt_of_lt_mul' (e (j, t0)).isLt⟩ : Fin C.s) = j :=
          Fin.ext (hdiv_eq t0)
        dsimp only [R]
        simp only [hj_fin, hmod_eq t0, ← ht0_eq]
        simp [LTFGate.eval, hsplit (C.bottom j) x y]
      · intro t _ hne
        have hj_fin : (⟨(e (j, t)).val / K, div_lt_of_lt_mul' (e (j, t)).isLt⟩ : Fin C.s) = j :=
          Fin.ext (hdiv_eq t)
        have hne_val : rowSum (C.bottom j) x ≠ (t.val : ℤ) - (W : ℤ) := by
          intro heq; apply hne; apply Fin.ext; dsimp only [t0, t0_val]; omega
        dsimp only [R]
        simp only [hj_fin, hmod_eq t]
        simp [hne_val]
      · intro hnot; exact absurd (Finset.mem_univ t0) hnot
    classical
    rw [← hC x y]
    dsimp only [ThrOfRects.eval, Depth2ThrMajCircuit.eval, R]
    rw [hlin]
  exact thrOfRects_signRank_le R F hR_comp

/-- **Bridge to Live `Depth3ThresholdCircuitCore.Depth3Circuit` (`depth3_maj_fanin1_signRank_le`):**
Every depth-3 threshold circuit `C : Depth3Circuit (Fin (2 * N))` with `C.BottomFaninLe 1` and
unweighted majority middle gates (`∀ j, (C.mid j).IsMaj`, covering `C.IsMajMajAnd`) computing `F`
induces a bounded-weight `Depth2ThrMajCircuit` of size `C.s` and weight `≤ C.size`, forcing
`signRank (sgnMatrix F) ≤ C.s * (2 * C.size + 1) + 1`. -/
theorem depth3_maj_fanin1_signRank_le {N : ℕ} (C : Depth3Circuit (Fin (2 * N)))
    (hfan : C.BottomFaninLe 1) (hmaj : ∀ j : Fin C.s, (C.mid j).IsMaj)
    (F : (Fin N → Bool) → (Fin N → Bool) → Bool)
    (hC : ∀ x y : Fin N → Bool, C.eval (joinTwoParty x y) = F x y) :
    signRank (sgnMatrix F) ≤ C.s * (2 * C.size + 1) + 1 := by
  classical
  let midGateToLTF (j : Fin C.s) : LTFGate (2 * N) :=
    let g := C.mid j
    let hmaj_j : ∃ t : Nat, g.φ = fun c => decide (t ≤ c) := hmaj j
    let tN : Nat := Classical.choose hmaj_j
    let t : ℤ := (tN : ℤ)
    let termW (a : Fin g.fanin) (p : Fin (2 * N)) : ℤ :=
      match g.ands a with
      | [l] => if l.var = p then (if l.pol then 1 else -1) else 0
      | _ => 0
    let termConst (a : Fin g.fanin) : ℤ :=
      match g.ands a with
      | [] => 1
      | [l] => if l.pol then 0 else 1
      | _ => 0
    { weights := fun p => ∑ a : Fin g.fanin, termW a p
      threshold := t - ∑ a : Fin g.fanin, termConst a }
  have hmid_weight : ∀ j : Fin C.s, (midGateToLTF j).weightSum ≤ C.size := fun j => by
    let g := C.mid j
    have hws_ltf : (midGateToLTF j).weightSum ≤ g.fanin := by
      dsimp only [LTFGate.weightSum, midGateToLTF]
      rw [natSum_finRange_eq]
      calc ∑ p : Fin (2 * N), (∑ a : Fin g.fanin,
              match g.ands a with | [l] => if l.var = p then if l.pol then (1 : ℤ) else -1 else 0 | _ => 0).natAbs
          ≤ ∑ p : Fin (2 * N), ∑ a : Fin g.fanin, (match g.ands a with
                | [l] => if l.var = p then if l.pol then (1 : ℤ) else -1 else 0 | _ => 0).natAbs := by
                refine Finset.sum_le_sum fun p _ => ?_
                have h1 := Finset.abs_sum_le_sum_abs (fun a : Fin g.fanin =>
                  match g.ands a with
                  | [l] => if l.var = p then if l.pol then (1 : ℤ) else -1 else 0 | _ => 0) Finset.univ
                simp only [← Int.natCast_natAbs] at h1
                exact_mod_cast h1
        _ = ∑ a : Fin g.fanin, ∑ p : Fin (2 * N),
              (match g.ands a with | [l] => if l.var = p then if l.pol then (1 : ℤ) else -1 else 0 | _ => 0).natAbs :=
              Finset.sum_comm
        _ ≤ ∑ _a : Fin g.fanin, 1 := Finset.sum_le_sum fun a _ => by
              have hlen := hfan j a
              cases ha : g.ands a with
              | nil => simp
              | cons l tl =>
                  cases tl with
                  | nil =>
                      have hite : ∀ p : Fin (2 * N),
                          (if l.var = p then if l.pol = true then (1 : ℤ) else -1 else 0).natAbs =
                            if l.var = p then 1 else 0 := fun p => by cases l.pol <;> split_ifs <;> simp
                      simp [hite]
                  | cons _ _ => rw [ha] at hlen; simp at hlen
        _ = g.fanin := by simp
    exact hws_ltf.trans (C.fanin_le_size j)
  have hmid_eval : ∀ (j : Fin C.s) (w : Fin (2 * N) → Bool),
      (midGateToLTF j).eval w = (C.mid j).eval w := fun j w => by
    let g := C.mid j
    let hmaj_j : ∃ t : Nat, g.φ = fun c => decide (t ≤ c) := hmaj j
    have hφ : g.φ = fun c => decide (Classical.choose hmaj_j ≤ c) := Classical.choose_spec hmaj_j
    have hsum_eq : (midGateToLTF j).weightedSum w +
        (∑ a : Fin g.fanin, match g.ands a with | [] => (1 : ℤ) | [l] => if l.pol then 0 else 1 | _ => 0) =
        ((g.count w : ℕ) : ℤ) := by
      dsimp only [LTFGate.weightedSum, midGateToLTF, MidGate.count, g]
      rw [intSum_finRange_eq, Finset.natCast_card_filter]
      have hif : ∀ p : Fin (2 * N),
          (if w p then ∑ a : Fin (C.mid j).fanin,
              match (C.mid j).ands a with
              | [l] => if l.var = p then if l.pol then (1 : ℤ) else -1 else 0 | _ => 0
            else 0) =
          ∑ a : Fin (C.mid j).fanin, if w p then
              match (C.mid j).ands a with
              | [l] => if l.var = p then if l.pol then (1 : ℤ) else -1 else 0 | _ => 0
            else 0 := fun p => by cases w p <;> simp
      simp_rw [hif]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hlen := hfan j a
      cases ha : (C.mid j).ands a with
      | nil => simp [AndGate.eval]
      | cons l tl =>
          cases tl with
          | nil =>
              have hite : ∀ p : Fin (2 * N),
                  (if w p = true then if l.var = p then if l.pol = true then (1 : ℤ) else -1 else 0 else 0) =
                  if l.var = p then (if w l.var = true then if l.pol = true then (1 : ℤ) else -1 else 0) else 0 :=
                fun p => by by_cases hp : l.var = p <;> simp [hp]
              simp_rw [hite]
              simp only [Finset.sum_ite_eq Finset.univ l.var, Finset.mem_univ, ↓reduceIte]
              cases hpol : l.pol <;> cases hwp : w l.var <;> simp [AndGate.eval, Lit.eval, hpol, hwp]
          | cons _ _ => rw [ha] at hlen; simp at hlen
    dsimp only [LTFGate.eval, MidGate.eval]
    change decide ((midGateToLTF j).threshold ≤ (midGateToLTF j).weightedSum w) = g.φ (g.count w)
    rw [hφ]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    have hthr : (midGateToLTF j).threshold = ((Classical.choose hmaj_j : ℕ) : ℤ) -
        ∑ a : Fin g.fanin, match g.ands a with | [] => (1 : ℤ) | [l] => if l.pol then 0 else 1 | _ => 0 := rfl
    rw [hthr]
    omega
  let D2 : Depth2ThrMajCircuit (2 * N) C.size :=
    { s := C.s
      bottom := midGateToLTF
      weight_le := hmid_weight
      topW := fun j => (C.wt j : ℝ)
      topTheta := (C.θ : ℝ) }
  have hD2_eval : ∀ x y : Fin N → Bool, D2.eval (joinTwoParty x y) = F x y := by
    intro x y
    rw [← hC x y]
    dsimp only [D2, Depth2ThrMajCircuit.eval, Depth3Circuit.eval, Depth3Circuit.linForm, boolInt]
    have hsum_cast : (∑ j : Fin C.s, (C.wt j : ℝ) *
        if (midGateToLTF j).eval (joinTwoParty x y) then (1 : ℝ) else 0) =
        ((∑ j : Fin C.s, C.wt j * if (C.mid j).eval (joinTwoParty x y) then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmid_eval j (joinTwoParty x y)]
    rw [hsum_cast]
    exact Bool.decide_congr Int.cast_le
  exact thr_of_maj_signRank_le D2 F hD2_eval

/-- Polynomial-size two-party family class `THR ∘ MAJ` (bounded bottom weights). -/
def HasPolyTHRofMAJ (bits : ℕ → ℕ) (F : ∀ t, (Fin (bits t) → Bool) → (Fin (bits t) → Bool) → Bool) : Prop :=
  ∃ A k : ℕ, ∀ t, ∃ (W : ℕ) (C : Depth2ThrMajCircuit (2 * bits t) W),
    C.s ≤ A * (bits t + 2) ^ k ∧ W ≤ A * (bits t + 2) ^ k ∧
    ∀ x y, C.eval (joinTwoParty x y) = F t x y

/-- Polynomial-size two-party family class `THR ∘ THR` (unbounded bottom weights). -/
def HasPolyTHRofTHR (bits : ℕ → ℕ) (F : ∀ t, (Fin (bits t) → Bool) → (Fin (bits t) → Bool) → Bool) : Prop :=
  ∃ A k : ℕ, ∀ t, ∃ C : Depth2ThrThrCircuit (2 * bits t),
    C.s ≤ A * (bits t + 2) ^ k ∧ ∀ x y, C.eval (joinTwoParty x y) = F t x y

/-- **Exponential Lower Bound for `EDL` Against `THR ∘ MAJ` (`edl_thr_maj_exp_lb`):**
Any `Depth2ThrMajCircuit` of `s` bottom gates and weight sum `≤ W` computing `edlFn (cmEll t) (cmWidth t)`
satisfies `2 ^ t ≤ s * (2 * W + 1) + 1`, and any `Depth3Circuit` (`BottomFaninLe 1`, `∀ j, (mid j).IsMaj`)
satisfies `2 ^ t ≤ C.s * (2 * C.size + 1) + 1`. -/
theorem edl_thr_maj_exp_lb {t W : ℕ} (ht : 1 ≤ t)
    (C : Depth2ThrMajCircuit (2 * cmBits t) W)
    (hC : ∀ x y : Fin (cmEll t) → Fin (cmWidth t) → Bool,
      C.eval (joinTwoParty (flattenBlocks (by dsimp only [cmWidth]; omega : 0 < cmWidth t) x)
        (flattenBlocks (by dsimp only [cmWidth]; omega : 0 < cmWidth t) y)) =
        edlFn (cmEll t) (cmWidth t) x y) :
    2 ^ t ≤ C.s * (2 * W + 1) + 1 := by
  have hm : 0 < cmWidth t := by dsimp only [cmWidth]; omega
  let e := blockWordEquiv (cmEll t) (cmWidth t) hm
  let Fword := fun x y : Fin (cmBits t) → Bool =>
    edlFn (cmEll t) (cmWidth t) (e.symm x) (e.symm y)
  have hCw : ∀ x y, C.eval (joinTwoParty x y) = Fword x y := fun x y => by
    have h1 := hC (e.symm x) (e.symm y)
    have hx : e (e.symm x) = x := e.apply_symm_apply x
    have hy : e (e.symm y) = y := e.apply_symm_apply y
    change C.eval (joinTwoParty (e (e.symm x)) (e (e.symm y))) =
        edlFn (cmEll t) (cmWidth t) (e.symm x) (e.symm y) at h1
    rwa [hx, hy] at h1
  have hsr_ub := thr_of_maj_signRank_le C Fword hCw
  have hsr_edl := (edl_signRank_exp_lb ht).2
  have hsr_eq : signRank (sgnMatrix (edlFn (cmEll t) (cmWidth t))) ≤ signRank (sgnMatrix Fword) := by
    rw [signRank_le_iff (isSignMatrix_sgnMatrix _)]
    obtain ⟨u, v, huv⟩ := signRank_spec (isSignMatrix_sgnMatrix Fword)
    refine ⟨fun x => u (e x), fun y => v (e y), fun x y => ?_⟩
    have hf : edlFn (cmEll t) (cmWidth t) x y = Fword (e x) (e y) := by
      simp [Fword]
    have h := huv (e x) (e y)
    dsimp only [sgnMatrix] at h ⊢
    rwa [← hf] at h
  omega

/-- Convert any finite real threshold over `{0, 1}^s` to an exact integer `LTFGate s` via
rational perturbation (`exists_rat_btwn`) and common-denominator clearing. -/
private theorem realThreshold_to_ltfGate (s : ℕ) (w : Fin s → ℝ) (θ : ℝ) :
    ∃ g : LTFGate s, ∀ z : Fin s → Bool,
      decide (θ ≤ ∑ j : Fin s, w j * if z j then (1 : ℝ) else 0) = g.eval z := by
  classical
  let evalR : (Fin s → Bool) → ℝ := fun z => ∑ j : Fin s, w j * if z j then (1 : ℝ) else 0
  let Fset : Finset (Fin s → Bool) := Finset.univ.filter fun z => evalR z < θ
  by_cases hne : Fset.Nonempty
  · let M : ℝ := (Fset.image evalR).max' (Finset.image_nonempty.mpr hne)
    have hM_lt : M < θ := by
      rw [Finset.max'_lt_iff]
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hz).2
    let θ' : ℝ := (M + θ) / 2
    let mar : ℝ := (θ - M) / 2
    have hmar_pos : 0 < mar := by dsimp only [mar]; linarith
    have hsep : ∀ z : Fin s → Bool,
        (θ ≤ evalR z → mar ≤ evalR z - θ') ∧ (evalR z < θ → mar ≤ θ' - evalR z) := fun z => by
      constructor
      · intro hge; dsimp only [θ', mar]; linarith
      · intro hlt
        have hzF : z ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle : evalR z ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hzF)
        dsimp only [θ', mar]; linarith
    let δ : ℝ := mar / (2 * ((s : ℝ) + 2))
    have hδ_pos : 0 < δ := by positivity
    have hrat_w : ∀ j : Fin s, ∃ q : ℚ, |((q : ℝ) - w j)| < δ := fun j => by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show w j - δ < w j + δ by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose qw hqw using hrat_w
    obtain ⟨qθ, hqθ1, hqθ2⟩ := exists_rat_btwn (show θ' - δ < θ' + δ by linarith)
    have hqθ : |((qθ : ℝ) - θ')| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    let D : ℕ := qθ.den * ∏ j : Fin s, (qw j).den
    have hD_pos : 0 < D := Nat.mul_pos qθ.pos (Finset.prod_pos fun j _ => (qw j).pos)
    have hD_real_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    let wi : Fin s → ℤ := fun j => (qw j).num * ((D / (qw j).den : ℕ) : ℤ)
    let θi : ℤ := qθ.num * ((D / qθ.den : ℕ) : ℤ)
    have hwi_cast : ∀ j : Fin s, ((wi j : ℤ) : ℝ) = (D : ℝ) * (qw j : ℝ) := fun j => by
      have hdvd : (qw j).den ∣ D := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
      have hden_ne : ((qw j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (qw j).pos)
      have hmulR : ((qw j).den : ℝ) * ((D / (qw j).den : ℕ) : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      simp only [wi, Int.cast_mul, Int.cast_natCast, Rat.cast_def, ← hmulR]
      field_simp [hden_ne]
    have hθi_cast : ((θi : ℤ) : ℝ) = (D : ℝ) * (qθ : ℝ) := by
      have hdvd : qθ.den ∣ D := Dvd.dvd.mul_right (dvd_refl _) _
      have hden_ne : (qθ.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt qθ.pos)
      have hmulR : (qθ.den : ℝ) * ((D / qθ.den : ℕ) : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      simp only [θi, Int.cast_mul, Int.cast_natCast, Rat.cast_def, ← hmulR]
      field_simp [hden_ne]
    refine ⟨{ weights := wi, threshold := θi }, fun z => ?_⟩
    have hlin_eq : (({ weights := wi, threshold := θi } : LTFGate s).weightedSum z : ℝ) =
        (D : ℝ) * ∑ j : Fin s, (qw j : ℝ) * if z j then (1 : ℝ) else 0 := by
      dsimp only [LTFGate.weightedSum]
      rw [intSum_finRange_eq]; push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by cases z j <;> simp [hwi_cast j]
    have hdiff : |(∑ j : Fin s, (qw j : ℝ) * if z j then (1 : ℝ) else 0) - evalR z| ≤
        (s : ℝ) * δ := by
      dsimp only [evalR]
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ j : Fin s, ((qw j : ℝ) * (if z j then (1 : ℝ) else 0) -
            w j * (if z j then (1 : ℝ) else 0))|
          ≤ ∑ j : Fin s, |(qw j : ℝ) * (if z j then (1 : ℝ) else 0) -
              w j * (if z j then (1 : ℝ) else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin s, δ := by
              refine Finset.sum_le_sum fun j _ => ?_
              cases z j
              · simp [le_of_lt hδ_pos]
              · simp [le_of_lt (hqw j)]
        _ = (s : ℝ) * δ := by simp
    have hsδ : ((s : ℝ) + 1) * δ < mar := by
      dsimp only [δ]
      have hpos_den : (0 : ℝ) < 2 * ((s : ℝ) + 2) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos_den]
      nlinarith
    dsimp only [LTFGate.eval]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hge
      have hm_le := (hsep z).1 hge
      have hdiff_abs := abs_le.mp hdiff
      have hqθ_abs := abs_lt.mp hqθ
      have hlt_q : (qθ : ℝ) ≤ ∑ j : Fin s, (qw j : ℝ) * if z j then (1 : ℝ) else 0 := by
        linarith
      have hmul : (θi : ℝ) ≤ (({ weights := wi, threshold := θi } : LTFGate s).weightedSum z : ℝ) := by
        rw [hθi_cast, hlin_eq]
        exact mul_le_mul_of_nonneg_left hlt_q (le_of_lt hD_real_pos)
      exact_mod_cast hmul
    · intro hge
      by_contra hlt
      have hlt' : evalR z < θ := lt_of_not_ge hlt
      have hm_le := (hsep z).2 hlt'
      have hdiff_abs := abs_le.mp hdiff
      have hqθ_abs := abs_lt.mp hqθ
      have hlt_q : (∑ j : Fin s, (qw j : ℝ) * if z j then (1 : ℝ) else 0) < (qθ : ℝ) := by
        linarith
      have hmul : (({ weights := wi, threshold := θi } : LTFGate s).weightedSum z : ℝ) < (θi : ℝ) := by
        rw [hθi_cast, hlin_eq]
        exact mul_lt_mul_of_pos_left hlt_q hD_real_pos
      have hgeR : (θi : ℝ) ≤ (({ weights := wi, threshold := θi } : LTFGate s).weightedSum z : ℝ) := by
        exact_mod_cast hge
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨{ weights := fun _ => 0, threshold := 0 }, fun z => ?_⟩
    have hge : θ ≤ evalR z := by
      by_contra hlt
      have hzF : z ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩
      rw [hne] at hzF
      exact Finset.notMem_empty _ hzF
    have h0 : ({ weights := fun _ => 0, threshold := 0 } : LTFGate s).weightedSum z = 0 := by
      dsimp only [LTFGate.weightedSum]
      have hz0 : ∀ l : List (Fin s), intSum l (fun _ => (0 : ℤ)) = 0 := fun l => by
        induction l with | nil => rfl | cons _ l ih => simp [ih]
      have hif : (fun i : Fin s => if z i then (0 : ℤ) else 0) = fun _ => 0 := by
        funext i; cases z i <;> rfl
      rw [hif, hz0]
    dsimp only [LTFGate.eval]
    rw [h0]
    simp [evalR] at hge
    simp [hge]

/-- Elementary exponential-beats-polynomial witness: `B * (2^s + 2)^d < 2^(2^s)` for
`s = B + 2 * d + 4`. -/
private theorem exp_gt_poly_at_two_pow (B d : ℕ) :
    let s := B + 2 * d + 4
    B * (2 ^ s + 2) ^ d < 2 ^ (2 ^ s) := by
  intro s
  have hB_lt : B < 2 ^ B := Nat.lt_pow_self (n := B) (by decide : 1 < 2)
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have h2_le : 2 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs1
  have hpow2 : (2 ^ s + 2) ^ d ≤ 2 ^ (d * (s + 1)) := by
    have hadd : 2 ^ s + 2 ≤ 2 ^ (s + 1) := by rw [Nat.pow_succ 2 s]; omega
    calc (2 ^ s + 2) ^ d ≤ (2 ^ (s + 1)) ^ d := Nat.pow_le_pow_left hadd d
      _ = 2 ^ (d * (s + 1)) := by rw [← pow_mul, mul_comm]
  have hmul : B * (2 ^ s + 2) ^ d < 2 ^ (B + d * (s + 1)) := calc
    B * (2 ^ s + 2) ^ d ≤ B * 2 ^ (d * (s + 1)) := Nat.mul_le_mul_left B hpow2
    _ < 2 ^ B * 2 ^ (d * (s + 1)) := Nat.mul_lt_mul_of_pos_right hB_lt (Nat.pow_pos (by decide))
    _ = 2 ^ (B + d * (s + 1)) := (Nat.pow_add 2 B (d * (s + 1))).symm
  have hBd_lt : B + d * (s + 1) < 2 ^ s := by
    have h1 : B + 1 ≤ 2 ^ B := Nat.lt_pow_self (n := B) (by decide : 1 < 2)
    have h2 : d + 1 ≤ 2 ^ d := Nat.lt_pow_self (n := d) (by decide : 1 < 2)
    have h4 : (d + 1) ^ 2 ≤ 2 ^ (2 * d) := calc
      (d + 1) ^ 2 ≤ (2 ^ d) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 2 ^ (2 * d) := by rw [← pow_mul]; ring_nf
    have hs_eq : 2 ^ s = 16 * 2 ^ B * 2 ^ (2 * d) := by
      dsimp only [s]; rw [Nat.pow_add, Nat.pow_add]
      have h16 : 2 ^ 4 = 16 := by decide
      rw [h16]; ring
    have hprod : 16 * (B + 1) * (d + 1) ^ 2 ≤ 2 ^ s := by
      rw [hs_eq]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 h1)).trans (Nat.mul_le_mul_left _ h4)
    have hlt_prod : B + d * (s + 1) < 16 * (B + 1) * (d + 1) ^ 2 := by
      dsimp only [s]
      rw [show 16 * (B + 1) * (d + 1) ^ 2 =
        16 * B * d ^ 2 + 32 * B * d + 16 * B + 16 * d ^ 2 + 32 * d + 16 by ring]
      nlinarith
    exact hlt_prod.trans_le hprod
  exact hmul.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) hBd_lt)

/-- **`THR ∘ MAJ ⊊ THR ∘ THR` (`thr_maj_strict_subset_thr_thr`):**
1. Inclusion `THR ∘ MAJ ⊆ THR ∘ THR` (`HasPolyTHRofMAJ → HasPolyTHRofTHR`).
2. Strictness: the explicit Chattopadhyay–Mande family lies in linear-size `THR ∘ THR`
   (`HasPolyTHRofTHR`, `2 · cmEll (t + 1) ≤ 2 · cmBits (t + 1)`) yet lies outside polynomial-size
   `THR ∘ MAJ` (`¬ HasPolyTHRofMAJ`). -/
theorem thr_maj_strict_subset_thr_thr :
    (∀ bits F, HasPolyTHRofMAJ bits F → HasPolyTHRofTHR bits F) ∧
    (let bits : ℕ → ℕ := fun t => cmBits (t + 1)
     let F : ∀ t, (Fin (bits t) → Bool) → (Fin (bits t) → Bool) → Bool := fun t x y =>
       let hm : 0 < cmWidth (t + 1) := by dsimp only [cmWidth]; omega
       edlFn (cmEll (t + 1)) (cmWidth (t + 1)) (unflattenBlocks hm x) (unflattenBlocks hm y)
     HasPolyTHRofTHR bits F ∧ ¬ HasPolyTHRofMAJ bits F) := by
  refine ⟨?_, ?_⟩
  · rintro bits F ⟨A, k, hF⟩
    refine ⟨A, k, fun t => ?_⟩
    obtain ⟨W, C, hs, _, hC⟩ := hF t
    obtain ⟨gTop, hgTop⟩ := realThreshold_to_ltfGate C.s C.topW C.topTheta
    refine ⟨{ s := C.s, bottom := C.bottom, top := gTop }, hs, fun x y => ?_⟩
    rw [← hC x y]
    dsimp only [Depth2ThrThrCircuit.eval, Depth2ThrMajCircuit.eval]
    exact (hgTop (fun j => (C.bottom j).eval (joinTwoParty x y))).symm
  · dsimp only
    let bits : ℕ → ℕ := fun t => cmBits (t + 1)
    let F : ∀ t, (Fin (bits t) → Bool) → (Fin (bits t) → Bool) → Bool := fun t x y =>
      let hm : 0 < cmWidth (t + 1) := by dsimp only [cmWidth]; omega
      edlFn (cmEll (t + 1)) (cmWidth (t + 1)) (unflattenBlocks hm x) (unflattenBlocks hm y)
    refine ⟨⟨2, 1, fun t => ?_⟩, ?_⟩
    · have hm : 0 < cmWidth (t + 1) := by dsimp only [cmWidth]; omega
      refine ⟨edlThrThrCircuit (cmEll (t + 1)) (cmWidth (t + 1)) hm, ?_, fun x y => ?_⟩
      · have hcm : 2 * cmEll (t + 1) ≤ 2 * (cmBits (t + 1) + 2) ^ 1 := by
          rw [pow_one]
          have hcm_le : cmEll (t + 1) ≤ cmBits (t + 1) := by
            dsimp only [cmBits, cmWidth]
            exact Nat.le_mul_of_pos_right _ (by omega)
          omega
        exact hcm
      · have hflx : flattenBlocks hm (unflattenBlocks hm x) = x :=
          (blockWordEquiv (cmEll (t + 1)) (cmWidth (t + 1)) hm).apply_symm_apply x
        have hfly : flattenBlocks hm (unflattenBlocks hm y) = y :=
          (blockWordEquiv (cmEll (t + 1)) (cmWidth (t + 1)) hm).apply_symm_apply y
        have h := (edl_in_thr_of_thr (cmEll (t + 1)) (cmWidth (t + 1)) hm
          (unflattenBlocks hm x) (unflattenBlocks hm y)).2
        rw [hflx, hfly] at h
        exact h
    · rintro ⟨A, k, hMAJ⟩
      have hpoly_t : ∀ t, 2 ^ (t + 1) ≤
          (4 * (A + 1) ^ 2 * 423938 ^ (2 * k)) * (t + 2) ^ (8 * k) := fun t => by
        obtain ⟨W, C, hs, hW, hC⟩ := hMAJ t
        have hm : 0 < cmWidth (t + 1) := by dsimp only [cmWidth]; omega
        have hlb := edl_thr_maj_exp_lb (by omega : 1 ≤ t + 1) C fun x y => by
          have hflx : unflattenBlocks hm (flattenBlocks hm x) = x :=
            (blockWordEquiv (cmEll (t + 1)) (cmWidth (t + 1)) hm).left_inv x
          have hfly : unflattenBlocks hm (flattenBlocks hm y) = y :=
            (blockWordEquiv (cmEll (t + 1)) (cmWidth (t + 1)) hm).left_inv y
          simpa [F, hflx, hfly] using hC (flattenBlocks hm x) (flattenBlocks hm y)
        have hcm := cmBits_le (t := t + 1) (by omega)
        have hbase : cmBits (t + 1) + 2 ≤ 423938 * (t + 2) ^ 4 := by
          calc cmBits (t + 1) + 2
              ≤ 423936 * (t + 1) ^ 4 + 2 := Nat.add_le_add_right hcm 2
            _ ≤ 423936 * (t + 2) ^ 4 + 2 * (t + 2) ^ 4 := by
                refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)) ?_
                have hpos : 1 ≤ (t + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
                omega
            _ = 423938 * (t + 2) ^ 4 := by ring
        have hpow_b : (cmBits (t + 1) + 2) ^ k ≤ 423938 ^ k * (t + 2) ^ (4 * k) := by
          calc (cmBits (t + 1) + 2) ^ k
              ≤ (423938 * (t + 2) ^ 4) ^ k := Nat.pow_le_pow_left hbase k
            _ = 423938 ^ k * (t + 2) ^ (4 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul]
        let S0 := A * (cmBits (t + 1) + 2) ^ k
        have hS0 : S0 ≤ A * 423938 ^ k * (t + 2) ^ (4 * k) := by
          dsimp only [S0]
          calc A * (cmBits (t + 1) + 2) ^ k
              ≤ A * (423938 ^ k * (t + 2) ^ (4 * k)) := Nat.mul_le_mul_left A hpow_b
            _ = A * 423938 ^ k * (t + 2) ^ (4 * k) := by ring
        have hquad : C.s * (2 * W + 1) + 1 ≤ 4 * (S0 + 1) ^ 2 := by
          have hs' : C.s ≤ S0 := hs
          have hW' : W ≤ S0 := hW
          have h1 : C.s * (2 * W + 1) + 1 ≤ S0 * (2 * S0 + 1) + 1 :=
            Nat.succ_le_succ (Nat.mul_le_mul hs' (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hW')))
          have h2 : S0 * (2 * S0 + 1) + 1 ≤ 4 * (S0 + 1) ^ 2 := by nlinarith
          exact h1.trans h2
        have hS01 : S0 + 1 ≤ (A + 1) * 423938 ^ k * (t + 2) ^ (4 * k) := by
          have hp1 : 1 ≤ 423938 ^ k := Nat.one_le_pow _ _ (by decide)
          have hp2 : 1 ≤ (t + 2) ^ (4 * k) := Nat.one_le_pow _ _ (by omega)
          have h12 : 1 ≤ 423938 ^ k * (t + 2) ^ (4 * k) := Nat.mul_pos hp1 hp2
          calc S0 + 1 ≤ A * 423938 ^ k * (t + 2) ^ (4 * k) + 423938 ^ k * (t + 2) ^ (4 * k) := by
                omega
            _ = (A + 1) * 423938 ^ k * (t + 2) ^ (4 * k) := by ring
        calc 2 ^ (t + 1)
            ≤ C.s * (2 * W + 1) + 1 := hlb
          _ ≤ 4 * (S0 + 1) ^ 2 := hquad
          _ ≤ 4 * ((A + 1) * 423938 ^ k * (t + 2) ^ (4 * k)) ^ 2 :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hS01 2)
          _ = (4 * (A + 1) ^ 2 * 423938 ^ (2 * k)) * (t + 2) ^ (8 * k) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 4 * k * 2 = 8 * k by ring,
                show k * 2 = 2 * k by ring]; ring
      let B0 := 4 * (A + 1) ^ 2 * 423938 ^ (2 * k)
      let s := B0 + 2 * (8 * k) + 4
      have hbad := hpoly_t (2 ^ s)
      have hlt := exp_gt_poly_at_two_pow B0 (8 * k)
      change B0 * (2 ^ s + 2) ^ (8 * k) < 2 ^ (2 ^ s) at hlt
      have h2pow : 2 ^ (2 ^ s) < 2 ^ (2 ^ s + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      exact absurd (h2pow.trans (hbad.trans_lt hlt)) (lt_irrefl _)

/-! ## Section 5: `P^{MA^{cc}} ⊈ UPP^{cc}` Communication Class Separation -/

/-- Deterministic binary communication/query tree with adaptive queries to `MA^{cc}` oracle
predicates `g : X → Y → Bool`, each certified to satisfy `HasMACost g m c`. -/
inductive MAOracleCommProtocol (X Y : Type) (m c : ℕ) where
  -- Output leaf.
  | leaf : Bool → MAOracleCommProtocol X Y m c
  -- Deterministic Alice communication bit.
  | alice : (X → Bool) → MAOracleCommProtocol X Y m c → MAOracleCommProtocol X Y m c →
      MAOracleCommProtocol X Y m c
  -- Deterministic Bob communication bit.
  | bob : (Y → Bool) → MAOracleCommProtocol X Y m c → MAOracleCommProtocol X Y m c →
      MAOracleCommProtocol X Y m c
  -- Adaptive query to an `MA^{cc}` oracle predicate with cost ≤ `(m, c)`.
  | query (g : X → Y → Bool) (hg : HasMACost g m c)
      (onFalse onTrue : MAOracleCommProtocol X Y m c) : MAOracleCommProtocol X Y m c

/-- Evaluate an `MAOracleCommProtocol` on `(x, y)`. -/
def MAOracleCommProtocol.eval {X Y : Type} {m c : ℕ} :
    MAOracleCommProtocol X Y m c → X → Y → Bool
  | .leaf b, _, _ => b
  | .alice f l r, x, y => if f x then r.eval x y else l.eval x y
  | .bob f l r, x, y => if f y then r.eval x y else l.eval x y
  | .query g _ l r, x, y => if g x y then r.eval x y else l.eval x y

/-- Worst-case number of deterministic bits plus adaptive `MA^{cc}` queries. -/
def MAOracleCommProtocol.cost {X Y : Type} {m c : ℕ} : MAOracleCommProtocol X Y m c → ℕ
  | .leaf _ => 0
  | .alice _ l r => 1 + max l.cost r.cost
  | .bob _ l r => 1 + max l.cost r.cost
  | .query _ _ l r => 1 + max l.cost r.cost

/-- `P^{MA^{cc}}` resource bound: computable in `≤ q` deterministic bits/oracle queries, where
every oracle predicate has `MA^{cc}` cost `≤ (m, c)`. -/
def HasPMACost {X Y : Type} (f : X → Y → Bool) (q m c : ℕ) : Prop :=
  ∃ π : MAOracleCommProtocol X Y m c, π.cost ≤ q ∧ ∀ x y, π.eval x y = f x y

/-- The oracle communication complexity class `P^{MA^{cc}}`: polylogarithmic queries and
deterministic communication to a polylogarithmic-cost `MA^{cc}` oracle. -/
def InPMACC (F : CommFamily) : Prop :=
  ∃ q m c : ℕ → ℕ,
    PolylogCost F.inputBits q ∧ PolylogCost F.inputBits m ∧ PolylogCost F.inputBits c ∧
    ∀ n, HasPMACost (F.fn n) (q n) (m n) (c n)

/-- Every `MA^{cc}` family lies in `P^{MA^{cc}}` via one root oracle query. -/
theorem inMAcc_subset_inPMACC {F : CommFamily} (h : InMAcc F) : InPMACC F := by
  obtain ⟨m, c, hm, hc, hMA⟩ := h
  refine ⟨fun _ => 1, m, c, polylogCost_const _ 1, hm, hc, fun n => ?_⟩
  refine ⟨.query (F.fn n) (hMA n) (.leaf false) (.leaf true), by simp [MAOracleCommProtocol.cost],
    fun x y => ?_⟩
  simp [MAOracleCommProtocol.eval]

/-- Two-party inner product mod 2 on `Fin m → Bool`. -/
def ip2Fin (m : ℕ) (r v : Fin m → Bool) : Bool :=
  (List.finRange m).foldl (fun acc j => xor acc (r j && v j)) false

private theorem foldl_xor_shift_cm {α : Type} (f : α → Bool) :
    ∀ (l : List α) (b : Bool),
      l.foldl (fun acc x => xor acc (f x)) b = xor b (l.foldl (fun acc x => xor acc (f x)) false)
  | [], b => by simp
  | a :: l, b => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_shift_cm f l (xor b (f a)), foldl_xor_shift_cm f l (f a)]
      cases b <;> cases f a <;> cases l.foldl (fun acc x => xor acc (f x)) false <;> rfl

private theorem ip2Fin_xor_right {m : ℕ} (r u v : Fin m → Bool) :
    xor (ip2Fin m r u) (ip2Fin m r v) = ip2Fin m r (fun j => xor (u j) (v j)) := by
  dsimp only [ip2Fin]
  have hind : ∀ (l : List (Fin m)),
      xor (l.foldl (fun acc j => xor acc (r j && u j)) false)
          (l.foldl (fun acc j => xor acc (r j && v j)) false) =
        l.foldl (fun acc j => xor acc (r j && xor (u j) (v j))) false := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_shift_cm _ l (r a && u a), foldl_xor_shift_cm _ l (r a && v a),
          foldl_xor_shift_cm _ l (r a && xor (u a) (v a)), ← ih]
        cases r a <;> cases u a <;> cases v a <;>
          cases l.foldl (fun acc j => xor acc (r j && u j)) false <;>
          cases l.foldl (fun acc j => xor acc (r j && v j)) false <;> rfl
  exact hind (List.finRange m)

private theorem ip2Fin_flip_coord {m : ℕ} (r d : Fin m → Bool) (j0 : Fin m) (hd : d j0 = true) :
    ip2Fin m (fun j => if j = j0 then !(r j) else r j) d = !(ip2Fin m r d) := by
  dsimp only [ip2Fin]
  let r' : Fin m → Bool := fun j => if j = j0 then !(r j) else r j
  have hfold : ∀ (l : List (Fin m)), l.Nodup →
      xor (l.foldl (fun acc j => xor acc (r' j && d j)) false)
          (l.foldl (fun acc j => xor acc (r j && d j)) false) =
        decide (j0 ∈ l) := fun l hnd => by
    induction l with
    | nil => simp
    | cons a l ih =>
        obtain ⟨hanot, hlnd⟩ := List.nodup_cons.mp hnd
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_shift_cm _ l (r' a && d a), foldl_xor_shift_cm _ l (r a && d a)]
        have ih' := ih hlnd
        generalize hx : l.foldl (fun acc j => xor acc (r' j && d j)) false = x
        generalize hy : l.foldl (fun acc j => xor acc (r j && d j)) false = y
        rw [hx, hy] at ih'
        by_cases ha : a = j0
        · subst ha
          have hmem : a ∉ l := hanot
          have hiff : xor x y = false := by simpa [hmem] using ih'
          have hra : r' a = !(r a) := by simp [r']
          rw [hra, hd]
          cases hr : r a <;> cases hx0 : x <;> cases hy0 : y <;> simp_all
        · have hra : r' a = r a := by simp [r', ha]
          have hne : j0 ≠ a := Ne.symm ha
          have hiff : xor x y = decide (j0 ∈ l) := ih'
          rw [hra]
          simp only [List.mem_cons, hne, false_or]
          cases hda : r a && d a <;> cases hx0 : x <;> cases hy0 : y <;> simp_all
  have heq := hfold (List.finRange m) (List.nodup_finRange m)
  simp only [List.mem_finRange, decide_true] at heq
  cases a : (List.finRange m).foldl (fun acc j => xor acc (r' j && d j)) false <;>
    cases b : (List.finRange m).foldl (fun acc j => xor acc (r j && d j)) false <;>
    simp_all

private theorem card_ip2Fin_eq_of_ne {m : ℕ} {u v : Fin m → Bool} (huv : u ≠ v) :
    2 * (Finset.univ.filter fun r : Fin m → Bool => decide (ip2Fin m r u = ip2Fin m r v)).card =
      2 ^ m := by
  have hex : ∃ j0 : Fin m, u j0 ≠ v j0 := by
    by_contra hall; push Not at hall; exact huv (funext hall)
  obtain ⟨j0, hj0⟩ := hex
  let d : Fin m → Bool := fun j => xor (u j) (v j)
  have hd : d j0 = true := by cases hu : u j0 <;> cases hv : v j0 <;> simp_all [d]
  let flip : (Fin m → Bool) → (Fin m → Bool) := fun r j => if j = j0 then !(r j) else r j
  have hflip_inv : ∀ r, flip (flip r) = r := fun r => by
    funext j; dsimp only [flip]; split_ifs <;> simp
  let A := Finset.univ.filter fun r : Fin m → Bool => decide (ip2Fin m r u = ip2Fin m r v)
  let B := Finset.univ.filter fun r : Fin m → Bool => decide (ip2Fin m r u ≠ ip2Fin m r v)
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun r _ => flip r) ?_ ?_ ?_
    · intro r hr
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hr ⊢
      have h1 : ip2Fin m r d = false := by
        dsimp only [d]; rw [← ip2Fin_xor_right, hr, Bool.xor_self]
      have h2 := ip2Fin_flip_coord r d j0 hd
      rw [h1] at h2
      change ip2Fin m (flip r) d = true at h2
      rw [show d = fun j => xor (u j) (v j) from rfl, ← ip2Fin_xor_right] at h2
      intro heq
      rw [heq, Bool.xor_self] at h2
      cases h2
    · intro r₁ _ r₂ _ h
      have h' := congrArg flip h
      rwa [hflip_inv, hflip_inv] at h'
    · intro r hr
      refine ⟨flip r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv r⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hr
      have h1 : ip2Fin m r d = true := by
        dsimp only [d]; rw [← ip2Fin_xor_right]
        cases a : ip2Fin m r u <;> cases b : ip2Fin m r v <;> simp_all
      have h2 := ip2Fin_flip_coord r d j0 hd
      rw [h1] at h2
      change ip2Fin m (flip r) d = false at h2
      rw [show d = fun j => xor (u j) (v j) from rfl, ← ip2Fin_xor_right] at h2
      rw [decide_eq_true_eq]
      cases a : ip2Fin m (flip r) u <;> cases b : ip2Fin m (flip r) v <;> simp_all
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun r hA hB => by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hA hB
    exact hB hA
  have hunion : A ∪ B = Finset.univ := by
    ext r
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, iff_true]
    exact em _
  have huniv : A.card + B.card = 2 ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  rw [← hAB] at huniv
  have h2A : 2 * A.card = 2 ^ m := by omega
  convert h2A

/-- Interval existence predicate `∃ i ∈ [lo, hi), x i = y i`. -/
def eqInRange (ℓ m lo hi : ℕ) (x y : Fin ℓ → Fin m → Bool) : Bool :=
  decide (∃ i : Fin ℓ, lo ≤ i.val ∧ i.val < hi ∧ x i = y i)

/-- **Interval-Equality `MA^{cc}` Oracle Protocol (`eqInRange_hasMACost`):**
`eqInRange ℓ m lo hi` admits an `MA^{cc}` protocol with `Nat.clog 2 (max ℓ 1)` Merlin bits and
3 bits of Arthur communication. -/
theorem eqInRange_hasMACost (ℓ m lo hi : ℕ) :
    HasMACost (eqInRange ℓ m lo hi) (Nat.clog 2 (max ℓ 1)) 3 := by
  classical
  let R := 2 ^ (2 * m)
  have hR_pos : 0 < R := Nat.pow_pos (by decide)
  let Coin := (Fin m → Bool) × (Fin m → Bool)
  have hcard_coin : Fintype.card Coin = R := by
    dsimp only [Coin, R]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      ← pow_add, Nat.two_mul]
  let eR : Fin R ≃ Coin := (Fintype.equivFinOfCardEq hcard_coin).symm
  let prot (w : Fin (2 ^ Nat.clog 2 (max ℓ 1))) (r : Fin R) :
      DetCommProtocol (Fin ℓ → Fin m → Bool) (Fin ℓ → Fin m → Bool) Bool :=
    if hw : w.val < ℓ ∧ lo ≤ w.val ∧ w.val < hi then
      let i : Fin ℓ := ⟨w.val, hw.1⟩
      let c := eR r
      .alice (fun x => ip2Fin m c.1 (x i))
        (.alice (fun x => ip2Fin m c.2 (x i))
          (.bob (fun y => decide (ip2Fin m c.1 (y i) = false && ip2Fin m c.2 (y i) = false))
            (.leaf false) (.leaf true))
          (.bob (fun y => decide (ip2Fin m c.1 (y i) = false && ip2Fin m c.2 (y i) = true))
            (.leaf false) (.leaf true)))
        (.alice (fun x => ip2Fin m c.2 (x i))
          (.bob (fun y => decide (ip2Fin m c.1 (y i) = true && ip2Fin m c.2 (y i) = false))
            (.leaf false) (.leaf true))
          (.bob (fun y => decide (ip2Fin m c.1 (y i) = true && ip2Fin m c.2 (y i) = true))
            (.leaf false) (.leaf true)))
    else .leaf false
  have hcost : ∀ w r, (prot w r).ccCost ≤ 3 := by
    intro w r
    dsimp only [prot]
    split_ifs <;> simp [DetCommProtocol.ccCost]
  have heval : ∀ w r x y, (prot w r).eval x y =
      if hw : w.val < ℓ ∧ lo ≤ w.val ∧ w.val < hi then
        let i : Fin ℓ := ⟨w.val, hw.1⟩
        let c := eR r
        decide (ip2Fin m c.1 (x i) = ip2Fin m c.1 (y i) ∧
          ip2Fin m c.2 (x i) = ip2Fin m c.2 (y i))
      else false := by
    intro w r x y
    dsimp only [prot]
    split_ifs with hw
    · cases h1 : ip2Fin m (eR r).1 (x ⟨w.val, hw.1⟩) <;>
        cases h2 : ip2Fin m (eR r).2 (x ⟨w.val, hw.1⟩) <;>
        cases k1 : ip2Fin m (eR r).1 (y ⟨w.val, hw.1⟩) <;>
        cases k2 : ip2Fin m (eR r).2 (y ⟨w.val, hw.1⟩) <;>
        simp [DetCommProtocol.eval, h1, h2, k1, k2]
    · rfl
  refine ⟨R, hR_pos, prot, hcost, fun x y ht => ?_, fun x y hf w => ?_⟩
  · rw [eqInRange, decide_eq_true_eq] at ht
    obtain ⟨i, hlo, hhi, hxy⟩ := ht
    have hlt_pow : i.val < 2 ^ Nat.clog 2 (max ℓ 1) := by
      have hi1 : i.val < max ℓ 1 := lt_of_lt_of_le i.isLt (le_max_left _ _)
      exact hi1.trans_le (Nat.le_pow_clog (by decide : 1 < 2) (max ℓ 1))
    let w : Fin (2 ^ Nat.clog 2 (max ℓ 1)) := ⟨i.val, hlt_pow⟩
    refine ⟨w, ?_⟩
    have hall : ∀ r : Fin R, (prot w r).eval x y = true := fun r => by
      rw [heval]
      have hw : w.val < ℓ ∧ lo ≤ w.val ∧ w.val < hi := ⟨i.isLt, hlo, hhi⟩
      have hiw : (⟨w.val, hw.1⟩ : Fin ℓ) = i := Fin.ext rfl
      simp only [hw, ↓reduceDIte, hiw, hxy, and_self, decide_true]
    have hc : countFin (fun r => (prot w r).eval x y) = R := by
      dsimp only [countFin]; simp [hall]
    rw [hc]; omega
  · rw [eqInRange, decide_eq_false_iff_not] at hf
    by_cases hw : w.val < ℓ ∧ lo ≤ w.val ∧ w.val < hi
    · let i : Fin ℓ := ⟨w.val, hw.1⟩
      have hne : x i ≠ y i := fun h => hf ⟨i, hw.2.1, hw.2.2, h⟩
      have h21 := card_ip2Fin_eq_of_ne hne
      let S1 := Finset.univ.filter fun c1 : Fin m → Bool => decide (ip2Fin m c1 (x i) = ip2Fin m c1 (y i))
      have hbij : countFin (fun r => (prot w r).eval x y) = S1.card * S1.card := by
        dsimp only [countFin]
        have h1 : (Finset.univ.filter fun r : Fin R => (prot w r).eval x y = true).card =
            (Finset.univ.filter fun c : Coin => decide (ip2Fin m c.1 (x i) = ip2Fin m c.1 (y i) ∧
              ip2Fin m c.2 (x i) = ip2Fin m c.2 (y i))).card := by
          refine Finset.card_bij (fun r _ => eR r) ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            rw [heval] at hr
            simp only [hw] at hr
            exact hr
          · intro r₁ _ r₂ _ h; exact eR.injective h
          · intro c hc
            refine ⟨eR.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eR.apply_symm_apply c⟩
            rw [heval]
            simp only [hw]
            simpa using (Finset.mem_filter.mp hc).2
        have h2 : (Finset.univ.filter fun c : Coin => decide (ip2Fin m c.1 (x i) = ip2Fin m c.1 (y i) ∧
            ip2Fin m c.2 (x i) = ip2Fin m c.2 (y i))) = S1 ×ˢ S1 := by
          ext ⟨c1, c2⟩
          dsimp only [S1]
          rw [Finset.mem_product]
          simp
        rw [h1, h2, Finset.card_product]
      rw [hbij]
      have h4 : 4 * (S1.card * S1.card) = R := by
        dsimp only [R]
        calc 4 * (S1.card * S1.card) = (2 * S1.card) * (2 * S1.card) := by ring
          _ = 2 ^ m * 2 ^ m := by rw [h21]
          _ = 2 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
      omega
    · have hc0 : countFin (fun r => (prot w r).eval x y) = 0 := by
        dsimp only [countFin]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _ htr
        rw [heval] at htr
        simp only [hw, ↓reduceDIte, Bool.false_eq_true] at htr
      rw [hc0]; omega

private theorem ombBool_eq_false_of_suffix_false {ℓ : ℕ} (z : Fin ℓ → Bool)
    (hz : ∀ i : Fin ℓ, z i = false) : ombBool ℓ z = false := by
  have heq : z = fun _ => false := funext hz
  rw [heq, ombBool_all_false]

private theorem ombBool_eq_ombBool_prefix {ℓ k : ℕ} (hk : k ≤ ℓ) (z : Fin ℓ → Bool)
    (hz : ∀ i : Fin ℓ, k ≤ i.val → z i = false) :
    ombBool ℓ z = ombBool k (fun i => z ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  by_cases hall : ∀ i : Fin k, z ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = false
  · have h1 : ombBool ℓ z = false := ombBool_eq_false_of_suffix_false z fun i => by
      by_cases hik : i.val < k
      · exact hall ⟨i.val, hik⟩
      · exact hz i (Nat.le_of_not_lt hik)
    have h2 : ombBool k (fun i => z ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) = false :=
      ombBool_eq_false_of_suffix_false _ hall
    rw [h1, h2]
  · push Not at hall
    let T : Finset (Fin k) := Finset.univ.filter fun i => z ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = true
    have hTne : T.Nonempty := by
      obtain ⟨i, hi⟩ := hall
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        cases hv : z ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ <;> simp_all⟩⟩
    let imax : Fin k := T.max' hTne
    let imaxL : Fin ℓ := ⟨imax.val, lt_of_lt_of_le imax.isLt hk⟩
    have hi_true : z imaxL = true := (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
    have hi_max : ∀ i : Fin ℓ, imaxL.val < i.val → z i = false := fun i hi => by
      by_cases hik : i.val < k
      · by_contra hne
        have hiT : (⟨i.val, hik⟩ : Fin k) ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases hv : z i <;> simp_all⟩
        exact absurd hi (not_lt.mpr (Finset.le_max' T _ hiT))
      · exact hz i (Nat.le_of_not_lt hik)
    have hk_max : ∀ i : Fin k, imax.val < i.val → z ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = false :=
      fun i hi => hi_max ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ hi
    rw [ombBool_eq_of_max z imaxL hi_true hi_max, ombBool_eq_of_max _ imax hi_true hk_max]

private theorem clog2_ceil_half_succ_le (len : ℕ) (hlen : 2 ≤ len) :
    Nat.clog 2 ((len + 1) / 2) + 1 ≤ Nat.clog 2 len := by
  rcases Nat.lt_or_ge (Nat.clog 2 len) 1 with h0 | h1
  · have hle1 : len ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega)
    omega
  · have hpow : len ≤ 2 ^ Nat.clog 2 len := Nat.le_pow_clog (by decide : 1 < 2) len
    have hsplit : 2 ^ Nat.clog 2 len = 2 * 2 ^ (Nat.clog 2 len - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hhalf : (len + 1) / 2 ≤ 2 ^ (Nat.clog 2 len - 1) := by omega
    have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hhalf
    omega

/-- Recursive binary search on `[lo, lo + len)` using `MA^{cc}` interval-equality queries. -/
private def edlBinSearch (ℓ m : ℕ) (lo len : ℕ) :
    MAOracleCommProtocol (Fin ℓ → Fin m → Bool) (Fin ℓ → Fin m → Bool) (Nat.clog 2 (max ℓ 1)) 3 :=
  if _h0 : len = 0 then .leaf false
  else if _h1 : len = 1 then .leaf (decide (lo % 2 = 1))
  else
    let half := len / 2
    .query (eqInRange ℓ m (lo + half) (lo + len)) (eqInRange_hasMACost ℓ m (lo + half) (lo + len))
      (edlBinSearch ℓ m lo half)
      (edlBinSearch ℓ m (lo + half) (len - half))
  termination_by len
  decreasing_by
    · exact Nat.div_lt_self (by omega) (by decide)
    · have : 1 ≤ len / 2 := Nat.div_pos (by omega) (by decide)
      omega

private theorem edlBinSearch_cost_le (ℓ m lo len : ℕ) (hlen : 1 ≤ len) :
    (edlBinSearch ℓ m lo len).cost ≤ Nat.clog 2 len := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
      unfold edlBinSearch
      split_ifs with h0 h1
      · omega
      · simp [MAOracleCommProtocol.cost]
      · have hlen2 : 2 ≤ len := by omega
        let half := len / 2
        have hhalf1 : 1 ≤ half := Nat.div_pos hlen2 (by decide)
        have hrem1 : 1 ≤ len - half := by omega
        have hlt1 : half < len := Nat.div_lt_self (by omega) (by decide)
        have hlt2 : len - half < len := by omega
        have c1 := ih half hlt1 lo hhalf1
        have c2 := ih (len - half) hlt2 (lo + half) hrem1
        have h1_le : half ≤ (len + 1) / 2 := by dsimp only [half]; omega
        have h2_le : len - half ≤ (len + 1) / 2 := by dsimp only [half]; omega
        have hc1 : Nat.clog 2 half ≤ Nat.clog 2 ((len + 1) / 2) := Nat.clog_mono_right 2 h1_le
        have hc2 : Nat.clog 2 (len - half) ≤ Nat.clog 2 ((len + 1) / 2) := Nat.clog_mono_right 2 h2_le
        have hceil := clog2_ceil_half_succ_le len hlen2
        change 1 + max (edlBinSearch ℓ m lo half).cost (edlBinSearch ℓ m (lo + half) (len - half)).cost ≤
          Nat.clog 2 len
        omega

private theorem edlBinSearch_eval_correct (ℓ m lo len : ℕ) (hle : lo + len ≤ ℓ)
    (x y : Fin ℓ → Fin m → Bool)
    (hex : ∃ i : Fin ℓ, lo ≤ i.val ∧ i.val < lo + len ∧ x i = y i)
    (hsuff : ∀ i : Fin ℓ, lo + len ≤ i.val → x i ≠ y i) :
    (edlBinSearch ℓ m lo len).eval x y = edlFn ℓ m x y := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
      unfold edlBinSearch
      split_ifs with h0 h1
      · subst h0; obtain ⟨i, hi1, hi2, _⟩ := hex; omega
      · subst h1
        obtain ⟨i, hi1, hi2, hxy⟩ := hex
        have hilo : i.val = lo := by omega
        have hi_mod : lo % 2 = i.val % 2 := by rw [hilo]
        have hm_max : ∀ j : Fin ℓ, i.val < j.val → decide (x j = y j) = false := fun j hj => by
          rw [decide_eq_false_iff_not]
          exact hsuff j (by omega)
        have homb := ombBool_eq_of_max (fun j => decide (x j = y j)) i (by simp [hxy]) hm_max
        dsimp only [edlFn, MAOracleCommProtocol.eval]
        rw [homb, hi_mod]
      · have hlen2 : 2 ≤ len := by omega
        let half := len / 2
        have hlt1 : half < len := Nat.div_lt_self (by omega) (by decide)
        have hlt2 : len - half < len := by
          have : 1 ≤ half := Nat.div_pos hlen2 (by decide)
          omega
        dsimp only [MAOracleCommProtocol.eval]
        by_cases htop : eqInRange ℓ m (lo + half) (lo + len) x y = true
        · rw [htop]; simp only [↓reduceIte]
          rw [eqInRange, decide_eq_true_eq] at htop
          have heq_len : lo + half + (len - half) = lo + len := by
            have : half ≤ len := Nat.div_le_self len 2
            omega
          refine ih (len - half) hlt2 (lo + half) (by omega) ?_ ?_
          · simpa [heq_len] using htop
          · simpa [heq_len] using hsuff
        · have htop_f : eqInRange ℓ m (lo + half) (lo + len) x y = false := Bool.eq_false_iff.mpr htop
          rw [htop_f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eqInRange, decide_eq_false_iff_not] at htop_f
          have hsuff' : ∀ i : Fin ℓ, lo + half ≤ i.val → x i ≠ y i := fun i hi heq => by
            by_cases hi_len : i.val < lo + len
            · exact htop_f ⟨i, hi, hi_len, heq⟩
            · exact hsuff i (Nat.le_of_not_lt hi_len) heq
          refine ih half hlt1 lo (by omega) ?_ hsuff'
          obtain ⟨i, hi1, hi2, hxy⟩ := hex
          have hilt : i.val < lo + half := by
            by_contra hge
            exact htop_f ⟨i, Nat.le_of_not_lt hge, hi2, hxy⟩
          exact ⟨i, hi1, hilt, hxy⟩

private theorem edlBinSearch_top_correct (ℓ m : ℕ) (x y : Fin ℓ → Fin m → Bool) :
    (if eqInRange ℓ m 0 ℓ x y then (edlBinSearch ℓ m 0 ℓ).eval x y else false) = edlFn ℓ m x y := by
  by_cases htop : eqInRange ℓ m 0 ℓ x y = true
  · rw [htop]; simp only [↓reduceIte]
    rw [eqInRange, decide_eq_true_eq] at htop
    exact edlBinSearch_eval_correct ℓ m 0 ℓ (by omega) x y
      (by simpa only [Nat.zero_add] using htop) (fun i _ => absurd i.isLt (by omega))
  · have hf : eqInRange ℓ m 0 ℓ x y = false := Bool.eq_false_iff.mpr htop
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eqInRange, decide_eq_false_iff_not] at hf
    have hall : ∀ i : Fin ℓ, decide (x i = y i) = false := fun i => by
      rw [decide_eq_false_iff_not]
      intro hxy
      exact hf ⟨i, Nat.zero_le _, i.isLt, hxy⟩
    exact (ombBool_eq_false_of_suffix_false _ hall).symm

/-- Canonical `CommFamily` realizing the Chattopadhyay–Mande Equality Decision List `EDL_{ℓ, m}`
at scale `t = n + 1` (`inputBits n = cmBits (n + 1)`). -/
def edlFamily : CommFamily where
  X n := Fin (cmEll (n + 1)) → Fin (cmWidth (n + 1)) → Bool
  Y n := Fin (cmEll (n + 1)) → Fin (cmWidth (n + 1)) → Bool
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := cmBits (n + 1)
  cardX_le n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      ← pow_mul, cmBits, mul_comm]
  cardY_le n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      ← pow_mul, cmBits, mul_comm]
  fn n := edlFn (cmEll (n + 1)) (cmWidth (n + 1))

/-- **`EDL ∈ P^{MA^{cc}}` (`edlFamily_in_p_ma_cc`):**
Binary search over `cmEll (n + 1)` blocks using `Nat.clog 2 (cmEll (n + 1)) + 1 = O(log N)`
adaptive queries to `eqInRange` (`HasMACost _ (Nat.clog 2 _) 3`) places `edlFamily` in `P^{MA^{cc}}`. -/
theorem edlFamily_in_p_ma_cc : InPMACC edlFamily := by
  let q : ℕ → ℕ := fun n => Nat.clog 2 (cmEll (n + 1)) + 1
  let m : ℕ → ℕ := fun n => Nat.clog 2 (max (cmEll (n + 1)) 1)
  let c : ℕ → ℕ := fun _ => 3
  have hcm_le_bits : ∀ n : ℕ, cmEll (n + 1) ≤ cmBits (n + 1) := fun n => by
    dsimp only [cmBits, cmWidth]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hlog_poly : PolylogCost edlFamily.inputBits (fun n => Nat.log 2 (cmBits (n + 1) + 2) + 1) :=
    polylogCost_log edlFamily.inputBits
  have hq_le : ∀ n : ℕ, q n ≤ (Nat.log 2 (edlFamily.inputBits n + 2) + 1) + 1 := fun n => by
    dsimp only [q, edlFamily]
    have h1 : cmEll (n + 1) ≤ cmBits (n + 1) + 1 := (hcm_le_bits n).trans (Nat.le_succ _)
    have hclog : Nat.clog 2 (cmEll (n + 1)) ≤ Nat.clog 2 (cmBits (n + 1) + 1) :=
      Nat.clog_mono_right 2 h1
    have hlog_eq : Nat.clog 2 (cmBits (n + 1) + 1) ≤ Nat.log 2 (cmBits (n + 1) + 2) + 1 := by
      refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (cmBits (n + 1) + 2)
      omega
    omega
  have hm_le : ∀ n : ℕ, m n ≤ (Nat.log 2 (edlFamily.inputBits n + 2) + 1) + 1 := fun n => by
    dsimp only [m, edlFamily]
    have hpos : 1 ≤ cmEll (n + 1) := by
      dsimp only [cmEll]; have : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos n); omega
    have hmax : max (cmEll (n + 1)) 1 = cmEll (n + 1) := max_eq_left hpos
    rw [hmax]
    have h1 := hq_le n
    dsimp only [q, edlFamily] at h1
    omega
  refine ⟨q, m, c,
    polylogCost_of_le hq_le (polylogCost_add hlog_poly (polylogCost_const _ 1)),
    polylogCost_of_le hm_le (polylogCost_add hlog_poly (polylogCost_const _ 1)),
    polylogCost_const _ 3,
    fun n => ?_⟩
  let ℓ := cmEll (n + 1)
  let w := cmWidth (n + 1)
  have hℓ_pos : 1 ≤ ℓ := by
    dsimp only [ℓ, cmEll]; have : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos n); omega
  let π : MAOracleCommProtocol (Fin ℓ → Fin w → Bool) (Fin ℓ → Fin w → Bool) (m n) 3 :=
    .query (eqInRange ℓ w 0 ℓ) (eqInRange_hasMACost ℓ w 0 ℓ)
      (.leaf false)
      (edlBinSearch ℓ w 0 ℓ)
  refine ⟨π, ?_, fun x y => ?_⟩
  · dsimp only [π, MAOracleCommProtocol.cost, q]
    have hc := edlBinSearch_cost_le ℓ w 0 ℓ hℓ_pos
    change 1 + max 0 (edlBinSearch ℓ w 0 ℓ).cost ≤ Nat.clog 2 ℓ + 1
    omega
  · dsimp only [π, MAOracleCommProtocol.eval, edlFamily]
    exact edlBinSearch_top_correct ℓ w x y

/-- **`EDL ∉ UPP^{cc}` (`edlFamily_not_in_uppcc`):**
By `edl_signRank_exp_lb` and `paturi_simon_signRank_le_two_pow_upp`, any `UPP^{cc}` protocol for
`edlFamily.fn n` requires cost `≥ n + 1`, ruling out `polylog(cmBits (n + 1))` protocols. -/
theorem edlFamily_not_in_uppcc : ¬ InUPPcc edlFamily := by
  rintro ⟨cost, hpl, hupp⟩
  obtain ⟨C, k, hC⟩ := hpl
  have hlin : ∀ n : ℕ, n + 1 ≤ cost n := fun n => by
    obtain ⟨P, hPcost, hPpp⟩ := hupp n
    have hps := paturi_simon_signRank_le_two_pow_upp (edlFamily.fn n) P hPpp
    have hsr := (edl_signRank_exp_lb (t := n + 1) (by omega)).2
    have hpow : 2 ^ (n + 1) ≤ 2 ^ P.cost := hsr.trans hps
    have hle : n + 1 ≤ P.cost := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    exact hle.trans hPcost
  let B1 : ℕ := C * 28 ^ k
  let m : ℕ := B1 + 2 * k + 4
  let s : ℕ := 2 ^ m
  let n : ℕ := 2 ^ s
  have hlog_ub : Nat.log 2 (edlFamily.inputBits n + 2) + 1 ≤ 28 * (s + 2) := by
    have hcm := cmBits_le (t := n + 1) (Nat.succ_pos n)
    have hpow2s : n + 2 ≤ 2 ^ (s + 2) := by
      dsimp only [n]
      have hs4 : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [pow_add]; ring
      have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      omega
    have hbits_le : edlFamily.inputBits n + 2 ≤ 2 ^ (4 * s + 27) := by
      dsimp only [edlFamily]
      calc cmBits (n + 1) + 2
          ≤ 423936 * (n + 1) ^ 4 + 2 := Nat.add_le_add_right hcm 2
        _ ≤ 423938 * (n + 2) ^ 4 := by
            have h1 : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ _) 4
            have h2 : 1 ≤ (n + 2) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos (n + 1))
            nlinarith
        _ ≤ 2 ^ 19 * (2 ^ (s + 2)) ^ 4 := by
            exact Nat.mul_le_mul (by decide : 423938 ≤ 2 ^ 19) (Nat.pow_le_pow_left hpow2s 4)
        _ = 2 ^ (4 * s + 27) := by
            rw [← pow_mul, ← pow_add]
            congr 1; ring
    have hlog_le : Nat.log 2 (edlFamily.inputBits n + 2) ≤ 4 * s + 27 := by
      by_contra hgt
      have hge : 4 * s + 28 ≤ Nat.log 2 (edlFamily.inputBits n + 2) := by omega
      have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge)
        (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
      have hlt : 2 ^ (4 * s + 27) < 2 ^ (4 * s + 28) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    omega
  have hpoly_n := hC n
  have hpow_le : cost n ≤ B1 * (s + 2) ^ k := by
    calc cost n ≤ C * (Nat.log 2 (edlFamily.inputBits n + 2) + 1) ^ k := hpoly_n
      _ ≤ C * (28 * (s + 2)) ^ k := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlog_ub k)
      _ = B1 * (s + 2) ^ k := by dsimp only [B1]; rw [Nat.mul_pow]; ring
  have hlin_n := hlin n
  have hexp := exp_gt_poly_at_two_pow B1 k
  change B1 * (s + 2) ^ k < n at hexp
  have hlt : n + 1 < n := (hlin_n.trans hpow_le).trans_lt hexp
  exact absurd hlt (Nat.not_lt_of_ge (Nat.le_succ n))

/-- **`P^{MA^{cc}} ⊈ UPP^{cc}` (`p_ma_cc_not_subset_upp_cc`):**
`edlFamily` belongs to `P^{MA^{cc}}` (`edlFamily_in_p_ma_cc`) yet lies strictly outside
`UPP^{cc}` (`edlFamily_not_in_uppcc`), and in particular `MA^{cc} ⊆ P^{MA^{cc}}`. -/
theorem p_ma_cc_not_subset_upp_cc :
    (∀ F : CommFamily, InMAcc F → InPMACC F) ∧
    (∃ F : CommFamily, InPMACC F ∧ ¬ InUPPcc F) :=
  ⟨fun _ h => inMAcc_subset_inPMACC h, ⟨edlFamily, edlFamily_in_p_ma_cc, edlFamily_not_in_uppcc⟩⟩

end PNP.ChattopadhyayMandeEqualitySignRankCore

