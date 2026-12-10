/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AKS87ExpanderWalkHittingCore
import PNP.HPV24SpectralINWLowerBoundCore
import PNP.TZ24FlowMatrixCalculusCore

/-!
# Unbalanced Expander Walk Confinement & Non-Symmetric Total Variation Fooling (`TZ '24`, Sections 4–5)

This module formalizes the unbalanced expander confinement bounds and bias-independent non-symmetric
confinement fooling theorems from Amnon Ta-Shma and Ron Zadicario, *The Expander Hitting Property
When the Sets Are Arbitrarily Unbalanced* (*APPROX/RANDOM 2024*, LIPIcs Vol. 317, Art. 31,
pp. 31:1–31:22, `doi:10.4230/LIPIcs.APPROX/RANDOM.2024.31`; full version ECCC `TR24-118`,
https://eccc.weizmann.ac.il/report/2024/118/), anchored directly on
`PNP.AKS87ExpanderWalkHittingCore` and `PNP.HPV24SpectralINWLowerBoundCore`.

## Main Results

1. **Graph & Linear-Algebraic Walk Bridge (Section 1):**
   - Bridges `AKS87ExpanderWalkHittingCore.LabelledGraph` / `walkProb` and
     `HPV24SpectralINWLowerBoundCore.IsUndirectedSpectral` into complex spectral matrices
     `walkMatC G` (`IsSpectralMatC (walkMatC G) lam`).
   - Proves exact matrix representations of `walkProb G n S` via both `∏ (P_i G)` and `∏ (G P_i)`,
     and handles the `lam = 0` boundary (`walkProb = ∏ density (S i)`).
2. **Tightened General-Density Hitting Upper Bound (`Proposition 4.1`, Section 2):**
   - `tz24_prop_4_1`: `walkProb G n S ≤ √(ρ_0 ρ_n) · ∏_{i < n} ((1 - λ) √(ρ_i ρ_{i+1}) + λ)`,
     removing the outer projection loss of `HLW06`.
3. **Sharp Unbalanced Confinement Lower Bounds (`Lemmas 4.1–4.4`, `Theorem 1.3`, Section 3):**
   - `tz24_lemma_4_1`, `tz24_corollary_4_1`, `tz24_corollary_4_2`: exact first-column flow matrix
     entries `ρ_i, σ_i` and flow-sequence lower bounds.
   - `tz24_lemma_4_2` and `tz24_lemma_4_3`: general varying-density refinements recovering both
     halves of `AFWZ95` (`Theorem 1.2`) as corollaries.
   - `tz24_lemma_4_4`: decreasing-variance confinement lower bound with explicit `σ_i = 0` /
     `lam = 0` boundary discharge.
   - `tz24_theorem_1_3` & `tz24_theorem_1_3_error_bound`: flagship equal-density bound
     `walkProb G n S ≥ ρ (ρ - λ (1 - ρ²))^n` under `λ ≤ ρ² / 3`, giving uniform error
     `|walkProb G n S - ρ^(n+1)| ≤ 2 ρ λ` across all `n` and `ρ ∈ [0, 1]` via finite telescoping,
     plus `afwz95_vs_tz24_gap_witness` demonstrating the `> 0.30` vs `< 0.07` gap at
     `t = 20, ρ = 19 / 20, λ = 1 / 10`.
4. **Non-Symmetric Confinement Fooling (`Prop. 5.1`, `Theorem 1.4`, Repaired `Cor. 1.1`, Section 4):**
   - `tz24_prop_5_1`: hybrid density-dependent bound `d_TV ≤ λ ∑_{ℓ < n} ρ_max^ℓ`.
   - `tz24_theorem_1_4`: flagship bias-independent `d_TV ≤ 3 ρ_max λ` (strict `<` when
     `0 < ρ_max ∧ 0 < λ`) whenever the largest-density set also has maximal variance.
   - `tz24_corollary_1_1_repaired`: repaired `Corollary 1.1` proving
     `d_TV ≤ 3 max(ρ, 1 - ρ) λ` (strict `<` when `0 < λ`) for arbitrary alternating sets
     `T i ∈ {S, Sᶜ}`.
   - `tz24_cor1_1_printed_counterexample`: explicit lazy complete graph `K_{100}` (`λ = 1 / 10`,
     `ρ = 1 / 100`, `t = 100`, `T i = Sᶜ`) proving the printed `3 ρ λ` bound fails by `> 12×`
     while the repaired `3 max(ρ, 1 - ρ) λ` bound holds.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

namespace PNP.TZ24UnbalancedExpanderConfinementCore

open scoped BigOperators Matrix
open Finset PNP.TZ24FlowMatrixCalculusCore

/-- Alias for `PNP.AKS87ExpanderWalkHittingCore.LabelledGraph` used throughout the `TZ '24`
confinement modules. -/
abbrev AKSGraph := PNP.AKS87ExpanderWalkHittingCore.LabelledGraph

/-- Alias for `PNP.INW94SpectralExpanderCore.LabelledGraph` used to bridge `HPV '24` undirected
expander witnesses onto `AKS '87` walk probabilities. -/
abbrev INWGraph := PNP.INW94SpectralExpanderCore.LabelledGraph

/-! ## Section 1: Graph & Linear-Algebraic Walk Bridge (`AKS87` × `HPV24` → `ℂ`) -/

section GraphBridge

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]

/-- Monotonicity of finite products of nonnegative real functions. -/
theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        hfs ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Convert an `AKS87` labelled graph to the structurally identical `INW94` labelled graph. -/
def toINWGraph (G : AKSGraph V L) : INWGraph V L := ⟨G.nbr⟩

/-- Convert an `INW94` labelled graph to the structurally identical `AKS87` labelled graph. -/
def ofINWGraph (G : INWGraph V L) : AKSGraph V L := ⟨G.nbr⟩

/-- Undirected `lam`-spectral expander predicate on `AKS87` labelled graphs, reusing
`HPV24SpectralINWLowerBoundCore.IsUndirectedSpectral`. -/
def IsUndirectedExpander (G : AKSGraph V L) (lam : ℝ) : Prop :=
  PNP.HPV24SpectralINWLowerBoundCore.IsUndirectedSpectral (toINWGraph G) lam

/-- Average definitions in `AKS87` and `INW94` agree identically. -/
theorem aks_avg_eq_inw_avg {α : Type} [Fintype α] (f : α → ℝ) :
    PNP.AKS87ExpanderWalkHittingCore.avg f = PNP.INW94SpectralExpanderCore.avg f := rfl

/-- Walk operators in `AKS87` and `INW94` agree identically. -/
theorem aks_walk_eq_inw_walk (G : AKSGraph V L) (g : V → ℝ) :
    PNP.AKS87ExpanderWalkHittingCore.walk G g =
      PNP.INW94SpectralExpanderCore.walk (toINWGraph G) g := rfl

/-- Every undirected `lam`-spectral expander is an `AKS87.IsSpectral G lam` expander. -/
theorem IsUndirectedExpander.isSpectral {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) :
    PNP.AKS87ExpanderWalkHittingCore.IsSpectral G lam :=
  hG.2

/-- Complex walk transition matrix `walkMatC G = ofRealMat (HPV24.walkMat (toINWGraph G))`. -/
noncomputable def walkMatC (G : AKSGraph V L) : Matrix V V ℂ :=
  ofRealMat (PNP.HPV24SpectralINWLowerBoundCore.walkMat (toINWGraph G))

/-- Complex walk matrix of any in-regular graph has spectral operator norm at most `1`. -/
theorem opNorm_walkMatC_le_one [Nonempty V] [Nonempty L] {G : AKSGraph V L}
    (hreg : PNP.INW94SpectralExpanderCore.InRegular (toINWGraph G)) :
    opNorm (walkMatC G) ≤ 1 := by
  apply opNorm_ofRealMat_le _ zero_le_one
  intro x
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := PNP.HPV24SpectralINWLowerBoundCore.inRegular_avg_walk_sq_le hreg x
  have hmul : ∀ u : V, (PNP.HPV24SpectralINWLowerBoundCore.walkMat (toINWGraph G) *ᵥ x) u =
      PNP.INW94SpectralExpanderCore.walk (toINWGraph G) x u := fun u => by
    rw [PNP.HPV24SpectralINWLowerBoundCore.walk_eq_mulVec]; rfl
  simp_rw [hmul, one_pow, one_mul]
  unfold PNP.INW94SpectralExpanderCore.avg at h1
  rwa [div_le_div_iff_of_pos_right hpos] at h1

/-- **Bridge theorem:** the complex walk matrix of an undirected `lam`-spectral expander satisfies
`IsSpectralMatC (walkMatC G) lam`. -/
theorem walkMatC_isSpectralMatC [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) :
    IsSpectralMatC (walkMatC G) lam := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_pos.mpr hpos
  refine ⟨hG.2.1, ?_, ?_, ?_⟩
  · unfold walkMatC
    rw [ofRealMat_conjTranspose]
    ext u v
    simp only [ofRealMat, Matrix.map_apply, Matrix.transpose_apply]
    exact congrArg Complex.ofReal (hG.1 v u)
  · funext u
    simp only [walkMatC, ofRealMat, Matrix.mulVec, dotProduct, Matrix.map_apply, oneVec]
    rw [← Finset.sum_mul]
    have hrow : ∑ v : V, ((PNP.HPV24SpectralINWLowerBoundCore.walkMat (toINWGraph G) u v : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, PNP.HPV24SpectralINWLowerBoundCore.walkMat_row_sum]
      simp
    rw [hrow, one_mul]
  · intro x hx
    set xr : V → ℝ := fun v => (x v).re
    set xi : V → ℝ := fun v => (x v).im
    have hsum_zero : ∑ v : V, x v = 0 := by
      have h1 : cInner (oneVec V) x =
          ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) * ∑ v : V, x v := by
        unfold cInner oneVec
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp
      rw [h1] at hx
      have hc_ne : ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (one_div_pos.mpr hsqrt_pos).ne'
      exact (mul_eq_zero.mp hx).resolve_left hc_ne
    have hxr_avg : PNP.INW94SpectralExpanderCore.avg xr = 0 := by
      unfold PNP.INW94SpectralExpanderCore.avg
      have hre := congrArg Complex.re hsum_zero
      simp only [Complex.re_sum, Complex.zero_re] at hre
      rw [show (∑ v : V, xr v) = 0 from hre, zero_div]
    have hxi_avg : PNP.INW94SpectralExpanderCore.avg xi = 0 := by
      unfold PNP.INW94SpectralExpanderCore.avg
      have him := congrArg Complex.im hsum_zero
      simp only [Complex.im_sum, Complex.zero_im] at him
      rw [show (∑ v : V, xi v) = 0 from him, zero_div]
    have hcr := hG.2.2.2 xr hxr_avg
    have hci := hG.2.2.2 xi hxi_avg
    unfold PNP.INW94SpectralExpanderCore.avg at hcr hci
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos] at hcr hci
    have hmul : ∀ (y : V → ℝ) (u : V),
        (PNP.HPV24SpectralINWLowerBoundCore.walkMat (toINWGraph G) *ᵥ y) u =
        PNP.INW94SpectralExpanderCore.walk (toINWGraph G) y u := fun y u => by
      rw [PNP.HPV24SpectralINWLowerBoundCore.walk_eq_mulVec]; rfl
    have hsplit : ∀ w : V → ℂ, cNormSq w = ∑ u : V, (w u).re ^ 2 + ∑ u : V, (w u).im ^ 2 := by
      intro w
      unfold cNormSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsq : cNormSq (walkMatC G *ᵥ x) ≤ (lam * cNorm x) ^ 2 := by
      rw [hsplit (walkMatC G *ᵥ x), mul_pow, cNorm_sq, hsplit x]
      have hre : ∑ u : V, ((walkMatC G *ᵥ x) u).re ^ 2 =
          ∑ u : V, PNP.INW94SpectralExpanderCore.walk (toINWGraph G) xr u ^ 2 :=
        Finset.sum_congr rfl fun u _ => by
          rw [walkMatC, (ofRealMat_mulVec_re_im _ x u).1, hmul xr u]
      have him : ∑ u : V, ((walkMatC G *ᵥ x) u).im ^ 2 =
          ∑ u : V, PNP.INW94SpectralExpanderCore.walk (toINWGraph G) xi u ^ 2 :=
        Finset.sum_congr rfl fun u _ => by
          rw [walkMatC, (ofRealMat_mulVec_re_im _ x u).2, hmul xi u]
      rw [hre, him, mul_add]
      exact add_le_add hcr hci
    unfold cNorm
    calc Real.sqrt (cNormSq (walkMatC G *ᵥ x)) ≤ Real.sqrt ((lam * cNorm x) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = lam * cNorm x := Real.sqrt_sq (mul_nonneg hG.2.1 (cNorm_nonneg x))

/-- Complex diagonal projection matrix `P_S` onto a vertex subset `S : Finset V`. -/
def setProjMat (S : Finset V) : Matrix V V ℂ :=
  Matrix.diagonal (fun v => if v ∈ S then (1 : ℂ) else 0)

/-- `setProjMat S` is Hermitian. -/
theorem setProjMat_conjTranspose (S : Finset V) : (setProjMat S)ᴴ = setProjMat S := by
  ext u v
  unfold setProjMat
  by_cases h : u = v
  · subst h; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- `setProjMat S` is idempotent. -/
theorem setProjMat_mul_self (S : Finset V) : setProjMat S * setProjMat S = setProjMat S := by
  ext u v
  simp only [setProjMat, Matrix.diagonal_mul_diagonal]
  by_cases h : u = v
  · subst h; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ h]

/-- `opNorm (setProjMat S) ≤ 1`. -/
theorem opNorm_setProjMat_le_one (S : Finset V) : opNorm (setProjMat S) ≤ 1 := by
  apply opNorm_diagonal_le _ zero_le_one
  intro v
  split_ifs <;> simp

/-- Standard deviation (variance parameter in `TZ '24`) `σ(S) = √(ρ(S) (1 - ρ(S)))` of a vertex
subset `S : Finset V`. -/
noncomputable def setVar (S : Finset V) : ℝ :=
  Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density S *
    (1 - PNP.AKS87ExpanderWalkHittingCore.density S))

/-- `setVar S ≥ 0`. -/
theorem setVar_nonneg (S : Finset V) : 0 ≤ setVar S :=
  Real.sqrt_nonneg _

/-- `setVar S ^ 2 = density S * (1 - density S)`. -/
theorem setVar_sq [Nonempty V] (S : Finset V) :
    setVar S ^ 2 = PNP.AKS87ExpanderWalkHittingCore.density S *
      (1 - PNP.AKS87ExpanderWalkHittingCore.density S) := by
  have h0 := PNP.AKS87ExpanderWalkHittingCore.density_nonneg S
  have h1 := PNP.AKS87ExpanderWalkHittingCore.density_le_one S
  exact Real.sq_sqrt (mul_nonneg h0 (by linarith))

/-- Density of a complement set: `density Sᶜ = 1 - density S`. -/
theorem density_compl [Nonempty V] (S : Finset V) :
    PNP.AKS87ExpanderWalkHittingCore.density Sᶜ =
      1 - PNP.AKS87ExpanderWalkHittingCore.density S := by
  rw [PNP.AKS87ExpanderWalkHittingCore.density_eq_card,
    PNP.AKS87ExpanderWalkHittingCore.density_eq_card, Finset.card_compl]
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [Nat.cast_sub hle, sub_div, div_self hpos.ne']

/-- Complementing a set leaves its variance `setVar` invariant: `setVar Sᶜ = setVar S`. -/
theorem setVar_compl [Nonempty V] (S : Finset V) : setVar Sᶜ = setVar S := by
  unfold setVar
  rw [density_compl]
  congr 1
  ring

/-- `⟨1_V, P_S 1_V⟩ = density S`. -/
theorem cInner_oneVec_setProjMat [Nonempty V] (S : Finset V) :
    cInner (oneVec V) (setProjMat S *ᵥ oneVec V) =
      (PNP.AKS87ExpanderWalkHittingCore.density S : ℂ) := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  unfold cInner setProjMat oneVec
  simp only [Matrix.mulVec_diagonal, Complex.star_def, Complex.conj_ofReal]
  rw [PNP.AKS87ExpanderWalkHittingCore.density_eq_card]
  have hterm : ∀ v : V,
      ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) *
        ((if v ∈ S then (1 : ℂ) else 0) * ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)) =
      if v ∈ S then ((1 / (Fintype.card V : ℝ) : ℝ) : ℂ) else 0 := by
    intro v
    split_ifs
    · have hsq : Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) := Real.mul_self_sqrt hpos.le
      have hreal : (1 / Real.sqrt (Fintype.card V : ℝ)) * (1 / Real.sqrt (Fintype.card V : ℝ)) =
          1 / (Fintype.card V : ℝ) := by
        rw [one_div_mul_one_div, hsq]
      rw [one_mul, ← Complex.ofReal_mul, hreal]
    · ring
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- `‖P_S 1_V‖₂² = density S`. -/
theorem cNormSq_setProjMat_oneVec [Nonempty V] (S : Finset V) :
    cNormSq (setProjMat S *ᵥ oneVec V) = PNP.AKS87ExpanderWalkHittingCore.density S := by
  have h : (cNormSq (setProjMat S *ᵥ oneVec V) : ℂ) =
      (PNP.AKS87ExpanderWalkHittingCore.density S : ℂ) := by
    rw [← cInner_self, cInner_mulVec, setProjMat_conjTranspose, Matrix.mulVec_mulVec,
      setProjMat_mul_self, ← cInner_conj_symm, cInner_oneVec_setProjMat]
    simp
  exact Complex.ofReal_injective h

/-- Forward constrained-walk matrix `P_{S 0} W P_{S 1} W ⋯ W P_{S n}`. -/
noncomputable def fwdWalkMat (G : AKSGraph V L) :
    (n : ℕ) → (Fin (n + 1) → Finset V) → Matrix V V ℂ
  | 0, S => setProjMat (S 0)
  | n + 1, S => setProjMat (S 0) * walkMatC G * fwdWalkMat G n (Fin.tail S)

/-- Action of `fwdWalkMat G n S` on `oneVec V` equals `constrProb G n S / √|V|`. -/
theorem fwdWalkMat_mulVec_oneVec [Nonempty V] (G : AKSGraph V L) :
    ∀ (n : ℕ) (S : Fin (n + 1) → Finset V) (u : V),
      (fwdWalkMat G n S *ᵥ oneVec V) u =
        ((PNP.AKS87ExpanderWalkHittingCore.constrProb G n S u : ℝ) : ℂ) *
          ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)
  | 0, S, u => by
      simp only [fwdWalkMat, setProjMat, Matrix.mulVec_diagonal, oneVec,
        PNP.AKS87ExpanderWalkHittingCore.constrProb, PNP.AKS87ExpanderWalkHittingCore.ind]
      split_ifs <;> simp
  | n + 1, S, u => by
      simp only [fwdWalkMat, Matrix.mul_assoc]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [setProjMat, Matrix.mulVec_diagonal]
      have hwalk : (walkMatC G *ᵥ (fwdWalkMat G n (Fin.tail S) *ᵥ oneVec V)) u =
          ((PNP.AKS87ExpanderWalkHittingCore.walk G
            (PNP.AKS87ExpanderWalkHittingCore.constrProb G n (Fin.tail S)) u : ℝ) : ℂ) *
            ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) := by
        have hsum_def : (walkMatC G *ᵥ (fwdWalkMat G n (Fin.tail S) *ᵥ oneVec V)) u =
            ∑ v : V,
              ((PNP.HPV24SpectralINWLowerBoundCore.walkMat (toINWGraph G) u v : ℝ) : ℂ) *
                (fwdWalkMat G n (Fin.tail S) *ᵥ oneVec V) v := rfl
        rw [hsum_def]
        simp_rw [fwdWalkMat_mulVec_oneVec G n (Fin.tail S)]
        have hfac : ∑ v : V,
            ((PNP.HPV24SpectralINWLowerBoundCore.walkMat (toINWGraph G) u v : ℝ) : ℂ) *
              (((PNP.AKS87ExpanderWalkHittingCore.constrProb G n (Fin.tail S) v : ℝ) : ℂ) *
                ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)) =
            (∑ v : V,
              ((PNP.HPV24SpectralINWLowerBoundCore.walkMat (toINWGraph G) u v *
                PNP.AKS87ExpanderWalkHittingCore.constrProb G n (Fin.tail S) v : ℝ) : ℂ)) *
              ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by push_cast; ring
        rw [hfac, ← Complex.ofReal_sum, ← PNP.HPV24SpectralINWLowerBoundCore.walk_eq_mulVec]
        rfl
      rw [hwalk]
      simp only [PNP.AKS87ExpanderWalkHittingCore.constrProb,
        PNP.AKS87ExpanderWalkHittingCore.proj, PNP.AKS87ExpanderWalkHittingCore.ind]
      split_ifs <;> simp

/-- `walkProb G n S` equals the inner product `⟨1_V, fwdWalkMat G n S · 1_V⟩`. -/
theorem walkProb_eq_cInner_fwdWalkMat [Nonempty V] (G : AKSGraph V L) (n : ℕ)
    (S : Fin (n + 1) → Finset V) :
    (PNP.AKS87ExpanderWalkHittingCore.walkProb G n S : ℂ) =
      cInner (oneVec V) (fwdWalkMat G n S *ᵥ oneVec V) := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [PNP.AKS87ExpanderWalkHittingCore.constrProb_eq_walk_avg]
  unfold PNP.AKS87ExpanderWalkHittingCore.avg cInner
  simp_rw [fwdWalkMat_mulVec_oneVec G n S]
  simp only [oneVec, Complex.star_def, Complex.conj_ofReal]
  have hsq : Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) =
      (Fintype.card V : ℝ) := Real.mul_self_sqrt hpos.le
  have hsum : ∑ v : V,
      ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) *
        (((PNP.AKS87ExpanderWalkHittingCore.constrProb G n S v : ℝ) : ℂ) *
          ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)) =
      ((∑ v : V, PNP.AKS87ExpanderWalkHittingCore.constrProb G n S v : ℝ) : ℂ) /
        (Fintype.card V : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hmul : ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) *
        ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) = (1 : ℂ) / (Fintype.card V : ℂ) := by
      have hreal : (1 / Real.sqrt (Fintype.card V : ℝ)) * (1 / Real.sqrt (Fintype.card V : ℝ)) =
          1 / (Fintype.card V : ℝ) := by
        rw [one_div_mul_one_div, hsq]
      rw [← Complex.ofReal_mul, hreal, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_natCast]
    calc ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) *
          (((PNP.AKS87ExpanderWalkHittingCore.constrProb G n S v : ℝ) : ℂ) *
            ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ))
        = ((PNP.AKS87ExpanderWalkHittingCore.constrProb G n S v : ℝ) : ℂ) *
          (((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) *
            ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hmul]; ring
  rw [hsum]
  push_cast
  rfl

/-- Peeling off index `0` from `revMatProd (n + 1) M`. -/
theorem revMatProd_succ_zero {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R] :
    ∀ (n : ℕ) (M : Fin (n + 1) → Matrix α α R),
      revMatProd (n + 1) M = revMatProd n (Fin.tail M) * M 0
  | 0, M => by simp [revMatProd]
  | n + 1, M => by
      change M (Fin.last (n + 1)) * revMatProd (n + 1) (fun i => M i.castSucc) =
        (Fin.tail M (Fin.last n) * revMatProd n (fun i => Fin.tail M i.castSucc)) * M 0
      rw [revMatProd_succ_zero n (fun i => M i.castSucc), ← Matrix.mul_assoc]
      rfl

/-- Exact matrix identity relating `revMatProd` of `P_i W` to `(fwdWalkMat G n S)ᴴ * W` for
symmetric graphs. -/
theorem revMatProd_proj_mul_walk_eq [Nonempty V] [Nonempty L] {G : AKSGraph V L}
    (hSym : PNP.HPV24SpectralINWLowerBoundCore.IsSymmetricWalk (toINWGraph G)) :
    ∀ (n : ℕ) (S : Fin (n + 1) → Finset V),
      revMatProd (n + 1) (fun i => setProjMat (S i) * walkMatC G) =
        (fwdWalkMat G n S)ᴴ * walkMatC G
  | 0, S => by
      simp [revMatProd, fwdWalkMat, setProjMat_conjTranspose]
  | n + 1, S => by
      have hWh : (walkMatC G)ᴴ = walkMatC G := by
        unfold walkMatC
        rw [ofRealMat_conjTranspose]
        ext u v
        simp only [ofRealMat, Matrix.map_apply, Matrix.transpose_apply]
        exact congrArg Complex.ofReal (hSym v u)
      rw [revMatProd_succ_zero]
      have htail : Fin.tail (fun i : Fin (n + 2) => setProjMat (S i) * walkMatC G) =
          fun i : Fin (n + 1) => setProjMat (Fin.tail S i) * walkMatC G := rfl
      rw [htail, revMatProd_proj_mul_walk_eq hSym n (Fin.tail S)]
      simp only [fwdWalkMat, Matrix.conjTranspose_mul, setProjMat_conjTranspose, hWh,
        Matrix.mul_assoc]

/-- Exact matrix identity relating `revMatProd` of `W P_i` to `W * (fwdWalkMat G n S)ᴴ` for
symmetric graphs. -/
theorem revMatProd_walk_mul_proj_eq [Nonempty V] [Nonempty L] {G : AKSGraph V L}
    (hSym : PNP.HPV24SpectralINWLowerBoundCore.IsSymmetricWalk (toINWGraph G)) :
    ∀ (n : ℕ) (S : Fin (n + 1) → Finset V),
      revMatProd (n + 1) (fun i => walkMatC G * setProjMat (S i)) =
        walkMatC G * (fwdWalkMat G n S)ᴴ
  | 0, S => by
      simp [revMatProd, fwdWalkMat, setProjMat_conjTranspose]
  | n + 1, S => by
      have hWh : (walkMatC G)ᴴ = walkMatC G := by
        unfold walkMatC
        rw [ofRealMat_conjTranspose]
        ext u v
        simp only [ofRealMat, Matrix.map_apply, Matrix.transpose_apply]
        exact congrArg Complex.ofReal (hSym v u)
      rw [revMatProd_succ_zero]
      have htail : Fin.tail (fun i : Fin (n + 2) => walkMatC G * setProjMat (S i)) =
          fun i : Fin (n + 1) => walkMatC G * setProjMat (Fin.tail S i) := rfl
      rw [htail, revMatProd_walk_mul_proj_eq hSym n (Fin.tail S)]
      simp only [fwdWalkMat, Matrix.conjTranspose_mul, setProjMat_conjTranspose, hWh,
        Matrix.mul_assoc]

/-- Linear-algebraic identity `walkProb G n S = ⟨1_V, (∏ (P_i G)) 1_V⟩`. -/
theorem walkProb_eq_cInner_revProd_proj_walk [Nonempty V] [Nonempty L] {G : AKSGraph V L}
    {lam : ℝ} (hG : IsUndirectedExpander G lam) (n : ℕ) (S : Fin (n + 1) → Finset V) :
    (PNP.AKS87ExpanderWalkHittingCore.walkProb G n S : ℂ) =
      cInner (oneVec V)
        (revMatProd (n + 1) (fun i => setProjMat (S i) * walkMatC G) *ᵥ oneVec V) := by
  have hspec := walkMatC_isSpectralMatC hG
  rw [revMatProd_proj_mul_walk_eq hG.1, ← Matrix.mulVec_mulVec, hspec.fix_one,
    cInner_mulVec, Matrix.conjTranspose_conjTranspose, ← cInner_conj_symm,
    ← walkProb_eq_cInner_fwdWalkMat]
  simp

/-- Flow-matrix `[0, 0]` identity for confinement probability:
`walkProb G n S = flowMat (∏ (P_i G)) 0 0`. -/
theorem walkProb_eq_flowMat_zero_zero [Nonempty V] [Nonempty L] {G : AKSGraph V L}
    {lam : ℝ} (hG : IsUndirectedExpander G lam) (n : ℕ) (S : Fin (n + 1) → Finset V) :
    PNP.AKS87ExpanderWalkHittingCore.walkProb G n S =
      flowMat (revMatProd (n + 1) (fun i => setProjMat (S i) * walkMatC G)) 0 0 := by
  rw [flowMat_zero_zero, ← walkProb_eq_cInner_revProd_proj_walk hG n S,
    Complex.norm_real, Real.norm_of_nonneg (PNP.AKS87ExpanderWalkHittingCore.walkProb_nonneg G n S)]

/-- Linear-algebraic identity `walkProb G n S = ⟨1_V, (∏ (G P_i)) 1_V⟩`. -/
theorem walkProb_eq_cInner_revProd_walk_proj [Nonempty V] [Nonempty L] {G : AKSGraph V L}
    {lam : ℝ} (hG : IsUndirectedExpander G lam) (n : ℕ) (S : Fin (n + 1) → Finset V) :
    (PNP.AKS87ExpanderWalkHittingCore.walkProb G n S : ℂ) =
      cInner (oneVec V)
        (revMatProd (n + 1) (fun i => walkMatC G * setProjMat (S i)) *ᵥ oneVec V) := by
  have hspec := walkMatC_isSpectralMatC hG
  rw [revMatProd_walk_mul_proj_eq hG.1, ← Matrix.mulVec_mulVec, cInner_mulVec, hspec.herm,
    hspec.fix_one, cInner_mulVec, Matrix.conjTranspose_conjTranspose, ← cInner_conj_symm,
    ← walkProb_eq_cInner_fwdWalkMat]
  simp

/-- Action of `∏ (Π₀ P_i)` on `oneVec V` multiplies by `∏ density (S i)`. -/
theorem revMatProd_projZero_setProj_mulVec [Nonempty V] :
    ∀ (t : ℕ) (S : Fin t → Finset V),
      revMatProd t (fun i => projZero V * setProjMat (S i)) *ᵥ oneVec V =
        ((∏ i : Fin t, PNP.AKS87ExpanderWalkHittingCore.density (S i) : ℝ) : ℂ) • oneVec V
  | 0, _ => by simp [revMatProd]
  | t + 1, S => by
      simp only [revMatProd]
      rw [← Matrix.mulVec_mulVec, revMatProd_projZero_setProj_mulVec t (fun i => S i.castSucc),
        Matrix.mulVec_smul]
      have hstep : (projZero V * setProjMat (S (Fin.last t))) *ᵥ oneVec V =
          ((PNP.AKS87ExpanderWalkHittingCore.density (S (Fin.last t)) : ℝ) : ℂ) • oneVec V := by
        rw [← Matrix.mulVec_mulVec, projZero, rankOne_mulVec, cInner_oneVec_setProjMat]
      rw [hstep, smul_smul, Fin.prod_univ_castSucc]
      push_cast
      rw [mul_comm]

/-- Independent-sampling identity `∏ density (S i) = ⟨1_V, (∏ Π₀ (G P_i)) 1_V⟩`. -/
theorem prod_density_eq_cInner_projZero [Nonempty V] [Nonempty L] {G : AKSGraph V L}
    {lam : ℝ} (hG : IsUndirectedExpander G lam) (t : ℕ) (S : Fin t → Finset V) :
    ((∏ i : Fin t, PNP.AKS87ExpanderWalkHittingCore.density (S i) : ℝ) : ℂ) =
      cInner (oneVec V)
        (revMatProd t (fun i => projZero V * (walkMatC G * setProjMat (S i))) *ᵥ oneVec V) := by
  have hspec := walkMatC_isSpectralMatC hG
  have heq : (fun i : Fin t => projZero V * (walkMatC G * setProjMat (S i))) =
      fun i : Fin t => projZero V * setProjMat (S i) := by
    funext i
    rw [← Matrix.mul_assoc, hspec.mul_projZero.2]
  rw [heq, revMatProd_projZero_setProj_mulVec, cInner_smul_right, cInner_self, cNormSq_oneVec]
  simp

/-- Action of `∏ (P_i Π₀)` on `oneVec V` equals `(∏_{j < n} ρ_j) • (P_n 1_V)`. -/
theorem revMatProd_setProj_projZero_mulVec [Nonempty V] :
    ∀ (n : ℕ) (S : Fin (n + 1) → Finset V),
      revMatProd (n + 1) (fun i => setProjMat (S i) * projZero V) *ᵥ oneVec V =
        ((∏ i : Fin n, PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) : ℝ) : ℂ) •
          (setProjMat (S (Fin.last n)) *ᵥ oneVec V)
  | 0, S => by
      simp only [revMatProd, Matrix.mul_one, Fin.prod_univ_zero, Complex.ofReal_one, one_smul]
      rw [← Matrix.mulVec_mulVec, projZero_mulVec_oneVec]
  | n + 1, S => by
      change ((setProjMat (S (Fin.last (n + 1))) * projZero V) *
        revMatProd (n + 1) (fun i => setProjMat (S i.castSucc) * projZero V)) *ᵥ oneVec V = _
      rw [← Matrix.mulVec_mulVec, revMatProd_setProj_projZero_mulVec n (fun i => S i.castSucc),
        Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, projZero, rankOne_mulVec,
        cInner_oneVec_setProjMat, Matrix.mulVec_smul, smul_smul, Fin.prod_univ_castSucc]
      push_cast
      rw [mul_comm]

/-- If `opNorm M = 0`, then `M = 0`. -/
theorem matrix_eq_zero_of_opNorm_eq_zero {M : Matrix V V ℂ} (h : opNorm M = 0) : M = 0 := by
  ext u v
  have h1 := cNorm_mulVec_le M (Pi.single v (1 : ℂ))
  rw [h, zero_mul] at h1
  have h2 : cNorm (M *ᵥ Pi.single v (1 : ℂ)) = 0 :=
    le_antisymm h1 (cNorm_nonneg _)
  have h3 := (cNorm_eq_zero_iff _).mp h2
  have h4 := congrFun h3 u
  simpa [Matrix.mulVec_single] using h4

/-- **Zero-expansion boundary (`lam = 0`):** on a `0`-spectral expander, `walkMatC G = projZero V`
and `walkProb G n S = ∏ i, density (S i)` identically. -/
theorem walkProb_eq_prod_density_of_lam_zero [Nonempty V] [Nonempty L] {G : AKSGraph V L}
    (hG : IsUndirectedExpander G 0) (n : ℕ) (S : Fin (n + 1) → Finset V) :
    PNP.AKS87ExpanderWalkHittingCore.walkProb G n S =
      ∏ i : Fin (n + 1), PNP.AKS87ExpanderWalkHittingCore.density (S i) := by
  have hspec := walkMatC_isSpectralMatC hG
  have h0 : opNorm (walkMatC G - projZero V) = 0 :=
    le_antisymm hspec.opNorm_sub_projZero_le (opNorm_nonneg _)
  have hGJ : walkMatC G = projZero V := sub_eq_zero.mp (matrix_eq_zero_of_opNorm_eq_zero h0)
  have hC : (PNP.AKS87ExpanderWalkHittingCore.walkProb G n S : ℂ) =
      ((∏ i : Fin (n + 1), PNP.AKS87ExpanderWalkHittingCore.density (S i) : ℝ) : ℂ) := by
    rw [walkProb_eq_cInner_revProd_walk_proj hG n S, prod_density_eq_cInner_projZero hG (n + 1) S]
    have hfun : (fun i : Fin (n + 1) => walkMatC G * setProjMat (S i)) =
        fun i : Fin (n + 1) => projZero V * (walkMatC G * setProjMat (S i)) := by
      funext i
      rw [hGJ, ← Matrix.mul_assoc, projZero_mul_projZero]
    rw [hfun]
  exact Complex.ofReal_injective hC

end GraphBridge

/-! ## Section 2: Tightened General-Density Hitting Upper Bound (`Proposition 4.1`) -/

section Prop41

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]

/-- Sharp `L₂` norm bound for `AKS87.constrProb G n S` with varying set densities. -/
theorem nrm_constrProb_le_tz24 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : PNP.AKS87ExpanderWalkHittingCore.IsSpectral G lam) (hlam1 : lam ≤ 1) :
    ∀ (n : ℕ) (S : Fin (n + 1) → Finset V),
      PNP.AKS87ExpanderWalkHittingCore.nrm (PNP.AKS87ExpanderWalkHittingCore.constrProb G n S) ≤
        Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S (Fin.last n))) *
          ∏ i : Fin n,
            ((1 - lam) *
              Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) *
                PNP.AKS87ExpanderWalkHittingCore.density (S i.succ)) + lam)
  | 0, S => by
      simp [PNP.AKS87ExpanderWalkHittingCore.constrProb, PNP.AKS87ExpanderWalkHittingCore.nrm_ind]
  | n + 1, S => by
      have hT := PNP.AKS87ExpanderWalkHittingCore.walk_spectralOp hG
      have ih := nrm_constrProb_le_tz24 hG hlam1 n (Fin.tail S)
      have hsupp := PNP.AKS87ExpanderWalkHittingCore.proj_constrProb G n (Fin.tail S)
      have hstep := PNP.AKS87ExpanderWalkHittingCore.proj_op_two_sets hT hlam1 (S 0)
        (Fin.tail S 0) (PNP.AKS87ExpanderWalkHittingCore.constrProb G n (Fin.tail S))
      rw [hsupp] at hstep
      have hfac0 : 0 ≤ lam + (1 - lam) *
          Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
            PNP.AKS87ExpanderWalkHittingCore.density (Fin.tail S 0)) :=
        add_nonneg hG.1 (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      have hprod_split :
          ∏ i : Fin (n + 1),
            ((1 - lam) *
              Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) *
                PNP.AKS87ExpanderWalkHittingCore.density (S i.succ)) + lam) =
          ((1 - lam) *
            Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
              PNP.AKS87ExpanderWalkHittingCore.density (Fin.tail S 0)) + lam) *
          ∏ i : Fin n,
            ((1 - lam) *
              Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (Fin.tail S i.castSucc) *
                PNP.AKS87ExpanderWalkHittingCore.density (Fin.tail S i.succ)) + lam) := by
        rw [Fin.prod_univ_succ]
        rfl
      have hlast : Fin.tail S (Fin.last n) = S (Fin.last (n + 1)) := rfl
      rw [hprod_split, ← hlast]
      calc PNP.AKS87ExpanderWalkHittingCore.nrm
              (PNP.AKS87ExpanderWalkHittingCore.constrProb G (n + 1) S)
          ≤ (lam + (1 - lam) *
              Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
                PNP.AKS87ExpanderWalkHittingCore.density (Fin.tail S 0))) *
            PNP.AKS87ExpanderWalkHittingCore.nrm
              (PNP.AKS87ExpanderWalkHittingCore.constrProb G n (Fin.tail S)) := hstep
        _ ≤ (lam + (1 - lam) *
              Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
                PNP.AKS87ExpanderWalkHittingCore.density (Fin.tail S 0))) *
            (Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (Fin.tail S (Fin.last n))) *
              ∏ i : Fin n,
                ((1 - lam) *
                  Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (Fin.tail S i.castSucc) *
                    PNP.AKS87ExpanderWalkHittingCore.density (Fin.tail S i.succ)) + lam)) :=
            mul_le_mul_of_nonneg_left ih hfac0
        _ = _ := by ring

/-- **Proposition 4.1 (`TZ '24`, Theorem 1.1 / p. 17 — Tightened General-Density Hitting Upper
Bound):** for any `lam`-spectral expander (`lam ≤ 1`) and any subsets `S 0, …, S n`,
`walkProb G n S ≤ √(ρ_0 ρ_n) · ∏_{i < n} ((1 - lam) √(ρ_i ρ_{i+1}) + lam)`. -/
theorem tz24_prop_4_1 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : PNP.AKS87ExpanderWalkHittingCore.IsSpectral G lam) (hlam1 : lam ≤ 1)
    (n : ℕ) (S : Fin (n + 1) → Finset V) :
    PNP.AKS87ExpanderWalkHittingCore.walkProb G n S ≤
      Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
        PNP.AKS87ExpanderWalkHittingCore.density (S (Fin.last n))) *
      ∏ i : Fin n,
        ((1 - lam) *
          Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) *
            PNP.AKS87ExpanderWalkHittingCore.density (S i.succ)) + lam) := by
  rw [PNP.AKS87ExpanderWalkHittingCore.constrProb_eq_walk_avg,
    ← PNP.AKS87ExpanderWalkHittingCore.proj_constrProb]
  have h1 := PNP.AKS87ExpanderWalkHittingCore.abs_avg_proj_le (S 0)
    (PNP.AKS87ExpanderWalkHittingCore.constrProb G n S)
  have h2 := nrm_constrProb_le_tz24 hG hlam1 n S
  calc PNP.AKS87ExpanderWalkHittingCore.avg
          (PNP.AKS87ExpanderWalkHittingCore.proj (S 0)
            (PNP.AKS87ExpanderWalkHittingCore.constrProb G n S))
      ≤ |PNP.AKS87ExpanderWalkHittingCore.avg
          (PNP.AKS87ExpanderWalkHittingCore.proj (S 0)
            (PNP.AKS87ExpanderWalkHittingCore.constrProb G n S))| := le_abs_self _
    _ ≤ Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S 0)) *
        PNP.AKS87ExpanderWalkHittingCore.nrm
          (PNP.AKS87ExpanderWalkHittingCore.constrProb G n S) := h1
    _ ≤ Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S 0)) *
        (Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S (Fin.last n))) *
          ∏ i : Fin n,
            ((1 - lam) *
              Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) *
                PNP.AKS87ExpanderWalkHittingCore.density (S i.succ)) + lam)) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = _ := by
        rw [← mul_assoc, ← Real.sqrt_mul (PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S 0))]

end Prop41

/-! ## Section 3: Confinement Probability Lower Bounds (`Lemmas 4.1–4.4`, `Theorem 1.3`) -/

section LowerBounds

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]

/-- Exact entries of the flow matrix of a set projection `P_S`:
`[0,0] = ρ`, `[1,0] = σ`, `[0,1] = σ`, `[1,1] ≤ 1`. -/
theorem flowMat_setProjMat [Nonempty V] (S : Finset V) :
    flowMat (setProjMat S) 0 0 = PNP.AKS87ExpanderWalkHittingCore.density S ∧
    flowMat (setProjMat S) 1 0 = setVar S ∧
    flowMat (setProjMat S) 0 1 = setVar S ∧
    flowMat (setProjMat S) 1 1 ≤ 1 := by
  have h00 : flowMat (setProjMat S) 0 0 = PNP.AKS87ExpanderWalkHittingCore.density S := by
    rw [flowMat_zero_zero, cInner_oneVec_setProjMat, Complex.norm_real,
      Real.norm_of_nonneg (PNP.AKS87ExpanderWalkHittingCore.density_nonneg S)]
  have h10 : flowMat (setProjMat S) 1 0 = setVar S := by
    rw [flowMat_one_zero]
    have hpyth := pythagoras_proj (setProjMat S *ᵥ oneVec V)
    have h0sq : cNormSq (projZero V *ᵥ (setProjMat S *ᵥ oneVec V)) =
        PNP.AKS87ExpanderWalkHittingCore.density S ^ 2 := by
      rw [projZero, rankOne_mulVec, cInner_oneVec_setProjMat, cNormSq_smul, cNormSq_oneVec,
        mul_one, Complex.norm_real,
        Real.norm_of_nonneg (PNP.AKS87ExpanderWalkHittingCore.density_nonneg S)]
    have h1sq : cNormSq (projOne V *ᵥ (setProjMat S *ᵥ oneVec V)) =
        PNP.AKS87ExpanderWalkHittingCore.density S *
          (1 - PNP.AKS87ExpanderWalkHittingCore.density S) := by
      rw [cNormSq_setProjMat_oneVec, h0sq] at hpyth
      linarith
    unfold cNorm setVar
    rw [h1sq]
  have h01 : flowMat (setProjMat S) 0 1 = setVar S := by
    rw [flowMat_zero_one, setProjMat_conjTranspose, ← flowMat_one_zero, h10]
  have h11 : flowMat (setProjMat S) 1 1 ≤ 1 := by
    simp only [flowMat, projSub, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
    calc opNorm (projOne V * setProjMat S * projOne V)
        ≤ opNorm (projOne V * setProjMat S) * opNorm (projOne V) := opNorm_mul_le _ _
      _ ≤ (opNorm (projOne V) * opNorm (setProjMat S)) * opNorm (projOne V) :=
          mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
      _ ≤ (1 * 1) * 1 :=
          mul_le_mul
            (mul_le_mul (opNorm_projOne_le (V := V)) (opNorm_setProjMat_le_one S)
              (opNorm_nonneg _) zero_le_one)
            (opNorm_projOne_le (V := V)) (opNorm_nonneg _) (by norm_num)
      _ = 1 := by ring
  exact ⟨h00, h10, h01, h11⟩

/-- **Lemma 4.1 (`TZ '24`, p. 18):** for an undirected `lam`-spectral expander `G` and any subset
`S`, `flowMat (P_S G)` has exact first column `(ρ, σ)` and satisfies
`flowMat (P_S G) ≤_{e.w.} !![ρ, lam * σ; σ, lam]` (proved division-free for all `lam ≥ 0`). -/
theorem tz24_lemma_4_1 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (S : Finset V) :
    flowMat (setProjMat S * walkMatC G) 0 0 = PNP.AKS87ExpanderWalkHittingCore.density S ∧
    flowMat (setProjMat S * walkMatC G) 1 0 = setVar S ∧
    flowMat (setProjMat S * walkMatC G) 0 1 ≤ lam * setVar S ∧
    flowMat (setProjMat S * walkMatC G) 1 1 ≤ lam := by
  have hspec := walkMatC_isSpectralMatC hG
  have ⟨h00P, h10P, h01P, h11P⟩ := flowMat_setProjMat S
  have hG_ent := flowMat_expander_entries hspec
  have hmul_le := flowMat_mul_le (setProjMat S) (walkMatC G)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [flowMat_zero_zero, ← Matrix.mulVec_mulVec, hspec.fix_one, ← flowMat_zero_zero, h00P]
  · rw [flowMat_one_zero, ← Matrix.mulVec_mulVec, hspec.fix_one, ← flowMat_one_zero, h10P]
  · have h := hmul_le 0 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, hG_ent.2.1, mul_zero, zero_add, h01P] at h
    calc flowMat (setProjMat S * walkMatC G) 0 1
        ≤ setVar S * flowMat (walkMatC G) 1 1 := h
      _ ≤ setVar S * lam := mul_le_mul_of_nonneg_left hG_ent.2.2.2 (setVar_nonneg S)
      _ = lam * setVar S := mul_comm _ _
  · have h := hmul_le 1 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, hG_ent.2.1, mul_zero, zero_add] at h
    calc flowMat (setProjMat S * walkMatC G) 1 1
        ≤ flowMat (setProjMat S) 1 1 * flowMat (walkMatC G) 1 1 := h
      _ ≤ 1 * lam := mul_le_mul h11P hG_ent.2.2.2 (flowMat_nonneg _ 1 1) zero_le_one
      _ = lam := one_mul _

/-- Entry-wise matrix form of `Lemma 4.1`: `flowMat (P_S G) ≤_{e.w.} !![ρ, lam * σ; σ, lam]`. -/
theorem tz24_lemma_4_1_entryLe [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (S : Finset V) :
    EntryLe (flowMat (setProjMat S * walkMatC G))
      !![PNP.AKS87ExpanderWalkHittingCore.density S, lam * setVar S; setVar S, lam] := by
  have ⟨h00, h10, h01, h11⟩ := tz24_lemma_4_1 hG S
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h00, h10, h01, h11]

/-- Entry-wise flow-matrix bound for `G P_S` (used in `Theorem 1.4`):
`flowMat (G P_S) ≤_{e.w.} !![ρ, σ; lam * σ, lam]` with exact `[0, 0] = ρ`. -/
theorem flowMat_walk_mul_setProj_le [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (S : Finset V) :
    flowMat (walkMatC G * setProjMat S) 0 0 = PNP.AKS87ExpanderWalkHittingCore.density S ∧
    EntryLe (flowMat (walkMatC G * setProjMat S))
      !![PNP.AKS87ExpanderWalkHittingCore.density S, setVar S; lam * setVar S, lam] := by
  have hspec := walkMatC_isSpectralMatC hG
  have ⟨h00P, h10P, h01P, h11P⟩ := flowMat_setProjMat S
  have hG_ent := flowMat_expander_entries hspec
  have hmul := flowMat_mul_le (walkMatC G) (setProjMat S)
  have h00 : flowMat (walkMatC G * setProjMat S) 0 0 =
      PNP.AKS87ExpanderWalkHittingCore.density S := by
    rw [flowMat_zero_zero, ← Matrix.mulVec_mulVec, cInner_mulVec, hspec.herm, hspec.fix_one,
      ← flowMat_zero_zero, h00P]
  refine ⟨h00, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · simp [h00]
  · have h := hmul 0 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, hG_ent.1, one_mul, hG_ent.2.1, zero_mul, add_zero,
      h01P] at h
    simpa using h
  · have h := hmul 1 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hG_ent.2.2.1, zero_mul, zero_add, h10P] at h
    simpa using h.trans (mul_le_mul_of_nonneg_right hG_ent.2.2.2 (setVar_nonneg S))
  · have h := hmul 1 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, hG_ent.2.2.1, zero_mul, zero_add] at h
    have hle := h.trans (mul_le_mul hG_ent.2.2.2 h11P (flowMat_nonneg _ 1 1) hG.2.1)
    simpa [mul_one] using hle

/-- Natural-number extension of a finite subset sequence `S : Fin (n + 1) → Finset V` to `P_i G`. -/
noncomputable def confOpSeq (G : AKSGraph V L) {n : ℕ} (S : Fin (n + 1) → Finset V) :
    ℕ → Matrix V V ℂ :=
  fun k => if h : k ≤ n then setProjMat (S ⟨k, Nat.lt_succ_of_le h⟩) * walkMatC G else 1

/-- Agreement of `revMatProdNat (confOpSeq G S) (n + 1)` with `revMatProd (n + 1)`. -/
theorem revMatProdNat_confOpSeq_eq (G : AKSGraph V L) {n : ℕ} (S : Fin (n + 1) → Finset V) :
    revMatProdNat (confOpSeq G S) (n + 1) =
      revMatProd (n + 1) (fun i => setProjMat (S i) * walkMatC G) := by
  rw [← revMatProd_eq_nat]
  congr 1
  funext i
  simp [confOpSeq, Nat.le_of_lt_succ i.2]

/-- **Corollary 4.1 (`TZ '24`, p. 19):** recurrence lower bound for the confinement flow sequence
`c = flowSeq (confOpSeq G S)` when `c k > 0`, `σ_{k+1} > 0`, and
`lam * σ_{k+1} ≤ c k * ρ_{k+1}`. -/
theorem tz24_corollary_4_1 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) {n : ℕ} (S : Fin (n + 1) → Finset V)
    (i : Fin n) (hci : 0 < flowSeq (confOpSeq G S) i.1)
    (hσ : 0 < setVar (S i.succ))
    (hnum : 0 ≤ flowSeq (confOpSeq G S) i.1 *
      PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) - lam * setVar (S i.succ)) :
    (flowSeq (confOpSeq G S) i.1 * PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
        lam * setVar (S i.succ)) /
      (flowSeq (confOpSeq G S) i.1 * setVar (S i.succ) + lam) ≤
      flowSeq (confOpSeq G S) (i.1 + 1) := by
  have hi1 : i.1 + 1 ≤ n := i.2
  have hOp : confOpSeq G S (i.1 + 1) = setProjMat (S i.succ) * walkMatC G := by
    simp [confOpSeq, hi1, Fin.succ]
  have ⟨h00, h10, h01, h11⟩ := tz24_lemma_4_1 hG (S i.succ)
  rw [flowSeq, hOp, h00, h10]
  have hden_pos : 0 < setVar (S i.succ) * flowSeq (confOpSeq G S) i.1 +
      flowMat (setProjMat (S i.succ) * walkMatC G) 1 1 :=
    add_pos_of_pos_of_nonneg (mul_pos hσ hci) (flowMat_nonneg _ 1 1)
  have hden_le : setVar (S i.succ) * flowSeq (confOpSeq G S) i.1 +
      flowMat (setProjMat (S i.succ) * walkMatC G) 1 1 ≤
      flowSeq (confOpSeq G S) i.1 * setVar (S i.succ) + lam := by linarith
  have hnum_le : flowSeq (confOpSeq G S) i.1 *
      PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) - lam * setVar (S i.succ) ≤
      PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) * flowSeq (confOpSeq G S) i.1 -
      flowMat (setProjMat (S i.succ) * walkMatC G) 0 1 := by linarith
  exact div_le_div₀ (hnum.trans hnum_le) hnum_le hden_pos hden_le

/-- **Corollary 4.2 (`TZ '24`, p. 19):** if the confinement flow sequence `c = flowSeq (confOpSeq G S)`
satisfies `c j > 0` for all `j ≤ n`, then
`walkProb G n S ≥ ρ_0 · ∏_{i < n} (ρ_{i+1} - (σ_{i+1} / c_i) * lam)`. -/
theorem tz24_corollary_4_2 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) {n : ℕ} (S : Fin (n + 1) → Finset V)
    (hpos : ∀ j ≤ n, 0 < flowSeq (confOpSeq G S) j)
    (hfac : ∀ i : Fin n, 0 ≤ PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
      (setVar (S i.succ) / flowSeq (confOpSeq G S) i.1) * lam) :
    PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
      ∏ i : Fin n, (PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
        (setVar (S i.succ) / flowSeq (confOpSeq G S) i.1) * lam) ≤
      PNP.AKS87ExpanderWalkHittingCore.walkProb G n S := by
  have hcor := tz24_corollary_3_1 (confOpSeq G S) n hpos
  rw [revMatProdNat_confOpSeq_eq, ← walkProb_eq_flowMat_zero_zero hG n S] at hcor
  have hOp0 : confOpSeq G S 0 = setProjMat (S 0) * walkMatC G := by simp [confOpSeq]
  rw [hOp0, (tz24_lemma_4_1 hG (S 0)).1] at hcor
  have hprod_eq : ∏ i ∈ Finset.range n,
      (flowMat (confOpSeq G S (i + 1)) 0 0 -
        flowMat (confOpSeq G S (i + 1)) 0 1 / flowSeq (confOpSeq G S) i) =
      ∏ i : Fin n,
        (flowMat (setProjMat (S i.succ) * walkMatC G) 0 0 -
          flowMat (setProjMat (S i.succ) * walkMatC G) 0 1 / flowSeq (confOpSeq G S) i.1) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi1 : i.1 + 1 ≤ n := i.2
    simp [confOpSeq, hi1, Fin.succ]
  rw [hprod_eq] at hcor
  refine le_trans ?_ hcor
  apply mul_le_mul_of_nonneg_left _ (PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S 0))
  refine prod_le_prod_nonneg Finset.univ (fun i _ => hfac i) fun i _ => ?_
  have ⟨h00, _, h01, _⟩ := tz24_lemma_4_1 hG (S i.succ)
  have hci := hpos i.1 (Nat.le_of_lt i.2)
  rw [h00]
  have hdiv : flowMat (setProjMat (S i.succ) * walkMatC G) 0 1 / flowSeq (confOpSeq G S) i.1 ≤
      (setVar (S i.succ) / flowSeq (confOpSeq G S) i.1) * lam := by
    rw [div_mul_eq_mul_div, mul_comm (setVar (S i.succ)) lam]
    exact div_le_div_of_nonneg_right h01 hci.le
  linarith

/-- **Lemma 4.2 (`TZ '24`, p. 19):** if for every `i < n`,
`lam < (1 / 6) * σ_i * σ_{i+1} * (1 + ρ_{i+1}) / (1 - ρ_{i+1})`, then
`walkProb G n S ≥ ρ_0 · ∏_{i < n} (ρ_{i+1} - 2 * (σ_{i+1} / σ_i) * lam)`.
Boundary `σ_i = 0` is automatically excluded when `n ≥ 1` by `0 ≤ lam < RHS`, and `n = 0` holds
trivially. -/
theorem tz24_lemma_4_2 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) {n : ℕ} (S : Fin (n + 1) → Finset V)
    (hlam : ∀ i : Fin n, lam <
      (1 / 6 : ℝ) * setVar (S i.castSucc) * setVar (S i.succ) *
        (1 + PNP.AKS87ExpanderWalkHittingCore.density (S i.succ)) /
        (1 - PNP.AKS87ExpanderWalkHittingCore.density (S i.succ))) :
    PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
      ∏ i : Fin n, (PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
        2 * (setVar (S i.succ) / setVar (S i.castSucc)) * lam) ≤
      PNP.AKS87ExpanderWalkHittingCore.walkProb G n S := by
  cases n with
  | zero =>
      simp only [Fin.prod_univ_zero, mul_one]
      have h := walkProb_eq_cInner_fwdWalkMat G 0 S
      simp only [fwdWalkMat, cInner_oneVec_setProjMat] at h
      exact le_of_eq (Complex.ofReal_injective h).symm
  | succ m =>
      have hσ_pos : ∀ k : Fin (m + 2), 0 < setVar (S k) := by
        intro k
        by_cases hk : k.1 = 0
        · have h0 := hlam ⟨0, Nat.succ_pos m⟩
          have hσ0_ne : setVar (S ⟨0, Nat.succ_pos (m + 1)⟩) ≠ 0 := by
            intro hzero
            simp only [Fin.castSucc_mk, hzero, mul_zero, zero_mul, zero_div] at h0
            linarith [hG.2.1]
          have hk0 : k = ⟨0, Nat.succ_pos (m + 1)⟩ := Fin.ext hk
          rw [hk0]
          exact lt_of_le_of_ne (setVar_nonneg _) (Ne.symm hσ0_ne)
        · have hk' : k.1 - 1 < m + 1 := by omega
          have hi := hlam ⟨k.1 - 1, hk'⟩
          have hsucc : (⟨k.1 - 1, hk'⟩ : Fin (m + 1)).succ = k := by
            ext; simp; omega
          rw [hsucc] at hi
          have hσk_ne : setVar (S k) ≠ 0 := by
            intro hzero
            simp only [hzero, mul_zero, zero_mul, zero_div] at hi
            linarith [hG.2.1]
          exact lt_of_le_of_ne (setVar_nonneg _) (Ne.symm hσk_ne)
      have hρ_lt1 : ∀ k : Fin (m + 2), PNP.AKS87ExpanderWalkHittingCore.density (S k) < 1 := by
        intro k
        have hpos := hσ_pos k
        have hsq := setVar_sq (S k)
        have hρ0 := PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S k)
        nlinarith [sq_pos_of_pos hpos]
      have hc_lb : ∀ (j : ℕ) (hj : j ≤ m + 1),
          setVar (S ⟨j, Nat.lt_succ_of_le hj⟩) / 2 ≤ flowSeq (confOpSeq G S) j := by
        intro j
        induction j with
        | zero =>
            intro _
            change setVar (S 0) / 2 ≤ flowSeq (confOpSeq G S) 0
            have hOp0 : confOpSeq G S 0 = setProjMat (S 0) * walkMatC G := by simp [confOpSeq]
            rw [flowSeq, hOp0, (tz24_lemma_4_1 hG (S 0)).1, (tz24_lemma_4_1 hG (S 0)).2.1]
            have hσ0 := hσ_pos 0
            have hsq0 := setVar_sq (S 0)
            have hlt1 := hρ_lt1 0
            have hρ0 := PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S 0)
            rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hσ0]
            nlinarith
        | succ k ih =>
            intro hk1
            have hk : k ≤ m + 1 := Nat.le_of_succ_le hk1
            have hih := ih hk
            set ik : Fin (m + 1) := ⟨k, hk1⟩
            change setVar (S ik.castSucc) / 2 ≤ flowSeq (confOpSeq G S) k at hih
            change setVar (S ik.succ) / 2 ≤ flowSeq (confOpSeq G S) (k + 1)
            have hσk := hσ_pos ik.castSucc
            have hσk1 := hσ_pos ik.succ
            have hck_pos : 0 < flowSeq (confOpSeq G S) k :=
              lt_of_lt_of_le (by linarith) hih
            set ρ1 := PNP.AKS87ExpanderWalkHittingCore.density (S ik.succ)
            set σ1 := setVar (S ik.succ)
            set ck := flowSeq (confOpSeq G S) k
            have h1ρ1 : 0 < 1 - ρ1 := sub_pos.mpr (hρ_lt1 ik.succ)
            have hρ1_nn : 0 ≤ ρ1 := PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S ik.succ)
            have hσ1sq : σ1 ^ 2 = ρ1 * (1 - ρ1) := setVar_sq (S ik.succ)
            have h3lam : 3 * lam * σ1 ≤ ck * ρ1 * (1 + ρ1) := by
              have hli := hlam ik
              have h1 : 6 * lam * (1 - ρ1) < setVar (S ik.castSucc) * σ1 * (1 + ρ1) := by
                rw [lt_div_iff₀ h1ρ1] at hli
                linarith
              have h2 : 6 * lam * (1 - ρ1) * σ1 ≤ 2 * ck * σ1 ^ 2 * (1 + ρ1) := by
                have h3 : setVar (S ik.castSucc) ≤ 2 * ck := by linarith
                have h4 : 0 ≤ σ1 * (1 + ρ1) := mul_nonneg hσk1.le (by linarith)
                have h5 : setVar (S ik.castSucc) * σ1 * (1 + ρ1) * σ1 ≤
                    2 * ck * σ1 * (1 + ρ1) * σ1 := by
                  have := mul_le_mul_of_nonneg_right h3 (mul_nonneg h4 hσk1.le)
                  linarith
                have h6 := mul_lt_mul_of_pos_right h1 hσk1
                nlinarith
              rw [hσ1sq] at h2
              nlinarith
            have hnum_nn : 0 ≤ ck * ρ1 - lam * σ1 := by
              have : 0 ≤ ck * ρ1 * (1 + ρ1) - 3 * lam * σ1 := by linarith
              have : ck * ρ1 * (1 + ρ1) ≤ 2 * (ck * ρ1) := by nlinarith [hρ_lt1 ik.succ]
              nlinarith [hG.2.1, hσk1]
            have hcor := tz24_corollary_4_1 hG S ik hck_pos hσk1 hnum_nn
            have hden_pos : 0 < ck * σ1 + lam := add_pos_of_pos_of_nonneg (mul_pos hck_pos hσk1) hG.2.1
            have hstep : σ1 / 2 ≤ (ck * ρ1 - lam * σ1) / (ck * σ1 + lam) := by
              rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
              have hρ1_eq : 2 * ρ1 - σ1 ^ 2 = ρ1 * (1 + ρ1) := by rw [hσ1sq]; ring
              nlinarith
            exact hstep.trans hcor
      have hpos : ∀ j ≤ m + 1, 0 < flowSeq (confOpSeq G S) j := fun j hj =>
        lt_of_lt_of_le (div_pos (hσ_pos ⟨j, Nat.lt_succ_of_le hj⟩) (by norm_num)) (hc_lb j hj)
      have hfac_lb : ∀ i : Fin (m + 1),
          0 ≤ PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
            2 * (setVar (S i.succ) / setVar (S i.castSucc)) * lam := by
        intro i
        have hli := hlam i
        set ρ1 := PNP.AKS87ExpanderWalkHittingCore.density (S i.succ)
        set σ0 := setVar (S i.castSucc)
        set σ1 := setVar (S i.succ)
        have hσ0 := hσ_pos i.castSucc
        have hσ1 := hσ_pos i.succ
        have h1ρ1 : 0 < 1 - ρ1 := sub_pos.mpr (hρ_lt1 i.succ)
        have hσ1sq : σ1 ^ 2 = ρ1 * (1 - ρ1) := setVar_sq (S i.succ)
        have h1 : 6 * lam * (1 - ρ1) < σ0 * σ1 * (1 + ρ1) := by
          rw [lt_div_iff₀ h1ρ1] at hli; linarith
        have h2 : 2 * (σ1 / σ0) * lam ≤ (1 / 3 : ℝ) * ρ1 * (1 + ρ1) := by
          rw [mul_comm (2 * (σ1 / σ0)) lam, ← mul_assoc, div_eq_mul_inv]
          have h3 : 2 * lam * σ1 * (1 - ρ1) ≤ (1 / 3 : ℝ) * σ0 * σ1 ^ 2 * (1 + ρ1) := by
            nlinarith [mul_lt_mul_of_pos_right h1 hσ1]
          rw [hσ1sq] at h3
          have h4 : 2 * lam * σ1 ≤ (1 / 3 : ℝ) * σ0 * ρ1 * (1 + ρ1) := by nlinarith
          have h5 := mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr hσ0.le)
          have h6 : 2 * lam * σ1 * σ0⁻¹ = lam * (2 * (σ1 * σ0⁻¹)) := by ring
          have h7 : (1 / 3 : ℝ) * σ0 * ρ1 * (1 + ρ1) * σ0⁻¹ = (1 / 3 : ℝ) * ρ1 * (1 + ρ1) := by
            have hσ0ne : σ0 ≠ 0 := hσ0.ne'
            field_simp [hσ0ne]
          linarith
        have hρ1_nn := PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S i.succ)
        have hρ1_le := PNP.AKS87ExpanderWalkHittingCore.density_le_one (S i.succ)
        nlinarith
      have hfac_c : ∀ i : Fin (m + 1),
          PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
            2 * (setVar (S i.succ) / setVar (S i.castSucc)) * lam ≤
          PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
            (setVar (S i.succ) / flowSeq (confOpSeq G S) i.1) * lam := by
        intro i
        have hci_lb : setVar (S i.castSucc) / 2 ≤ flowSeq (confOpSeq G S) i.1 :=
          hc_lb i.1 (Nat.le_of_lt i.2)
        have hσ0 := hσ_pos i.castSucc
        have hci := hpos i.1 (Nat.le_of_lt i.2)
        have hinv : (flowSeq (confOpSeq G S) i.1)⁻¹ ≤ 2 / setVar (S i.castSucc) := by
          rw [inv_eq_one_div, div_le_div_iff₀ hci hσ0]
          linarith
        have hmul : setVar (S i.succ) / flowSeq (confOpSeq G S) i.1 ≤
            2 * (setVar (S i.succ) / setVar (S i.castSucc)) := by
          rw [div_eq_mul_inv]
          calc setVar (S i.succ) * (flowSeq (confOpSeq G S) i.1)⁻¹
              ≤ setVar (S i.succ) * (2 / setVar (S i.castSucc)) :=
                mul_le_mul_of_nonneg_left hinv (setVar_nonneg _)
            _ = 2 * (setVar (S i.succ) / setVar (S i.castSucc)) := by ring
        nlinarith [hG.2.1]
      have hcor2 := tz24_corollary_4_2 hG S hpos (fun i => (hfac_lb i).trans (hfac_c i))
      refine le_trans ?_ hcor2
      apply mul_le_mul_of_nonneg_left _ (PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S 0))
      exact prod_le_prod_nonneg Finset.univ (fun i _ => hfac_lb i) (fun i _ => hfac_c i)

/-- **Lemma 4.3 (`TZ '24`, p. 20):** if for every `i < n`,
`lam < (1 / 2) * (σ_i / σ_{i+1}) * ρ_{i+1} ^ 2`, then
`walkProb G n S ≥ ρ_0 · ∏_{i < n} (ρ_{i+1} - (σ_{i+1} / σ_i) * lam)`. -/
theorem tz24_lemma_4_3 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) {n : ℕ} (S : Fin (n + 1) → Finset V)
    (hlam : ∀ i : Fin n, lam <
      (1 / 2 : ℝ) * (setVar (S i.castSucc) / setVar (S i.succ)) *
        PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) ^ 2) :
    PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
      ∏ i : Fin n, (PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
        (setVar (S i.succ) / setVar (S i.castSucc)) * lam) ≤
      PNP.AKS87ExpanderWalkHittingCore.walkProb G n S := by
  cases n with
  | zero =>
      simp only [Fin.prod_univ_zero, mul_one]
      have h := walkProb_eq_cInner_fwdWalkMat G 0 S
      simp only [fwdWalkMat, cInner_oneVec_setProjMat] at h
      exact le_of_eq (Complex.ofReal_injective h).symm
  | succ m =>
      have hσ_pos : ∀ k : Fin (m + 2), 0 < setVar (S k) := by
        intro k
        by_cases hk : k.1 = 0
        · have h0 := hlam ⟨0, Nat.succ_pos m⟩
          have hσ0_ne : setVar (S ⟨0, Nat.succ_pos (m + 1)⟩) ≠ 0 := by
            intro hzero
            simp only [Fin.castSucc_mk, hzero, zero_div, mul_zero, zero_mul] at h0
            linarith [hG.2.1]
          have hk0 : k = ⟨0, Nat.succ_pos (m + 1)⟩ := Fin.ext hk
          rw [hk0]
          exact lt_of_le_of_ne (setVar_nonneg _) (Ne.symm hσ0_ne)
        · have hk' : k.1 - 1 < m + 1 := by omega
          have hi := hlam ⟨k.1 - 1, hk'⟩
          have hsucc : (⟨k.1 - 1, hk'⟩ : Fin (m + 1)).succ = k := by ext; simp; omega
          rw [hsucc] at hi
          have hσk_ne : setVar (S k) ≠ 0 := by
            intro hzero
            simp only [hzero, div_zero, mul_zero, zero_mul] at hi
            linarith [hG.2.1]
          exact lt_of_le_of_ne (setVar_nonneg _) (Ne.symm hσk_ne)
      have hρ_lt1 : ∀ k : Fin (m + 2), PNP.AKS87ExpanderWalkHittingCore.density (S k) < 1 := by
        intro k
        have hpos := hσ_pos k
        have hsq := setVar_sq (S k)
        have hρ0 := PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S k)
        nlinarith [sq_pos_of_pos hpos]
      have hc_lb : ∀ (j : ℕ) (hj : j ≤ m + 1),
          setVar (S ⟨j, Nat.lt_succ_of_le hj⟩) ≤ flowSeq (confOpSeq G S) j := by
        intro j
        induction j with
        | zero =>
            intro _
            change setVar (S 0) ≤ flowSeq (confOpSeq G S) 0
            have hOp0 : confOpSeq G S 0 = setProjMat (S 0) * walkMatC G := by simp [confOpSeq]
            rw [flowSeq, hOp0, (tz24_lemma_4_1 hG (S 0)).1, (tz24_lemma_4_1 hG (S 0)).2.1]
            have hσ0 := hσ_pos 0
            have hsq0 := setVar_sq (S 0)
            have hρ0 := PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S 0)
            rw [le_div_iff₀ hσ0]
            nlinarith
        | succ k ih =>
            intro hk1
            have hk : k ≤ m + 1 := Nat.le_of_succ_le hk1
            have hih := ih hk
            set ik : Fin (m + 1) := ⟨k, hk1⟩
            change setVar (S ik.castSucc) ≤ flowSeq (confOpSeq G S) k at hih
            change setVar (S ik.succ) ≤ flowSeq (confOpSeq G S) (k + 1)
            have hσk := hσ_pos ik.castSucc
            have hσk1 := hσ_pos ik.succ
            have hck_pos : 0 < flowSeq (confOpSeq G S) k := lt_of_lt_of_le hσk hih
            set ρ1 := PNP.AKS87ExpanderWalkHittingCore.density (S ik.succ)
            set σ1 := setVar (S ik.succ)
            set ck := flowSeq (confOpSeq G S) k
            have hσ1sq : σ1 ^ 2 = ρ1 * (1 - ρ1) := setVar_sq (S ik.succ)
            have h2lam : 2 * lam * σ1 ≤ ck * ρ1 ^ 2 := by
              have hli := hlam ik
              have h1 : 2 * lam * σ1 < setVar (S ik.castSucc) * ρ1 ^ 2 := by
                have h2 : lam * σ1 < (1 / 2 : ℝ) * setVar (S ik.castSucc) * ρ1 ^ 2 := by
                  have h3 := mul_lt_mul_of_pos_right hli hσk1
                  have h4 : (1 / 2 : ℝ) * (setVar (S ik.castSucc) / σ1) * ρ1 ^ 2 * σ1 =
                      (1 / 2 : ℝ) * setVar (S ik.castSucc) * ρ1 ^ 2 := by
                    field_simp [hσk1.ne']
                  linarith
                linarith
              nlinarith [sq_nonneg ρ1]
            have hnum_nn : 0 ≤ ck * ρ1 - lam * σ1 := by
              have hρ1_le := PNP.AKS87ExpanderWalkHittingCore.density_le_one (S ik.succ)
              have hρ1_nn := PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S ik.succ)
              nlinarith [hG.2.1, hσk1]
            have hcor := tz24_corollary_4_1 hG S ik hck_pos hσk1 hnum_nn
            have hden_pos : 0 < ck * σ1 + lam :=
              add_pos_of_pos_of_nonneg (mul_pos hck_pos hσk1) hG.2.1
            have hstep : σ1 ≤ (ck * ρ1 - lam * σ1) / (ck * σ1 + lam) := by
              rw [le_div_iff₀ hden_pos]
              have hdiff : ck * ρ1 - ck * σ1 ^ 2 = ck * ρ1 ^ 2 := by rw [hσ1sq]; ring
              nlinarith
            exact hstep.trans hcor
      have hpos : ∀ j ≤ m + 1, 0 < flowSeq (confOpSeq G S) j := fun j hj =>
        lt_of_lt_of_le (hσ_pos ⟨j, Nat.lt_succ_of_le hj⟩) (hc_lb j hj)
      have hfac_lb : ∀ i : Fin (m + 1),
          0 ≤ PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
            (setVar (S i.succ) / setVar (S i.castSucc)) * lam := by
        intro i
        have hli := hlam i
        have hσ0 := hσ_pos i.castSucc
        have hσ1 := hσ_pos i.succ
        have hρ1_nn := PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S i.succ)
        have hρ1_le := PNP.AKS87ExpanderWalkHittingCore.density_le_one (S i.succ)
        have h1 : (setVar (S i.succ) / setVar (S i.castSucc)) * lam ≤
            (1 / 2 : ℝ) * PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hli.le (div_nonneg hσ1.le hσ0.le)
          have hcancel : (setVar (S i.succ) / setVar (S i.castSucc)) *
              ((1 / 2 : ℝ) * (setVar (S i.castSucc) / setVar (S i.succ)) *
                PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) ^ 2) =
              (1 / 2 : ℝ) * PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) ^ 2 := by
            field_simp [hσ0.ne', hσ1.ne']
          linarith
        nlinarith
      have hfac_c : ∀ i : Fin (m + 1),
          PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
            (setVar (S i.succ) / setVar (S i.castSucc)) * lam ≤
          PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
            (setVar (S i.succ) / flowSeq (confOpSeq G S) i.1) * lam := by
        intro i
        have hci_lb := hc_lb i.1 (Nat.le_of_lt i.2)
        have hσ0 := hσ_pos i.castSucc
        have hdiv : setVar (S i.succ) / flowSeq (confOpSeq G S) i.1 ≤
            setVar (S i.succ) / setVar (S i.castSucc) :=
          div_le_div_of_nonneg_left (setVar_nonneg _) hσ0 hci_lb
        nlinarith [hG.2.1]
      have hcor2 := tz24_corollary_4_2 hG S hpos (fun i => (hfac_lb i).trans (hfac_c i))
      refine le_trans ?_ hcor2
      apply mul_le_mul_of_nonneg_left _ (PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S 0))
      exact prod_le_prod_nonneg Finset.univ (fun i _ => hfac_lb i) (fun i _ => hfac_c i)

/-- **Theorem 1.2 (`AFWZ '95`, both parts via Lemmas 4.2 & 4.3):**
for equal-density subsets `density (S i) = ρ`:
1. If `lam < ρ / 6`, then `walkProb G n S ≥ ρ * (ρ - 2 * lam) ^ n` (for `ρ < 1`, or `lam = 0`).
2. If `lam < ρ ^ 2 / 2`, then `walkProb G n S ≥ ρ * (ρ - lam) ^ n`. -/
theorem afwz95_theorem_1_2 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam ρ : ℝ}
    (hG : IsUndirectedExpander G lam) {n : ℕ} (S : Fin (n + 1) → Finset V)
    (hρ : ∀ i, PNP.AKS87ExpanderWalkHittingCore.density (S i) = ρ) :
    (lam < ρ / 6 → ρ < 1 → ρ * (ρ - 2 * lam) ^ n ≤ PNP.AKS87ExpanderWalkHittingCore.walkProb G n S) ∧
    (lam < ρ ^ 2 / 2 → ρ < 1 → ρ * (ρ - lam) ^ n ≤ PNP.AKS87ExpanderWalkHittingCore.walkProb G n S) := by
  have hρ_nn : 0 ≤ ρ := by rw [← hρ 0]; exact PNP.AKS87ExpanderWalkHittingCore.density_nonneg _
  constructor
  · intro hlam hlt1
    have hρ_pos : 0 < ρ := by linarith [hG.2.1]
    have hσ_pos : ∀ i, 0 < setVar (S i) := fun i => by
      unfold setVar; rw [hρ i]; exact Real.sqrt_pos.mpr (mul_pos hρ_pos (by linarith))
    have h := tz24_lemma_4_2 hG S (fun i => by
      have hsq : setVar (S i.castSucc) * setVar (S i.succ) = ρ * (1 - ρ) := by
        unfold setVar; rw [hρ, hρ, Real.mul_self_sqrt (mul_nonneg hρ_nn (by linarith))]
      rw [hρ i.succ]
      have h1ρ : 1 - ρ ≠ 0 := by linarith
      have hEq : (1 / 6 : ℝ) * setVar (S i.castSucc) * setVar (S i.succ) * (1 + ρ) / (1 - ρ) =
          (1 / 6 : ℝ) * ρ * (1 + ρ) := by
        calc (1 / 6 : ℝ) * setVar (S i.castSucc) * setVar (S i.succ) * (1 + ρ) / (1 - ρ)
            = (1 / 6 : ℝ) * (setVar (S i.castSucc) * setVar (S i.succ)) * (1 + ρ) / (1 - ρ) := by
                ring
          _ = (1 / 6 : ℝ) * (ρ * (1 - ρ)) * (1 + ρ) / (1 - ρ) := by rw [hsq]
          _ = (1 / 6 : ℝ) * ρ * (1 + ρ) := by field_simp [h1ρ]
      rw [hEq]
      nlinarith)
    have hsimp : ∏ i : Fin n, (PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
        2 * (setVar (S i.succ) / setVar (S i.castSucc)) * lam) = (ρ - 2 * lam) ^ n := by
      have hcongr : ∀ i : Fin n,
          PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
            2 * (setVar (S i.succ) / setVar (S i.castSucc)) * lam = ρ - 2 * lam := fun i => by
        have hσeq : setVar (S i.succ) = setVar (S i.castSucc) := by unfold setVar; rw [hρ, hρ]
        rw [hρ, hσeq, div_self (hσ_pos i.castSucc).ne']
        ring
      simp_rw [hcongr]
      simp
    rwa [hρ 0, hsimp] at h
  · intro hlam hlt1
    have hρ_pos : 0 < ρ := by
      have : 0 < ρ ^ 2 := by linarith [hG.2.1]
      nlinarith
    have hσ_pos : ∀ i, 0 < setVar (S i) := fun i => by
      unfold setVar; rw [hρ i]; exact Real.sqrt_pos.mpr (mul_pos hρ_pos (by linarith))
    have h := tz24_lemma_4_3 hG S (fun i => by
      have hσeq : setVar (S i.castSucc) = setVar (S i.succ) := by unfold setVar; rw [hρ, hρ]
      rw [hρ i.succ, hσeq, div_self (hσ_pos i.succ).ne']
      linarith)
    have hsimp : ∏ i : Fin n, (PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
        (setVar (S i.succ) / setVar (S i.castSucc)) * lam) = (ρ - lam) ^ n := by
      have hcongr : ∀ i : Fin n,
          PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
            (setVar (S i.succ) / setVar (S i.castSucc)) * lam = ρ - lam := fun i => by
        have hσeq : setVar (S i.succ) = setVar (S i.castSucc) := by unfold setVar; rw [hρ, hρ]
        rw [hρ, hσeq, div_self (hσ_pos i.castSucc).ne']
        ring
      simp_rw [hcongr]
      simp
    rwa [hρ 0, hsimp] at h

/-- **Sharpened decreasing-variance confinement lower bound (`TZ '24`, Lemma 4.4 core):**
under `σ_0 ≥ σ_1 ≥ … ≥ σ_n` and
`lam ≤ (σ_{i+1} / σ_i) * (ρ_i * ρ_{i+1} / ((1 + ρ_i) * (2 - ρ_{i+1} ^ 2)))` for all `i < n`,
`walkProb G n S ≥ ρ_0 · ∏_{i < n} (ρ_{i+1} - lam * (1 - ρ_i ^ 2))`.
Explicitly discharges `n = 0` and `lam = 0` (the `σ_i = 0` boundary cases) before invoking the
flow sequence. -/
theorem tz24_lemma_4_4_sharp [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) {n : ℕ} (S : Fin (n + 1) → Finset V)
    (hvar : ∀ i : Fin n, setVar (S i.succ) ≤ setVar (S i.castSucc))
    (hlam : ∀ i : Fin n, lam ≤
      (setVar (S i.succ) / setVar (S i.castSucc)) *
        (PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) *
          PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) /
          ((1 + PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc)) *
            (2 - PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) ^ 2)))) :
    PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
      ∏ i : Fin n, (PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
        lam * (1 - PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) ^ 2)) ≤
      PNP.AKS87ExpanderWalkHittingCore.walkProb G n S := by
  by_cases hlam0 : lam = 0
  · subst hlam0
    rw [walkProb_eq_prod_density_of_lam_zero hG n S, Fin.prod_univ_succ]
    simp
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hG.2.1 (Ne.symm hlam0)
    cases n with
    | zero =>
        simp only [Fin.prod_univ_zero, mul_one]
        have h := walkProb_eq_cInner_fwdWalkMat G 0 S
        simp only [fwdWalkMat, cInner_oneVec_setProjMat] at h
        exact le_of_eq (Complex.ofReal_injective h).symm
    | succ m =>
        have hσ_pos : ∀ k : Fin (m + 2), 0 < setVar (S k) := by
          intro k
          by_cases hk : k.1 = 0
          · have h0 := hlam ⟨0, Nat.succ_pos m⟩
            have hσ0_ne : setVar (S ⟨0, Nat.succ_pos (m + 1)⟩) ≠ 0 := by
              intro hzero
              simp only [Fin.castSucc_mk, hzero, div_zero, zero_mul] at h0
              linarith
            have hk0 : k = ⟨0, Nat.succ_pos (m + 1)⟩ := Fin.ext hk
            rw [hk0]
            exact lt_of_le_of_ne (setVar_nonneg _) (Ne.symm hσ0_ne)
          · have hk' : k.1 - 1 < m + 1 := by omega
            have hi := hlam ⟨k.1 - 1, hk'⟩
            have hsucc : (⟨k.1 - 1, hk'⟩ : Fin (m + 1)).succ = k := by ext; simp; omega
            rw [hsucc] at hi
            have hσk_ne : setVar (S k) ≠ 0 := by
              intro hzero
              simp only [hzero, zero_div, zero_mul] at hi
              linarith
            exact lt_of_le_of_ne (setVar_nonneg _) (Ne.symm hσk_ne)
        have hρ_bounds : ∀ k : Fin (m + 2),
            0 < PNP.AKS87ExpanderWalkHittingCore.density (S k) ∧
            PNP.AKS87ExpanderWalkHittingCore.density (S k) < 1 := by
          intro k
          have hpos := hσ_pos k
          have hsq := setVar_sq (S k)
          have h0 := PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S k)
          have h1 := PNP.AKS87ExpanderWalkHittingCore.density_le_one (S k)
          constructor <;> nlinarith [sq_pos_of_pos hpos]
        have hc_inv : ∀ (j : ℕ) (hj : j ≤ m + 1),
            setVar (S ⟨j, Nat.lt_succ_of_le hj⟩) ≤
              (1 - PNP.AKS87ExpanderWalkHittingCore.density (S ⟨j, Nat.lt_succ_of_le hj⟩) ^ 2) *
                flowSeq (confOpSeq G S) j := by
          intro j
          induction j with
          | zero =>
              intro _
              change setVar (S 0) ≤
                (1 - PNP.AKS87ExpanderWalkHittingCore.density (S 0) ^ 2) * flowSeq (confOpSeq G S) 0
              have hOp0 : confOpSeq G S 0 = setProjMat (S 0) * walkMatC G := by simp [confOpSeq]
              rw [flowSeq, hOp0, (tz24_lemma_4_1 hG (S 0)).1, (tz24_lemma_4_1 hG (S 0)).2.1]
              have hσ0 := hσ_pos 0
              have hsq0 := setVar_sq (S 0)
              have ⟨hρ0_pos, _⟩ := hρ_bounds 0
              have hEq : (1 - PNP.AKS87ExpanderWalkHittingCore.density (S 0) ^ 2) *
                  (PNP.AKS87ExpanderWalkHittingCore.density (S 0) / setVar (S 0)) =
                  (1 + PNP.AKS87ExpanderWalkHittingCore.density (S 0)) * setVar (S 0) := by
                have hfac : (1 - PNP.AKS87ExpanderWalkHittingCore.density (S 0) ^ 2) *
                    PNP.AKS87ExpanderWalkHittingCore.density (S 0) =
                    (1 + PNP.AKS87ExpanderWalkHittingCore.density (S 0)) * setVar (S 0) ^ 2 := by
                  rw [hsq0]; ring
                field_simp [hσ0.ne']
                linarith
              rw [hEq]
              nlinarith
          | succ k ih =>
              intro hk1
              have hk : k ≤ m + 1 := Nat.le_of_succ_le hk1
              have hih := ih hk
              set ik : Fin (m + 1) := ⟨k, hk1⟩
              change setVar (S ik.castSucc) ≤
                (1 - PNP.AKS87ExpanderWalkHittingCore.density (S ik.castSucc) ^ 2) *
                  flowSeq (confOpSeq G S) k at hih
              change setVar (S ik.succ) ≤
                (1 - PNP.AKS87ExpanderWalkHittingCore.density (S ik.succ) ^ 2) *
                  flowSeq (confOpSeq G S) (k + 1)
              set ρ0 := PNP.AKS87ExpanderWalkHittingCore.density (S ik.castSucc)
              set ρ1 := PNP.AKS87ExpanderWalkHittingCore.density (S ik.succ)
              set σ0 := setVar (S ik.castSucc)
              set σ1 := setVar (S ik.succ)
              set ck := flowSeq (confOpSeq G S) k
              have hσ0 := hσ_pos ik.castSucc
              have hσ1 := hσ_pos ik.succ
              have ⟨hρ0_pos, hρ0_lt1⟩ := hρ_bounds ik.castSucc
              have ⟨hρ1_pos, hρ1_lt1⟩ := hρ_bounds ik.succ
              have hσ0sq : σ0 ^ 2 = ρ0 * (1 - ρ0) := setVar_sq (S ik.castSucc)
              have hσ1sq : σ1 ^ 2 = ρ1 * (1 - ρ1) := setVar_sq (S ik.succ)
              have h1ρ0sq : 0 < 1 - ρ0 ^ 2 := by nlinarith
              have h1ρ1sq : 0 < 1 - ρ1 ^ 2 := by nlinarith
              have hck_pos : 0 < ck := by
                have : 0 < (1 - ρ0 ^ 2) * ck := lt_of_lt_of_le hσ0 hih
                nlinarith
              have hkey : lam * (2 - ρ1 ^ 2) ≤ ck * σ1 * ρ1 := by
                have hli := hlam ik
                have hden_pos : 0 < (1 + ρ0) * (2 - ρ1 ^ 2) :=
                  mul_pos (by linarith) (by nlinarith)
                have h1 : lam * (2 - ρ1 ^ 2) ≤ (σ1 / σ0) * (ρ0 * ρ1 / (1 + ρ0)) := by
                  have h2 := mul_le_mul_of_nonneg_right hli (by nlinarith : 0 ≤ 2 - ρ1 ^ 2)
                  have h3 : (σ1 / σ0) * (ρ0 * ρ1 / ((1 + ρ0) * (2 - ρ1 ^ 2))) * (2 - ρ1 ^ 2) =
                      (σ1 / σ0) * (ρ0 * ρ1 / (1 + ρ0)) := by
                    have h2ne : 2 - ρ1 ^ 2 ≠ 0 := by nlinarith
                    field_simp [h2ne, hσ0.ne', (by linarith : 1 + ρ0 ≠ 0)]
                  linarith
                have h2 : (σ1 / σ0) * (ρ0 * ρ1 / (1 + ρ0)) = σ0 * σ1 * ρ1 / (1 - ρ0 ^ 2) := by
                  have hσ0ne : σ0 ≠ 0 := hσ0.ne'
                  have hne1 : 1 + ρ0 ≠ 0 := by linarith
                  have hne2 : 1 - ρ0 ^ 2 ≠ 0 := h1ρ0sq.ne'
                  field_simp [hσ0ne, hne1, hne2]
                  rw [hσ0sq]
                  ring
                have h3 : σ0 * σ1 * ρ1 / (1 - ρ0 ^ 2) ≤ ck * σ1 * ρ1 := by
                  rw [div_le_iff₀ h1ρ0sq]
                  have hmul := mul_le_mul_of_nonneg_right hih (mul_nonneg hσ1.le hρ1_pos.le)
                  have hEq : (1 - ρ0 ^ 2) * ck * (σ1 * ρ1) = ck * σ1 * ρ1 * (1 - ρ0 ^ 2) := by ring
                  linarith
                linarith
              have hnum_nn : 0 ≤ ck * ρ1 - lam * σ1 := by
                have h1 : 0 ≤ ck * σ1 * (1 + ρ1) - lam * (1 - ρ1 ^ 2) := by
                  have : ck * σ1 * (1 + ρ1) - lam * (1 - ρ1 ^ 2) =
                      (ck * σ1 + lam) + (ck * σ1 * ρ1 - lam * (2 - ρ1 ^ 2)) := by ring
                  nlinarith [mul_pos hck_pos hσ1]
                have h2 : (1 - ρ1 ^ 2) * (ck * ρ1 - lam * σ1) =
                    σ1 * (ck * σ1 * (1 + ρ1) - lam * (1 - ρ1 ^ 2)) := by
                  have : (1 - ρ1 ^ 2) * ρ1 = σ1 ^ 2 * (1 + ρ1) := by rw [hσ1sq]; ring
                  nlinarith
                nlinarith [mul_nonneg hσ1.le h1]
              have hcor := tz24_corollary_4_1 hG S ik hck_pos hσ1 hnum_nn
              have hden_pos : 0 < ck * σ1 + lam := add_pos (mul_pos hck_pos hσ1) hlam_pos
              have hstep : σ1 ≤ (1 - ρ1 ^ 2) * ((ck * ρ1 - lam * σ1) / (ck * σ1 + lam)) := by
                rw [mul_div_assoc', le_div_iff₀ hden_pos]
                have h2 : (1 - ρ1 ^ 2) * (ck * ρ1 - lam * σ1) =
                    σ1 * ((ck * σ1 + lam) + (ck * σ1 * ρ1 - lam * (2 - ρ1 ^ 2))) := by
                  have : (1 - ρ1 ^ 2) * ρ1 = σ1 ^ 2 * (1 + ρ1) := by rw [hσ1sq]; ring
                  nlinarith
                nlinarith [mul_nonneg hσ1.le (sub_nonneg.mpr hkey)]
              exact hstep.trans (mul_le_mul_of_nonneg_left hcor h1ρ1sq.le)
        have hpos : ∀ j ≤ m + 1, 0 < flowSeq (confOpSeq G S) j := fun j hj => by
          have hσj := hσ_pos ⟨j, Nat.lt_succ_of_le hj⟩
          have ⟨_, hlt1⟩ := hρ_bounds ⟨j, Nat.lt_succ_of_le hj⟩
          have h0 := PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S ⟨j, Nat.lt_succ_of_le hj⟩)
          have h1 : 0 < 1 - PNP.AKS87ExpanderWalkHittingCore.density (S ⟨j, Nat.lt_succ_of_le hj⟩) ^ 2 := by
            nlinarith
          have hlb := hc_inv j hj
          nlinarith
        have hfac_lb : ∀ i : Fin (m + 1),
            0 ≤ PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
              lam * (1 - PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) ^ 2) := by
          intro i
          have hli := hlam i
          set ρ0 := PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc)
          set ρ1 := PNP.AKS87ExpanderWalkHittingCore.density (S i.succ)
          have hσ_rat : setVar (S i.succ) / setVar (S i.castSucc) ≤ 1 :=
            (div_le_one (hσ_pos i.castSucc)).mpr (hvar i)
          have ⟨hρ0_pos, hρ0_lt1⟩ := hρ_bounds i.castSucc
          have ⟨hρ1_pos, hρ1_lt1⟩ := hρ_bounds i.succ
          have hlam_le_ρ1 : lam ≤ ρ1 := by
            have hfrac : ρ0 * ρ1 / ((1 + ρ0) * (2 - ρ1 ^ 2)) ≤ ρ1 := by
              have ha1 : 1 ≤ 1 + ρ0 := by linarith
              have hb1 : 1 ≤ 2 - ρ1 ^ 2 := by nlinarith
              have hge1 : 1 ≤ (1 + ρ0) * (2 - ρ1 ^ 2) := by nlinarith
              rw [div_le_iff₀ (by linarith)]
              nlinarith
            calc lam ≤ (setVar (S i.succ) / setVar (S i.castSucc)) *
                  (ρ0 * ρ1 / ((1 + ρ0) * (2 - ρ1 ^ 2))) := hli
              _ ≤ 1 * ρ1 := mul_le_mul hσ_rat hfrac
                  (div_nonneg (mul_nonneg hρ0_pos.le hρ1_pos.le)
                    (mul_nonneg (by linarith) (by nlinarith))) zero_le_one
              _ = ρ1 := one_mul _
          nlinarith [sq_nonneg ρ0]
        have hfac_c : ∀ i : Fin (m + 1),
            PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
              lam * (1 - PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) ^ 2) ≤
            PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
              (setVar (S i.succ) / flowSeq (confOpSeq G S) i.1) * lam := by
          intro i
          have hci := hpos i.1 (Nat.le_of_lt i.2)
          have hinv := hc_inv i.1 (Nat.le_of_lt i.2)
          have hle : setVar (S i.succ) ≤
              (1 - PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) ^ 2) *
                flowSeq (confOpSeq G S) i.1 :=
            (hvar i).trans hinv
          have hdiv : setVar (S i.succ) / flowSeq (confOpSeq G S) i.1 ≤
              1 - PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) ^ 2 :=
            (div_le_iff₀ hci).mpr hle
          nlinarith
        have hcor2 := tz24_corollary_4_2 hG S hpos (fun i => (hfac_lb i).trans (hfac_c i))
        refine le_trans ?_ hcor2
        apply mul_le_mul_of_nonneg_left _ (PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S 0))
        exact prod_le_prod_nonneg Finset.univ (fun i _ => hfac_lb i) (fun i _ => hfac_c i)

/-- **Lemma 4.4 (`TZ '24`, p. 20):** for subsets with nonincreasing variances `σ_0 ≥ ⋯ ≥ σ_n` and
`lam ≤ (σ_{i+1} / σ_i) * (ρ_i * ρ_{i+1} / 4)`,
`walkProb G n S ≥ ρ_0 · ∏_{i < n} (ρ_{i+1} - lam * (1 - ρ_i ^ 2))`. -/
theorem tz24_lemma_4_4 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) {n : ℕ} (S : Fin (n + 1) → Finset V)
    (hvar : ∀ i : Fin n, setVar (S i.succ) ≤ setVar (S i.castSucc))
    (hlam : ∀ i : Fin n, lam ≤
      (setVar (S i.succ) / setVar (S i.castSucc)) *
        (PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) *
          PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) / 4)) :
    PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
      ∏ i : Fin n, (PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
        lam * (1 - PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) ^ 2)) ≤
      PNP.AKS87ExpanderWalkHittingCore.walkProb G n S := by
  apply tz24_lemma_4_4_sharp hG S hvar
  intro i
  set ρ0 := PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc)
  set ρ1 := PNP.AKS87ExpanderWalkHittingCore.density (S i.succ)
  have hρ0_nn := PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S i.castSucc)
  have hρ0_le := PNP.AKS87ExpanderWalkHittingCore.density_le_one (S i.castSucc)
  have hρ1_nn := PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S i.succ)
  have hρ1_le := PNP.AKS87ExpanderWalkHittingCore.density_le_one (S i.succ)
  have hden_pos : 0 < (1 + ρ0) * (2 - ρ1 ^ 2) := mul_pos (by linarith) (by nlinarith)
  have hden_le : (1 + ρ0) * (2 - ρ1 ^ 2) ≤ 4 := by nlinarith [sq_nonneg ρ1]
  have hfrac : ρ0 * ρ1 / 4 ≤ ρ0 * ρ1 / ((1 + ρ0) * (2 - ρ1 ^ 2)) :=
    div_le_div_of_nonneg_left (mul_nonneg hρ0_nn hρ1_nn) hden_pos hden_le
  exact (hlam i).trans
    (mul_le_mul_of_nonneg_left hfrac (div_nonneg (setVar_nonneg _) (setVar_nonneg _)))

/-- Exact polynomial identity `(1 + ρ) * (2 - ρ ^ 2) ≤ 3` on `[0, 1]`, with exact slack
`3 - (1 + ρ) * (2 - ρ ^ 2) = (1 - ρ) ^ 2 + ρ ^ 3 ≥ 0`. -/
theorem tz24_cubic_slack (ρ : ℝ) :
    3 - (1 + ρ) * (2 - ρ ^ 2) = (1 - ρ) ^ 2 + ρ ^ 3 := by
  ring

/-- **Flagship Theorem 1.3 (`TZ '24`, p. 3 & p. 21 — Sharp Unbalanced Confinement Lower Bound):**
for an undirected `lam`-spectral expander `G`, subsets `S 0, …, S n` all of density `ρ`, and
`lam ≤ ρ ^ 2 / 3`,
`walkProb G n S ≥ ρ * (ρ - lam * (1 - ρ ^ 2)) ^ n`.
Discharges the boundary cases `ρ = 0`, `ρ = 1`, and `lam = 0` cleanly. -/
theorem tz24_theorem_1_3 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam ρ : ℝ}
    (hG : IsUndirectedExpander G lam) {n : ℕ} (S : Fin (n + 1) → Finset V)
    (hρ : ∀ i, PNP.AKS87ExpanderWalkHittingCore.density (S i) = ρ)
    (hlam : lam ≤ ρ ^ 2 / 3) :
    ρ * (ρ - lam * (1 - ρ ^ 2)) ^ n ≤ PNP.AKS87ExpanderWalkHittingCore.walkProb G n S := by
  have hρ_nn : 0 ≤ ρ := by rw [← hρ 0]; exact PNP.AKS87ExpanderWalkHittingCore.density_nonneg _
  have hρ_le1 : ρ ≤ 1 := by rw [← hρ 0]; exact PNP.AKS87ExpanderWalkHittingCore.density_le_one _
  by_cases hρ0 : ρ = 0
  · rw [hρ0, zero_mul]
    exact PNP.AKS87ExpanderWalkHittingCore.walkProb_nonneg G n S
  · by_cases hρ1 : ρ = 1
    · have hS_univ : ∀ i, S i = Finset.univ := fun i => by
        have hd := hρ i
        rw [hρ1, PNP.AKS87ExpanderWalkHittingCore.density_eq_card] at hd
        have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
        have hcard : (S i).card = Fintype.card V := by
          have : ((S i).card : ℝ) = (Fintype.card V : ℝ) := (div_eq_one_iff_eq hpos.ne').mp hd
          exact_mod_cast this
        exact Finset.eq_univ_of_card (S i) hcard
      have hwp : PNP.AKS87ExpanderWalkHittingCore.walkProb G n S = 1 := by
        unfold PNP.AKS87ExpanderWalkHittingCore.walkProb
        have hfun : (fun p : V × (Fin n → L) =>
            ∏ i : Fin (n + 1), PNP.AKS87ExpanderWalkHittingCore.ind (S i)
              (PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i)) = fun _ => (1 : ℝ) := by
          funext p
          simp [hS_univ, PNP.AKS87ExpanderWalkHittingCore.ind_univ]
        rw [hfun, PNP.AKS87ExpanderWalkHittingCore.avg_const]
      rw [hρ1, hwp]
      norm_num
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
      have hρ_lt1 : ρ < 1 := lt_of_le_of_ne hρ_le1 hρ1
      have hσ_pos : ∀ i, 0 < setVar (S i) := fun i => by
        unfold setVar; rw [hρ i]; exact Real.sqrt_pos.mpr (mul_pos hρ_pos (by linarith))
      have h := tz24_lemma_4_4_sharp hG S (fun i => by unfold setVar; rw [hρ, hρ]) (fun i => by
        have hσeq : setVar (S i.succ) = setVar (S i.castSucc) := by unfold setVar; rw [hρ, hρ]
        rw [hρ, hρ, hσeq, div_self (hσ_pos i.castSucc).ne', one_mul]
        have hden_pos : 0 < (1 + ρ) * (2 - ρ ^ 2) := by nlinarith
        have hden_le3 : (1 + ρ) * (2 - ρ ^ 2) ≤ 3 := by
          have hs := tz24_cubic_slack ρ
          nlinarith [sq_nonneg (1 - ρ), pow_nonneg hρ_nn 3]
        have hsq : ρ * ρ = ρ ^ 2 := by ring
        rw [hsq]
        exact hlam.trans (div_le_div_of_nonneg_left (sq_nonneg ρ) hden_pos hden_le3))
      have hsimp : ∏ i : Fin n, (PNP.AKS87ExpanderWalkHittingCore.density (S i.succ) -
          lam * (1 - PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) ^ 2)) =
          (ρ - lam * (1 - ρ ^ 2)) ^ n := by
        simp [hρ]
      rwa [hρ 0, hsimp] at h

/-- **Uniform-in-`n`-and-`ρ` error bound from Theorem 1.3 (`TZ '24`, p. 3):**
for any undirected `lam`-spectral expander `G`, sets `S 0, …, S n` all of density `ρ`, and
`lam ≤ ρ ^ 2 / 3`,
`|walkProb G n S - ρ ^ (n + 1)| ≤ 2 * ρ * lam` (proved via finite geometric telescoping,
holding identically at `ρ = 1` without `0 / 0`). -/
theorem tz24_theorem_1_3_error_bound [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam ρ : ℝ}
    (hG : IsUndirectedExpander G lam) {n : ℕ} (S : Fin (n + 1) → Finset V)
    (hρ : ∀ i, PNP.AKS87ExpanderWalkHittingCore.density (S i) = ρ)
    (hlam : lam ≤ ρ ^ 2 / 3) :
    |PNP.AKS87ExpanderWalkHittingCore.walkProb G n S - ρ ^ (n + 1)| ≤ 2 * ρ * lam := by
  have hρ_nn : 0 ≤ ρ := by rw [← hρ 0]; exact PNP.AKS87ExpanderWalkHittingCore.density_nonneg _
  have hρ_le1 : ρ ≤ 1 := by rw [← hρ 0]; exact PNP.AKS87ExpanderWalkHittingCore.density_le_one _
  have hlam_nn : 0 ≤ lam := hG.2.1
  have hlam1 : lam ≤ 1 := by nlinarith
  have hlb := tz24_theorem_1_3 hG S hρ hlam
  have hub := PNP.AKS87ExpanderWalkHittingCore.aks87_walk_hitting_varying hG.isSpectral hlam1 n S
    (fun i => le_of_eq (hρ i))
  have hupper_gap : ρ * (ρ + lam * (1 - ρ)) ^ n - ρ ^ (n + 1) ≤ ρ * lam := by
    set μ := ρ + lam * (1 - ρ)
    have hμ_le1 : μ ≤ 1 := by simp only [μ]; nlinarith
    have hμ_nn : 0 ≤ μ := by simp only [μ]; nlinarith
    have hdiff : ρ * μ ^ n - ρ ^ (n + 1) = ρ * (μ ^ n - ρ ^ n) := by rw [pow_succ']; ring
    rw [hdiff, pow_sub_pow_eq_sum μ ρ n]
    have hμsub : μ - ρ = lam * (1 - ρ) := by simp only [μ]; ring
    rw [hμsub]
    have hsum_le : ∑ k ∈ Finset.range n, ρ ^ k * μ ^ (n - 1 - k) ≤
        ∑ k ∈ Finset.range n, ρ ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hpow : μ ^ (n - 1 - k) ≤ 1 := pow_le_one₀ hμ_nn hμ_le1
      nlinarith [pow_nonneg hρ_nn k]
    have htel := finite_geom_telescope_le_one hρ_nn n
    calc ρ * (lam * (1 - ρ) * ∑ k ∈ Finset.range n, ρ ^ k * μ ^ (n - 1 - k))
        ≤ ρ * (lam * (1 - ρ) * ∑ k ∈ Finset.range n, ρ ^ k) := by
            have h1 : 0 ≤ ρ * (lam * (1 - ρ)) := mul_nonneg hρ_nn (mul_nonneg hlam_nn (by linarith))
            have h2 := mul_le_mul_of_nonneg_left hsum_le h1
            linarith
      _ = ρ * lam * ((1 - ρ) * ∑ k ∈ Finset.range n, ρ ^ k) := by ring
      _ ≤ ρ * lam * 1 := mul_le_mul_of_nonneg_left htel (mul_nonneg hρ_nn hlam_nn)
      _ = ρ * lam := mul_one _
  have hlower_gap : ρ ^ (n + 1) - ρ * (ρ - lam * (1 - ρ ^ 2)) ^ n ≤ 2 * ρ * lam := by
    set ν := ρ - lam * (1 - ρ ^ 2)
    have hν_nn : 0 ≤ ν := by
      simp only [ν]
      have : 0 ≤ 1 - ρ ^ 2 := by nlinarith
      have : lam * (1 - ρ ^ 2) ≤ ρ ^ 2 / 3 := by nlinarith
      nlinarith
    have hν_le_ρ : ν ≤ ρ := by
      simp only [ν]
      have : 0 ≤ lam * (1 - ρ ^ 2) := mul_nonneg hlam_nn (by nlinarith)
      linarith
    have hdiff : ρ ^ (n + 1) - ρ * ν ^ n = ρ * (ρ ^ n - ν ^ n) := by rw [pow_succ']; ring
    rw [hdiff, pow_sub_pow_eq_sum ρ ν n]
    have hsub : ρ - ν = lam * (1 - ρ ^ 2) := by simp only [ν]; ring
    rw [hsub]
    have hsum_le : ∑ k ∈ Finset.range n, ν ^ k * ρ ^ (n - 1 - k) ≤
        ∑ k ∈ Finset.range n, ρ ^ (n - 1 - k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hpow : ν ^ k ≤ 1 := pow_le_one₀ hν_nn (hν_le_ρ.trans hρ_le1)
      nlinarith [pow_nonneg hρ_nn (n - 1 - k)]
    have hrev : ∑ k ∈ Finset.range n, ρ ^ (n - 1 - k) = ∑ k ∈ Finset.range n, ρ ^ k :=
      Finset.sum_range_reflect (fun k => ρ ^ k) n
    rw [hrev] at hsum_le
    have htel := finite_geom_telescope_le_one hρ_nn n
    calc ρ * (lam * (1 - ρ ^ 2) * ∑ k ∈ Finset.range n, ν ^ k * ρ ^ (n - 1 - k))
        ≤ ρ * (lam * (1 - ρ ^ 2) * ∑ k ∈ Finset.range n, ρ ^ k) := by
            have h1 : 0 ≤ ρ * (lam * (1 - ρ ^ 2)) := by nlinarith
            have h2 := mul_le_mul_of_nonneg_left hsum_le h1
            linarith
      _ = ρ * lam * (1 + ρ) * ((1 - ρ) * ∑ k ∈ Finset.range n, ρ ^ k) := by ring
      _ ≤ ρ * lam * (1 + ρ) * 1 :=
          mul_le_mul_of_nonneg_left htel (by nlinarith [mul_nonneg hρ_nn hlam_nn])
      _ ≤ 2 * ρ * lam := by nlinarith [mul_nonneg hρ_nn hlam_nn]
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hρ_nn hlam_nn]

/-- **Quantitative `AFWZ '95` vs `TZ '24` separation witness (`t = 20`, `ρ = 19 / 20`, `λ = 1 / 10`):**
`AFWZ '95` loses strictly more than `3 / 10` against `ρ ^ 20`, whereas `TZ '24` loses strictly
less than `7 / 100`. -/
theorem afwz95_vs_tz24_gap_witness :
    let ρ : ℝ := 19 / 20
    let lam : ℝ := 1 / 10
    lam ≤ ρ ^ 2 / 3 ∧
    (3 / 10 : ℝ) < ρ ^ 20 - ρ * (ρ - lam) ^ 19 ∧
    ρ ^ 20 - ρ * (ρ - lam * (1 - ρ ^ 2)) ^ 19 < 7 / 100 := by
  norm_num

end LowerBounds

/-! ## Section 4: Non-Symmetric Confinement Fooling (`Prop. 5.1`, `Theorem 1.4`, Repaired `Cor. 1.1`) -/

section NonSymmetricFooling

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]

/-- Boolean distribution of the confinement indicator `1_{S 0} ⊗ ⋯ ⊗ 1_{S n}` on an expander
random walk of `n` steps (`n + 1` vertices). -/
noncomputable def confWalkDist (G : AKSGraph V L) (n : ℕ) (S : Fin (n + 1) → Finset V) :
    Bool → ℝ :=
  fun b => PNP.AKS87ExpanderWalkHittingCore.avg (fun p : V × (Fin n → L) =>
    if decide (∀ i : Fin (n + 1),
        PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i ∈ S i) = b
    then (1 : ℝ) else 0)

/-- Boolean distribution of the confinement indicator `1_{S 0} ⊗ ⋯ ⊗ 1_{S n}` on `n + 1`
independent uniform vertices. -/
noncomputable def confIndDist (n : ℕ) (S : Fin (n + 1) → Finset V) : Bool → ℝ :=
  fun b => PNP.AKS87ExpanderWalkHittingCore.avg (fun vs : Fin (n + 1) → V =>
    if decide (∀ i : Fin (n + 1), vs i ∈ S i) = b then (1 : ℝ) else 0)

/-- `confWalkDist G n S true = walkProb G n S`. -/
theorem confWalkDist_true (G : AKSGraph V L) (n : ℕ) (S : Fin (n + 1) → Finset V) :
    confWalkDist G n S true = PNP.AKS87ExpanderWalkHittingCore.walkProb G n S := by
  unfold confWalkDist PNP.AKS87ExpanderWalkHittingCore.walkProb
  congr 1
  funext p
  split_ifs with hdec
  · have h := of_decide_eq_true hdec
    symm
    exact Finset.prod_eq_one fun i _ => by simp [PNP.AKS87ExpanderWalkHittingCore.ind, h i]
  · have h : ¬ ∀ i : Fin (n + 1),
        PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i ∈ S i :=
      fun hall => hdec (decide_eq_true hall)
    have hex : ∃ i, PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i ∉ S i := by
      by_contra hnone
      exact h fun i => by by_contra hi; exact hnone ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PNP.AKS87ExpanderWalkHittingCore.ind, hi])

/-- `confWalkDist G n S false = 1 - walkProb G n S`. -/
theorem confWalkDist_false [Nonempty V] [Nonempty L] (G : AKSGraph V L) (n : ℕ)
    (S : Fin (n + 1) → Finset V) :
    confWalkDist G n S false = 1 - PNP.AKS87ExpanderWalkHittingCore.walkProb G n S := by
  rw [← confWalkDist_true G n S]
  have hsum : confWalkDist G n S true + confWalkDist G n S false = 1 := by
    unfold confWalkDist
    rw [← PNP.AKS87ExpanderWalkHittingCore.avg_add]
    have h1 : (fun p : V × (Fin n → L) =>
        (if decide (∀ i : Fin (n + 1),
            PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i ∈ S i) = true
          then (1 : ℝ) else 0) +
        (if decide (∀ i : Fin (n + 1),
            PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i ∈ S i) = false
          then (1 : ℝ) else 0)) = fun _ => (1 : ℝ) := by
      funext p
      cases decide (∀ i : Fin (n + 1),
        PNP.AKS87ExpanderWalkHittingCore.walkPath G n p.1 p.2 i ∈ S i) <;> norm_num
    rw [h1, PNP.AKS87ExpanderWalkHittingCore.avg_const]
  linarith

/-- `confIndDist n S true = ∏ i, density (S i)`. -/
theorem confIndDist_true [Nonempty V] (n : ℕ) (S : Fin (n + 1) → Finset V) :
    confIndDist n S true = ∏ i : Fin (n + 1), PNP.AKS87ExpanderWalkHittingCore.density (S i) := by
  unfold confIndDist PNP.AKS87ExpanderWalkHittingCore.avg
  have hfun : (fun vs : Fin (n + 1) → V =>
      if decide (∀ i : Fin (n + 1), vs i ∈ S i) = true then (1 : ℝ) else 0) =
      fun vs : Fin (n + 1) → V =>
        ∏ i : Fin (n + 1), PNP.AKS87ExpanderWalkHittingCore.ind (S i) (vs i) := by
    funext vs
    split_ifs with hdec
    · have h := of_decide_eq_true hdec
      symm
      exact Finset.prod_eq_one fun i _ => by simp [PNP.AKS87ExpanderWalkHittingCore.ind, h i]
    · have h : ¬ ∀ i : Fin (n + 1), vs i ∈ S i := fun hall => hdec (decide_eq_true hall)
      have hex : ∃ i, vs i ∉ S i := by
        by_contra hnone
        exact h fun i => by by_contra hi; exact hnone ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [PNP.AKS87ExpanderWalkHittingCore.ind, hi])
  rw [hfun, ← Fintype.prod_sum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hden : (Fintype.card V : ℝ) ^ (n + 1) = ∏ _i : Fin (n + 1), (Fintype.card V : ℝ) := by
    simp
  rw [hden, ← Finset.prod_div_distrib]
  rfl

/-- `confIndDist n S false = 1 - ∏ i, density (S i)`. -/
theorem confIndDist_false [Nonempty V] (n : ℕ) (S : Fin (n + 1) → Finset V) :
    confIndDist n S false =
      1 - ∏ i : Fin (n + 1), PNP.AKS87ExpanderWalkHittingCore.density (S i) := by
  rw [← confIndDist_true n S]
  have hsum : confIndDist n S true + confIndDist n S false = 1 := by
    unfold confIndDist
    rw [← PNP.AKS87ExpanderWalkHittingCore.avg_add]
    have h1 : (fun vs : Fin (n + 1) → V =>
        (if decide (∀ i : Fin (n + 1), vs i ∈ S i) = true then (1 : ℝ) else 0) +
        (if decide (∀ i : Fin (n + 1), vs i ∈ S i) = false then (1 : ℝ) else 0)) =
        fun _ => (1 : ℝ) := by
      funext vs
      cases decide (∀ i : Fin (n + 1), vs i ∈ S i) <;> norm_num
    rw [h1, PNP.AKS87ExpanderWalkHittingCore.avg_const]
  linarith

/-- Total variation distance of Boolean confinement distributions equals
`|walkProb G n S - ∏ i, density (S i)|`. -/
theorem tvDist_confWalk_confInd [Nonempty V] [Nonempty L] (G : AKSGraph V L) (n : ℕ)
    (S : Fin (n + 1) → Finset V) :
    tvDist (confWalkDist G n S) (confIndDist n S) =
      |PNP.AKS87ExpanderWalkHittingCore.walkProb G n S -
        ∏ i : Fin (n + 1), PNP.AKS87ExpanderWalkHittingCore.density (S i)| := by
  unfold tvDist
  rw [Fintype.sum_bool, confWalkDist_true, confIndDist_true, confWalkDist_false, confIndDist_false]
  have hsub : (1 - PNP.AKS87ExpanderWalkHittingCore.walkProb G n S) -
      (1 - ∏ i : Fin (n + 1), PNP.AKS87ExpanderWalkHittingCore.density (S i)) =
      -(PNP.AKS87ExpanderWalkHittingCore.walkProb G n S -
        ∏ i : Fin (n + 1), PNP.AKS87ExpanderWalkHittingCore.density (S i)) := by ring
  rw [hsub, abs_neg]
  ring

/-- Maximum density `ρ_max = max_i density (S i)` of a nonempty sequence of subsets. -/
noncomputable def maxDensity {n : ℕ} (S : Fin (n + 1) → Finset V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) =>
    PNP.AKS87ExpanderWalkHittingCore.density (S i))

/-- Every subset has density at most `maxDensity S`. -/
theorem density_le_maxDensity {n : ℕ} (S : Fin (n + 1) → Finset V) (i : Fin (n + 1)) :
    PNP.AKS87ExpanderWalkHittingCore.density (S i) ≤ maxDensity S :=
  Finset.le_sup' (fun j => PNP.AKS87ExpanderWalkHittingCore.density (S j)) (Finset.mem_univ i)

/-- `0 ≤ maxDensity S`. -/
theorem maxDensity_nonneg {n : ℕ} (S : Fin (n + 1) → Finset V) : 0 ≤ maxDensity S :=
  (PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S 0)).trans (density_le_maxDensity S 0)

/-- `maxDensity S ≤ 1`. -/
theorem maxDensity_le_one [Nonempty V] {n : ℕ} (S : Fin (n + 1) → Finset V) :
    maxDensity S ≤ 1 :=
  (Finset.sup'_le_iff _ _).mpr fun i _ => PNP.AKS87ExpanderWalkHittingCore.density_le_one (S i)

/-- Hybrid norm induction for `Proposition 5.1`. -/
theorem hybrid_walk_sub_ind_cNorm_le [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) :
    ∀ (n : ℕ) (S : Fin (n + 1) → Finset V) (ρmax : ℝ),
      (∀ i, PNP.AKS87ExpanderWalkHittingCore.density (S i) ≤ ρmax) →
      cNorm (revMatProd (n + 1) (fun i => setProjMat (S i) * walkMatC G) *ᵥ oneVec V -
        revMatProd (n + 1) (fun i => setProjMat (S i) * projZero V) *ᵥ oneVec V) ≤
        lam * ∑ ℓ ∈ Finset.range n, ρmax ^ ℓ
  | 0, S, _, _ => by
      have hspec := walkMatC_isSpectralMatC hG
      simp only [revMatProd, Matrix.mul_one, Finset.range_zero, Finset.sum_empty, mul_zero]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hspec.fix_one, projZero_mulVec_oneVec,
        sub_self, cNorm_zero]
  | n + 1, S, ρmax, hρmax => by
      have hspec := walkMatC_isSpectralMatC hG
      have hρ_nn : 0 ≤ ρmax :=
        (PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S 0)).trans (hρmax 0)
      set Sn := setProjMat (S (Fin.last (n + 1)))
      set A := revMatProd (n + 1) (fun i => setProjMat (S i.castSucc) * walkMatC G)
      set B := revMatProd (n + 1) (fun i => setProjMat (S i.castSucc) * projZero V)
      have hdecomp :
          (Sn * walkMatC G * A) *ᵥ oneVec V - (Sn * projZero V * B) *ᵥ oneVec V =
          (Sn * walkMatC G) *ᵥ (A *ᵥ oneVec V - B *ᵥ oneVec V) +
          (Sn * (walkMatC G - projZero V)) *ᵥ (B *ᵥ oneVec V) := by
        rw [← Matrix.mulVec_mulVec (oneVec V) (Sn * walkMatC G) A,
          ← Matrix.mulVec_mulVec (oneVec V) (Sn * projZero V) B, Matrix.mulVec_sub,
          Matrix.mul_sub, Matrix.sub_mulVec]
        abel
      have hih := hybrid_walk_sub_ind_cNorm_le hG n (fun i => S i.castSucc) ρmax
        (fun i => hρmax i.castSucc)
      have hW1 : opNorm (walkMatC G) ≤ 1 := opNorm_walkMatC_le_one hG.2.2.1
      have hterm1 : cNorm ((Sn * walkMatC G) *ᵥ (A *ᵥ oneVec V - B *ᵥ oneVec V)) ≤
          lam * ∑ ℓ ∈ Finset.range n, ρmax ^ ℓ := by
        calc cNorm ((Sn * walkMatC G) *ᵥ (A *ᵥ oneVec V - B *ᵥ oneVec V))
            ≤ opNorm (Sn * walkMatC G) * cNorm (A *ᵥ oneVec V - B *ᵥ oneVec V) :=
              cNorm_mulVec_le _ _
          _ ≤ (opNorm Sn * opNorm (walkMatC G)) * cNorm (A *ᵥ oneVec V - B *ᵥ oneVec V) :=
              mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (cNorm_nonneg _)
          _ ≤ (1 * 1) * (lam * ∑ ℓ ∈ Finset.range n, ρmax ^ ℓ) := by
              have h1 : opNorm Sn * opNorm (walkMatC G) ≤ 1 * 1 :=
                mul_le_mul (opNorm_setProjMat_le_one _) hW1 (opNorm_nonneg _) zero_le_one
              exact mul_le_mul h1 hih (cNorm_nonneg _) (by norm_num)
          _ = lam * ∑ ℓ ∈ Finset.range n, ρmax ^ ℓ := by ring
      have hB_norm : cNorm (B *ᵥ oneVec V) ≤ ρmax ^ n := by
        rw [revMatProd_setProj_projZero_mulVec n (fun i => S i.castSucc), cNorm_smul]
        have hprod_nn : 0 ≤ ∏ i : Fin n,
            PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc.castSucc) :=
          Finset.prod_nonneg fun i _ => PNP.AKS87ExpanderWalkHittingCore.density_nonneg _
        rw [Complex.norm_real, Real.norm_of_nonneg hprod_nn]
        have hprod_le : ∏ i : Fin n,
            PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc.castSucc) ≤ ρmax ^ n := by
          calc ∏ i : Fin n, PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc.castSucc)
              ≤ ∏ _i : Fin n, ρmax :=
                prod_le_prod_nonneg Finset.univ
                  (fun _ _ => PNP.AKS87ExpanderWalkHittingCore.density_nonneg _)
                  (fun i _ => hρmax _)
            _ = ρmax ^ n := by simp
        have hlast_le1 : cNorm (setProjMat (S (Fin.last n).castSucc) *ᵥ oneVec V) ≤ 1 := by
          unfold cNorm
          rw [cNormSq_setProjMat_oneVec]
          exact Real.sqrt_le_one.mpr (PNP.AKS87ExpanderWalkHittingCore.density_le_one _)
        calc (∏ i : Fin n, PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc.castSucc)) *
              cNorm (setProjMat (S (Fin.last n).castSucc) *ᵥ oneVec V)
            ≤ ρmax ^ n * 1 := mul_le_mul hprod_le hlast_le1 (cNorm_nonneg _) (pow_nonneg hρ_nn n)
          _ = ρmax ^ n := mul_one _
      have hterm2 : cNorm ((Sn * (walkMatC G - projZero V)) *ᵥ (B *ᵥ oneVec V)) ≤
          lam * ρmax ^ n := by
        calc cNorm ((Sn * (walkMatC G - projZero V)) *ᵥ (B *ᵥ oneVec V))
            ≤ opNorm (Sn * (walkMatC G - projZero V)) * cNorm (B *ᵥ oneVec V) :=
              cNorm_mulVec_le _ _
          _ ≤ (opNorm Sn * opNorm (walkMatC G - projZero V)) * cNorm (B *ᵥ oneVec V) :=
              mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (cNorm_nonneg _)
          _ ≤ (1 * lam) * ρmax ^ n := by
              have h1 : opNorm Sn * opNorm (walkMatC G - projZero V) ≤ 1 * lam :=
                mul_le_mul (opNorm_setProjMat_le_one _) hspec.opNorm_sub_projZero_le
                  (opNorm_nonneg _) zero_le_one
              exact mul_le_mul h1 hB_norm (cNorm_nonneg _) (by linarith [hG.2.1])
          _ = lam * ρmax ^ n := by ring
      change cNorm ((Sn * walkMatC G * A) *ᵥ oneVec V - (Sn * projZero V * B) *ᵥ oneVec V) ≤
        lam * ∑ ℓ ∈ Finset.range (n + 1), ρmax ^ ℓ
      rw [hdecomp, Finset.sum_range_succ, mul_add]
      exact (cNorm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- **Proposition 5.1 (`TZ '24`, p. 22 — Hybrid Density-Dependent Confinement Bound):**
for every undirected `lam`-spectral expander `G` and every sequence `S 0, …, S n`,
1. Sharp finite-sum bound (valid at `ρ_max = 1` without `0 / 0`):
   `tvDist (confWalkDist G n S) (confIndDist n S) ≤ lam * ∑ ℓ ∈ range n, maxDensity S ^ ℓ`;
2. Published `Proposition 5.1` closed form when `maxDensity S < 1`:
   `tvDist ≤ (1 + (1 - maxDensity S ^ n) / (1 - maxDensity S)) * lam`;
3. Universal `t * lam` bound: `tvDist ≤ (n + 1) * lam`. -/
theorem tz24_prop_5_1 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (n : ℕ) (S : Fin (n + 1) → Finset V) :
    tvDist (confWalkDist G n S) (confIndDist n S) ≤
      lam * ∑ ℓ ∈ Finset.range n, maxDensity S ^ ℓ ∧
    (maxDensity S < 1 →
      tvDist (confWalkDist G n S) (confIndDist n S) ≤
        (1 + (1 - maxDensity S ^ n) / (1 - maxDensity S)) * lam) ∧
    tvDist (confWalkDist G n S) (confIndDist n S) ≤ ((n + 1 : ℕ) : ℝ) * lam := by
  have h1 : tvDist (confWalkDist G n S) (confIndDist n S) ≤
      lam * ∑ ℓ ∈ Finset.range n, maxDensity S ^ ℓ := by
    rw [tvDist_confWalk_confInd]
    have hB : cInner (oneVec V)
        (revMatProd (n + 1) (fun i => setProjMat (S i) * projZero V) *ᵥ oneVec V) =
        ((∏ i : Fin (n + 1), PNP.AKS87ExpanderWalkHittingCore.density (S i) : ℝ) : ℂ) := by
      rw [revMatProd_setProj_projZero_mulVec, cInner_smul_right, cInner_oneVec_setProjMat,
        Fin.prod_univ_castSucc]
      push_cast
      ring
    have hdiff_eq :
        ((PNP.AKS87ExpanderWalkHittingCore.walkProb G n S -
          ∏ i : Fin (n + 1), PNP.AKS87ExpanderWalkHittingCore.density (S i) : ℝ) : ℂ) =
        cInner (oneVec V)
          (revMatProd (n + 1) (fun i => setProjMat (S i) * walkMatC G) *ᵥ oneVec V -
            revMatProd (n + 1) (fun i => setProjMat (S i) * projZero V) *ᵥ oneVec V) := by
      rw [cInner_sub_right, hB, ← walkProb_eq_cInner_revProd_proj_walk hG n S]
      push_cast
      rfl
    have hnorm : |PNP.AKS87ExpanderWalkHittingCore.walkProb G n S -
        ∏ i : Fin (n + 1), PNP.AKS87ExpanderWalkHittingCore.density (S i)| =
        ‖cInner (oneVec V)
          (revMatProd (n + 1) (fun i => setProjMat (S i) * walkMatC G) *ᵥ oneVec V -
            revMatProd (n + 1) (fun i => setProjMat (S i) * projZero V) *ᵥ oneVec V)‖ := by
      rw [← hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    calc ‖cInner (oneVec V) _‖
        ≤ cNorm (oneVec V) * cNorm _ := norm_cInner_le _ _
      _ = cNorm _ := by rw [cNorm_oneVec, one_mul]
      _ ≤ lam * ∑ ℓ ∈ Finset.range n, maxDensity S ^ ℓ :=
          hybrid_walk_sub_ind_cNorm_le hG n S (maxDensity S) (density_le_maxDensity S)
  refine ⟨h1, ?_, ?_⟩
  · intro hlt1
    have h1m : 0 < 1 - maxDensity S := sub_pos.mpr hlt1
    have htel := finite_geom_telescope (maxDensity S) n
    have hsum_eq : ∑ ℓ ∈ Finset.range n, maxDensity S ^ ℓ =
        (1 - maxDensity S ^ n) / (1 - maxDensity S) := by
      rw [eq_div_iff h1m.ne', mul_comm]
      exact htel
    rw [hsum_eq] at h1
    nlinarith [hG.2.1]
  · have hsum_le : ∑ ℓ ∈ Finset.range n, maxDensity S ^ ℓ ≤ ((n + 1 : ℕ) : ℝ) := by
      calc ∑ ℓ ∈ Finset.range n, maxDensity S ^ ℓ
          ≤ ∑ _ℓ ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_le_sum fun ℓ _ => pow_le_one₀ (maxDensity_nonneg S) (maxDensity_le_one S)
        _ = (n : ℝ) := by simp
        _ ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc tvDist (confWalkDist G n S) (confIndDist n S)
        ≤ lam * ∑ ℓ ∈ Finset.range n, maxDensity S ^ ℓ := h1
      _ ≤ lam * ((n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsum_le hG.2.1
      _ = ((n + 1 : ℕ) : ℝ) * lam := mul_comm _ _

/-- **Flagship Theorem 1.4 (`TZ '24`, p. 5 & pp. 22–24 — Bias-Independent Non-Symmetric Confinement
Fooling):** for any undirected `lam`-spectral expander `G` with `lam ≤ 1 / 3` and any subsets
`S 0, …, S n` such that the largest-density set also has maximal variance
(`∀ i, setVar (S i) ≤ √(ρ_max (1 - ρ_max))`),
1. `tvDist (confWalkDist G n S) (confIndDist n S) ≤ 3 * maxDensity S * lam` unconditionally;
2. `tvDist (confWalkDist G n S) (confIndDist n S) < 3 * maxDensity S * lam` strictly whenever
   `0 < maxDensity S` and `0 < lam`.
Proved via finite geometric telescoping without `0 / 0` division at `ρ_max = 1`. -/
theorem tz24_theorem_1_4 [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (hlam : lam ≤ 1 / 3)
    (n : ℕ) (S : Fin (n + 1) → Finset V)
    (hmaxvar : ∀ i : Fin (n + 1),
      setVar (S i) ≤ Real.sqrt (maxDensity S * (1 - maxDensity S))) :
    tvDist (confWalkDist G n S) (confIndDist n S) ≤ 3 * maxDensity S * lam ∧
    (0 < maxDensity S → 0 < lam →
      tvDist (confWalkDist G n S) (confIndDist n S) < 3 * maxDensity S * lam) := by
  set ρmax := maxDensity S
  have hρ_nn : 0 ≤ ρmax := maxDensity_nonneg S
  have hρ_le1 : ρmax ≤ 1 := maxDensity_le_one S
  have hlam_nn : 0 ≤ lam := hG.2.1
  have hlam1 : lam ≤ 1 := by linarith
  cases n with
  | zero =>
      have h0 : tvDist (confWalkDist G 0 S) (confIndDist 0 S) = 0 := by
        rw [tvDist_confWalk_confInd, Fin.prod_univ_one]
        have h := walkProb_eq_cInner_fwdWalkMat G 0 S
        simp only [fwdWalkMat, cInner_oneVec_setProjMat] at h
        rw [Complex.ofReal_injective h, sub_self, abs_zero]
      rw [h0]
      exact ⟨by positivity, fun hρp hlp => by positivity⟩
  | succ m =>
      by_cases hlam0 : lam = 0
      · subst hlam0
        have h0 : tvDist (confWalkDist G (m + 1) S) (confIndDist (m + 1) S) = 0 := by
          rw [tvDist_confWalk_confInd, walkProb_eq_prod_density_of_lam_zero hG, sub_self, abs_zero]
        rw [h0]
        exact ⟨by simp, fun _ hlp => (lt_irrefl 0 hlp).elim⟩
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
        by_cases hρ0 : ρmax = 0
        · have hall0 : ∀ i, PNP.AKS87ExpanderWalkHittingCore.density (S i) = 0 := fun i =>
            le_antisymm ((density_le_maxDensity S i).trans (le_of_eq hρ0))
              (PNP.AKS87ExpanderWalkHittingCore.density_nonneg (S i))
          have hwp0 : PNP.AKS87ExpanderWalkHittingCore.walkProb G (m + 1) S = 0 := by
            have hub := tz24_prop_4_1 hG.isSpectral hlam1 (m + 1) S
            rw [hall0 0, zero_mul, Real.sqrt_zero, zero_mul] at hub
            exact le_antisymm hub (PNP.AKS87ExpanderWalkHittingCore.walkProb_nonneg G (m + 1) S)
          have h0 : tvDist (confWalkDist G (m + 1) S) (confIndDist (m + 1) S) = 0 := by
            rw [tvDist_confWalk_confInd, hwp0, Fin.prod_univ_succ, hall0 0, zero_mul, sub_self,
              abs_zero]
          rw [h0]
          exact ⟨by simp [hρ0], fun hρp _ => (lt_irrefl 0 (hρ0 ▸ hρp)).elim⟩
        · have hρ_pos : 0 < ρmax := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
          suffices hstrict :
              tvDist (confWalkDist G (m + 1) S) (confIndDist (m + 1) S) < 3 * ρmax * lam by
            exact ⟨hstrict.le, fun _ _ => hstrict⟩
          rw [tvDist_confWalk_confInd]
          by_cases hcase : ρmax ≤ 2 * lam
          · -- Case 1: `ρmax ≤ 2 * lam`, bounded by `Proposition 4.1`.
            have hub_rw : PNP.AKS87ExpanderWalkHittingCore.walkProb G (m + 1) S ≤
                ρmax * (lam + ρmax * (1 - lam)) ^ (m + 1) := by
              have hp := tz24_prop_4_1 hG.isSpectral hlam1 (m + 1) S
              have houter : Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
                  PNP.AKS87ExpanderWalkHittingCore.density (S (Fin.last (m + 1)))) ≤ ρmax := by
                calc Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S 0) *
                      PNP.AKS87ExpanderWalkHittingCore.density (S (Fin.last (m + 1))))
                    ≤ Real.sqrt (ρmax * ρmax) :=
                      Real.sqrt_le_sqrt (mul_le_mul (density_le_maxDensity S 0)
                        (density_le_maxDensity S _)
                        (PNP.AKS87ExpanderWalkHittingCore.density_nonneg _) hρ_nn)
                  _ = ρmax := Real.sqrt_mul_self hρ_nn
              have hprod : ∏ i : Fin (m + 1),
                    ((1 - lam) * Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) *
                      PNP.AKS87ExpanderWalkHittingCore.density (S i.succ)) + lam) ≤
                  (lam + ρmax * (1 - lam)) ^ (m + 1) := by
                calc ∏ i : Fin (m + 1), _
                    ≤ ∏ _i : Fin (m + 1), (lam + ρmax * (1 - lam)) := by
                      refine prod_le_prod_nonneg Finset.univ (fun i _ =>
                        add_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hlam_nn)
                        fun i _ => ?_
                      have hsq : Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) *
                          PNP.AKS87ExpanderWalkHittingCore.density (S i.succ)) ≤ ρmax := by
                        calc _ ≤ Real.sqrt (ρmax * ρmax) :=
                              Real.sqrt_le_sqrt (mul_le_mul (density_le_maxDensity S _)
                                (density_le_maxDensity S _)
                                (PNP.AKS87ExpanderWalkHittingCore.density_nonneg _) hρ_nn)
                          _ = ρmax := Real.sqrt_mul_self hρ_nn
                      nlinarith
                  _ = (lam + ρmax * (1 - lam)) ^ (m + 1) := by simp
              have hprod_nn : 0 ≤ ∏ i : Fin (m + 1),
                  ((1 - lam) * Real.sqrt (PNP.AKS87ExpanderWalkHittingCore.density (S i.castSucc) *
                    PNP.AKS87ExpanderWalkHittingCore.density (S i.succ)) + lam) :=
                Finset.prod_nonneg fun i _ =>
                  add_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hlam_nn
              exact hp.trans (mul_le_mul houter hprod hprod_nn hρ_nn)
            have hub_ind : ∏ i : Fin (m + 2), PNP.AKS87ExpanderWalkHittingCore.density (S i) ≤
                ρmax * (lam + ρmax * (1 - lam)) ^ (m + 1) := by
              have h1 : ∏ i : Fin (m + 2), PNP.AKS87ExpanderWalkHittingCore.density (S i) ≤
                  ρmax ^ (m + 2) := by
                calc ∏ i : Fin (m + 2), PNP.AKS87ExpanderWalkHittingCore.density (S i)
                    ≤ ∏ _i : Fin (m + 2), ρmax :=
                      prod_le_prod_nonneg Finset.univ
                        (fun _ _ => PNP.AKS87ExpanderWalkHittingCore.density_nonneg _)
                        (fun i _ => density_le_maxDensity S i)
                  _ = ρmax ^ (m + 2) := by simp
              have h2 : ρmax ≤ lam + ρmax * (1 - lam) := by nlinarith
              calc ∏ i : Fin (m + 2), PNP.AKS87ExpanderWalkHittingCore.density (S i)
                  ≤ ρmax * ρmax ^ (m + 1) := by rw [← pow_succ']; exact h1
                _ ≤ ρmax * (lam + ρmax * (1 - lam)) ^ (m + 1) :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_nn h2 (m + 1)) hρ_nn
            have hdiff_le : |PNP.AKS87ExpanderWalkHittingCore.walkProb G (m + 1) S -
                ∏ i : Fin (m + 2), PNP.AKS87ExpanderWalkHittingCore.density (S i)| ≤
                ρmax * (lam + ρmax * (1 - lam)) ^ (m + 1) := by
              have hwp_nn := PNP.AKS87ExpanderWalkHittingCore.walkProb_nonneg G (m + 1) S
              have hind_nn : 0 ≤ ∏ i : Fin (m + 2),
                  PNP.AKS87ExpanderWalkHittingCore.density (S i) :=
                Finset.prod_nonneg fun _ _ => PNP.AKS87ExpanderWalkHittingCore.density_nonneg _
              rw [abs_le]
              constructor <;> linarith
            have hbase_lt : lam + ρmax * (1 - lam) < 3 * lam := by
              have : lam + ρmax * (1 - lam) ≤ lam + 2 * lam * (1 - lam) := by nlinarith
              nlinarith [sq_pos_of_pos hlam_pos]
            have hbase_nn : 0 ≤ lam + ρmax * (1 - lam) := by nlinarith
            have hpow_lt : (lam + ρmax * (1 - lam)) ^ (m + 1) < 3 * lam := by
              calc (lam + ρmax * (1 - lam)) ^ (m + 1)
                  = (lam + ρmax * (1 - lam)) * (lam + ρmax * (1 - lam)) ^ m := pow_succ' _ _
                _ ≤ (lam + ρmax * (1 - lam)) * 1 :=
                    mul_le_mul_of_nonneg_left (pow_le_one₀ hbase_nn (by linarith)) hbase_nn
                _ = lam + ρmax * (1 - lam) := mul_one _
                _ < 3 * lam := hbase_lt
            calc |PNP.AKS87ExpanderWalkHittingCore.walkProb G (m + 1) S -
                    ∏ i : Fin (m + 2), PNP.AKS87ExpanderWalkHittingCore.density (S i)|
                ≤ ρmax * (lam + ρmax * (1 - lam)) ^ (m + 1) := hdiff_le
              _ < ρmax * (3 * lam) := mul_lt_mul_of_pos_left hpow_lt hρ_pos
              _ = 3 * ρmax * lam := by ring
          · -- Case 2: `2 * lam < ρmax`, bounded by Lemmas 3.4, 3.5, 3.3 + finite telescoping.
            have h2lam : 2 * lam ≤ ρmax := le_of_not_ge hcase
            set σmax := Real.sqrt (ρmax * (1 - ρmax))
            have hσmax_nn : 0 ≤ σmax := Real.sqrt_nonneg _
            have hσmax_sq : σmax ^ 2 = ρmax * (1 - ρmax) :=
              Real.sq_sqrt (mul_nonneg hρ_nn (by linarith))
            set A : Matrix (Fin 2) (Fin 2) ℝ := !![ρmax, σmax; lam * σmax, lam]
            have hA_nn : NonnegMat A := fun i j => by
              fin_cases i <;> fin_cases j <;> simp [A] <;> positivity
            have hda : A 1 1 < A 0 0 := by simp [A]; linarith
            set M : Fin (m + 2) → Matrix V V ℂ := fun i => walkMatC G * setProjMat (S i)
            have hM_le : ∀ i : Fin (m + 2), EntryLe (flowMat (M i)) A := fun i r c => by
              have h1 := (flowMat_walk_mul_setProj_le hG (S i)).2 r c
              have hd := density_le_maxDensity S i
              have hv := hmaxvar i
              fin_cases r <;> fin_cases c
              · exact h1.trans (by simpa [A] using hd)
              · exact h1.trans (by simpa [A] using hv)
              · exact h1.trans (by simpa [A] using mul_le_mul_of_nonneg_left hv hlam_nn)
              · exact h1
            have hlem34 := tz24_lemma_3_4 (m + 2) M
            rw [← walkProb_eq_cInner_revProd_walk_proj hG (m + 1) S,
              ← prod_density_eq_cInner_projZero hG (m + 2) S] at hlem34
            have hnorm_eq : ‖(PNP.AKS87ExpanderWalkHittingCore.walkProb G (m + 1) S : ℂ) -
                ((∏ i : Fin (m + 2), PNP.AKS87ExpanderWalkHittingCore.density (S i) : ℝ) : ℂ)‖ =
                |PNP.AKS87ExpanderWalkHittingCore.walkProb G (m + 1) S -
                  ∏ i : Fin (m + 2), PNP.AKS87ExpanderWalkHittingCore.density (S i)| := by
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            rw [hnorm_eq] at hlem34
            have hlem35 := tz24_lemma_3_5 (m + 2) (fun i => flowMat (M i)) A
              (fun i => flowMat_nonneg (M i)) hM_le
            have hlem33 := tz24_lemma_3_3 hA_nn hda (m + 1)
            have hdiff_pos : 0 < ρmax - lam := by linarith
            have hrat1 : ρmax / (ρmax - lam) ≤ 2 := by
              rw [div_le_iff₀ hdiff_pos]; linarith
            have hrat2 : lam / (ρmax - lam) ≤ 1 := by
              rw [div_le_iff₀ hdiff_pos]; linarith
            have hbase_le1 : ρmax + σmax * (lam * σmax) / (ρmax - lam) ≤ 1 := by
              have hEq : σmax * (lam * σmax) / (ρmax - lam) =
                  (lam / (ρmax - lam)) * (ρmax * (1 - ρmax)) := by
                rw [← hσmax_sq]; ring
              rw [hEq]
              have h1 : (lam / (ρmax - lam)) * (ρmax * (1 - ρmax)) ≤ 1 * (ρmax * (1 - ρmax)) :=
                mul_le_mul_of_nonneg_right hrat2 (mul_nonneg hρ_nn (by linarith))
              nlinarith [sq_nonneg (1 - ρmax)]
            have hbase_nn : 0 ≤ ρmax + σmax * (lam * σmax) / (ρmax - lam) := by positivity
            have hsum_le : ∑ k ∈ Finset.range (m + 1),
                  ρmax ^ k * (ρmax + σmax * (lam * σmax) / (ρmax - lam)) ^ (m - k) ≤
                ∑ k ∈ Finset.range (m + 1), ρmax ^ k := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hpow : (ρmax + σmax * (lam * σmax) / (ρmax - lam)) ^ (m - k) ≤ 1 :=
                pow_le_one₀ hbase_nn hbase_le1
              nlinarith [pow_nonneg hρ_nn k]
            have hpref_le : ρmax * σmax * (lam * σmax) / (ρmax - lam) ≤
                2 * ρmax * lam * (1 - ρmax) := by
              have hEq : ρmax * σmax * (lam * σmax) / (ρmax - lam) =
                  (ρmax / (ρmax - lam)) * (ρmax * lam * (1 - ρmax)) := by
                have : ρmax * σmax * (lam * σmax) = ρmax * (ρmax * lam * (1 - ρmax)) := by
                  have h1 : σmax * σmax = ρmax * (1 - ρmax) := by rw [← sq, hσmax_sq]
                  calc ρmax * σmax * (lam * σmax) = ρmax * lam * (σmax * σmax) := by ring
                    _ = ρmax * lam * (ρmax * (1 - ρmax)) := by rw [h1]
                    _ = ρmax * (ρmax * lam * (1 - ρmax)) := by ring
                rw [this, mul_div_right_comm]
              rw [hEq]
              have h1 := mul_le_mul_of_nonneg_right hrat1
                (mul_nonneg (mul_nonneg hρ_nn hlam_nn) (by linarith : 0 ≤ 1 - ρmax))
              linarith
            have hle2 : (A ^ (m + 2)) 0 0 - (A 0 0) ^ (m + 2) ≤ 2 * ρmax * lam := by
              simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.add_sub_cancel] at hlem33
              have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
                  ρmax ^ k * (ρmax + σmax * (lam * σmax) / (ρmax - lam)) ^ (m - k) :=
                Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hρ_nn k) (pow_nonneg hbase_nn _)
              have htel := finite_geom_telescope_le_one hρ_nn (m + 1)
              calc (A ^ (m + 2)) 0 0 - (A 0 0) ^ (m + 2)
                  ≤ (ρmax * σmax * (lam * σmax) / (ρmax - lam)) *
                      ∑ k ∈ Finset.range (m + 1),
                        ρmax ^ k * (ρmax + σmax * (lam * σmax) / (ρmax - lam)) ^ (m - k) := hlem33
                _ ≤ (2 * ρmax * lam * (1 - ρmax)) * ∑ k ∈ Finset.range (m + 1), ρmax ^ k :=
                    mul_le_mul hpref_le hsum_le hsum_nn (by nlinarith [mul_nonneg hρ_nn hlam_nn])
                _ = 2 * ρmax * lam * ((1 - ρmax) * ∑ k ∈ Finset.range (m + 1), ρmax ^ k) := by ring
                _ ≤ 2 * ρmax * lam * 1 :=
                    mul_le_mul_of_nonneg_left htel (by positivity)
                _ = 2 * ρmax * lam := mul_one _
            have hle_all : |PNP.AKS87ExpanderWalkHittingCore.walkProb G (m + 1) S -
                ∏ i : Fin (m + 2), PNP.AKS87ExpanderWalkHittingCore.density (S i)| ≤
                2 * ρmax * lam :=
              (hlem34.trans hlem35).trans hle2
            have hpos_prod : 0 < ρmax * lam := mul_pos hρ_pos hlam_pos
            linarith

/-- **Repaired Corollary 1.1 (`TZ '24`, p. 5):** for any undirected `lam`-spectral expander `G`
with `lam ≤ 1 / 3`, any subset `S : Finset V` of density `ρ`, and any alternating sequence
`T : Fin (n + 1) → Finset V` with `∀ i, T i = S ∨ T i = Sᶜ`,
`tvDist (confWalkDist G n T) (confIndDist n T) ≤ 3 * max ρ (1 - ρ) * lam` (and strictly `<`
whenever `0 < lam`). This repairs the printed `3 ρ λ` bound, which fails by `> 12×` on the lazy
complete graph `K_{100}` (`tz24_cor1_1_printed_counterexample`). -/
theorem tz24_corollary_1_1_repaired [Nonempty V] [Nonempty L] {G : AKSGraph V L} {lam : ℝ}
    (hG : IsUndirectedExpander G lam) (hlam : lam ≤ 1 / 3)
    (n : ℕ) (S : Finset V) (T : Fin (n + 1) → Finset V)
    (hT : ∀ i, T i = S ∨ T i = Sᶜ) :
    tvDist (confWalkDist G n T) (confIndDist n T) ≤
      3 * max (PNP.AKS87ExpanderWalkHittingCore.density S)
        (1 - PNP.AKS87ExpanderWalkHittingCore.density S) * lam ∧
    (0 < lam →
      tvDist (confWalkDist G n T) (confIndDist n T) <
        3 * max (PNP.AKS87ExpanderWalkHittingCore.density S)
          (1 - PNP.AKS87ExpanderWalkHittingCore.density S) * lam) := by
  have hmax_le : maxDensity T ≤ max (PNP.AKS87ExpanderWalkHittingCore.density S)
      (1 - PNP.AKS87ExpanderWalkHittingCore.density S) := by
    refine (Finset.sup'_le_iff _ _).mpr fun i _ => ?_
    rcases hT i with hi | hi
    · rw [hi]; exact le_max_left _ _
    · rw [hi, density_compl]; exact le_max_right _ _
  have hmax_var : ∀ i : Fin (n + 1),
      setVar (T i) ≤ Real.sqrt (maxDensity T * (1 - maxDensity T)) := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin (n + 1) => PNP.AKS87ExpanderWalkHittingCore.density (T i))
    have heq_var : ∀ i : Fin (n + 1), setVar (T i) = setVar S := fun i => by
      rcases hT i with hi | hi
      · rw [hi]
      · rw [hi, setVar_compl]
    intro i
    have h1 : setVar (T i) = setVar (T i₀) := by rw [heq_var i, heq_var i₀]
    rw [h1]
    unfold setVar maxDensity
    rw [← hi₀]
  have ⟨hle, hlt⟩ := tz24_theorem_1_4 hG hlam n T hmax_var
  have hmax_pos : 0 < max (PNP.AKS87ExpanderWalkHittingCore.density S)
      (1 - PNP.AKS87ExpanderWalkHittingCore.density S) := by
    have h1 : (1 / 2 : ℝ) ≤ max (PNP.AKS87ExpanderWalkHittingCore.density S)
        (1 - PNP.AKS87ExpanderWalkHittingCore.density S) := by
      rcases le_or_gt (1 / 2 : ℝ) (PNP.AKS87ExpanderWalkHittingCore.density S) with h | h
      · exact h.trans (le_max_left _ _)
      · exact (by linarith : (1 / 2 : ℝ) ≤ 1 - PNP.AKS87ExpanderWalkHittingCore.density S).trans
          (le_max_right _ _)
    linarith
  refine ⟨hle.trans (by nlinarith [hG.2.1]), fun hlam_pos => ?_⟩
  by_cases h0 : maxDensity T = 0
  · have hle0 : tvDist (confWalkDist G n T) (confIndDist n T) ≤ 0 := by simpa [h0] using hle
    have hpos : 0 < 3 * max (PNP.AKS87ExpanderWalkHittingCore.density S)
        (1 - PNP.AKS87ExpanderWalkHittingCore.density S) * lam := by positivity
    linarith
  · have hposT : 0 < maxDensity T := lt_of_le_of_ne (maxDensity_nonneg T) (Ne.symm h0)
    exact (hlt hposT hlam_pos).trans_le (by nlinarith [hlam_pos])

/-- Exact constrained-walk recursion on `HPV24.lazyCompleteGraph V a b` for a constant set `A`. -/
theorem constrProb_lazyCompleteGraph_const [Nonempty V] {a b : ℕ} (hab : a ≤ b) (hb : 0 < b)
    (A : Finset V) :
    ∀ n : ℕ,
      PNP.AKS87ExpanderWalkHittingCore.constrProb
        (ofINWGraph (PNP.HPV24SpectralINWLowerBoundCore.lazyCompleteGraph V a b)) n (fun _ => A) =
      fun u => (PNP.AKS87ExpanderWalkHittingCore.density A +
        ((a : ℝ) / (b : ℝ)) * (1 - PNP.AKS87ExpanderWalkHittingCore.density A)) ^ n *
        PNP.AKS87ExpanderWalkHittingCore.ind A u
  | 0 => by
      funext u
      simp [PNP.AKS87ExpanderWalkHittingCore.constrProb]
  | n + 1 => by
      funext u
      have hG_eq : toINWGraph (ofINWGraph (PNP.HPV24SpectralINWLowerBoundCore.lazyCompleteGraph V a b)) =
          PNP.HPV24SpectralINWLowerBoundCore.lazyCompleteGraph V a b := rfl
      have htail : Fin.tail (fun _ : Fin (n + 2) => A) = fun _ : Fin (n + 1) => A := rfl
      simp only [PNP.AKS87ExpanderWalkHittingCore.constrProb, PNP.AKS87ExpanderWalkHittingCore.proj,
        htail, constrProb_lazyCompleteGraph_const hab hb A n]
      rw [aks_walk_eq_inw_walk, hG_eq]
      unfold PNP.HPV24SpectralINWLowerBoundCore.lazyCompleteGraph
      rw [PNP.HPV24SpectralINWLowerBoundCore.walk_convexCombGraph Nat.one_pos
        (Fintype.card_pos (α := V)) hab hb,
        PNP.HPV24SpectralINWLowerBoundCore.walk_idGraph,
        PNP.HPV24SpectralINWLowerBoundCore.walk_completeGraph]
      rw [← aks_avg_eq_inw_avg, PNP.AKS87ExpanderWalkHittingCore.avg_const_mul]
      change PNP.AKS87ExpanderWalkHittingCore.ind A u *
          (((a : ℝ) / (b : ℝ)) *
            ((PNP.AKS87ExpanderWalkHittingCore.density A +
              ((a : ℝ) / (b : ℝ)) * (1 - PNP.AKS87ExpanderWalkHittingCore.density A)) ^ n *
              PNP.AKS87ExpanderWalkHittingCore.ind A u) +
            (1 - (a : ℝ) / (b : ℝ)) *
              ((PNP.AKS87ExpanderWalkHittingCore.density A +
                ((a : ℝ) / (b : ℝ)) * (1 - PNP.AKS87ExpanderWalkHittingCore.density A)) ^ n *
                PNP.AKS87ExpanderWalkHittingCore.density A)) = _
      have hind2 : PNP.AKS87ExpanderWalkHittingCore.ind A u *
          PNP.AKS87ExpanderWalkHittingCore.ind A u =
          PNP.AKS87ExpanderWalkHittingCore.ind A u := by
        rw [← sq, PNP.AKS87ExpanderWalkHittingCore.ind_sq]
      rw [pow_succ]
      have hlin : PNP.AKS87ExpanderWalkHittingCore.ind A u *
          (((a : ℝ) / (b : ℝ)) *
            ((PNP.AKS87ExpanderWalkHittingCore.density A +
              ((a : ℝ) / (b : ℝ)) * (1 - PNP.AKS87ExpanderWalkHittingCore.density A)) ^ n *
              PNP.AKS87ExpanderWalkHittingCore.ind A u)) =
          ((a : ℝ) / (b : ℝ)) *
            (PNP.AKS87ExpanderWalkHittingCore.density A +
              ((a : ℝ) / (b : ℝ)) * (1 - PNP.AKS87ExpanderWalkHittingCore.density A)) ^ n *
            PNP.AKS87ExpanderWalkHittingCore.ind A u := by
        calc _ = ((a : ℝ) / (b : ℝ)) *
              (PNP.AKS87ExpanderWalkHittingCore.density A +
                ((a : ℝ) / (b : ℝ)) * (1 - PNP.AKS87ExpanderWalkHittingCore.density A)) ^ n *
              (PNP.AKS87ExpanderWalkHittingCore.ind A u *
                PNP.AKS87ExpanderWalkHittingCore.ind A u) := by ring
          _ = _ := by rw [hind2]
      rw [mul_add, hlin]
      ring

/-- Exact constant-set confinement probability on `lazyCompleteGraph V a b`:
`walkProb = q * (q + (a / b) * (1 - q)) ^ n`. -/
theorem walkProb_lazyCompleteGraph_const [Nonempty V] {a b : ℕ} (hab : a ≤ b) (hb : 0 < b)
    (n : ℕ) (A : Finset V) :
    PNP.AKS87ExpanderWalkHittingCore.walkProb
      (ofINWGraph (PNP.HPV24SpectralINWLowerBoundCore.lazyCompleteGraph V a b)) n (fun _ => A) =
      PNP.AKS87ExpanderWalkHittingCore.density A *
        (PNP.AKS87ExpanderWalkHittingCore.density A +
          ((a : ℝ) / (b : ℝ)) * (1 - PNP.AKS87ExpanderWalkHittingCore.density A)) ^ n := by
  rw [PNP.AKS87ExpanderWalkHittingCore.constrProb_eq_walk_avg,
    constrProb_lazyCompleteGraph_const hab hb A n,
    PNP.AKS87ExpanderWalkHittingCore.avg_const_mul]
  change _ * PNP.AKS87ExpanderWalkHittingCore.density A = _
  ring

/-- **Explicit Counterexample Refuting Printed `Corollary 1.1` (`3 ρ λ` fails by `> 12×`):**
On the lazy complete graph `G = lazyCompleteGraph (Fin 100) 1 10` (`λ = 1 / 10 ≤ 1 / 3`), with
`S = {0}` (`ρ = 1 / 100`) and `T : Fin 100 → Finset (Fin 100) := fun _ => Sᶜ` (every `T i ∈ {S, Sᶜ}`),
we have:
1. `IsUndirectedExpander G (1 / 10)` with `(1 / 10 : ℝ) ≤ 1 / 3`;
2. `density S = 1 / 100`;
3. `12 * (3 * density S * (1 / 10)) < tvDist (confWalkDist G 99 T) (confIndDist 99 T)` (exact
   `tvDist = (99 / 100) * (991 / 1000) ^ 99 - (99 / 100) ^ 100 > 36 / 1000 = 12 * (3 ρ λ)`);
4. `tvDist (confWalkDist G 99 T) (confIndDist 99 T) < 3 * max (density S) (1 - density S) * (1 / 10)`
   (confirming the repaired bound `tz24_corollary_1_1_repaired`). -/
theorem tz24_cor1_1_printed_counterexample :
    let G := ofINWGraph (PNP.HPV24SpectralINWLowerBoundCore.lazyCompleteGraph (Fin 100) 1 10)
    let S : Finset (Fin 100) := {0}
    let T : Fin 100 → Finset (Fin 100) := fun _ => Sᶜ
    IsUndirectedExpander G (1 / 10) ∧
    (1 / 10 : ℝ) ≤ 1 / 3 ∧
    (∀ i, T i = S ∨ T i = Sᶜ) ∧
    PNP.AKS87ExpanderWalkHittingCore.density S = 1 / 100 ∧
    12 * (3 * PNP.AKS87ExpanderWalkHittingCore.density S * (1 / 10)) <
      tvDist (confWalkDist G 99 T) (confIndDist 99 T) ∧
    tvDist (confWalkDist G 99 T) (confIndDist 99 T) <
      3 * max (PNP.AKS87ExpanderWalkHittingCore.density S)
        (1 - PNP.AKS87ExpanderWalkHittingCore.density S) * (1 / 10) := by
  dsimp only
  set G := ofINWGraph (PNP.HPV24SpectralINWLowerBoundCore.lazyCompleteGraph (Fin 100) 1 10)
  set S : Finset (Fin 100) := {0}
  set T : Fin 100 → Finset (Fin 100) := fun _ => Sᶜ
  have hG : IsUndirectedExpander G (1 / 10) := by
    have h := PNP.HPV24SpectralINWLowerBoundCore.lazyCompleteGraph_isUndirectedSpectral
      (Fin 100) (a := 1) (b := 10) (by decide) (by decide)
    simpa [IsUndirectedExpander, toINWGraph, ofINWGraph, G] using h
  have hρS : PNP.AKS87ExpanderWalkHittingCore.density S = 1 / 100 := by
    rw [PNP.AKS87ExpanderWalkHittingCore.density_eq_card]
    norm_num [S]
  have hρSc : PNP.AKS87ExpanderWalkHittingCore.density Sᶜ = 99 / 100 := by
    rw [density_compl, hρS]; norm_num
  have hwp : PNP.AKS87ExpanderWalkHittingCore.walkProb G 99 T =
      (99 / 100 : ℝ) * (991 / 1000 : ℝ) ^ 99 := by
    have h := walkProb_lazyCompleteGraph_const (V := Fin 100) (a := 1) (b := 10)
      (by decide) (by decide) 99 Sᶜ
    rw [hρSc] at h
    convert h using 1
    norm_num
  have hind : ∏ i : Fin 100, PNP.AKS87ExpanderWalkHittingCore.density (T i) =
      (99 / 100 : ℝ) ^ 100 := by
    simp [T, hρSc, div_pow]
  have htv_eq : tvDist (confWalkDist G 99 T) (confIndDist 99 T) =
      |(99 / 100 : ℝ) * (991 / 1000 : ℝ) ^ 99 - (99 / 100 : ℝ) ^ 100| := by
    rw [tvDist_confWalk_confInd, hwp, hind]
  have hlo : (9053 / 10000 : ℝ) ≤ (991 / 1000 : ℝ) ^ 11 := by norm_num
  have hhi : (99 / 100 : ℝ) ^ 10 ≤ (9044 / 10000 : ℝ) := by norm_num
  have h99 : (9053 / 10000 : ℝ) ^ 9 ≤ (991 / 1000 : ℝ) ^ 99 := by
    calc (9053 / 10000 : ℝ) ^ 9 ≤ ((991 / 1000 : ℝ) ^ 11) ^ 9 :=
          pow_le_pow_left₀ (by norm_num) hlo 9
      _ = (991 / 1000 : ℝ) ^ 99 := by rw [← pow_mul]
  have h100 : (99 / 100 : ℝ) ^ 100 ≤ (9044 / 10000 : ℝ) ^ 10 := by
    calc (99 / 100 : ℝ) ^ 100 = ((99 / 100 : ℝ) ^ 10) ^ 10 := by rw [← pow_mul]
      _ ≤ (9044 / 10000 : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) hhi 10
  have hnum : (36 / 1000 : ℝ) < (99 / 100 : ℝ) * (9053 / 10000 : ℝ) ^ 9 -
      (9044 / 10000 : ℝ) ^ 10 := by norm_num
  have hgt : (36 / 1000 : ℝ) <
      (99 / 100 : ℝ) * (991 / 1000 : ℝ) ^ 99 - (99 / 100 : ℝ) ^ 100 := by
    linarith
  have hgt_tv : 12 * (3 * PNP.AKS87ExpanderWalkHittingCore.density S * (1 / 10)) <
      tvDist (confWalkDist G 99 T) (confIndDist 99 T) := by
    rw [htv_eq, hρS]
    have hpos_diff : 0 ≤ (99 / 100 : ℝ) * (991 / 1000 : ℝ) ^ 99 - (99 / 100 : ℝ) ^ 100 := by
      linarith
    rw [abs_of_nonneg hpos_diff]
    linarith
  have hrep := (tz24_corollary_1_1_repaired hG (by norm_num) 99 S T (fun _ => Or.inr rfl)).2
    (by norm_num)
  exact ⟨hG, by norm_num, fun _ => Or.inr rfl, hρS, hgt_tv, hrep⟩

end NonSymmetricFooling

end PNP.TZ24UnbalancedExpanderConfinementCore
