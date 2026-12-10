/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AKLLR79GraphRandomWalkCore
import PNP.HPV24SpectralINWLowerBoundCore
import PNP.INW94SpectralExpanderCore
import PNP.MRSV19SpectralApproxAndZigZagCore
import PNP.RV05DerandomizedSquaringCore

/-!
# MRSV '19 Irregular Multigraph Derandomized Product `G₀ ⓢ_H G₁`, Theorem 3.2, & Lemma 4.1

This module formalizes the irregular-graph random-walk calculus, the symmetrized irregular
derandomized product `G₀ ⓢ_H G₁` (Definition 3.1), its spectral approximation theorem
(**Theorem 3.2**), and squaring preservation (**Lemma 4.1**) from Jack Murtagh, Omer Reingold,
Aaron Sidford, and Salil Vadhan, *Deterministic Approximation of Random Walks in Small Space*
(*APPROX/RANDOM 2019*, LIPIcs Vol. 145, Art. 42, pp. 42:1–42:22,
`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2019.42`; full version
`https://arxiv.org/abs/1903.06361`).

## Main Contents

1. **Irregular Multigraph Walk & Normalized-Laplacian Calculus (`Section 1`, `[MRSV19-P2-3]`):**
   - Operates directly on `PNP.AKLLR79GraphRandomWalkCore.UndirGraph n` (two-way labeled irregular
     multigraphs via involutive dart maps `rot : Dart G → Dart G`) with explicit positive-degree
     guard `HasPosDeg G` (`∀ v, 0 < G.deg v`).
   - Defines `adjMat`, `degSqrtMat`, `degInvSqrtMat`, `transMat` (`T = A D⁻¹`), `normWalkMat`
     (`M = D^{-1/2} A D^{-1/2}`), and `normLap` (`I - M`), proving symmetry, exact similarity
     `M ^ r = D^{-1/2} T ^ r D^{1/2}`, `L₂`-contraction `‖M‖ ≤ 1`, and PSD of `I - M ^ r`.
   - Constructs `dupGraph k G` (`k`-fold edge duplication preserving `M` and `T`),
     `selfLoopGraph G` (`M = I`, for the `r = 0` guard), and `lazyStepGraph t G` (`t` copies plus
     `d_v` self-loops, giving `M₀ = (t M + I) / (t + 1)` for Lemma 4.4).
2. **Irregular Derandomized Product `G₀ ⓢ_H G₁` (`Section 2`, Definition 3.1):**
   - Defines `derandProd G₀ G₁ hdeg H hpos : UndirGraph n` (degrees `2 * c * G₀.deg v`) and its
     proportional-degree extension `derandProdProp` (`G₀.deg v = k * G₁.deg v`), using uniform
     `c`-regular all-size expanders `H` from `MRSV19SpectralApproxAndZigZagCore`.
3. **Theorem 3.2 — Spectral Approximation of Irregular Derandomized Product (`Section 3`):**
   - Formalizes the dart-space operators `R₀, R₁, Btilde, Jtilde` and isometric lift `W = Q D^{1/2}`,
     proves `Wᵀ W = I`, `Wᵀ R₀ Jtilde R₁ W = M₀ M₁`, and
     `Wᵀ ((1/2)(R₀ Btilde R₁ + R₁ Btilde R₀)) W = M_{G₀ ⓢ_H G₁}`.
   - Proves **Theorem 3.2** (`I - M_{G₀ ⓢ_H G₁} ≈_λ I - (1/2) (M₀ M₁ + M₁ M₀)`) and its
     proportional-degree corollary purely via `[MRSV19-P2-2]` algebraic polarization (zero
     Moore–Penrose pseudoinverses).
4. **Lemma 4.1 — Squaring Preserves Spectral Approximation (`Section 4`):**
   - Combines `Claims C.1–C.3` from `MRSV19SpectralApproxAndZigZagCore` to prove **Lemma 4.1**:
     for symmetric `N, Ntilde` with `N` PSD and `I - Ntilde ≈_ε I - N` (`0 ≤ ε ≤ 1`, or any
     `0 ≤ ε` for contractions), `I - Ntilde² ≈_ε I - N²`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MRSV19IrregularDerandSquaringCore

open scoped BigOperators Matrix
open Finset PNP.AKLLR79GraphRandomWalkCore PNP.INW94SpectralExpanderCore
open PNP.RV05DerandomizedSquaringCore PNP.HPV24SpectralINWLowerBoundCore
open PNP.MRSV19SpectralApproxAndZigZagCore

/-! ## Section 1: Irregular `UndirGraph n` Walk & Normalized-Laplacian Calculus -/

section IrregularWalkCalculus

/-- Helper: reconstructing a dependent pair after transporting its second component along
`h : d.1 = a`. -/
private theorem sigma_mk_cast {α : Type*} {β : α → Type*} (d : Sigma β) {a : α} (h : d.1 = a) :
    (⟨a, h ▸ d.2⟩ : Sigma β) = d := by
  cases d; cases h; rfl

/-- Helper: building an `UndirGraph n` from a port-type equivalence `e` and an involution `step`
on the decoded dart space `Σ v : Fin n, α v`. -/
private def mkUndirGraphEquiv {n : Nat} {α : Fin n → Type} {d : Fin n → Nat}
    (e : ∀ v, α v ≃ Fin (d v))
    (step : (Σ v : Fin n, α v) → (Σ v : Fin n, α v))
    (hstep : ∀ x, step (step x) = x) : UndirGraph n where
  deg := d
  rot := fun ⟨v, p⟩ =>
    let r := step ⟨v, (e v).symm p⟩
    ⟨r.1, e r.1 r.2⟩
  rot_invol := by
    rintro ⟨v, p⟩
    dsimp only
    generalize hr : step ⟨v, (e v).symm p⟩ = r
    have hback : (⟨r.1, (e r.1).symm (e r.1 r.2)⟩ : Σ v : Fin n, α v) = r := by
      cases r; simp
    rw [hback, ← hr, hstep]
    simp

/-- Positive-degree guard (`[MRSV19-P2-3]`): every vertex of `G : UndirGraph n` has degree `> 0`. -/
def HasPosDeg {n : Nat} (G : UndirGraph n) : Prop :=
  ∀ v : Fin n, 0 < G.deg v

/-- Adjacency matrix `A_{u, v}` of an irregular `UndirGraph n`: number of darts leaving `u`
whose partner lies at `v`. -/
noncomputable def adjMat {n : Nat} (G : UndirGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  fun u v => ((Finset.univ.filter fun p : Fin (G.deg u) => (G.rot ⟨u, p⟩).1 = v).card : ℝ)

/-- Every entry of `adjMat G` is nonnegative. -/
theorem adjMat_nonneg {n : Nat} (G : UndirGraph n) (u v : Fin n) : 0 ≤ adjMat G u v := by
  unfold adjMat; positivity

/-- The adjacency matrix of any `UndirGraph n` is symmetric (via the dart involution `G.rot`). -/
theorem adjMat_isSymm {n : Nat} (G : UndirGraph n) : (adjMat G).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, adjMat]
  norm_cast
  refine Finset.card_bij
    (fun (p : Fin (G.deg v)) (hp : p ∈ Finset.univ.filter fun p => (G.rot ⟨v, p⟩).1 = u) =>
      let h : (G.rot ⟨v, p⟩).1 = u := (Finset.mem_filter.mp hp).2
      h ▸ (G.rot ⟨v, p⟩).2)
    ?_ ?_ ?_
  · intro p hp
    have h : (G.rot ⟨v, p⟩).1 = u := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sigma_mk_cast (G.rot ⟨v, p⟩) h, G.rot_invol]
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : (G.rot ⟨v, p₁⟩).1 = u := (Finset.mem_filter.mp hp₁).2
    have h2 : (G.rot ⟨v, p₂⟩).1 = u := (Finset.mem_filter.mp hp₂).2
    have hdart1 : (⟨u, h1 ▸ (G.rot ⟨v, p₁⟩).2⟩ : Dart G) = G.rot ⟨v, p₁⟩ := sigma_mk_cast _ h1
    have hdart2 : (⟨u, h2 ▸ (G.rot ⟨v, p₂⟩).2⟩ : Dart G) = G.rot ⟨v, p₂⟩ := sigma_mk_cast _ h2
    have hrot_eq : G.rot ⟨v, p₁⟩ = G.rot ⟨v, p₂⟩ := by
      rw [← hdart1, ← hdart2]
      exact congrArg (Sigma.mk u) heq
    have hinv := congrArg G.rot hrot_eq
    rw [G.rot_invol, G.rot_invol] at hinv
    exact eq_of_heq (Sigma.mk.inj hinv).2
  · intro q hq
    have h : (G.rot ⟨u, q⟩).1 = v := (Finset.mem_filter.mp hq).2
    have hdart : (⟨v, h ▸ (G.rot ⟨u, q⟩).2⟩ : Dart G) = G.rot ⟨u, q⟩ := sigma_mk_cast _ h
    refine ⟨h ▸ (G.rot ⟨u, q⟩).2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdart, G.rot_invol]
    · have hback : G.rot ⟨v, h ▸ (G.rot ⟨u, q⟩).2⟩ = ⟨u, q⟩ := by
        rw [hdart, G.rot_invol]
      have hcast : ∀ (d : Dart G) (hd : d = ⟨u, q⟩) (hf : d.1 = u), hf ▸ d.2 = q := by
        rintro _ rfl _; rfl
      exact hcast _ hback _

/-- Row sum of `adjMat G` at vertex `u` equals `G.deg u`. -/
theorem adjMat_row_sum {n : Nat} (G : UndirGraph n) (u : Fin n) :
    ∑ v : Fin n, adjMat G u v = (G.deg u : ℝ) := by
  unfold adjMat
  norm_cast
  have hcard : ∑ v : Fin n, (Finset.univ.filter fun p : Fin (G.deg u) => (G.rot ⟨u, p⟩).1 = v).card =
      (Finset.univ : Finset (Fin (G.deg u))).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro v₁ _ v₂ _ hne
      refine Finset.disjoint_filter.mpr fun p _ h1 h2 => hne (h1.symm.trans h2)
  simpa using hcard

/-- Exact summation identity: `∑ v, adjMat G u v * f v = ∑ p : Fin (G.deg u), f (G.rot ⟨u, p⟩).1`. -/
theorem sum_adjMat_mul {n : Nat} (G : UndirGraph n) (u : Fin n) (f : Fin n → ℝ) :
    ∑ v : Fin n, adjMat G u v * f v = ∑ p : Fin (G.deg u), f (G.rot ⟨u, p⟩).1 := by
  unfold adjMat
  have h1 : ∀ v : Fin n,
      ((Finset.univ.filter fun p : Fin (G.deg u) => (G.rot ⟨u, p⟩).1 = v).card : ℝ) * f v =
        ∑ p : Fin (G.deg u), if (G.rot ⟨u, p⟩).1 = v then f v else 0 := by
    intro v
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => by simp

/-- Diagonal square-root degree matrix `D^{1/2}`. -/
noncomputable def degSqrtMat {n : Nat} (G : UndirGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => √(G.deg v : ℝ))

/-- Diagonal inverse square-root degree matrix `D^{-1/2}`. -/
noncomputable def degInvSqrtMat {n : Nat} (G : UndirGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => (√(G.deg v : ℝ))⁻¹)

/-- `D^{1/2} * D^{-1/2} = I` when `HasPosDeg G`. -/
theorem degSqrtMat_mul_degInvSqrtMat {n : Nat} {G : UndirGraph n} (hpos : HasPosDeg G) :
    degSqrtMat G * degInvSqrtMat G = 1 := by
  ext u v
  simp only [degSqrtMat, degInvSqrtMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with huv
  · have hsqrt : √(G.deg u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hpos u))).ne'
    exact mul_inv_cancel₀ hsqrt
  · rfl

/-- `D^{-1/2} * D^{1/2} = I` when `HasPosDeg G`. -/
theorem degInvSqrtMat_mul_degSqrtMat {n : Nat} {G : UndirGraph n} (hpos : HasPosDeg G) :
    degInvSqrtMat G * degSqrtMat G = 1 := by
  ext u v
  simp only [degSqrtMat, degInvSqrtMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with huv
  · have hsqrt : √(G.deg u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hpos u))).ne'
    exact inv_mul_cancel₀ hsqrt
  · rfl

/-- Random-walk transition matrix `T = A D⁻¹` (`T_{u, v} = A_{u, v} / d_v`, column-stochastic
convention of MRSV '19 Section 2.1). -/
noncomputable def transMat {n : Nat} (G : UndirGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  fun u v => adjMat G u v / (G.deg v : ℝ)

/-- Normalized random-walk matrix `M = D^{-1/2} A D^{-1/2}` (Definition 1.3 of MRSV '19). -/
noncomputable def normWalkMat {n : Nat} (G : UndirGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  degInvSqrtMat G * adjMat G * degInvSqrtMat G

/-- Normalized Laplacian `L = I - M` of an irregular `UndirGraph n`. -/
noncomputable def normLap {n : Nat} (G : UndirGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - normWalkMat G

/-- Explicit entry formula for `normWalkMat G`: `M_{u, v} = A_{u, v} / (√d_u * √d_v)`. -/
theorem normWalkMat_apply {n : Nat} (G : UndirGraph n) (u v : Fin n) :
    normWalkMat G u v = adjMat G u v / (√(G.deg u : ℝ) * √(G.deg v : ℝ)) := by
  unfold normWalkMat degInvSqrtMat
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- `normWalkMat G` is always symmetric. -/
theorem normWalkMat_isSymm {n : Nat} (G : UndirGraph n) : (normWalkMat G).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, normWalkMat_apply]
  rw [(adjMat_isSymm G).apply u v]
  ring

/-- `normLap G = I - M` is always symmetric. -/
theorem normLap_isSymm {n : Nat} (G : UndirGraph n) : (normLap G).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, normLap, Matrix.sub_apply, Matrix.one_apply, eq_comm,
    (normWalkMat_isSymm G).apply]

/-- Exact similarity `M = D^{-1/2} T D^{1/2}` for `HasPosDeg G` (Section 2.1 of MRSV '19). -/
theorem normWalkMat_eq_conj_transMat {n : Nat} {G : UndirGraph n} (hpos : HasPosDeg G) :
    normWalkMat G = degInvSqrtMat G * transMat G * degSqrtMat G := by
  ext u v
  rw [normWalkMat_apply]
  unfold degInvSqrtMat degSqrtMat
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold transMat
  have hv_pos : (0 : ℝ) < (G.deg v : ℝ) := Nat.cast_pos.mpr (hpos v)
  have hsq : √(G.deg v : ℝ) * √(G.deg v : ℝ) = (G.deg v : ℝ) := Real.mul_self_sqrt hv_pos.le
  have hsqrt_ne : √(G.deg v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have hdiv : (√(G.deg v : ℝ))⁻¹ = √(G.deg v : ℝ) / (G.deg v : ℝ) := by
    rw [eq_div_iff hv_pos.ne', inv_mul_eq_iff_eq_mul₀ hsqrt_ne]
    exact hsq.symm
  rw [div_eq_mul_inv, mul_inv, hdiv]
  ring

/-- Exact `r`-step power similarity `M ^ r = D^{-1/2} T ^ r D^{1/2}` for all `r : Nat`. -/
theorem normWalkMat_pow_eq_conj_transMat_pow {n : Nat} {G : UndirGraph n} (hpos : HasPosDeg G) :
    ∀ r : Nat, (normWalkMat G) ^ r = degInvSqrtMat G * (transMat G) ^ r * degSqrtMat G
  | 0 => by
      simp only [pow_zero, Matrix.mul_one]
      exact (degInvSqrtMat_mul_degSqrtMat hpos).symm
  | r + 1 => by
      rw [pow_succ, pow_succ, normWalkMat_pow_eq_conj_transMat_pow hpos r,
        normWalkMat_eq_conj_transMat hpos]
      calc (degInvSqrtMat G * transMat G ^ r * degSqrtMat G) *
            (degInvSqrtMat G * transMat G * degSqrtMat G)
          = degInvSqrtMat G * transMat G ^ r * (degSqrtMat G * degInvSqrtMat G) *
              transMat G * degSqrtMat G := by simp [Matrix.mul_assoc]
        _ = degInvSqrtMat G * transMat G ^ r * 1 * transMat G * degSqrtMat G := by
              rw [degSqrtMat_mul_degInvSqrtMat hpos]
        _ = degInvSqrtMat G * (transMat G ^ r * transMat G) * degSqrtMat G := by
              simp [Matrix.mul_assoc]

/-- Action of `normWalkMat G` on a vector `v` expressed as a sum over outgoing darts. -/
theorem normWalkMat_mulVec_eq_sum_dart {n : Nat} (G : UndirGraph n) (v : Fin n → ℝ) (u : Fin n) :
    (normWalkMat G).mulVec v u =
      (√(G.deg u : ℝ))⁻¹ * ∑ p : Fin (G.deg u), v (G.rot ⟨u, p⟩).1 / √(G.deg (G.rot ⟨u, p⟩).1 : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, normWalkMat_apply]
  have hterm : ∀ w : Fin n,
      adjMat G u w / (√(G.deg u : ℝ) * √(G.deg w : ℝ)) * v w =
        (√(G.deg u : ℝ))⁻¹ * (adjMat G u w * (v w / √(G.deg w : ℝ))) := fun w => by ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_adjMat_mul G u (fun w => v w / √(G.deg w : ℝ))]

/-- **Spectral Contraction `‖M‖ ≤ 1` for Every Irregular Multigraph:**
For any `G : UndirGraph n` with `HasPosDeg G`, `∀ v, vᵀ M² v ≤ vᵀ v`, proved in 10 lines via
Cauchy–Schwarz over outgoing ports and the dart involution `G.rot`. -/
theorem normWalkMat_contraction {n : Nat} {G : UndirGraph n} (hpos : HasPosDeg G) (v : Fin n → ℝ) :
    quadForm (normWalkMat G * normWalkMat G) v ≤ quadForm 1 v := by
  rw [quadForm_sq_of_symm (normWalkMat_isSymm G), quadForm_one]
  let g : Fin n → ℝ := fun w => v w / √(G.deg w : ℝ)
  have hpt : ∀ u : Fin n,
      ((normWalkMat G).mulVec v u) ^ 2 ≤ ∑ p : Fin (G.deg u), g (G.rot ⟨u, p⟩).1 ^ 2 := by
    intro u
    rw [normWalkMat_mulVec_eq_sum_dart]
    have hu_pos : (0 : ℝ) < (G.deg u : ℝ) := Nat.cast_pos.mpr (hpos u)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (G.deg u)))
      (fun _ => (1 : ℝ)) (fun p => g (G.rot ⟨u, p⟩).1)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
    rw [mul_pow, inv_pow, Real.sq_sqrt hu_pos.le]
    have hmul : (G.deg u : ℝ)⁻¹ * ((∑ p : Fin (G.deg u), g (G.rot ⟨u, p⟩).1) ^ 2) ≤
        (G.deg u : ℝ)⁻¹ * ((G.deg u : ℝ) * ∑ p : Fin (G.deg u), g (G.rot ⟨u, p⟩).1 ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have hcancel : (G.deg u : ℝ)⁻¹ * ((G.deg u : ℝ) * ∑ p : Fin (G.deg u), g (G.rot ⟨u, p⟩).1 ^ 2) =
        ∑ p : Fin (G.deg u), g (G.rot ⟨u, p⟩).1 ^ 2 := by
      field_simp [hu_pos.ne']
    exact hmul.trans_eq hcancel
  calc ∑ u : Fin n, ((normWalkMat G).mulVec v u) ^ 2
      ≤ ∑ u : Fin n, ∑ p : Fin (G.deg u), g (G.rot ⟨u, p⟩).1 ^ 2 := Finset.sum_le_sum fun u _ => hpt u
    _ = ∑ e : Dart G, g (G.rot e).1 ^ 2 :=
          (Fintype.sum_sigma (fun e : Dart G => g (G.rot e).1 ^ 2)).symm
    _ = ∑ e : Dart G, g e.1 ^ 2 := Fintype.sum_equiv (rotEquiv G) _ _ (fun _ => rfl)
    _ = ∑ u : Fin n, ∑ _p : Fin (G.deg u), g u ^ 2 := Fintype.sum_sigma _
    _ = ∑ u : Fin n, v u ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu_pos : (0 : ℝ) < (G.deg u : ℝ) := Nat.cast_pos.mpr (hpos u)
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, g, div_pow,
          Real.sq_sqrt hu_pos.le]
        field_simp [hu_pos.ne']

/-- For every `r : Nat` and `HasPosDeg G`, `I - M ^ r` is symmetric PSD. -/
theorem one_sub_normWalkMat_pow_isSymmPSD {n : Nat} {G : UndirGraph n} (hpos : HasPosDeg G)
    (r : Nat) : IsSymmPSD (1 - (normWalkMat G) ^ r) :=
  (contraction_imp_one_sub_and_add_psd (isSymm_pow (normWalkMat_isSymm G) r)
    (contraction_pow (normWalkMat_isSymm G) (normWalkMat_contraction hpos) r)).1

/-- The normalized Laplacian `normLap G = I - M` is symmetric PSD whenever `HasPosDeg G`. -/
theorem normLap_isSymmPSD {n : Nat} {G : UndirGraph n} (hpos : HasPosDeg G) :
    IsSymmPSD (normLap G) := by
  simpa [normLap] using one_sub_normWalkMat_pow_isSymmPSD hpos 1

/-- Pure self-loop graph `selfLoopGraph G` with the same vertex degrees as `G` and `rot = id`,
used for the `r = 0` base case of Algorithm 4.1 (`[MRSV19-E3]`). -/
def selfLoopGraph {n : Nat} (G : UndirGraph n) : UndirGraph n where
  deg := G.deg
  rot := id
  rot_invol := fun _ => rfl

/-- `selfLoopGraph G` has adjacency matrix `D` and normalized walk matrix `I`. -/
theorem selfLoopGraph_normWalkMat {n : Nat} {G : UndirGraph n} (hpos : HasPosDeg G) :
    normWalkMat (selfLoopGraph G) = 1 := by
  ext u v
  rw [normWalkMat_apply]
  unfold adjMat selfLoopGraph
  dsimp only [id_eq]
  rw [Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    have hu_pos : (0 : ℝ) < (G.deg u : ℝ) := Nat.cast_pos.mpr (hpos u)
    simp only [↓reduceIte, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    rw [Real.mul_self_sqrt hu_pos.le, div_self hu_pos.ne']
  · simp only [huv, ↓reduceIte, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]

/-- `k`-fold edge duplication `dupGraph k G : UndirGraph n`, multiplying every vertex degree
by `k` while keeping `M` and `T` unchanged for `k > 0`. -/
def dupGraph {n : Nat} (k : Nat) (G : UndirGraph n) : UndirGraph n :=
  mkUndirGraphEquiv (fun v => pairFinEquiv k (G.deg v))
    (fun ⟨v, c, p⟩ => let r := G.rot ⟨v, p⟩; ⟨r.1, (c, r.2)⟩)
    (fun ⟨v, c, p⟩ => by
      dsimp only
      have h := G.rot_invol ⟨v, p⟩
      cases hr : G.rot ⟨v, p⟩ with
      | mk w q =>
        rw [hr] at h
        dsimp only
        rw [h])

/-- Adjacency matrix of `dupGraph k G` equals `k • adjMat G`. -/
theorem dupGraph_adjMat {n : Nat} (k : Nat) (G : UndirGraph n) (u v : Fin n) :
    adjMat (dupGraph k G) u v = (k : ℝ) * adjMat G u v := by
  unfold adjMat
  norm_cast
  have hcard :
      (Finset.univ.filter fun p : Fin ((dupGraph k G).deg u) =>
          ((dupGraph k G).rot ⟨u, p⟩).1 = v).card =
      ((Finset.univ : Finset (Fin k)) ×ˢ
        (Finset.univ.filter fun q : Fin (G.deg u) => (G.rot ⟨u, q⟩).1 = v)).card := by
    refine Finset.card_bij
      (fun (p : Fin (k * G.deg u)) _ => (pairFinEquiv k (G.deg u)).symm p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ heq
      exact (pairFinEquiv k (G.deg u)).symm.injective heq
    · rintro ⟨c, q⟩ hcq
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hcq
      refine ⟨pairFinEquiv k (G.deg u) (c, q), ?_, Equiv.symm_apply_apply _ _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [dupGraph, mkUndirGraphEquiv]
        simpa [Equiv.symm_apply_apply] using hcq⟩
  rw [hcard, Finset.card_product, Finset.card_fin]

/-- Duplicating edges `k > 0` times leaves `normWalkMat` invariant. -/
theorem dupGraph_normWalkMat {n : Nat} {k : Nat} (hk : 0 < k) (G : UndirGraph n) :
    normWalkMat (dupGraph k G) = normWalkMat G := by
  ext u v
  rw [normWalkMat_apply, normWalkMat_apply, dupGraph_adjMat]
  dsimp only [dupGraph, mkUndirGraphEquiv]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  push_cast
  rw [Real.sqrt_mul hk_pos.le, Real.sqrt_mul hk_pos.le]
  have hsq : √(k : ℝ) * √(k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
  have hden :
      √(k : ℝ) * √(G.deg u : ℝ) * (√(k : ℝ) * √(G.deg v : ℝ)) =
      (k : ℝ) * (√(G.deg u : ℝ) * √(G.deg v : ℝ)) := by
    linear_combination (√(G.deg u : ℝ) * √(G.deg v : ℝ)) * hsq
  rw [hden, mul_div_mul_left _ _ hk_pos.ne']

/-- Duplicating edges `k > 0` times leaves `transMat` invariant. -/
theorem dupGraph_transMat {n : Nat} {k : Nat} (hk : 0 < k) (G : UndirGraph n) :
    transMat (dupGraph k G) = transMat G := by
  ext u v
  unfold transMat
  rw [dupGraph_adjMat]
  dsimp only [dupGraph, mkUndirGraphEquiv]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast
  rw [mul_div_mul_left _ _ hk_ne]

/-- **Lazy-Step Multigraph (`lazyStepGraph t G`, Lemma 4.4 of MRSV '19):**
duplicates every edge of `G` `t` times and adds `G.deg v` self-loops at each vertex `v`,
resulting in degrees `(t + 1) * G.deg v` and walk matrix `M₀ = (t * M + I) / (t + 1)`. -/
def lazyStepGraph {n : Nat} (t : Nat) (G : UndirGraph n) : UndirGraph n :=
  mkUndirGraphEquiv (fun v => pairFinEquiv (t + 1) (G.deg v))
    (fun ⟨v, c, p⟩ =>
      if c.1 < t then
        let r := G.rot ⟨v, p⟩
        ⟨r.1, (c, r.2)⟩
      else
        ⟨v, (c, p)⟩)
    (fun ⟨v, c, p⟩ => by
      dsimp only
      by_cases hc : c.1 < t
      · have h1 :
            (if c.1 < t then
              let r := G.rot ⟨v, p⟩
              (⟨r.1, (c, r.2)⟩ : Σ v : Fin n, Fin (t + 1) × Fin (G.deg v))
             else ⟨v, (c, p)⟩) = ⟨(G.rot ⟨v, p⟩).1, (c, (G.rot ⟨v, p⟩).2)⟩ := by simp [hc]
        rw [h1]
        dsimp only
        have h2 :
            (if c.1 < t then
              let r := G.rot ⟨(G.rot ⟨v, p⟩).1, (G.rot ⟨v, p⟩).2⟩
              (⟨r.1, (c, r.2)⟩ : Σ v : Fin n, Fin (t + 1) × Fin (G.deg v))
             else ⟨(G.rot ⟨v, p⟩).1, (c, (G.rot ⟨v, p⟩).2)⟩) =
            ⟨(G.rot (G.rot ⟨v, p⟩)).1, (c, (G.rot (G.rot ⟨v, p⟩)).2)⟩ := by simp [hc]
        rw [h2, G.rot_invol]
      · have h1 :
            (if c.1 < t then
              let r := G.rot ⟨v, p⟩
              (⟨r.1, (c, r.2)⟩ : Σ v : Fin n, Fin (t + 1) × Fin (G.deg v))
             else ⟨v, (c, p)⟩) = ⟨v, (c, p)⟩ := by simp [hc]
        rw [h1]
        dsimp only
        exact h1)

/-- Adjacency matrix of `lazyStepGraph t G`: `t * A_G + D_G`. -/
theorem lazyStepGraph_adjMat {n : Nat} (t : Nat) (G : UndirGraph n) (u v : Fin n) :
    adjMat (lazyStepGraph t G) u v =
      (t : ℝ) * adjMat G u v + if u = v then (G.deg u : ℝ) else 0 := by
  unfold adjMat
  have hpart :
      (Finset.univ.filter fun p : Fin ((t + 1) * G.deg u) =>
          (if ((pairFinEquiv (t + 1) (G.deg u)).symm p).1.1 < t then
            (G.rot ⟨u, ((pairFinEquiv (t + 1) (G.deg u)).symm p).2⟩).1
           else u) = v).card =
      (Finset.univ.filter fun p : Fin ((t + 1) * G.deg u) =>
          ((pairFinEquiv (t + 1) (G.deg u)).symm p).1.1 < t ∧
          (G.rot ⟨u, ((pairFinEquiv (t + 1) (G.deg u)).symm p).2⟩).1 = v).card +
      (Finset.univ.filter fun p : Fin ((t + 1) * G.deg u) =>
          ¬ ((pairFinEquiv (t + 1) (G.deg u)).symm p).1.1 < t ∧ u = v).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      split_ifs with h <;> tauto
    · refine Finset.disjoint_filter.mpr fun p _ h1 h2 => h2.1 h1.1
  have h1 :
      (Finset.univ.filter fun p : Fin ((t + 1) * G.deg u) =>
          ((pairFinEquiv (t + 1) (G.deg u)).symm p).1.1 < t ∧
          (G.rot ⟨u, ((pairFinEquiv (t + 1) (G.deg u)).symm p).2⟩).1 = v).card =
      t * (Finset.univ.filter fun q : Fin (G.deg u) => (G.rot ⟨u, q⟩).1 = v).card := by
    have hbij :
        (Finset.univ.filter fun p : Fin ((t + 1) * G.deg u) =>
            ((pairFinEquiv (t + 1) (G.deg u)).symm p).1.1 < t ∧
            (G.rot ⟨u, ((pairFinEquiv (t + 1) (G.deg u)).symm p).2⟩).1 = v).card =
        ((Finset.univ : Finset (Fin t)) ×ˢ
          (Finset.univ.filter fun q : Fin (G.deg u) => (G.rot ⟨u, q⟩).1 = v)).card := by
      refine Finset.card_bij
        (fun p hp =>
          let co := (pairFinEquiv (t + 1) (G.deg u)).symm p
          ((⟨co.1.1, (Finset.mem_filter.mp hp).2.1⟩ : Fin t), co.2))
        ?_ ?_ ?_
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
        exact h.2
      · intro p₁ hp₁ p₂ hp₂ heq
        have hf : ((pairFinEquiv (t + 1) (G.deg u)).symm p₁).1 =
            ((pairFinEquiv (t + 1) (G.deg u)).symm p₂).1 :=
          Fin.ext (congrArg (fun x : Fin t × Fin (G.deg u) => x.1.1) heq)
        have hs : ((pairFinEquiv (t + 1) (G.deg u)).symm p₁).2 =
            ((pairFinEquiv (t + 1) (G.deg u)).symm p₂).2 :=
          congrArg (fun x : Fin t × Fin (G.deg u) => x.2) heq
        exact (pairFinEquiv (t + 1) (G.deg u)).symm.injective (Prod.ext hf hs)
      · rintro ⟨c, q⟩ hcq
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hcq
        refine ⟨pairFinEquiv (t + 1) (G.deg u) (⟨c.1, by omega⟩, q), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact ⟨c.isLt, hcq⟩
        · simp only [Equiv.symm_apply_apply]
    rw [hbij, Finset.card_product, Finset.card_fin]
  have h2 :
      (Finset.univ.filter fun p : Fin ((t + 1) * G.deg u) =>
          ¬ ((pairFinEquiv (t + 1) (G.deg u)).symm p).1.1 < t ∧ u = v).card =
      if u = v then G.deg u else 0 := by
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, and_true]
      have hbij :
          (Finset.univ.filter fun p : Fin ((t + 1) * G.deg u) =>
              ¬ ((pairFinEquiv (t + 1) (G.deg u)).symm p).1.1 < t).card =
          (Finset.univ : Finset (Fin (G.deg u))).card := by
        refine Finset.card_bij
          (fun p _ => ((pairFinEquiv (t + 1) (G.deg u)).symm p).2)
          (fun _ _ => Finset.mem_univ _)
          ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ heq
          have hge1 := (Finset.mem_filter.mp hp₁).2
          have hge2 := (Finset.mem_filter.mp hp₂).2
          have hlt1 := ((pairFinEquiv (t + 1) (G.deg u)).symm p₁).1.isLt
          have hlt2 := ((pairFinEquiv (t + 1) (G.deg u)).symm p₂).1.isLt
          have hf : ((pairFinEquiv (t + 1) (G.deg u)).symm p₁).1 =
              ((pairFinEquiv (t + 1) (G.deg u)).symm p₂).1 := Fin.ext (by omega)
          exact (pairFinEquiv (t + 1) (G.deg u)).symm.injective (Prod.ext hf heq)
        · intro q _
          refine ⟨pairFinEquiv (t + 1) (G.deg u) (⟨t, by omega⟩, q), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact Nat.lt_irrefl t
      simpa using hbij
    · simp only [huv, ↓reduceIte, and_false, Finset.filter_false, Finset.card_empty]
  have hstep :
      (Finset.univ.filter fun p : Fin ((lazyStepGraph t G).deg u) =>
          ((lazyStepGraph t G).rot ⟨u, p⟩).1 = v).card =
      (Finset.univ.filter fun p : Fin ((t + 1) * G.deg u) =>
          (if ((pairFinEquiv (t + 1) (G.deg u)).symm p).1.1 < t then
            (G.rot ⟨u, ((pairFinEquiv (t + 1) (G.deg u)).symm p).2⟩).1
           else u) = v).card := by
    refine Finset.card_bij (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [lazyStepGraph, mkUndirGraphEquiv] at h
      split_ifs at h ⊢ with hc <;> exact h
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      dsimp only [lazyStepGraph, mkUndirGraphEquiv]
      split_ifs with hc
      · simpa [hc] using h
      · simpa [hc] using h
  rw [hstep, hpart, h1, h2]
  split_ifs <;> push_cast <;> ring

/-- Exact walk matrix of `lazyStepGraph t G`:
`M_{lazyStepGraph t G} = (t / (t + 1)) • M_G + (1 / (t + 1)) • I`. -/
theorem lazyStepGraph_normWalkMat {n : Nat} (t : Nat) {G : UndirGraph n} (hpos : HasPosDeg G) :
    normWalkMat (lazyStepGraph t G) =
      ((t : ℝ) / ((t + 1 : Nat) : ℝ)) • normWalkMat G +
      ((1 : ℝ) / ((t + 1 : Nat) : ℝ)) • 1 := by
  ext u v
  rw [normWalkMat_apply, lazyStepGraph_adjMat]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, normWalkMat_apply, Matrix.one_apply]
  dsimp only [lazyStepGraph, mkUndirGraphEquiv]
  have ht1 : (0 : ℝ) < ((t + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
  have hu : (0 : ℝ) < (G.deg u : ℝ) := Nat.cast_pos.mpr (hpos u)
  have hv : (0 : ℝ) < (G.deg v : ℝ) := Nat.cast_pos.mpr (hpos v)
  have hsu : √(G.deg u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hsv : √(G.deg v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hsqt : √((t + 1 : Nat) : ℝ) * √((t + 1 : Nat) : ℝ) = ((t + 1 : Nat) : ℝ) :=
    Real.mul_self_sqrt ht1.le
  rw [Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul ht1.le, Real.sqrt_mul ht1.le]
  have hden :
      √((t + 1 : Nat) : ℝ) * √(G.deg u : ℝ) * (√((t + 1 : Nat) : ℝ) * √(G.deg v : ℝ)) =
      ((t + 1 : Nat) : ℝ) * (√(G.deg u : ℝ) * √(G.deg v : ℝ)) := by
    linear_combination (√(G.deg u : ℝ) * √(G.deg v : ℝ)) * hsqt
  rw [hden]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    rw [Real.mul_self_sqrt hu.le]
    field_simp [ht1.ne', hu.ne']
  · simp only [huv, ↓reduceIte, add_zero, mul_zero]
    field_simp [ht1.ne', hsu, hsv]

end IrregularWalkCalculus

/-! ## Section 2: Irregular Derandomized Product `G₀ ⓢ_H G₁` (Definition 3.1) -/

section DerandomizedProduct

/-- Computable equivalence `Bool ≃ Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolFin2Equiv : Bool ≃ Fin 2 where
  toFun b := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  invFun z := decide (z.1 = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by fin_cases z <;> decide

/-- Explicit port encoding `(Fin d × Fin c × Bool) ≃ Fin (2 * c * d)` for Definition 3.1. -/
def derandPortEquiv (d c : Nat) : (Fin d × Fin c × Bool) ≃ Fin (2 * c * d) :=
  ((Equiv.refl (Fin d)).prodCongr ((Equiv.refl (Fin c)).prodCongr boolFin2Equiv)).trans <|
    ((Equiv.refl (Fin d)).prodCongr (pairFinEquiv c 2)).trans <|
      (pairFinEquiv d (c * 2)).trans (finCongr (by ring))

/-- Helper choosing either `G₀.rot` (`b = false`) or `G₁.rot` (`b = true`) on `Dart G₀`
whenever `∀ v, G₀.deg v = G₁.deg v`. -/
def branchRot {n : Nat} (G₀ G₁ : UndirGraph n) (hdeg : ∀ v, G₀.deg v = G₁.deg v)
    (b : Bool) (e : Dart G₀) : Dart G₀ :=
  if b then
    let r := G₁.rot ⟨e.1, e.2.cast (hdeg e.1)⟩
    ⟨r.1, r.2.cast (hdeg r.1).symm⟩
  else
    G₀.rot e

/-- `branchRot G₀ G₁ hdeg b` is an involution on `Dart G₀` for both `b = false` and `b = true`. -/
theorem branchRot_invol {n : Nat} (G₀ G₁ : UndirGraph n) (hdeg : ∀ v, G₀.deg v = G₁.deg v)
    (b : Bool) (e : Dart G₀) :
    branchRot G₀ G₁ hdeg b (branchRot G₀ G₁ hdeg b e) = e := by
  cases b
  · exact G₀.rot_invol e
  · have hb : ∀ d : Dart G₀,
        branchRot G₀ G₁ hdeg true d =
          ⟨(G₁.rot ⟨d.1, d.2.cast (hdeg d.1)⟩).1,
            (G₁.rot ⟨d.1, d.2.cast (hdeg d.1)⟩).2.cast (hdeg _).symm⟩ := fun _ => rfl
    rw [hb, hb]
    dsimp only
    have hcast : ∀ (d : Dart G₁),
        (⟨d.1, (d.2.cast (hdeg d.1).symm).cast (hdeg d.1)⟩ : Dart G₁) = d := by
      rintro ⟨w, q⟩; rfl
    rw [hcast, G₁.rot_invol]
    cases e with
    | mk v p => rfl

/-- Core 4-step involution of Definition 3.1 on `(v₀, (j₀, a₀, b))`. -/
def derandProdStep {n c : Nat} (G₀ G₁ : UndirGraph n) (hdeg : ∀ v, G₀.deg v = G₁.deg v)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (hpos : HasPosDeg G₀)
    (x : Σ v : Fin n, Fin (G₀.deg v) × Fin c × Bool) :
    Σ v : Fin n, Fin (G₀.deg v) × Fin c × Bool :=
  let v₀ := x.1
  let j₀ := x.2.1
  let a₀ := x.2.2.1
  let b := x.2.2.2
  let s1 := branchRot G₀ G₁ hdeg b ⟨v₀, j₀⟩
  let s2 := (H (G₀.deg s1.1) (hpos s1.1)).rot (s1.2, a₀)
  let s3 := branchRot G₀ G₁ hdeg (!b) ⟨s1.1, s2.1⟩
  ⟨s3.1, (s3.2, s2.2, !b)⟩

/-- `derandProdStep` is an exact involution. -/
theorem derandProdStep_invol {n c : Nat} (G₀ G₁ : UndirGraph n) (hdeg : ∀ v, G₀.deg v = G₁.deg v)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (hpos : HasPosDeg G₀)
    (x : Σ v : Fin n, Fin (G₀.deg v) × Fin c × Bool) :
    derandProdStep G₀ G₁ hdeg H hpos (derandProdStep G₀ G₁ hdeg H hpos x) = x := by
  rcases x with ⟨v₀, j₀, a₀, b⟩
  unfold derandProdStep
  dsimp only
  set s1 := branchRot G₀ G₁ hdeg b ⟨v₀, j₀⟩
  set s2 := (H (G₀.deg s1.1) (hpos s1.1)).rot (s1.2, a₀)
  have hb3 : branchRot G₀ G₁ hdeg (!b) ⟨(branchRot G₀ G₁ hdeg (!b) ⟨s1.1, s2.1⟩).1,
      (branchRot G₀ G₁ hdeg (!b) ⟨s1.1, s2.1⟩).2⟩ = ⟨s1.1, s2.1⟩ :=
    branchRot_invol G₀ G₁ hdeg (!b) ⟨s1.1, s2.1⟩
  have hs1_eq : branchRot G₀ G₁ hdeg (!b) (branchRot G₀ G₁ hdeg (!b) ⟨s1.1, s2.1⟩) = ⟨s1.1, s2.1⟩ :=
    branchRot_invol G₀ G₁ hdeg (!b) ⟨s1.1, s2.1⟩
  -- Rewrite sequentially through the three involutions
  have hstep :
      (let t1 := branchRot G₀ G₁ hdeg (!b) (branchRot G₀ G₁ hdeg (!b) ⟨s1.1, s2.1⟩)
       let t2 := (H (G₀.deg t1.1) (hpos t1.1)).rot (t1.2, s2.2)
       let t3 := branchRot G₀ G₁ hdeg (!!b) ⟨t1.1, t2.1⟩
       (⟨t3.1, (t3.2, t2.2, !!b)⟩ : Σ v : Fin n, Fin (G₀.deg v) × Fin c × Bool)) =
      ⟨v₀, (j₀, a₀, b)⟩ := by
    rw [hs1_eq]
    dsimp only
    have hH : (H (G₀.deg s1.1) (hpos s1.1)).rot (s2.1, s2.2) = (s1.2, a₀) :=
      (H (G₀.deg s1.1) (hpos s1.1)).rot_invol (s1.2, a₀)
    rw [hH, Bool.not_not]
    dsimp only
    have hB : branchRot G₀ G₁ hdeg b ⟨s1.1, s1.2⟩ = ⟨v₀, j₀⟩ := branchRot_invol G₀ G₁ hdeg b ⟨v₀, j₀⟩
    rw [hB]
  exact hstep

/-- **Irregular Derandomized Product `G₀ ⓢ_H G₁` (Definition 3.1 of MRSV '19):**
Given undirected multigraphs `G₀, G₁ : UndirGraph n` with matching positive degrees
`∀ v, G₀.deg v = G₁.deg v` and a uniform `c`-regular expander family `H`, constructs the
undirected multigraph `derandProd G₀ G₁ hdeg H hpos : UndirGraph n` with degrees `2 * c * G₀.deg v`. -/
def derandProd {n c : Nat} (G₀ G₁ : UndirGraph n) (hdeg : ∀ v, G₀.deg v = G₁.deg v)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (hpos : HasPosDeg G₀) : UndirGraph n :=
  mkUndirGraphEquiv (fun v => derandPortEquiv (G₀.deg v) c)
    (derandProdStep G₀ G₁ hdeg H hpos)
    (derandProdStep_invol G₀ G₁ hdeg H hpos)

/-- **Proportional-Degree Irregular Derandomized Product (`derandProdProp`):**
when `∀ v, G₀.deg v = k * G₁.deg v` (`k > 0`), duplicates `G₁` `k` times and takes the
derandomized product `G₀ ⓢ_H (k · G₁)` (MRSV '19 Section 3, p. 7). -/
def derandProdProp {n c k : Nat} (G₀ G₁ : UndirGraph n)
    (hdeg : ∀ v, G₀.deg v = k * G₁.deg v)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (hpos : HasPosDeg G₀) : UndirGraph n :=
  derandProd G₀ (dupGraph k G₁) hdeg H hpos

end DerandomizedProduct

/-! ## Section 3: Theorem 3.2 — Spectral Approximation of `G₀ ⓢ_H G₁` -/

section Theorem32

/-- Symmetric involutive permutation matrix on `Dart G₀` induced by `branchRot G₀ G₁ hdeg b`. -/
def branchPermMat {n : Nat} (G₀ G₁ : UndirGraph n) (hdeg : ∀ v, G₀.deg v = G₁.deg v)
    (b : Bool) : Matrix (Dart G₀) (Dart G₀) ℝ :=
  fun e₁ e₂ => if branchRot G₀ G₁ hdeg b e₁ = e₂ then 1 else 0

/-- `branchPermMat` is symmetric (because `branchRot` is an involution). -/
theorem branchPermMat_isSymm {n : Nat} (G₀ G₁ : UndirGraph n) (hdeg : ∀ v, G₀.deg v = G₁.deg v)
    (b : Bool) : (branchPermMat G₀ G₁ hdeg b).IsSymm := by
  ext e₁ e₂
  simp only [Matrix.transpose_apply, branchPermMat]
  have hiff : branchRot G₀ G₁ hdeg b e₂ = e₁ ↔ branchRot G₀ G₁ hdeg b e₁ = e₂ := by
    constructor <;> intro h
    · rw [← h, branchRot_invol]
    · rw [← h, branchRot_invol]
  simp only [hiff]

/-- Action of `branchPermMat` on a dart vector `v`: `(R_b *ᵥ v) e = v (branchRot b e)`. -/
theorem branchPermMat_mulVec {n : Nat} (G₀ G₁ : UndirGraph n) (hdeg : ∀ v, G₀.deg v = G₁.deg v)
    (b : Bool) (v : Dart G₀ → ℝ) (e : Dart G₀) :
    (branchPermMat G₀ G₁ hdeg b).mulVec v e = v (branchRot G₀ G₁ hdeg b e) := by
  simp [Matrix.mulVec, dotProduct, branchPermMat]

/-- `R_b * R_b = I` on `Dart G₀`. -/
theorem branchPermMat_sq {n : Nat} (G₀ G₁ : UndirGraph n) (hdeg : ∀ v, G₀.deg v = G₁.deg v)
    (b : Bool) : branchPermMat G₀ G₁ hdeg b * branchPermMat G₀ G₁ hdeg b = 1 := by
  ext e₁ e₂
  simp only [Matrix.mul_apply, branchPermMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (branchRot G₀ G₁ hdeg b e₁)]
  · simp only [↓reduceIte, one_mul, branchRot_invol]
  · intro e _ hne
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Block-diagonal expander walk matrix `Btilde` on `Dart G₀`: block `v` is the walk matrix of
`H (G₀.deg v)`. -/
noncomputable def blockExpMat {n c : Nat} (G₀ : UndirGraph n)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (hpos : HasPosDeg G₀) :
    Matrix (Dart G₀) (Dart G₀) ℝ :=
  fun e₁ e₂ =>
    if h : e₁.1 = e₂.1 then
      walkMat (portGraphToLabelled (H (G₀.deg e₁.1) (hpos e₁.1))) e₁.2 (h ▸ e₂.2)
    else
      0

/-- Block-diagonal complete-graph walk matrix `Jtilde` on `Dart G₀`: block `v` is `J_{G₀.deg v}`. -/
noncomputable def blockCompleteMat {n : Nat} (G₀ : UndirGraph n) :
    Matrix (Dart G₀) (Dart G₀) ℝ :=
  fun e₁ e₂ => if e₁.1 = e₂.1 then (1 : ℝ) / (G₀.deg e₁.1 : ℝ) else 0

/-- Isometric lift matrix `W = Q D^{1/2} : Matrix (Dart G₀) (Fin n) ℝ` mapping `v : Fin n → ℝ`
to `(W v) ⟨u, p⟩ = v u / √(G₀.deg u)`. -/
noncomputable def liftMat {n : Nat} (G₀ : UndirGraph n) : Matrix (Dart G₀) (Fin n) ℝ :=
  fun e v => if e.1 = v then (√(G₀.deg v : ℝ))⁻¹ else 0

/-- `Wᵀ * W = I_n` when `HasPosDeg G₀`. -/
theorem liftMat_transpose_mul_self {n : Nat} {G₀ : UndirGraph n} (hpos : HasPosDeg G₀) :
    (liftMat G₀)ᵀ * liftMat G₀ = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, liftMat, Matrix.one_apply]
  rw [Fintype.sum_sigma]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single u]
    · have hu_pos : (0 : ℝ) < (G₀.deg u : ℝ) := Nat.cast_pos.mpr (hpos u)
      simp only [↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hsq : √(G₀.deg u : ℝ) * √(G₀.deg u : ℝ) = (G₀.deg u : ℝ) :=
        Real.mul_self_sqrt hu_pos.le
      have hinv : (√(G₀.deg u : ℝ))⁻¹ * (√(G₀.deg u : ℝ))⁻¹ = (G₀.deg u : ℝ)⁻¹ := by
        rw [← mul_inv, hsq]
      rw [hinv, mul_inv_cancel₀ hu_pos.ne']
    · intro w _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [huv, ↓reduceIte]
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun p _ => ?_
    by_cases hw : w = u
    · subst hw; simp [huv]
    · simp [hw]

/-- `blockExpMat` is symmetric whenever `0 < c`. -/
theorem blockExpMat_isSymm {n c : Nat} (hc : 0 < c) (G₀ : UndirGraph n)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (hpos : HasPosDeg G₀) :
    (blockExpMat G₀ H hpos).IsSymm := by
  ext ⟨v₁, p₁⟩ ⟨v₂, p₂⟩
  simp only [Matrix.transpose_apply, blockExpMat]
  by_cases h : v₁ = v₂
  · subst h
    simp only [↓reduceDIte]
    exact (portGraph_walkMat_isSymm hc (H (G₀.deg v₁) (hpos v₁))).apply p₁ p₂
  · have h' : v₂ ≠ v₁ := Ne.symm h
    simp only [h, h', ↓reduceDIte]

/-- `blockCompleteMat` is symmetric PSD. -/
theorem blockCompleteMat_isSymmPSD {n : Nat} (G₀ : UndirGraph n) :
    IsSymmPSD (blockCompleteMat G₀) := by
  have hsymm : (blockCompleteMat G₀).IsSymm := by
    ext ⟨v₁, p₁⟩ ⟨v₂, p₂⟩
    simp only [Matrix.transpose_apply, blockCompleteMat]
    by_cases h : v₁ = v₂
    · subst h; simp
    · simp [h, Ne.symm h]
  refine ⟨hsymm, fun x => ?_⟩
  have hsum : quadForm (blockCompleteMat G₀) x =
      ∑ v : Fin n, quadForm (completeWalkMat (G₀.deg v)) (fun p => x ⟨v, p⟩) := by
    unfold quadForm bilinForm blockCompleteMat completeWalkMat
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hinner : ∀ p : Fin (G₀.deg v),
        ∑ e₂ : Dart G₀, x ⟨v, p⟩ * (if v = e₂.1 then (1 : ℝ) / (G₀.deg v : ℝ) else 0) * x e₂ =
        ∑ q : Fin (G₀.deg v), x ⟨v, p⟩ * ((1 : ℝ) / (G₀.deg v : ℝ)) * x ⟨v, q⟩ := by
      intro p
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
  rw [hsum]
  exact Finset.sum_nonneg fun v _ => (completeWalkMat_isSymmPSD (G₀.deg v)).2 _

/-- Block-diagonal spectral approximation on `Dart G₀`:
if every `H (G₀.deg v)` is a `lam`-expander (`0 ≤ lam`, `0 < c`), then
`I - Btilde ≈_lam I - Jtilde`. -/
theorem blockExpMat_spectralApprox {n c : Nat} (hc : 0 < c) (G₀ : UndirGraph n)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (hpos : HasPosDeg G₀) {lam : ℝ} (hlam : 0 ≤ lam)
    (hH : ∀ (d : Nat) (hd : 1 ≤ d), IsSpectral (portGraphToLabelled (H d hd)) lam) :
    SpectralApprox lam (1 - blockExpMat G₀ H hpos) (1 - blockCompleteMat G₀) := by
  have hB : ∀ x : Dart G₀ → ℝ,
      quadForm (1 - blockExpMat G₀ H hpos) x =
        ∑ v : Fin n,
          quadForm (1 - walkMat (portGraphToLabelled (H (G₀.deg v) (hpos v))))
            (fun p => x ⟨v, p⟩) := by
    intro x
    rw [quadForm_sub, quadForm_one]
    have h1 : ∑ e : Dart G₀, x e ^ 2 = ∑ v : Fin n, ∑ p : Fin (G₀.deg v), x ⟨v, p⟩ ^ 2 :=
      Fintype.sum_sigma _
    have h2 : quadForm (blockExpMat G₀ H hpos) x =
        ∑ v : Fin n,
          quadForm (walkMat (portGraphToLabelled (H (G₀.deg v) (hpos v)))) (fun p => x ⟨v, p⟩) := by
      unfold quadForm bilinForm blockExpMat
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_sigma, Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by rw [quadForm_sub, quadForm_one]
  have hJ : ∀ x : Dart G₀ → ℝ,
      quadForm (1 - blockCompleteMat G₀) x =
        ∑ v : Fin n, quadForm (1 - completeWalkMat (G₀.deg v)) (fun p => x ⟨v, p⟩) := by
    intro x
    rw [quadForm_sub, quadForm_one]
    have h1 : ∑ e : Dart G₀, x e ^ 2 = ∑ v : Fin n, ∑ p : Fin (G₀.deg v), x ⟨v, p⟩ ^ 2 :=
      Fintype.sum_sigma _
    have h2 : quadForm (blockCompleteMat G₀) x =
        ∑ v : Fin n, quadForm (completeWalkMat (G₀.deg v)) (fun p => x ⟨v, p⟩) := by
      unfold quadForm bilinForm blockCompleteMat completeWalkMat
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_sigma, Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by rw [quadForm_sub, quadForm_one]
  intro x
  rw [hB x, hJ x, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun v _ => ?_
    exact ((lemma2_4_portGraph_iff (hpos v) hc (H (G₀.deg v) (hpos v)) hlam).mp
      (hH (G₀.deg v) (hpos v)) (fun p => x ⟨v, p⟩)).1
  · refine Finset.sum_le_sum fun v _ => ?_
    exact ((lemma2_4_portGraph_iff (hpos v) hc (H (G₀.deg v) (hpos v)) hlam).mp
      (hH (G₀.deg v) (hpos v)) (fun p => x ⟨v, p⟩)).2

/-- Helper: entry `(u, w)` of `adjMat` for `branchRot` (`b = false` gives `G₀`, `b = true` gives `G₁`). -/
private theorem card_branchRot_eq_adjMat {n : Nat} (G₀ G₁ : UndirGraph n)
    (hdeg : ∀ v, G₀.deg v = G₁.deg v) (b : Bool) (w u : Fin n) :
    ((Finset.univ.filter fun p : Fin (G₀.deg w) =>
        (branchRot G₀ G₁ hdeg b ⟨w, p⟩).1 = u).card : ℝ) =
      if b then adjMat G₁ w u else adjMat G₀ w u := by
  cases b
  · rfl
  · simp only [↓reduceIte, adjMat]
    norm_cast
    refine Finset.card_bij (fun p _ => p.cast (hdeg w))
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp)
      (fun p₁ _ p₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun q hq => ⟨q.cast (hdeg w).symm, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        simpa [branchRot] using hq, by ext; rfl⟩)

/-- Exact matrix identity for the true product branch `b`:
`Wᵀ * (R_b * Jtilde * R_{!b}) * W = M_b * M_{!b}`. -/
theorem lift_branch_complete_eq_mul {n : Nat} (G₀ G₁ : UndirGraph n)
    (hdeg : ∀ v, G₀.deg v = G₁.deg v) (hpos : HasPosDeg G₀) (b : Bool) :
    (liftMat G₀)ᵀ * (branchPermMat G₀ G₁ hdeg b * blockCompleteMat G₀ *
      branchPermMat G₀ G₁ hdeg (!b)) * liftMat G₀ =
      (if b then normWalkMat G₁ else normWalkMat G₀) *
      (if b then normWalkMat G₀ else normWalkMat G₁) := by
  ext u v
  -- Compute `(R_b * W) e u = (if (branchRot b e).1 = u then (√d_u)⁻¹ else 0)`
  have hRW : ∀ (c : Bool) (e : Dart G₀) (x : Fin n),
      (branchPermMat G₀ G₁ hdeg c * liftMat G₀) e x =
        if (branchRot G₀ G₁ hdeg c e).1 = x then (√(G₀.deg x : ℝ))⁻¹ else 0 := by
    intro c e x
    simp only [Matrix.mul_apply, branchPermMat, liftMat]
    rw [Finset.sum_eq_single (branchRot G₀ G₁ hdeg c e)]
    · simp
    · intro e' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Rewrite LHS as `(R_b * W)ᵀ * Jtilde * (R_{!b} * W)`
  have hreassoc :
      (liftMat G₀)ᵀ * (branchPermMat G₀ G₁ hdeg b * blockCompleteMat G₀ *
        branchPermMat G₀ G₁ hdeg (!b)) * liftMat G₀ =
      (branchPermMat G₀ G₁ hdeg b * liftMat G₀)ᵀ * blockCompleteMat G₀ *
        (branchPermMat G₀ G₁ hdeg (!b) * liftMat G₀) := by
    rw [Matrix.transpose_mul, (branchPermMat_isSymm G₀ G₁ hdeg b).eq]
    simp [Matrix.mul_assoc]
  rw [hreassoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hRW]
  -- Collapse the double sum over `Dart G₀ × Dart G₀` onto vertex blocks `w : Fin n`
  have hLHS :
      ∑ e₂ : Dart G₀,
        (∑ e₁ : Dart G₀,
          (if (branchRot G₀ G₁ hdeg b e₁).1 = u then (√(G₀.deg u : ℝ))⁻¹ else 0) *
            blockCompleteMat G₀ e₁ e₂) *
          (if (branchRot G₀ G₁ hdeg (!b) e₂).1 = v then (√(G₀.deg v : ℝ))⁻¹ else 0) =
      ∑ w : Fin n,
        (if b then adjMat G₁ w u else adjMat G₀ w u) *
        (if b then adjMat G₀ w v else adjMat G₁ w v) /
          ((G₀.deg w : ℝ) * (√(G₀.deg u : ℝ) * √(G₀.deg v : ℝ))) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hinner : ∀ q : Fin (G₀.deg w),
        (∑ e₁ : Dart G₀,
          (if (branchRot G₀ G₁ hdeg b e₁).1 = u then (√(G₀.deg u : ℝ))⁻¹ else 0) *
            blockCompleteMat G₀ e₁ ⟨w, q⟩) =
        (if b then adjMat G₁ w u else adjMat G₀ w u) / ((G₀.deg w : ℝ) * √(G₀.deg u : ℝ)) := by
      intro q
      rw [Fintype.sum_sigma, Finset.sum_eq_single w]
      · simp only [blockCompleteMat, ↓reduceIte]
        have hstep : ∑ p : Fin (G₀.deg w),
            (if (branchRot G₀ G₁ hdeg b ⟨w, p⟩).1 = u then (√(G₀.deg u : ℝ))⁻¹ else 0) *
              ((1 : ℝ) / (G₀.deg w : ℝ)) =
            ((Finset.univ.filter fun p : Fin (G₀.deg w) =>
                (branchRot G₀ G₁ hdeg b ⟨w, p⟩).1 = u).card : ℝ) *
              ((√(G₀.deg u : ℝ))⁻¹ * ((1 : ℝ) / (G₀.deg w : ℝ))) := by
          rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hstep, card_branchRot_eq_adjMat]
        ring
      · intro w' _ hne; simp [blockCompleteMat, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum]
    have hsum_q :
        ∑ q : Fin (G₀.deg w),
          (if (branchRot G₀ G₁ hdeg (!b) ⟨w, q⟩).1 = v then (√(G₀.deg v : ℝ))⁻¹ else 0) =
        (if b then adjMat G₀ w v else adjMat G₁ w v) / √(G₀.deg v : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        card_branchRot_eq_adjMat]
      cases b <;> simp [div_eq_mul_inv]
    rw [hsum_q]
    ring
  rw [hLHS]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw_pos : (0 : ℝ) < (G₀.deg w : ℝ) := Nat.cast_pos.mpr (hpos w)
  have hsqw : √(G₀.deg w : ℝ) * √(G₀.deg w : ℝ) = (G₀.deg w : ℝ) := Real.mul_self_sqrt hw_pos.le
  have hden :
      (√(G₀.deg u : ℝ) * √(G₀.deg w : ℝ)) * (√(G₀.deg w : ℝ) * √(G₀.deg v : ℝ)) =
      (G₀.deg w : ℝ) * (√(G₀.deg u : ℝ) * √(G₀.deg v : ℝ)) := by
    linear_combination (√(G₀.deg u : ℝ) * √(G₀.deg v : ℝ)) * hsqw
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, normWalkMat_apply, (adjMat_isSymm G₀).apply w u]
    rw [← hdeg w, ← hdeg v, div_mul_div_comm, hden]
  · simp only [↓reduceIte, normWalkMat_apply, (adjMat_isSymm G₁).apply w u]
    rw [← hdeg u, ← hdeg w, div_mul_div_comm, hden]

/-- Exact matrix identity for the derandomized product `G₀ ⓢ_H G₁`:
`Wᵀ * ((1 / 2) • (R₀ * Btilde * R₁ + R₁ * Btilde * R₀)) * W = normWalkMat (derandProd G₀ G₁ hdeg H hpos)`. -/
theorem lift_derandProd_eq_normWalkMat {n c : Nat} (hc : 0 < c)
    (G₀ G₁ : UndirGraph n) (hdeg : ∀ v, G₀.deg v = G₁.deg v)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (hpos : HasPosDeg G₀) :
    (liftMat G₀)ᵀ *
      (((2 : ℝ)⁻¹) • (branchPermMat G₀ G₁ hdeg false * blockExpMat G₀ H hpos *
        branchPermMat G₀ G₁ hdeg true +
        branchPermMat G₀ G₁ hdeg true * blockExpMat G₀ H hpos *
        branchPermMat G₀ G₁ hdeg false)) *
      liftMat G₀ =
    normWalkMat (derandProd G₀ G₁ hdeg H hpos) := by
  -- Helper: compute entry `(u, v)` of `Wᵀ * (R_b * Btilde * R_{!b}) * W` as a dart count over `b`
  have hbranch_entry : ∀ (b : Bool) (u v : Fin n),
      ((liftMat G₀)ᵀ * (branchPermMat G₀ G₁ hdeg b * blockExpMat G₀ H hpos *
        branchPermMat G₀ G₁ hdeg (!b)) * liftMat G₀) u v =
      ((Finset.univ.filter fun ja : Fin (G₀.deg u) × Fin c =>
          (derandProdStep G₀ G₁ hdeg H hpos ⟨u, (ja.1, ja.2, b)⟩).1 = v).card : ℝ) /
        ((c : ℝ) * (√(G₀.deg u : ℝ) * √(G₀.deg v : ℝ))) := by
    intro b u v
    have hRW : ∀ (fl : Bool) (e : Dart G₀) (x : Fin n),
        (branchPermMat G₀ G₁ hdeg fl * liftMat G₀) e x =
          if (branchRot G₀ G₁ hdeg fl e).1 = x then (√(G₀.deg x : ℝ))⁻¹ else 0 := by
      intro fl e x
      simp only [Matrix.mul_apply, branchPermMat, liftMat]
      rw [Finset.sum_eq_single (branchRot G₀ G₁ hdeg fl e)]
      · simp
      · intro e' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hreassoc :
        (liftMat G₀)ᵀ * (branchPermMat G₀ G₁ hdeg b * blockExpMat G₀ H hpos *
          branchPermMat G₀ G₁ hdeg (!b)) * liftMat G₀ =
        (branchPermMat G₀ G₁ hdeg b * liftMat G₀)ᵀ * blockExpMat G₀ H hpos *
          (branchPermMat G₀ G₁ hdeg (!b) * liftMat G₀) := by
      rw [Matrix.transpose_mul, (branchPermMat_isSymm G₀ G₁ hdeg b).eq]
      simp [Matrix.mul_assoc]
    rw [hreassoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hRW]
    -- Collapse to sum over `w : Fin n`, `j₁ j₂ : Fin (G₀.deg w)`, and `a : Fin c`
    have hsum_eq :
        ∑ e₂ : Dart G₀,
          (∑ e₁ : Dart G₀,
            (if (branchRot G₀ G₁ hdeg b e₁).1 = u then (√(G₀.deg u : ℝ))⁻¹ else 0) *
              blockExpMat G₀ H hpos e₁ e₂) *
            (if (branchRot G₀ G₁ hdeg (!b) e₂).1 = v then (√(G₀.deg v : ℝ))⁻¹ else 0) =
        (∑ e₁ : Dart G₀, ∑ a : Fin c,
          if (branchRot G₀ G₁ hdeg b e₁).1 = u ∧
             (branchRot G₀ G₁ hdeg (!b)
               ⟨e₁.1, ((H (G₀.deg e₁.1) (hpos e₁.1)).rot (e₁.2, a)).1⟩).1 = v
          then (1 : ℝ) else 0) /
          ((c : ℝ) * (√(G₀.deg u : ℝ) * √(G₀.deg v : ℝ))) := by
      rw [Fintype.sum_sigma]
      have h1 : ∀ w : Fin n,
          ∑ q : Fin (G₀.deg w),
            (∑ e₁ : Dart G₀,
              (if (branchRot G₀ G₁ hdeg b e₁).1 = u then (√(G₀.deg u : ℝ))⁻¹ else 0) *
                blockExpMat G₀ H hpos e₁ ⟨w, q⟩) *
              (if (branchRot G₀ G₁ hdeg (!b) ⟨w, q⟩).1 = v then (√(G₀.deg v : ℝ))⁻¹ else 0) =
          (∑ p : Fin (G₀.deg w), ∑ a : Fin c,
            if (branchRot G₀ G₁ hdeg b ⟨w, p⟩).1 = u ∧
               (branchRot G₀ G₁ hdeg (!b)
                 ⟨w, ((H (G₀.deg w) (hpos w)).rot (p, a)).1⟩).1 = v
            then (1 : ℝ) else 0) /
            ((c : ℝ) * (√(G₀.deg u : ℝ) * √(G₀.deg v : ℝ))) := by
        intro w
        have hblock : ∀ q : Fin (G₀.deg w),
            (∑ e₁ : Dart G₀,
              (if (branchRot G₀ G₁ hdeg b e₁).1 = u then (√(G₀.deg u : ℝ))⁻¹ else 0) *
                blockExpMat G₀ H hpos e₁ ⟨w, q⟩) =
            ∑ p : Fin (G₀.deg w),
              (if (branchRot G₀ G₁ hdeg b ⟨w, p⟩).1 = u then (√(G₀.deg u : ℝ))⁻¹ else 0) *
                walkMat (portGraphToLabelled (H (G₀.deg w) (hpos w))) p q := by
          intro q
          rw [Fintype.sum_sigma, Finset.sum_eq_single w]
          · simp [blockExpMat]
          · intro w' _ hne; simp [blockExpMat, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hblock, Finset.sum_mul]
        rw [Finset.sum_comm]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hwm : ∀ q : Fin (G₀.deg w),
            walkMat (portGraphToLabelled (H (G₀.deg w) (hpos w))) p q =
              (∑ a : Fin c,
                if ((H (G₀.deg w) (hpos w)).rot (p, a)).1 = q then (1 : ℝ) else 0) / (c : ℝ) := by
          intro q
          unfold walkMat portGraphToLabelled PortGraph.stepPort avg
          rw [Fintype.card_fin]
        simp_rw [hwm]
        have hswap :
            ∑ q : Fin (G₀.deg w),
              (if (branchRot G₀ G₁ hdeg b ⟨w, p⟩).1 = u then (√(G₀.deg u : ℝ))⁻¹ else 0) *
                ((∑ a : Fin c, if ((H (G₀.deg w) (hpos w)).rot (p, a)).1 = q then (1 : ℝ) else 0) /
                  (c : ℝ)) *
                (if (branchRot G₀ G₁ hdeg (!b) ⟨w, q⟩).1 = v then (√(G₀.deg v : ℝ))⁻¹ else 0) =
            ∑ a : Fin c, ∑ q : Fin (G₀.deg w),
              (if ((H (G₀.deg w) (hpos w)).rot (p, a)).1 = q then
                ((if (branchRot G₀ G₁ hdeg b ⟨w, p⟩).1 = u then (√(G₀.deg u : ℝ))⁻¹ else 0) *
                 (if (branchRot G₀ G₁ hdeg (!b) ⟨w, q⟩).1 = v then (√(G₀.deg v : ℝ))⁻¹ else 0)) /
                  (c : ℝ)
              else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
        rw [hswap, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single ((H (G₀.deg w) (hpos w)).rot (p, a)).1]
        · simp only [↓reduceIte]
          by_cases h1u : (branchRot G₀ G₁ hdeg b ⟨w, p⟩).1 = u <;>
          by_cases h2v : (branchRot G₀ G₁ hdeg (!b)
              ⟨w, ((H (G₀.deg w) (hpos w)).rot (p, a)).1⟩).1 = v <;>
          simp only [h1u, h2v, and_self, and_false, false_and, ↓reduceIte] <;> ring
        · intro q _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      rw [← Finset.sum_div, ← Fintype.sum_sigma
        (fun e₁ : Dart G₀ => ∑ a : Fin c,
          if (branchRot G₀ G₁ hdeg b e₁).1 = u ∧
             (branchRot G₀ G₁ hdeg (!b)
               ⟨e₁.1, ((H (G₀.deg e₁.1) (hpos e₁.1)).rot (e₁.2, a)).1⟩).1 = v
          then (1 : ℝ) else 0)]
    rw [hsum_eq]
    congr 1
    -- Bijection between `(e₁, a)` with `(branchRot b e₁).1 = u` and `(j₀, a)` via `e₁ = branchRot b ⟨u, j₀⟩`
    have hcard_eq :
        (∑ e₁ : Dart G₀, ∑ a : Fin c,
          if (branchRot G₀ G₁ hdeg b e₁).1 = u ∧
             (branchRot G₀ G₁ hdeg (!b)
               ⟨e₁.1, ((H (G₀.deg e₁.1) (hpos e₁.1)).rot (e₁.2, a)).1⟩).1 = v
          then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun ja : Fin (G₀.deg u) × Fin c =>
          (derandProdStep G₀ G₁ hdeg H hpos ⟨u, (ja.1, ja.2, b)⟩).1 = v).card : ℝ) := by
      rw [← Fintype.sum_prod_type (fun ea : Dart G₀ × Fin c =>
            if (branchRot G₀ G₁ hdeg b ea.1).1 = u ∧
               (branchRot G₀ G₁ hdeg (!b)
                 ⟨ea.1.1, ((H (G₀.deg ea.1.1) (hpos ea.1.1)).rot (ea.1.2, ea.2)).1⟩).1 = v
            then (1 : ℝ) else 0), Finset.sum_boole]
      norm_cast
      refine Finset.card_bij
        (fun (ea : Dart G₀ × Fin c) (hea : ea ∈ Finset.univ.filter _) =>
          let h1 : (branchRot G₀ G₁ hdeg b ea.1).1 = u := (Finset.mem_filter.mp hea).2.1
          (h1 ▸ (branchRot G₀ G₁ hdeg b ea.1).2, ea.2))
        ?_ ?_ ?_
      · intro ⟨e₁, a⟩ hea
        have h := (Finset.mem_filter.mp hea).2
        have hdart : (⟨u, h.1 ▸ (branchRot G₀ G₁ hdeg b e₁).2⟩ : Dart G₀) =
            branchRot G₀ G₁ hdeg b e₁ := sigma_mk_cast _ h.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [derandProdStep]
        have hinv : branchRot G₀ G₁ hdeg b ⟨u, h.1 ▸ (branchRot G₀ G₁ hdeg b e₁).2⟩ = e₁ := by
          rw [hdart, branchRot_invol]
        change (fun d : Dart G₀ =>
            (branchRot G₀ G₁ hdeg (!b)
              ⟨d.1, ((H (G₀.deg d.1) (hpos d.1)).rot (d.2, a)).1⟩).1 = v)
          (branchRot G₀ G₁ hdeg b ⟨u, h.1 ▸ (branchRot G₀ G₁ hdeg b e₁).2⟩)
        rw [hinv]
        exact h.2
      · intro ⟨e₁, a₁⟩ hea₁ ⟨e₂, a₂⟩ hea₂ heq
        have h1 : (branchRot G₀ G₁ hdeg b e₁).1 = u := (Finset.mem_filter.mp hea₁).2.1
        have h2 : (branchRot G₀ G₁ hdeg b e₂).1 = u := (Finset.mem_filter.mp hea₂).2.1
        have hdart1 : (⟨u, h1 ▸ (branchRot G₀ G₁ hdeg b e₁).2⟩ : Dart G₀) =
            branchRot G₀ G₁ hdeg b e₁ := sigma_mk_cast _ h1
        have hdart2 : (⟨u, h2 ▸ (branchRot G₀ G₁ hdeg b e₂).2⟩ : Dart G₀) =
            branchRot G₀ G₁ hdeg b e₂ := sigma_mk_cast _ h2
        have hf : h1 ▸ (branchRot G₀ G₁ hdeg b e₁).2 = h2 ▸ (branchRot G₀ G₁ hdeg b e₂).2 :=
          congrArg Prod.fst heq
        have ha : a₁ = a₂ := congrArg Prod.snd heq
        have hrot : branchRot G₀ G₁ hdeg b e₁ = branchRot G₀ G₁ hdeg b e₂ := by
          rw [← hdart1, ← hdart2]; exact congrArg (Sigma.mk u) hf
        have he : e₁ = e₂ := by
          have hinv := congrArg (branchRot G₀ G₁ hdeg b) hrot
          rwa [branchRot_invol, branchRot_invol] at hinv
        exact Prod.ext he ha
      · rintro ⟨j₀, a⟩ hja
        have hja' := (Finset.mem_filter.mp hja).2
        dsimp only [derandProdStep] at hja'
        refine ⟨(branchRot G₀ G₁ hdeg b ⟨u, j₀⟩, a), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, branchRot_invol]
          exact hja'
        · apply Prod.ext
          · dsimp only
            have hinv := branchRot_invol G₀ G₁ hdeg b ⟨u, j₀⟩
            have hcast : ∀ (d : Dart G₀) (hd : d = ⟨u, j₀⟩) (hf : d.1 = u), hf ▸ d.2 = j₀ := by
              rintro _ rfl _; rfl
            exact hcast _ hinv _
          · rfl
    exact hcard_eq
  -- Combine `b = false` and `b = true` branches into `derandProd`
  ext u v
  have hsplit :
      ((liftMat G₀)ᵀ *
        (((2 : ℝ)⁻¹) • (branchPermMat G₀ G₁ hdeg false * blockExpMat G₀ H hpos *
          branchPermMat G₀ G₁ hdeg true +
          branchPermMat G₀ G₁ hdeg true * blockExpMat G₀ H hpos *
          branchPermMat G₀ G₁ hdeg false)) *
        liftMat G₀) u v =
      (2 : ℝ)⁻¹ *
        (((liftMat G₀)ᵀ * (branchPermMat G₀ G₁ hdeg false * blockExpMat G₀ H hpos *
            branchPermMat G₀ G₁ hdeg true) * liftMat G₀) u v +
         ((liftMat G₀)ᵀ * (branchPermMat G₀ G₁ hdeg true * blockExpMat G₀ H hpos *
            branchPermMat G₀ G₁ hdeg false) * liftMat G₀) u v) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    simp [Matrix.smul_apply, Matrix.add_apply]
  have hbf := hbranch_entry false u v
  have hbt := hbranch_entry true u v
  simp only [Bool.not_false, Bool.not_true] at hbf hbt
  rw [hsplit, hbf, hbt, normWalkMat_apply]
  -- Match total dart count of `derandProd` with sum of `b = false` and `b = true` counts
  have hcard_tot :
      adjMat (derandProd G₀ G₁ hdeg H hpos) u v =
        ((Finset.univ.filter fun ja : Fin (G₀.deg u) × Fin c =>
            (derandProdStep G₀ G₁ hdeg H hpos ⟨u, (ja.1, ja.2, false)⟩).1 = v).card : ℝ) +
        ((Finset.univ.filter fun ja : Fin (G₀.deg u) × Fin c =>
            (derandProdStep G₀ G₁ hdeg H hpos ⟨u, (ja.1, ja.2, true)⟩).1 = v).card : ℝ) := by
    unfold adjMat
    norm_cast
    have hbij :
        (Finset.univ.filter fun p : Fin ((derandProd G₀ G₁ hdeg H hpos).deg u) =>
            ((derandProd G₀ G₁ hdeg H hpos).rot ⟨u, p⟩).1 = v).card =
        (Finset.univ.filter fun jab : Fin (G₀.deg u) × Fin c × Bool =>
            (derandProdStep G₀ G₁ hdeg H hpos ⟨u, jab⟩).1 = v).card := by
      refine Finset.card_bij
        (fun p _ => (derandPortEquiv (G₀.deg u) c).symm p)
        (fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp)
        (fun p₁ _ p₂ _ h => (derandPortEquiv (G₀.deg u) c).symm.injective h)
        (fun jab hjab => ⟨derandPortEquiv (G₀.deg u) c jab,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := (Finset.mem_filter.mp hjab).2
            dsimp only [derandProd, mkUndirGraphEquiv]
            simpa [Equiv.symm_apply_apply] using h⟩, Equiv.symm_apply_apply _ _⟩)
    rw [hbij]
    have hbool :
        (Finset.univ.filter fun jab : Fin (G₀.deg u) × Fin c × Bool =>
            (derandProdStep G₀ G₁ hdeg H hpos ⟨u, jab⟩).1 = v).card =
        (Finset.univ.filter fun jab : Fin (G₀.deg u) × Fin c × Bool =>
            jab.2.2 = false ∧ (derandProdStep G₀ G₁ hdeg H hpos ⟨u, jab⟩).1 = v).card +
        (Finset.univ.filter fun jab : Fin (G₀.deg u) × Fin c × Bool =>
            jab.2.2 = true ∧ (derandProdStep G₀ G₁ hdeg H hpos ⟨u, jab⟩).1 = v).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext ⟨j, a, b⟩
        cases b <;> simp
      · refine Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.1] at h2; cases h2.1
    rw [hbool]
    congr 1
    · refine Finset.card_bij (fun jab _ => (jab.1, jab.2.1))
        (fun ⟨j, a, b⟩ h => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          rcases h with ⟨rfl, hv⟩; exact hv)
        (fun ⟨j₁, a₁, b₁⟩ h₁ ⟨j₂, a₂, b₂⟩ h₂ heq => by
          have hb1 := (Finset.mem_filter.mp h₁).2.1
          have hb2 := (Finset.mem_filter.mp h₂).2.1
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1 (Prod.ext heq.2 (hb1.trans hb2.symm)))
        (fun ⟨j, a⟩ h => ⟨(j, a, false), by simpa using h, rfl⟩)
    · refine Finset.card_bij (fun jab _ => (jab.1, jab.2.1))
        (fun ⟨j, a, b⟩ h => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          rcases h with ⟨rfl, hv⟩; exact hv)
        (fun ⟨j₁, a₁, b₁⟩ h₁ ⟨j₂, a₂, b₂⟩ h₂ heq => by
          have hb1 := (Finset.mem_filter.mp h₁).2.1
          have hb2 := (Finset.mem_filter.mp h₂).2.1
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1 (Prod.ext heq.2 (hb1.trans hb2.symm)))
        (fun ⟨j, a⟩ h => ⟨(j, a, true), by simpa using h, rfl⟩)
  rw [hcard_tot]
  dsimp only [derandProd, mkUndirGraphEquiv]
  have h2c_pos : (0 : ℝ) < (2 * c : ℝ) := by positivity
  have hsq2c : √(2 * c : ℝ) * √(2 * c : ℝ) = (2 * c : ℝ) := Real.mul_self_sqrt h2c_pos.le
  push_cast
  rw [Real.sqrt_mul h2c_pos.le, Real.sqrt_mul h2c_pos.le]
  have hden :
      √(2 * (c : ℝ)) * √(G₀.deg u : ℝ) * (√(2 * (c : ℝ)) * √(G₀.deg v : ℝ)) =
      2 * (c : ℝ) * (√(G₀.deg u : ℝ) * √(G₀.deg v : ℝ)) := by
    have hsq : √(2 * (c : ℝ)) * √(2 * (c : ℝ)) = 2 * (c : ℝ) := by
      exact Real.mul_self_sqrt (by positivity)
    calc √(2 * (c : ℝ)) * √(G₀.deg u : ℝ) * (√(2 * (c : ℝ)) * √(G₀.deg v : ℝ))
        = (√(2 * (c : ℝ)) * √(2 * (c : ℝ))) * (√(G₀.deg u : ℝ) * √(G₀.deg v : ℝ)) := by ring
      _ = 2 * (c : ℝ) * (√(G₀.deg u : ℝ) * √(G₀.deg v : ℝ)) := by rw [hsq]
  rw [hden]
  ring

/-- **Theorem 3.2 (MRSV '19 — Spectral Approximation of the Irregular Derandomized Product):**
Let `G₀, G₁ : UndirGraph n` have matching positive vertex degrees `∀ v, G₀.deg v = G₁.deg v`,
and let `H` be a uniform `c`-regular (`c > 0`) family of `λ`-spectral expanders (`0 ≤ λ`).
Then the irregular derandomized product `Gtilde = derandProd G₀ G₁ hdeg H hpos` satisfies
`I - M_{Gtilde} ≈_λ I - (1 / 2) * (M_{G₀} M_{G₁} + M_{G₁} M_{G₀})`. -/
theorem theorem3_2_derandProd_spectralApprox {n c : Nat} (hc : 0 < c)
    (G₀ G₁ : UndirGraph n) (hdeg : ∀ v, G₀.deg v = G₁.deg v)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (hpos : HasPosDeg G₀)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hH : ∀ (d : Nat) (hd : 1 ≤ d), IsSpectral (portGraphToLabelled (H d hd)) lam) :
    SpectralApprox lam
      (normLap (derandProd G₀ G₁ hdeg H hpos))
      (1 - ((2 : ℝ)⁻¹) • (normWalkMat G₀ * normWalkMat G₁ + normWalkMat G₁ * normWalkMat G₀)) := by
  set R₀ := branchPermMat G₀ G₁ hdeg false
  set R₁ := branchPermMat G₀ G₁ hdeg true
  set Btilde := blockExpMat G₀ H hpos
  set Jtilde := blockCompleteMat G₀
  have hR0_symm : R₀.IsSymm := branchPermMat_isSymm G₀ G₁ hdeg false
  have hR1_symm : R₁.IsSymm := branchPermMat_isSymm G₀ G₁ hdeg true
  have hB_symm : Btilde.IsSymm := blockExpMat_isSymm hc G₀ H hpos
  have hJ_symm : Jtilde.IsSymm := (blockCompleteMat_isSymmPSD G₀).1
  have hB_approx := blockExpMat_spectralApprox hc G₀ H hpos hlam hH
  have h1B_symm : (1 - Btilde).IsSymm := by
    ext e₁ e₂
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, eq_comm,
      hB_symm.apply]
  have h1J_symm : (1 - Jtilde).IsSymm := by
    ext e₁ e₂
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, eq_comm,
      hJ_symm.apply]
  have hdir : DirectedApprox lam (1 - Btilde) (1 - Jtilde) :=
    (lemma2_9_symm_directed_iff_spectral h1B_symm h1J_symm).mpr hB_approx
  -- Dart-space spectral approximation: `I - (1/2)(R₀ B R₁ + R₁ B R₀) ≈_λ I - (1/2)(R₀ J R₁ + R₁ J R₀)`
  have hdart_approx :
      SpectralApprox lam
        (1 - ((2 : ℝ)⁻¹) • (R₀ * Btilde * R₁ + R₁ * Btilde * R₀))
        (1 - ((2 : ℝ)⁻¹) • (R₀ * Jtilde * R₁ + R₁ * Jtilde * R₀)) := by
    rw [spectralApprox_iff_abs]
    intro v
    set x := R₀.mulVec v
    set y := R₁.mulVec v
    have habs := lemma2_7_directedApprox_abs hdir x y
    rw [symPart_eq_self h1J_symm] at habs
    -- `xᵀ (Jtilde - Btilde) y = (1/2) vᵀ (R₀ (J - B) R₁ + R₁ (J - B) R₀) v`
    have hdiff_eq :
        quadForm (1 - ((2 : ℝ)⁻¹) • (R₀ * Btilde * R₁ + R₁ * Btilde * R₀)) v -
        quadForm (1 - ((2 : ℝ)⁻¹) • (R₀ * Jtilde * R₁ + R₁ * Jtilde * R₀)) v =
        bilinForm ((1 - Btilde) - (1 - Jtilde)) x y := by
      have hmat : (1 - Btilde) - (1 - Jtilde) = Jtilde - Btilde := by
        ext e₁ e₂; simp [Matrix.sub_apply]
      rw [hmat]
      have hsym_quad : ∀ A : Matrix (Dart G₀) (Dart G₀) ℝ, A.IsSymm →
          quadForm (((2 : ℝ)⁻¹) • (R₀ * A * R₁ + R₁ * A * R₀)) v = bilinForm A x y := by
        intro A hA
        have htr : (R₁ * A * R₀)ᵀ = R₀ * A * R₁ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, hR0_symm.eq, hR1_symm.eq, hA.eq,
            Matrix.mul_assoc]
        have hq : quadForm (R₀ * A * R₁) v = bilinForm A x y := by
          unfold quadForm
          have h1 : R₀ * A * R₁ = R₀ᵀ * A * R₁ := by rw [hR0_symm.eq]
          rw [h1, bilinForm_conj]
        rw [quadForm_smul, quadForm_add, ← quadForm_transpose (R₁ * A * R₀), htr, hq]
        ring
      rw [quadForm_sub, quadForm_sub, hsym_quad Btilde hB_symm, hsym_quad Jtilde hJ_symm,
        bilinForm_sub]
      ring
    -- Use `0 ≤ (x - y)ᵀ Jtilde (x - y)` to bound `xᵀ (I - J) x + yᵀ (I - J) y ≤ 2 vᵀ (I - R₀ J R₁) v`
    have hJ_psd := (blockCompleteMat_isSymmPSD G₀).2 (x - y)
    have hJ_expand : quadForm Jtilde (x - y) =
        quadForm Jtilde x + quadForm Jtilde y - 2 * bilinForm Jtilde x y := by
      unfold quadForm
      rw [bilinForm_sub_left, bilinForm_sub_right, bilinForm_sub_right,
        bilinForm_symm hJ_symm y x]
      ring
    have hx_norm : quadForm 1 x = quadForm 1 v := by
      have h : quadForm 1 x = quadForm (R₀ᵀ * 1 * R₀) v := (quadForm_conj R₀ 1 v).symm
      rw [h, hR0_symm.eq, Matrix.mul_one, branchPermMat_sq]
    have hy_norm : quadForm 1 y = quadForm 1 v := by
      have h : quadForm 1 y = quadForm (R₁ᵀ * 1 * R₁) v := (quadForm_conj R₁ 1 v).symm
      rw [h, hR1_symm.eq, Matrix.mul_one, branchPermMat_sq]
    have hRHS_eq :
        quadForm (1 - ((2 : ℝ)⁻¹) • (R₀ * Jtilde * R₁ + R₁ * Jtilde * R₀)) v =
        quadForm 1 v - bilinForm Jtilde x y := by
      have htr : (R₁ * Jtilde * R₀)ᵀ = R₀ * Jtilde * R₁ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hR0_symm.eq, hR1_symm.eq, hJ_symm.eq,
          Matrix.mul_assoc]
      have hq : quadForm (R₀ * Jtilde * R₁) v = bilinForm Jtilde x y := by
        unfold quadForm
        have h1 : R₀ * Jtilde * R₁ = R₀ᵀ * Jtilde * R₁ := by rw [hR0_symm.eq]
        rw [h1, bilinForm_conj]
      rw [quadForm_sub, quadForm_smul, quadForm_add, ← quadForm_transpose (R₁ * Jtilde * R₀),
        htr, hq]
      ring
    rw [hdiff_eq, hRHS_eq]
    rw [quadForm_sub, quadForm_sub, hx_norm, hy_norm] at habs
    have hstep : quadForm 1 v - quadForm Jtilde x + (quadForm 1 v - quadForm Jtilde y) ≤
        2 * (quadForm 1 v - bilinForm Jtilde x y) := by linarith
    have hfinal : (lam / 2) * (quadForm 1 v - quadForm Jtilde x +
          (quadForm 1 v - quadForm Jtilde y)) ≤
        lam * (quadForm 1 v - bilinForm Jtilde x y) := by nlinarith
    exact habs.trans hfinal
  -- Project down via `W = liftMat G₀` (Proposition 2.2 Part 3)
  have hconj := prop2_2_conj (liftMat G₀) hdart_approx
  have hL_eq :
      (liftMat G₀)ᵀ * (1 - ((2 : ℝ)⁻¹) • (R₀ * Btilde * R₁ + R₁ * Btilde * R₀)) * liftMat G₀ =
      normLap (derandProd G₀ G₁ hdeg H hpos) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, liftMat_transpose_mul_self hpos,
      lift_derandProd_eq_normWalkMat hc G₀ G₁ hdeg H hpos]
    rfl
  have hR_eq :
      (liftMat G₀)ᵀ * (1 - ((2 : ℝ)⁻¹) • (R₀ * Jtilde * R₁ + R₁ * Jtilde * R₀)) * liftMat G₀ =
      1 - ((2 : ℝ)⁻¹) • (normWalkMat G₀ * normWalkMat G₁ + normWalkMat G₁ * normWalkMat G₀) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, liftMat_transpose_mul_self hpos,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    have hf := lift_branch_complete_eq_mul G₀ G₁ hdeg hpos false
    have ht := lift_branch_complete_eq_mul G₀ G₁ hdeg hpos true
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at hf ht
    rw [hf, ht]
  rwa [hL_eq, hR_eq] at hconj

/-- **Theorem 3.2 (Proportional-Degree Form):**
If `∀ v, G₀.deg v = k * G₁.deg v` (`0 < k`) and `HasPosDeg G₀`, then `derandProdProp` satisfies
`I - M_{G₀ ⓢ_H (k · G₁)} ≈_λ I - (1 / 2) * (M_{G₀} M_{G₁} + M_{G₁} M_{G₀})`. -/
theorem theorem3_2_derandProdProp_spectralApprox {n c k : Nat} (hc : 0 < c) (hk : 0 < k)
    (G₀ G₁ : UndirGraph n) (hdeg : ∀ v, G₀.deg v = k * G₁.deg v)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (hpos : HasPosDeg G₀)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hH : ∀ (d : Nat) (hd : 1 ≤ d), IsSpectral (portGraphToLabelled (H d hd)) lam) :
    SpectralApprox lam
      (normLap (derandProdProp G₀ G₁ hdeg H hpos))
      (1 - ((2 : ℝ)⁻¹) • (normWalkMat G₀ * normWalkMat G₁ + normWalkMat G₁ * normWalkMat G₀)) := by
  have h := theorem3_2_derandProd_spectralApprox hc G₀ (dupGraph k G₁) hdeg H hpos hlam hH
  rwa [dupGraph_normWalkMat hk G₁] at h

/-- **Irregular Derandomized Square Corollary (`G₀ = G₁ = G`):**
`I - M_{G ⓢ_H G} ≈_λ I - M_G ^ 2`. -/
theorem theorem3_2_derandSquare_spectralApprox {n c : Nat} (hc : 0 < c)
    (G : UndirGraph n) (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (hpos : HasPosDeg G)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hH : ∀ (d : Nat) (hd : 1 ≤ d), IsSpectral (portGraphToLabelled (H d hd)) lam) :
    SpectralApprox lam
      (normLap (derandProd G G (fun _ => rfl) H hpos))
      (1 - (normWalkMat G) ^ 2) := by
  have h := theorem3_2_derandProd_spectralApprox hc G G (fun _ => rfl) H hpos hlam hH
  have hhalf : ((2 : ℝ)⁻¹) • (normWalkMat G * normWalkMat G + normWalkMat G * normWalkMat G) =
      (normWalkMat G) ^ 2 := by
    rw [pow_two]
    ext u v
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rwa [hhalf] at h

end Theorem32

/-! ## Section 4: Lemma 4.1 — Squaring Preserves Spectral Approximation -/

section Lemma41

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Lemma 4.1 (MRSV '19, adapted from CCLPT — Standard `0 ≤ ε ≤ 1` Form):**
Let `N, Ntilde` be symmetric matrices such that `N` is PSD and `I - Ntilde ≈_ε I - N` with
`0 ≤ ε ≤ 1`. Then `I - Ntilde² ≈_ε I - N²`. -/
theorem lemma4_1_sq_approx {ε : ℝ} {Ntilde N : Matrix ι ι ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hNt : Ntilde.IsSymm) (hNpsd : IsSymmPSD N)
    (happrox : SpectralApprox ε (1 - Ntilde) (1 - N)) :
    SpectralApprox ε (1 - Ntilde ^ 2) (1 - N ^ 2) := by
  have hadd : SpectralApprox ε (1 + Ntilde) (1 + N) :=
    claimC_1_one_add_approx hε0 hNpsd.2 happrox
  have hblk : SpectralApprox ε (blockTwo Ntilde) (blockTwo N) :=
    claimC_2_blockTwo_approx hNt hNpsd.1 happrox hadd
  rw [pow_two, pow_two]
  intro x
  have h1m : 0 ≤ 1 - ε := by linarith
  have h1p : 0 ≤ 1 + ε := by linarith
  constructor
  · calc (1 - ε) * quadForm (1 - N * N) x
        ≤ (1 - ε) * quadForm (blockTwo N) (Sum.elim x (Ntilde.mulVec x)) :=
            mul_le_mul_of_nonneg_left (claimC_3_le hNpsd.1 x (Ntilde.mulVec x)) h1m
      _ ≤ quadForm (blockTwo Ntilde) (Sum.elim x (Ntilde.mulVec x)) :=
            (hblk (Sum.elim x (Ntilde.mulVec x))).1
      _ = quadForm (1 - Ntilde * Ntilde) x := claimC_3_eq_at_mulVec hNt x
  · calc quadForm (1 - Ntilde * Ntilde) x
        ≤ quadForm (blockTwo Ntilde) (Sum.elim x (N.mulVec x)) :=
            claimC_3_le hNt x (N.mulVec x)
      _ ≤ (1 + ε) * quadForm (blockTwo N) (Sum.elim x (N.mulVec x)) :=
            (hblk (Sum.elim x (N.mulVec x))).2
      _ = (1 + ε) * quadForm (1 - N * N) x := by rw [claimC_3_eq_at_mulVec hNpsd.1 x]

/-- **Lemma 4.1 (Contraction Form for Arbitrary `0 ≤ ε`):**
When `N` and `Ntilde` are symmetric contractions (`‖N‖ ≤ 1, ‖Ntilde‖ ≤ 1`), `I - Ntilde²` and
`I - N²` are PSD, so `I - Ntilde ≈_ε I - N` implies `I - Ntilde² ≈_ε I - N²` for ALL `0 ≤ ε`. -/
theorem lemma4_1_sq_approx_of_contraction {ε : ℝ} {Ntilde N : Matrix ι ι ℝ}
    (hε0 : 0 ≤ ε) (hNt : Ntilde.IsSymm) (hNpsd : IsSymmPSD N)
    (hNt_norm : ∀ v : ι → ℝ, quadForm (Ntilde * Ntilde) v ≤ quadForm 1 v)
    (hN_norm : ∀ v : ι → ℝ, quadForm (N * N) v ≤ quadForm 1 v)
    (happrox : SpectralApprox ε (1 - Ntilde) (1 - N)) :
    SpectralApprox ε (1 - Ntilde ^ 2) (1 - N ^ 2) := by
  by_cases hε1 : ε ≤ 1
  · exact lemma4_1_sq_approx hε0 hε1 hNt hNpsd happrox
  · push Not at hε1
    have hadd : SpectralApprox ε (1 + Ntilde) (1 + N) :=
      claimC_1_one_add_approx hε0 hNpsd.2 happrox
    have hblk : SpectralApprox ε (blockTwo Ntilde) (blockTwo N) :=
      claimC_2_blockTwo_approx hNt hNpsd.1 happrox hadd
    rw [pow_two, pow_two]
    intro x
    have hNt_psd : 0 ≤ quadForm (1 - Ntilde * Ntilde) x := by
      rw [quadForm_sub]; linarith [hNt_norm x]
    have hN_psd : 0 ≤ quadForm (1 - N * N) x := by
      rw [quadForm_sub]; linarith [hN_norm x]
    constructor
    · nlinarith
    · calc quadForm (1 - Ntilde * Ntilde) x
          ≤ quadForm (blockTwo Ntilde) (Sum.elim x (N.mulVec x)) :=
              claimC_3_le hNt x (N.mulVec x)
        _ ≤ (1 + ε) * quadForm (blockTwo N) (Sum.elim x (N.mulVec x)) :=
              (hblk (Sum.elim x (N.mulVec x))).2
        _ = (1 + ε) * quadForm (1 - N * N) x := by rw [claimC_3_eq_at_mulVec hNpsd.1 x]

end Lemma41

end PNP.MRSV19IrregularDerandSquaringCore
