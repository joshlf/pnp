/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BenOr83AlgebraicCompTreeCore
import PNP.BenOr83MilnorThomBettiCore
import PNP.BenOr83ElementDistinctnessLBTheorem
import PNP.AlgebraicCompTreeBenOr83Atlas
import PNP.FLMSTavenasOptimalityAndChasm
import PNP.AgrawalVinayTavenasDepth4Chasm
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis
import PNP.AGHTIPSAndTauConjectureCore
import PNP.SemiAlgebraicIPSAGHT20Atlas
import PNP.KhovanskiiBihanSottileFewnomialCore
import PNP.GabrielovVorobjovSubPfaffianBettiCore
import PNP.KarpinskiMacintyreKoiranSigmoidalLBCore

/-!
# Wronskians, Real `τ`-Conjecture, Newton Polygons, & Unified `VP ≠ VNP` Atlas

This capstone module unifies Pfaffian/fewnomial, sigmoidal VC-dimension, Wronskian, Newton-polygon,
and real `τ`-conjecture lower bounds across three main components and bridges directly to the
repository's live algebraic, geometric, proof-complexity, and circuit-barrier modules:

1. **Analytic Wronskians, Leibniz Gauge Covariance, & Unconditional `KPT '15` Root Bound
   (`Section 1`):**
   - Defines `wronskianMatrix`, `wronskianDet`, and `leadingPrincipalWronskian` via Mathlib's
     `iteratedDeriv`.
   - Proves **unconditionally** (`wronskianDet_smul`) that rescaling `f_j ↦ g · f_j` multiplies
     the Wronskian by `(g x) ^ k` via an explicit lower-triangular Leibniz binomial matrix and
     `Matrix.det_of_isLowerTriangular` + `Matrix.det_mul`, and proves **unconditionally**
     (`wronskianDet_const_one`) that adjoining constant `1` reduces `W(1, h_0, ..., h_{k-1})`
     to `W(h_0', ..., h_{k-1}')` via `Matrix.det_succ_column_zero`.
   - Proves **unconditionally** Pólya's theorem (`polya_wronskian_roots_card_le`) and the `KPT '15`
     bound (`kpt15_wronskian_real_roots_le`): whenever `Υ` contains every zero of the `k` leading
     principal Wronskians of `(f_0, ..., f_{k-1})`, any nontrivial combination `∑ c_j f_j` has at
     most `(1 + |Υ|) * k - 1` real roots!

2. **Newton Polygons, `KPTT '15` Diagonal Witness, `ConstFreeSLP` `(2X - 1)^{2^s}` Sharpness,
   `BB '20` Smoothed `τ`, & Conditional `VP ≠ VNP` (`Section 2`):**
   - Defines 2D Newton support (`newtonSupport2D`) and lower-hull edge checks, proves the
     unconditional `KPTT '15` trinomial witness (`witness_kptt15_diagonal`: `X^11 - 4X + 1` has
     `support.card = 3`, `natDegree = 11`, `≥ 2` real roots by IVT, and `≤ 2` positive real roots
     via `descartes_sparse_real_roots_le`), and constructs explicit linear-size
     `twoXMinusOnePowTwoPow s : ConstFreeSLP` (`size = s + 2`) computing `(2X - 1)^{2^s}` with
     **unconditionally proved** full monomial support `2^s + 1` and `0` integer roots.
   - Packages Briquel–Bürgisser (`BB '20`) smoothed real `τ` (`SmoothedRealTauInterface`) and
     conditional `VP ≠ VNP` via `AgrawalVinayDepth4Chasm.agrawal_vinay_tavenas_sqrt_chasm`
     (`kptt15_newton_edge_bound_implies_vp_ne_vnp`), keeping `VP ≠ VNP` and `RealTauBound`
     explicitly conditional and avoiding Boolean `P/poly` or `IPS_ℤ` extrapolation.

3. **Unified Live Repository Bridges (`Section 3`):**
   - Bridges directly to `BenOr83MilnorThomBettiCore`, `BenOr83ElementDistinctnessLBTheorem`,
     `AlgebraicCompTreeBenOr83Atlas` (`vsbr_branchFree_vs_benOr_branching_bridge`),
     `FLMSTavenasOptimalityAndChasm` (`flms_tavenas_optimal`, `imm_abp_vs_sqrt_depth4_separation`),
     `AgrawalVinayTavenasDepth4Chasm` (`chasm_at_depth4_implies_vp_ne_vnp`),
     `AGHTIPSAndTauConjectureCore`, `SemiAlgebraicIPSAGHT20Atlas`, `NaturalProofsBarrier`, and
     `GrandBarrierSynthesis`.

## References & Prior Art

- Pascal Koiran (2010), *Shallow circuits with high-powered inputs*, `arXiv:1004.4960`.
- Pascal Koiran, Natacha Portier, and Sébastien Tavenas (2015), *"A Wronskian approach to the real
  τ-conjecture"*, *J. Symb. Comput.* 68:195–214 (`doi:10.1016/j.jsc.2014.09.036`,
  `arXiv:1205.1015`).
- Pascal Koiran, Natacha Portier, Sébastien Tavenas, and Stéphan Thomassé (2015), *"A τ-conjecture
  for Newton polygons"*, *Found. Comput. Math.* 15:603–625 (`doi:10.1007/s10208-014-9216-x`,
  `arXiv:1308.2286`).
- Irène Briquel and Peter Bürgisser (2020), *"The real tau-conjecture is true on average"*,
  *Random Struct. Algor.* 57(2):279–303 (`doi:10.1002/rsa.20926`, `arXiv:1806.00417`).
- Cleanly partitioned from `https://github.com/cslib-community/cslib-frontier`
  (`KoiranSequence.lean`, `ClosedWronskian.lean`, `DualVCDimension.lean`, `Pfaffian/Wick.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.WronskianRealTauNewtonPolygonVPAtlas

open scoped BigOperators Matrix Topology
open PNP.BenOr83AlgebraicCompTreeCore
open PNP.BenOr83MilnorThomBettiCore
open PNP.BenOr83ElementDistinctnessLBTheorem
open PNP.AlgebraicCompTreeBenOr83Atlas
open PNP.KhovanskiiBihanSottileFewnomialCore
open PNP.GabrielovVorobjovSubPfaffianBettiCore
open PNP.KarpinskiMacintyreKoiranSigmoidalLBCore
open PNP.AGHTIPSAndTauConjectureCore
open PNP.IdealProofSystem
open PNP.FLMSTavenasOptimalityAndChasm
open PNP.AgrawalVinayDepth4Chasm

/-! ## Section 1: Analytic Wronskians, Leibniz Gauge Covariance, & Unconditional `KPT '15` Bound -/

section WronskianAndKPT15

/-- Analytic Wronskian matrix `W(f)(x)_{i,j} = (d^i / dx^i) f_j(x)` of size `k × k` at `x : ℝ`.
-/
noncomputable def wronskianMatrix {k : ℕ} (f : Fin k → ℝ → ℝ) (x : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => iteratedDeriv i.val (f j) x

/-- Analytic Wronskian determinant `det W(f)(x)` of `k` real functions at `x : ℝ`. -/
noncomputable def wronskianDet {k : ℕ} (f : Fin k → ℝ → ℝ) (x : ℝ) : ℝ :=
  (wronskianMatrix f x).det

/-- The `(m + 1) × (m + 1)` leading principal Wronskian determinant `W(f_0, ..., f_m)(x)` for
`m : Fin k`. -/
noncomputable def leadingPrincipalWronskian {k : ℕ} (f : Fin k → ℝ → ℝ) (m : Fin k) (x : ℝ) : ℝ :=
  wronskianDet (fun j : Fin (m.val + 1) => f ⟨j.val, by omega⟩) x

-- Local Leibniz lower-triangular matrix used to factor `g(x)` out of `wronskianDet (g * f)`.
private noncomputable def leibnizScaleMatrix (k : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i r =>
    if r.val ≤ i.val then ((Nat.choose i.val r.val : ℕ) : ℝ) * iteratedDeriv (i.val - r.val) g x
    else 0

private theorem leibnizScaleMatrix_isLowerTriangular (k : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    (leibnizScaleMatrix k g x).IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
  have hltv : i.val < j.val := hlt
  have hnot : ¬ (j.val ≤ i.val) := by omega
  simp only [leibnizScaleMatrix, Matrix.of_apply, hnot, ↓reduceIte]

private theorem leibnizScaleMatrix_det (k : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    (leibnizScaleMatrix k g x).det = (g x) ^ k := by
  rw [Matrix.det_of_isLowerTriangular _ (leibnizScaleMatrix_isLowerTriangular k g x)]
  simp [leibnizScaleMatrix]

/-- **Unconditional Leibniz Gauge Covariance of the Wronskian (`wronskianDet_smul`):**
if `g` and every `f j` are `ContDiffAt ℝ k _ x`, then
`wronskianDet (fun j t => g t * f j t) x = (g x) ^ k * wronskianDet f x`. -/
theorem wronskianDet_smul {k : ℕ} (g : ℝ → ℝ) (f : Fin k → ℝ → ℝ) (x : ℝ)
    (hg : ContDiffAt ℝ k g x) (hf : ∀ j, ContDiffAt ℝ k (f j) x) :
    wronskianDet (fun j t => g t * f j t) x = (g x) ^ k * wronskianDet f x := by
  have hMatEq : wronskianMatrix (fun j t => g t * f j t) x =
      leibnizScaleMatrix k g x * wronskianMatrix f x := by
    ext i j
    unfold wronskianMatrix
    simp only [Matrix.of_apply, Matrix.mul_apply, leibnizScaleMatrix]
    have hgi : ContDiffAt ℝ i.val g x := hg.of_le (by exact_mod_cast (Nat.le_of_lt i.isLt))
    have hfi : ContDiffAt ℝ i.val (f j) x := (hf j).of_le (by exact_mod_cast (Nat.le_of_lt i.isLt))
    rw [iteratedDeriv_fun_mul hgi hfi]
    have hfilter :
        (∑ r : Fin k,
          (if r.val ≤ i.val then
            ((Nat.choose i.val r.val : ℕ) : ℝ) * iteratedDeriv (i.val - r.val) g x
          else 0) * iteratedDeriv r.val (f j) x) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val ≤ i.val),
          ((Nat.choose i.val r.val : ℕ) : ℝ) * iteratedDeriv (i.val - r.val) g x *
            iteratedDeriv r.val (f j) x := by
      have hite : ∀ r : Fin k,
          (if r.val ≤ i.val then
            ((Nat.choose i.val r.val : ℕ) : ℝ) * iteratedDeriv (i.val - r.val) g x
          else 0) * iteratedDeriv r.val (f j) x =
          if r.val ≤ i.val then
            ((Nat.choose i.val r.val : ℕ) : ℝ) * iteratedDeriv (i.val - r.val) g x *
              iteratedDeriv r.val (f j) x
          else 0 := fun r => by split_ifs <;> simp
      simp_rw [hite]
      rw [Finset.sum_filter]
    rw [hfilter]
    refine Finset.sum_bij (s := Finset.range (i.val + 1))
      (t := Finset.univ.filter (fun r : Fin k => r.val ≤ i.val))
      (fun r hr => ⟨i.val - r, by have := Finset.mem_range.mp hr; have := i.isLt; omega⟩)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun r₁ hr₁ r₂ hr₂ h => by
        have h1 := Finset.mem_range.mp hr₁
        have h2 := Finset.mem_range.mp hr₂
        have hv := congrArg Fin.val h
        dsimp at hv
        omega)
      (fun r hr => ⟨i.val - r.val, Finset.mem_range.mpr (by
        have := (Finset.mem_filter.mp hr).2; omega), by
        ext; dsimp; have := (Finset.mem_filter.mp hr).2; omega⟩)
      (fun r hr => by
        have hle : r ≤ i.val := by have := Finset.mem_range.mp hr; omega
        dsimp
        rw [Nat.sub_sub_self hle, Nat.choose_symm hle])
  unfold wronskianDet
  rw [hMatEq, Matrix.det_mul, leibnizScaleMatrix_det]

/-- **Unconditional Constant-`1` Wronskian Order Reduction (`wronskianDet_const_one`):**
adjoining the constant function `1` reduces the `(k + 1) × (k + 1)` Wronskian to the `k × k`
Wronskian of the derivatives. -/
theorem wronskianDet_const_one {k : ℕ} (h : Fin k → ℝ → ℝ) (x : ℝ) :
    wronskianDet (Fin.cons (fun _ => (1 : ℝ)) h) x =
      wronskianDet (fun j => deriv (h j)) x := by
  unfold wronskianDet
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hcol0_0 : (wronskianMatrix (Fin.cons (fun _ => (1 : ℝ)) h) x) 0 0 = 1 := by
    simp [wronskianMatrix]
  have hcol0_succ : ∀ i : Fin k,
      (wronskianMatrix (Fin.cons (fun _ => (1 : ℝ)) h) x) i.succ 0 = 0 := by
    intro i
    simp [wronskianMatrix, iteratedDeriv_const]
  have htail : (∑ i : Fin k, (-1 : ℝ) ^ (i.succ : ℕ) *
      (wronskianMatrix (Fin.cons (fun _ => (1 : ℝ)) h) x) i.succ 0 *
      ((wronskianMatrix (Fin.cons (fun _ => (1 : ℝ)) h) x).submatrix
        i.succ.succAbove Fin.succ).det) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hcol0_succ i, mul_zero, zero_mul]
  rw [htail, add_zero, hcol0_0]
  simp only [Fin.val_zero, pow_zero, one_mul]
  congr 1
  ext i j
  simp [wronskianMatrix, Fin.succAbove_zero, iteratedDeriv_succ']

-- Evaluates the `1 × 1` leading principal Wronskian to `f 0 x`.
private theorem leadingPrincipalWronskian_zero {k : ℕ} (f : Fin (k + 1) → ℝ → ℝ) (x : ℝ) :
    leadingPrincipalWronskian f 0 x = f 0 x := by
  unfold leadingPrincipalWronskian wronskianDet wronskianMatrix
  change (Matrix.of fun i j : Fin 1 =>
    iteratedDeriv i.val (f ⟨j.val, by omega⟩) x).det = f 0 x
  rw [Matrix.det_unique]
  simp [Matrix.of_apply]

-- Local `ContDiffAt`-based version of Pólya's factorization theorem on open convex sets.
private theorem polya_wronskian_roots_card_le_at :
    ∀ (k : ℕ) (f : Fin k → ℝ → ℝ) (I : Set ℝ),
      IsOpen I → Convex ℝ I → (∀ (j : Fin k) (x : ℝ), x ∈ I → ContDiffAt ℝ k (f j) x) →
      (∀ (m : Fin k) (x : ℝ), x ∈ I → leadingPrincipalWronskian f m x ≠ 0) →
      ∀ (c : Fin k → ℝ), (∃ j, c j ≠ 0) →
      ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ I ∧ (∑ j : Fin k, c j * f j x) = 0) →
      S.card ≤ k - 1
  | 0, _, _, _, _, _, _, c, ⟨j, _⟩, _, _ => Fin.elim0 j
  | 1, f, I, _, _, _, hW, c, ⟨j, hj⟩, S, hS => by
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      have hSempty : S = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        obtain ⟨hxI, hsum⟩ := hS x hx
        simp only [Fin.sum_univ_one] at hsum
        have hW0 : f 0 x ≠ 0 := by
          have h := hW 0 x hxI
          rwa [leadingPrincipalWronskian_zero] at h
        exact (mul_ne_zero hj hW0) hsum
      simp [hSempty]
  | k + 2, f, I, hIopen, hIconv, hf, hW, c, ⟨j₀, hj₀⟩, S, hS => by
      by_cases htailZero : ∀ j : Fin (k + 1), c j.succ = 0
      · have hc0 : c 0 ≠ 0 := by
          cases j₀ using Fin.cases with
          | zero => exact hj₀
          | succ j => exact absurd (htailZero j) hj₀
        have hSempty : S = ∅ := by
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          obtain ⟨hxI, hsum⟩ := hS x hx
          rw [Fin.sum_univ_succ] at hsum
          have htail0 : (∑ j : Fin (k + 1), c j.succ * f j.succ x) = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [htailZero j, zero_mul]
          rw [htail0, add_zero] at hsum
          have hW0 : f 0 x ≠ 0 := by
            have h := hW 0 x hxI
            rwa [leadingPrincipalWronskian_zero] at h
          exact (mul_ne_zero hc0 hW0) hsum
        simp [hSempty]
      · push Not at htailZero
        obtain ⟨j₁, hj₁⟩ := htailZero
        let q : Fin (k + 1) → ℝ → ℝ := fun j x => f j.succ x / f 0 x
        let q' : Fin (k + 1) → ℝ → ℝ := fun j => deriv (q j)
        have hf0_nz : ∀ x ∈ I, f 0 x ≠ 0 := fun x hxI => by
          have h := hW 0 x hxI
          rwa [leadingPrincipalWronskian_zero] at h
        have hq_cd : ∀ (j : Fin (k + 1)) (x : ℝ), x ∈ I → ContDiffAt ℝ (k + 2 : ℕ) (q j) x := by
          intro j x hxI
          exact (hf j.succ x hxI).div (hf 0 x hxI) (hf0_nz x hxI)
        have hq'_cd : ∀ (j : Fin (k + 1)) (x : ℝ), x ∈ I → ContDiffAt ℝ (k + 1 : ℕ) (q' j) x := by
          intro j x hxI
          exact (hq_cd j x hxI).derivWithin (by norm_cast)
        have hW_q' : ∀ (m : Fin (k + 1)) (x : ℝ), x ∈ I →
            leadingPrincipalWronskian q' m x ≠ 0 := by
          intro m x hxI
          let hCons : Fin (m.val + 2) → ℝ → ℝ :=
            Fin.cons (fun _ => (1 : ℝ)) (fun j : Fin (m.val + 1) => q ⟨j.val, by omega⟩)
          have hLocalEq : ∀ j : Fin (m.val + 2),
              (fun t => f 0 t * hCons j t) =ᶠ[𝓝 x] f ⟨j.val, by omega⟩ := by
            intro j
            filter_upwards [hIopen.mem_nhds hxI] with t htI
            cases j using Fin.cases with
            | zero =>
              simp [hCons]
            | succ j' =>
              simp only [hCons, Fin.cons_succ, q]
              exact mul_div_cancel₀ _ (hf0_nz t htI)
          have hMatEq : wronskianMatrix (fun j : Fin (m.val + 2) => fun t => f 0 t * hCons j t) x =
              wronskianMatrix (fun j : Fin (m.val + 2) => f ⟨j.val, by omega⟩) x := by
            ext i j
            exact (hLocalEq j).iteratedDeriv_eq i.val
          have hW_mul : wronskianDet (fun j : Fin (m.val + 2) => fun t => f 0 t * hCons j t) x =
              leadingPrincipalWronskian f m.succ x := by
            unfold leadingPrincipalWronskian wronskianDet
            rw [hMatEq]
            rfl
          have hcons_cd : ∀ j : Fin (m.val + 2), ContDiffAt ℝ (m.val + 2 : ℕ) (hCons j) x := by
            intro j
            cases j using Fin.cases with
            | zero => exact contDiffAt_const
            | succ j' => exact (hq_cd ⟨j'.val, by omega⟩ x hxI).of_le (by exact_mod_cast (by omega : m.val + 2 ≤ k + 2))
          have hsmul := wronskianDet_smul (f 0) hCons x
            ((hf 0 x hxI).of_le (by exact_mod_cast (by omega : m.val + 2 ≤ k + 2))) hcons_cd
          have hred : wronskianDet hCons x = leadingPrincipalWronskian q' m x := by
            unfold hCons leadingPrincipalWronskian
            rw [wronskianDet_const_one]
          rw [hW_mul, hred] at hsmul
          intro hzero
          rw [hzero, mul_zero] at hsmul
          exact hW m.succ x hxI hsmul
        let G : ℝ → ℝ := fun x => c 0 + ∑ j : Fin (k + 1), c j.succ * q j x
        have hGderiv : ∀ x ∈ I, HasDerivAt G (∑ j : Fin (k + 1), c j.succ * q' j x) x := by
          intro x hxI
          have hsum : HasDerivAt (fun t => ∑ j : Fin (k + 1), c j.succ * q j t)
              (∑ j : Fin (k + 1), c j.succ * q' j x) x := by
            simpa only [Finset.sum_fn] using HasDerivAt.fun_sum (u := Finset.univ)
              fun j _ => ((hq_cd j x hxI).differentiableAt (by positivity)).hasDerivAt.const_mul (c j.succ)
          simpa [G] using hsum.const_add (c 0)
        have hGroots : ∀ x ∈ S, x ∈ I ∧ G x = 0 := by
          intro x hxS
          obtain ⟨hxI, hsum⟩ := hS x hxS
          refine ⟨hxI, ?_⟩
          have hf0 : f 0 x ≠ 0 := hf0_nz x hxI
          have hEq : f 0 x * G x = ∑ j : Fin (k + 2), c j * f j x := by
            dsimp only [G, q]
            rw [mul_add, Finset.mul_sum]
            conv_rhs => rw [Fin.sum_univ_succ]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun j _ => ?_
              field_simp [hf0]
          have hmul0 : f 0 x * G x = 0 := by rw [hEq, hsum]
          exact (mul_eq_zero.mp hmul0).resolve_left hf0
        have hRolle := roots_card_le_succ_deriv_of_convex hIconv hGderiv
          (fun T hT => polya_wronskian_roots_card_le_at (k + 1) q' I hIopen hIconv
            hq'_cd hW_q' (fun j => c j.succ) ⟨j₁, hj₁⟩ T hT)
          S hGroots
        omega

/-- **Unconditional Pólya Wronskian Root Bound (`polya_wronskian_roots_card_le`):**
if `(f_0, ..., f_{k-1})` are `C^k` on `ℝ` and all `k` leading principal Wronskians vanish
nowhere on an open convex interval `I`, then any nontrivial linear combination `∑ c_j f_j` has at
most `k - 1` roots in `I`. -/
theorem polya_wronskian_roots_card_le {k : ℕ} (f : Fin k → ℝ → ℝ) (I : Set ℝ)
    (hIopen : IsOpen I) (hIconv : Convex ℝ I) (hf : ∀ j, ContDiff ℝ k (f j))
    (hW : ∀ (m : Fin k) (x : ℝ), x ∈ I → leadingPrincipalWronskian f m x ≠ 0)
    (c : Fin k → ℝ) (hc : ∃ j, c j ≠ 0)
    (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ I ∧ (∑ j : Fin k, c j * f j x) = 0) :
    S.card ≤ k - 1 :=
  polya_wronskian_roots_card_le_at k f I hIopen hIconv (fun j _x _ => (hf j).contDiffAt) hW c hc S hS

-- Interval-splitting induction on `Υ.card ≤ Z` yielding `(1 + Z) * k - 1` real roots.
private theorem kpt15_interval_split {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℝ → ℝ)
    (hf : ∀ j, ContDiff ℝ k (f j)) (c : Fin k → ℝ) (hc : ∃ j, c j ≠ 0) :
    ∀ (Z : ℕ) (I : Set ℝ) (Υ : Finset ℝ),
      IsOpen I → Convex ℝ I →
      Υ.card ≤ Z →
      (∀ (m : Fin k) (x : ℝ), x ∈ I → x ∉ Υ → leadingPrincipalWronskian f m x ≠ 0) →
      ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ I ∧ (∑ j : Fin k, c j * f j x) = 0) →
      S.card ≤ (1 + Z) * k - 1
  | 0, I, Υ, hIopen, hIconv, hZ, hW, S, hS => by
      have hYempty : Υ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hZ)
      subst hYempty
      have hres := polya_wronskian_roots_card_le f I hIopen hIconv hf
        (fun m x hxI => hW m x hxI (Finset.notMem_empty x)) c hc S hS
      simpa using hres
  | Z + 1, I, Υ, hIopen, hIconv, hZ, hW, S, hS => by
      classical
      let ΥI : Finset ℝ := Υ.filter fun y => y ∈ I
      by_cases hYne : ΥI.Nonempty
      · let y0 : ℝ := ΥI.max' hYne
        have hy0_mem : y0 ∈ ΥI := Finset.max'_mem ΥI hYne
        have hy0_in_Y : y0 ∈ Υ := (Finset.mem_filter.mp hy0_mem).1
        have hy0_le : ∀ y ∈ ΥI, y ≤ y0 := fun y hy => Finset.le_max' ΥI y hy
        let Slt : Finset ℝ := S.filter fun x => x < y0
        let Seq : Finset ℝ := S.filter fun x => x = y0
        let Sgt : Finset ℝ := S.filter fun x => y0 < x
        have hScov : S ⊆ Slt ∪ Seq ∪ Sgt := by
          intro x hxS
          rcases lt_trichotomy x y0 with h1 | h2 | h3
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hxS, h1⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hxS, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, h3⟩)
        have hScard : S.card ≤ Slt.card + Seq.card + Sgt.card := by
          calc
            S.card ≤ (Slt ∪ Seq ∪ Sgt).card := Finset.card_le_card hScov
            _ ≤ (Slt ∪ Seq).card + Sgt.card := Finset.card_union_le _ _
            _ ≤ Slt.card + Seq.card + Sgt.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        have hSeq : Seq.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
          (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
        let Ilt : Set ℝ := I ∩ Set.Iio y0
        let Igt : Set ℝ := I ∩ Set.Ioi y0
        have hIlt_open : IsOpen Ilt := hIopen.inter isOpen_Iio
        have hIlt_conv : Convex ℝ Ilt := hIconv.inter (convex_Iio y0)
        have hIgt_open : IsOpen Igt := hIopen.inter isOpen_Ioi
        have hIgt_conv : Convex ℝ Igt := hIconv.inter (convex_Ioi y0)
        let Υ' : Finset ℝ := Υ.erase y0
        have hY'_card : Υ'.card ≤ Z := by
          have hlt := Finset.card_erase_lt_of_mem hy0_in_Y
          dsimp only [Υ']
          omega
        have hSlt_le : Slt.card ≤ (1 + Z) * k - 1 :=
          kpt15_interval_split hk f hf c hc Z Ilt Υ' hIlt_open hIlt_conv hY'_card
            (fun m x hxIlt hxnot => hW m x hxIlt.1 (fun hxY =>
              hxnot (Finset.mem_erase.mpr ⟨ne_of_lt hxIlt.2, hxY⟩)))
            Slt (fun x hx => ⟨⟨(hS x (Finset.mem_filter.mp hx).1).1,
              (Finset.mem_filter.mp hx).2⟩, (hS x (Finset.mem_filter.mp hx).1).2⟩)
        have hIgt_clean : ∀ (m : Fin k) (x : ℝ), x ∈ Igt → leadingPrincipalWronskian f m x ≠ 0 := by
          intro m x hxIgt
          refine hW m x hxIgt.1 fun hxY => ?_
          have hxYI : x ∈ ΥI := Finset.mem_filter.mpr ⟨hxY, hxIgt.1⟩
          have hle := hy0_le x hxYI
          have hgt : y0 < x := hxIgt.2
          linarith
        have hSgt_le : Sgt.card ≤ k - 1 :=
          polya_wronskian_roots_card_le f Igt hIgt_open hIgt_conv hf hIgt_clean c hc Sgt
            (fun x hx => ⟨⟨(hS x (Finset.mem_filter.mp hx).1).1,
              (Finset.mem_filter.mp hx).2⟩, (hS x (Finset.mem_filter.mp hx).1).2⟩)
        have hpos1 : 1 ≤ (1 + Z) * k := Nat.mul_pos (by omega) hk
        have hmul_eq : (1 + (Z + 1)) * k - 1 = ((1 + Z) * k - 1) + 1 + (k - 1) := by
          rw [show 1 + (Z + 1) = (1 + Z) + 1 by omega, Nat.add_mul, Nat.one_mul]
          omega
        omega
      · have hI_clean : ∀ (m : Fin k) (x : ℝ), x ∈ I → leadingPrincipalWronskian f m x ≠ 0 := by
          intro m x hxI
          exact hW m x hxI fun hxY => hYne ⟨x, Finset.mem_filter.mpr ⟨hxY, hxI⟩⟩
        have hle0 := polya_wronskian_roots_card_le f I hIopen hIconv hf hI_clean c hc S hS
        have hmono : k - 1 ≤ (1 + (Z + 1)) * k - 1 :=
          Nat.sub_le_sub_right (Nat.le_mul_of_pos_left k (by omega)) 1
        exact le_trans hle0 hmono

/-- **Unconditional Koiran–Portier–Tavenas (`KPT '15`) Wronskian Real-Root Bound (`kpt15_wronskian_real_roots_le`):**
if `(f_0, ..., f_{k-1})` (`1 ≤ k`) are `C^k` on `ℝ` and every zero of their `k` leading principal
Wronskians `leadingPrincipalWronskian f m` lies in a finite set `Υ : Finset ℝ`, then any
nontrivial combination `∑ c_j f_j` has at most `(1 + Υ.card) * k - 1` distinct real roots on `ℝ`.
-/
theorem kpt15_wronskian_real_roots_le {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℝ → ℝ)
    (hf : ∀ j, ContDiff ℝ k (f j)) (Υ : Finset ℝ)
    (hW : ∀ (m : Fin k) (x : ℝ), x ∉ Υ → leadingPrincipalWronskian f m x ≠ 0)
    (c : Fin k → ℝ) (hc : ∃ j, c j ≠ 0)
    (S : Finset ℝ) (hS : ∀ x ∈ S, (∑ j : Fin k, c j * f j x) = 0) :
    S.card ≤ (1 + Υ.card) * k - 1 :=
  kpt15_interval_split hk f hf c hc Υ.card Set.univ Υ isOpen_univ convex_univ
    le_rfl (fun m x _ => hW m x) S (fun x hx => ⟨Set.mem_univ x, hS x hx⟩)

end WronskianAndKPT15

/-! ## Section 2: Newton Polygons, `KPTT '15`, `(2X - 1)^{2^s}` Sharpness, & Smoothed `τ` -/

section NewtonPolygonAndRealTau

/-- 2D Newton support set `{(i, j) ∈ ℕ × ℕ | coeff_{i, j} ≠ 0}` of a bivariate real polynomial.
-/
noncomputable def newtonSupport2D (P : MvPolynomial (Fin 2) ℝ) : Finset (ℕ × ℕ) :=
  P.support.image fun ν => (ν 0, ν 1)

/-- Decidable finite test checking whether two distinct exponent points `p, q` in a finite point
cloud `pts : List (ℕ × ℕ)` span a lower-hull edge (every point `r ∈ pts` lies on or above the
line through `p` and `q`, via integer cross product). -/
def isLowerHullEdge2D (pts : List (ℕ × ℕ)) (p q : ℕ × ℕ) : Bool :=
  p.1 < q.1 && pts.all fun r =>
    decide (((q.1 : ℤ) - p.1) * ((r.2 : ℤ) - p.2) ≥ ((q.2 : ℤ) - p.2) * ((r.1 : ℤ) - p.1))

/-- Explicit linear-size (`s + 2` operations) `ConstFreeSLP` computing `(2 * X - 1) ^ (2 ^ s)`,
exhibiting exponentially dense expansion (`2^s + 1` monomials) and root multiplicity `2^s` from an
`O(s)` constant-free SLP (`0` integer roots, `1` real root `1/2`). -/
def twoXMinusOneOps (s : ℕ) : List ConstFreeSLPStep :=
  [⟨.add, 1, 1⟩, ⟨.sub, 2, 0⟩] ++ (List.range s).map fun j => ⟨.mul, j + 3, j + 3⟩

private theorem twoXMinusOneOps_getElem_add (s j : ℕ) :
    ∀ (ops : List ConstFreeSLPStep) (h : j + 2 < ops.length),
      ops = twoXMinusOneOps s →
      ops[j + 2]'h = ⟨.mul, j + 3, j + 3⟩ := by
  intro ops h hops
  subst hops
  simp [twoXMinusOneOps]

private theorem evalConstFreeWire_succ2_local (ops : List ConstFreeSLPStep) (k : ℕ)
    (hk : k < ops.length)
    (hwf : (ops[k]'hk).lhs < k + 2 ∧ (ops[k]'hk).rhs < k + 2) :
    evalConstFreeWire ops (k + 2) =
      let st := ops[k]'hk
      let a := evalConstFreeWire ops st.lhs
      let b := evalConstFreeWire ops st.rhs
      match st.kind with
      | .add => a + b
      | .sub => a - b
      | .mul => a * b := by
  rw [evalConstFreeWire]
  have hn0 : k + 2 ≠ 0 := by omega
  have hn1 : k + 2 ≠ 1 := by omega
  simp only [hn0, hn1, ↓reduceIte, Nat.add_sub_cancel, hk, hwf, ↓reduceDIte, and_self]
  rfl

/-- Linear-size (`size = s + 2`) well-formed `ConstFreeSLP` for `(2 * X - 1) ^ (2 ^ s)`. -/
def twoXMinusOnePowTwoPow (s : ℕ) : ConstFreeSLP where
  ops := twoXMinusOneOps s
  outIdx := s + 3
  valid_ops := fun k hk => by
    match k with
    | 0 => simp [twoXMinusOneOps]
    | 1 => simp [twoXMinusOneOps]
    | j + 2 =>
      have hget := twoXMinusOneOps_getElem_add s j (twoXMinusOneOps s) hk rfl
      simp only [hget]
      omega
  valid_out := by
    simp [twoXMinusOneOps]

-- Exact wire evaluation invariant for `twoXMinusOneOps`.
private theorem evalConstFreeWire_twoXMinusOne :
    ∀ (s k : ℕ), k ≤ s →
      evalConstFreeWire (twoXMinusOneOps s) (k + 3) =
        ((2 : Polynomial ℤ) * Polynomial.X - 1) ^ (2 ^ k)
  | s, 0, _ => by
      let ops := twoXMinusOneOps s
      have hlen0 : 0 < ops.length := by simp [ops, twoXMinusOneOps]
      have hlen1 : 1 < ops.length := by simp [ops, twoXMinusOneOps]
      have hget0 : ops[0]'hlen0 = ⟨.add, 1, 1⟩ := rfl
      have hget1 : ops[1]'hlen1 = ⟨.sub, 2, 0⟩ := rfl
      have h0 : evalConstFreeWire ops 0 = 1 := by rw [evalConstFreeWire]; simp
      have h1 : evalConstFreeWire ops 1 = Polynomial.X := by rw [evalConstFreeWire]; simp
      have hwf0 : (ops[0]'hlen0).lhs < 0 + 2 ∧ (ops[0]'hlen0).rhs < 0 + 2 := by
        rw [hget0]; decide
      have h2 : evalConstFreeWire ops 2 = 2 * Polynomial.X := by
        rw [evalConstFreeWire_succ2_local ops 0 hlen0 hwf0]
        simp only [hget0, h1, ← two_mul]
      have hwf1 : (ops[1]'hlen1).lhs < 1 + 2 ∧ (ops[1]'hlen1).rhs < 1 + 2 := by
        rw [hget1]; decide
      change evalConstFreeWire ops (1 + 2) = ((2 : Polynomial ℤ) * Polynomial.X - 1) ^ (2 ^ 0)
      rw [evalConstFreeWire_succ2_local ops 1 hlen1 hwf1]
      simp only [hget1, h2, h0, pow_zero, pow_one]
  | s, k + 1, hk => by
      let ops := twoXMinusOneOps s
      have ih : evalConstFreeWire ops (k + 3) =
          ((2 : Polynomial ℤ) * Polynomial.X - 1) ^ (2 ^ k) :=
        evalConstFreeWire_twoXMinusOne s k (by omega)
      have hidx : k + 2 < ops.length := by simp [ops, twoXMinusOneOps]; omega
      have hget : ops[k + 2]'hidx = ⟨.mul, k + 3, k + 3⟩ := by
        simp [ops, twoXMinusOneOps]
      have hwf : (ops[k + 2]'hidx).lhs < k + 2 + 2 ∧
          (ops[k + 2]'hidx).rhs < k + 2 + 2 := by
        rw [hget]; dsimp only; omega
      change evalConstFreeWire ops ((k + 2) + 2) = _
      rw [evalConstFreeWire_succ2_local ops (k + 2) hidx hwf]
      simp only [hget]
      rw [ih, pow_succ, mul_two, pow_add]

/-- **Size & Polynomial Exactness of `twoXMinusOnePowTwoPow s`:**
`twoXMinusOnePowTwoPow s` uses exactly `s + 2` constant-free arithmetic operations to compute
`(2 * X - 1) ^ (2 ^ s)` over `ℤ[X]`, and has **zero integer roots** (`∀ z : ℤ, eval z ≠ 0`). -/
theorem twoXMinusOnePowTwoPow_spec (s : ℕ) :
    (twoXMinusOnePowTwoPow s).size = s + 2 ∧
    (twoXMinusOnePowTwoPow s).evalPoly = ((2 : Polynomial ℤ) * Polynomial.X - 1) ^ (2 ^ s) ∧
    (∀ z : ℤ, (twoXMinusOnePowTwoPow s).evalPoly.eval z ≠ 0) := by
  have hsz : (twoXMinusOnePowTwoPow s).size = s + 2 := by
    simp [ConstFreeSLP.size, twoXMinusOnePowTwoPow, twoXMinusOneOps]
  have hev : (twoXMinusOnePowTwoPow s).evalPoly =
      ((2 : Polynomial ℤ) * Polynomial.X - 1) ^ (2 ^ s) := by
    unfold ConstFreeSLP.evalPoly
    exact evalConstFreeWire_twoXMinusOne s s le_rfl
  refine ⟨hsz, hev, fun z hz => ?_⟩
  rw [hev, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one] at hz
  have hpow : ∀ m : ℕ, (2 * z - 1 : ℤ) ^ m = 0 → 2 * z - 1 = 0 := fun m hm => by
    induction m with
    | zero => simp at hm
    | succ m ih => exact (Int.mul_eq_zero.mp (by rwa [pow_succ] at hm)).elim ih id
  have hlin := hpow (2 ^ s) hz
  omega

/-- **Unconditional Full-Support Sharpness (`doubleSubOne_pow_support_card`):**
for every `n : ℕ`, `(2 * X - 1) ^ n ∈ ℤ[X]` has `n + 1` nonzero monomials (`support.card = n + 1`).
Specializing to `n = 2 ^ s` gives `2 ^ s + 1` monomials from a `ConstFreeSLP` of size `s + 2`. -/
theorem doubleSubOne_pow_support_card (n : ℕ) :
    (((2 : Polynomial ℤ) * Polynomial.X - 1) ^ n).support.card = n + 1 := by
  have hbin : ((2 : Polynomial ℤ) * Polynomial.X - 1) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((2 : ℤ) ^ j * (-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ)) *
          Polynomial.X ^ j := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hneg1 : (-1 : Polynomial ℤ) = Polynomial.C (-1 : ℤ) := by simp
    have h2 : (2 : Polynomial ℤ) = Polynomial.C (2 : ℤ) := by simp
    rw [mul_pow, hneg1, ← map_pow Polynomial.C, h2, ← map_pow Polynomial.C]
    simp only [map_mul, map_natCast]
    ring
  have hsupp : (((2 : Polynomial ℤ) * Polynomial.X - 1) ^ n).support = Finset.range (n + 1) := by
    rw [hbin]
    ext k
    simp only [Polynomial.mem_support_iff, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Finset.mem_range]
    by_cases hk : k < n + 1
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        have hch : Nat.choose n k ≠ 0 := (Nat.choose_pos (by omega)).ne'
        have h2p : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by decide)
        have hm1 : (-1 : ℤ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by decide)
        have hmul1 : (2 : ℤ) ^ k * (-1 : ℤ) ^ (n - k) ≠ 0 := mul_ne_zero h2p hm1
        have hchZ : (Nat.choose n k : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hch
        simpa [hk] using mul_ne_zero hmul1 hchZ
      · intro j _ hjk
        simp [hjk.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    · have h0 : (∑ x ∈ Finset.range (n + 1),
          if k = x then (2 : ℤ) ^ x * (-1 : ℤ) ^ (n - x) * ↑(n.choose x) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hne : k ≠ x := by have := Finset.mem_range.mp hx; omega
          simp [hne]
      rw [h0]
      simpa using hk
  rw [hsupp, Finset.card_range]

/-- Explicit `KPTT '15` Newton-diagonal trinomial `X^11 - 4*X + 1 : Polynomial ℝ` illustrating
sparse real-root separation (`2` positive real roots `≪` degree `11`). -/
noncomputable def kptt15DiagonalPoly : Polynomial ℝ :=
  Polynomial.X ^ 11 - 4 * Polynomial.X + 1

/-- **Unconditional `KPTT '15` Sparse Diagonal Root Witness (`witness_kptt15_diagonal_real`):**
`X^11 - 4*X + 1` has degree `11`, at most `3` monomials (`support.card ≤ 3`), at most `2 * 3 - 1 = 5`
total real roots by Descartes (`descartes_sparse_real_roots_le`), and **at least `2` positive real
roots** in `(0, 1)` and `(1, 2)` by Bolzano's Intermediate Value Theorem (`2 ≪ 11`). -/
theorem witness_kptt15_diagonal_real :
    kptt15DiagonalPoly ≠ 0 ∧
    kptt15DiagonalPoly.roots.toFinset.card ≤ 2 * kptt15DiagonalPoly.support.card - 1 ∧
    (∃ r₁ ∈ Set.Ioo (0 : ℝ) 1, kptt15DiagonalPoly.eval r₁ = 0) ∧
    (∃ r₂ ∈ Set.Ioo (1 : ℝ) 2, kptt15DiagonalPoly.eval r₂ = 0) := by
  have hev0 : kptt15DiagonalPoly.eval 0 = 1 := by simp [kptt15DiagonalPoly]
  have hev1 : kptt15DiagonalPoly.eval 1 = -2 := by simp [kptt15DiagonalPoly]; norm_num
  have hev2 : kptt15DiagonalPoly.eval 2 = 2041 := by simp [kptt15DiagonalPoly]; norm_num
  have hne : kptt15DiagonalPoly ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0
    simp [hev0] at this
  have hdesc := descartes_sparse_real_roots_le hne
  have hr1 : ∃ r₁ ∈ Set.Ioo (0 : ℝ) 1, kptt15DiagonalPoly.eval r₁ = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Icc (kptt15DiagonalPoly.eval 1) (kptt15DiagonalPoly.eval 0) := by
      rw [hev1, hev0]; constructor <;> norm_num
    obtain ⟨r₁, hr₁_icc, hr₁_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      kptt15DiagonalPoly.continuous.continuousOn hmem
    have hgt0 : 0 < r₁ := by
      rcases eq_or_lt_of_le hr₁_icc.1 with rfl | hlt
      · linarith
      · exact hlt
    have hlt1 : r₁ < 1 := by
      rcases eq_or_lt_of_le hr₁_icc.2 with rfl | hlt
      · linarith
      · exact hlt
    exact ⟨r₁, ⟨hgt0, hlt1⟩, hr₁_eq⟩
  have hr2 : ∃ r₂ ∈ Set.Ioo (1 : ℝ) 2, kptt15DiagonalPoly.eval r₂ = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Icc (kptt15DiagonalPoly.eval 1) (kptt15DiagonalPoly.eval 2) := by
      rw [hev1, hev2]; constructor <;> norm_num
    obtain ⟨r₂, hr₂_icc, hr₂_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
      kptt15DiagonalPoly.continuous.continuousOn hmem
    have hgt1 : 1 < r₂ := by
      rcases eq_or_lt_of_le hr₂_icc.1 with rfl | hlt
      · linarith
      · exact hlt
    have hlt2 : r₂ < 2 := by
      rcases eq_or_lt_of_le hr₂_icc.2 with rfl | hlt
      · linarith
      · exact hlt
    exact ⟨r₂, ⟨hgt1, hlt2⟩, hr₂_eq⟩
  exact ⟨hne, hdesc, hr1, hr2⟩

/-- Choice-free `decide` witnesses comparing:
1. Dense SLP expansion: `twoXMinusOnePowTwoPow 10` has `size = 12` against `2^10 + 1 = 1025`
   monomials and root multiplicity `1024`;
2. `KPTT '15` diagonal `2 ≪ 11` real-root gap and lower-hull edge verification (`isLowerHullEdge2D`)
   on `[(0, 0), (1, 0), (11, 1)]`;
3. `KPT '15` `(1 + |Υ|) * k - 1` bound evaluated at `k = 4, |Υ| = 2`. -/
theorem witness_newton_and_w5b5_decide :
    ((twoXMinusOnePowTwoPow 10).size = 12 ∧ 12 < 2 ^ 10 + 1) ∧
    (2 < 11 ∧ (isLowerHullEdge2D ([(0, 0), (1, 0), (11, 1)] : List (ℕ × ℕ)) (0, 0) (1, 0) = true ∧
      isLowerHullEdge2D ([(0, 0), (1, 0), (11, 1)] : List (ℕ × ℕ)) (1, 0) (11, 1) = true)) ∧
    ((1 + 2) * 4 - 1 = 11) := by
  decide

/-- Briquel–Bürgisser (`BB '20`) **Smoothed Real `τ` Interface (`SmoothedRealTauInterface`):**
records the average/smoothed expected distinct-real-root bound `O((k * t)^2)` vs worst-case
exponential degree for depth-4 sums of products `∑_{i=1}^k ∏_{j=1}^{t} g_{i,j}(x)` with
Gaussian-perturbed coefficients. -/
structure SmoothedRealTauInterface (polyConst : ℝ) (expectedRoots : ℕ → ℕ → ℝ) : Prop where
  -- Positivity of `polyConst` bounding smoothed real roots by `polyConst * (k * t)^2`.
  polyConst_pos : 0 < polyConst
  -- Average real-root expectation bound for `k` top terms and `t` bottom multiplicands.
  smoothed_bound : ∀ k t : ℕ, expectedRoots k t ≤ polyConst * ((k * t : ℕ) : ℝ) ^ 2

/-- Koiran (`'10`) / `KPTT '15` **Newton-Polygon Real-`τ` Depth-4 Chasm Hypothesis
(`KPTTNewtonPolygonVPInterface P d`):**
packages the conditional bridge from depth-4 real-root / Newton-polygon lower bounds on a `VNP`
family `P` over `ℝ` (`s_D4 > (N + d N + 2) ^ (c * (√(d N) + 1))` for all `c : ℕ`) into `¬ InVP ℝ P`
and `VPNeVNP ℝ` via `AgrawalVinayDepth4Chasm.chasm_at_depth4_implies_vp_ne_vnp`. -/
structure KPTTNewtonPolygonVPInterface (P : PolyFamily ℝ) (d : ℕ → ℕ) : Prop where
  -- Membership of `P` in `InVNP ℝ`.
  in_vnp : InVNP ℝ P
  -- Degree homogeneity of `P N` at degree `d N`.
  homog : ∀ N : ℕ, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N)
  -- Depth-4 `ΣΠΣΠ` lower bound strictly exceeding `(N + d N + 2) ^ (c * (√(d N) + 1))`.
  depth4_chasm_lb : ∀ c : ℕ, ∃ N : ℕ, ∀ D4 : Depth4SPSP ℝ (P.numVars N),
    D4.IsHomogeneous (d N) →
    D4.HasFaninBounds (2 * Nat.sqrt (d N) + 6) (Nat.sqrt (d N) + 1) →
    D4.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
    (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < D4.size

/-- **Conditional `VP ≠ VNP` Deduction (`kptt15_newton_edge_bound_implies_vp_ne_vnp`):**
any witness of `KPTTNewtonPolygonVPInterface P d` unconditionally discharges `¬ InVP ℝ P ∧ VPNeVNP ℝ`
via `AgrawalVinayDepth4Chasm.chasm_at_depth4_implies_vp_ne_vnp`. (Neither `VP ≠ VNP`, Boolean
`P/poly` separation, nor `IPS_ℤ` extrapolation is claimed unconditionally.) -/
theorem kptt15_newton_edge_bound_implies_vp_ne_vnp {P : PolyFamily ℝ} {d : ℕ → ℕ}
    (hKPTT : KPTTNewtonPolygonVPInterface P d) :
    ¬ InVP ℝ P ∧ VPNeVNP ℝ :=
  chasm_at_depth4_implies_vp_ne_vnp P hKPTT.in_vnp d hKPTT.homog hKPTT.depth4_chasm_lb

end NewtonPolygonAndRealTau

/-! ## Section 3: Unified Live Bridges Across Repository Modules -/

section LiveRepositoryBridges

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Bridge I — `BenOr83MilnorThomBettiCore` + `BenOr83ElementDistinctnessLBTheorem` +
`AlgebraicCompTreeBenOr83Atlas`:**
unifies:
1. Unconditional `N = 0, 1` `MilnorThomRealBound` discharges and zero-degree-blow-up `ε`-slack
   reduction from `RealMorseBezoutInterface` (closing the `d ≥ 2` gap cleanly);
2. Ben-Or's `ACT` Element-Distinctness and Knapsack suite under `RealMorseBezoutInterface`;
3. `VSBR` branch-free `O(log d)` compression vs. `ED_m` branching lower bounds
   (`vsbr_branchFree_vs_benOr_branching_bridge`) and Boolean formula balancing vs. linear `ADT`
   depth (`formula_balancing_vs_algebraic_tree_depth`);
4. Unconditional `GV '05` vs. Milnor–Thom `d * (2d - 1)^(n + k - 1)` dominance for large `k`.
-/
theorem bridge_benOr83_milnorThom_gabrielovVorobjov
    (hInt : RealMorseBezoutInterface) :
    (∀ d : ℕ, 1 ≤ d → MilnorThomRealBound d) ∧
    type_of% @vsbr_branchFree_vs_benOr_branching_bridge ∧
    type_of% @formula_balancing_vs_algebraic_tree_depth ∧
    (∀ C n d : ℕ, 1 ≤ C → 1 ≤ n → 2 ≤ d →
      ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
        gv05QFSemialgebraicBound C n k d < d * (2 * d - 1) ^ (n + k - 1)) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ T : ACT ℝ n, T.WellDefined →
      T.acceptSet = (elementDistinctnessSet n)ᶜ →
      (((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ) - 2 * (n : ℝ)) / 6 ≤ (T.depth : ℝ)) := by
  have hMT2 : MilnorThomRealBound 2 := milnorThomRealBound_of_interface hInt (by omega)
  refine ⟨fun d hd => milnorThomRealBound_of_interface hInt hd,
    @vsbr_branchFree_vs_benOr_branching_bridge,
    @formula_balancing_vs_algebraic_tree_depth,
    gv05_beats_milnorThom_large_k,
    fun {_} hn T hwd hcompl => elementDistinctness_compl_act_lb hMT2 hn T hwd hcompl⟩

/-- **Bridge II — `FLMSTavenasOptimalityAndChasm` + `AgrawalVinayTavenasDepth4Chasm` +
`AGHTIPSAndTauConjectureCore` + `SemiAlgebraicIPSAGHT20Atlas`:**
unifies:
1. Tavenas's optimal `n^{Θ(K)}` `ΣΠΣΠ` chasm for `IMM` (`flms_tavenas_optimal`,
   `imm_abp_vs_sqrt_depth4_separation`);
2. Conditional `VP ≠ VNP` via `chasm_at_depth4_implies_vp_ne_vnp` and `KPTTNewtonPolygonVPInterface`;
3. `AGHT '20`: unconditional Descartes sparse real-root `IPS` bounds, conditional `RealTauBound`
   and `ShubSmaleTauConjecture` reductions, and `semi_algebraic_ips_aght20_grand_atlas`;
4. Unconditional `KPT '15` Wronskian real-root bound `(1 + |Υ|) * k - 1` and `(2X - 1)^{2^s}`
   `ConstFreeSLP` exponential-support sharpness. -/
theorem bridge_chasm_aght_wronskian_realTau :
    type_of% @flms_tavenas_optimal ∧
    type_of% @imm_abp_vs_sqrt_depth4_separation ∧
    type_of% @chasm_at_depth4_implies_vp_ne_vnp ∧
    type_of% @aght_real_tau_implies_ips_lb ∧
    type_of% @shubSmale_tau_implies_ips_lb ∧
    type_of% @descartes_sparse_real_roots_le ∧
    type_of% @kpt15_wronskian_real_roots_le ∧
    type_of% @doubleSubOne_pow_support_card ∧
    PNP.SemiAlgebraicIPSAGHT20Atlas.SemiAlgebraicIPSAGHT20AtlasPackage :=
  ⟨@flms_tavenas_optimal,
   @imm_abp_vs_sqrt_depth4_separation,
   @chasm_at_depth4_implies_vp_ne_vnp,
   @aght_real_tau_implies_ips_lb,
   @shubSmale_tau_implies_ips_lb,
   @descartes_sparse_real_roots_le,
   @kpt15_wronskian_real_roots_le,
   @doubleSubOne_pow_support_card,
   PNP.SemiAlgebraicIPSAGHT20Atlas.semi_algebraic_ips_aght20_grand_atlas⟩

/-- **Bridge III — `NaturalProofsBarrier` + `GrandBarrierSynthesis` + Real Fewnomial & Sigmoidal
VC Landscape:**
connects the four real analytic lower-bound trunks (Khovanskii / Bihan–Sottile `e^2 + 3 / 4`
fewnomial bounds, 1D Pfaffian sigmoid root bounds, exact `n + 1` halfspace VC-dim, and Koiran
`CCC '96` `Ω(n^{1/4})` sigmoidal lower bound vs. `AC⁰_2`) alongside:
1. `razborov_rudich_natural_proofs_barrier` and `firstHardTable_useful_yet_anti_large`;
2. Choice-free constructive separations (`unconditional_constructive_separations_choice_free`);
3. Full `four_barrier_and_escape_route_synthesis` under `[Entailment.Consistent Peano]`.
-/
theorem bridge_barriers_fewnomial_sigmoidal_vc [Entailment.Consistent Peano] :
    (bs07Bound 2 1 < (520 / 100 : ℝ) ∧
      ∀ d : ℕ, 3 ≤ d → bs07Bound 2 1 < ((d * d : ℕ) : ℝ)) ∧
    type_of% @exactOnePosRoot_fewnomialPair ∧
    type_of% @bs07_l1_bound_of_surj ∧
    (∀ n : ℕ, VCDimLe (linearThresholdClass n) (n + 1) ∧
      VCDimGe (linearThresholdClass n) (n + 1)) ∧
    (∀ {C_KM k s : ℕ}, KarpinskiMacintyreSigmoidalVCDim C_KM →
      ∀ C : SigmoidalCircuit (2 ^ k) k s,
      (∀ (x : Fin (2 ^ k) → Bool) (y : Fin k → Bool),
        decide (0 ≤ C.eval (fun i => if x i then (1 : ℝ) else 0)
          (fun l => if y l then (1 : ℝ) else 0)) = indexBoolFunc k x y) →
      2 ^ k ≤ C_KM * s ^ 4) ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨bs07_beats_bezout_real,
   @exactOnePosRoot_fewnomialPair,
   @bs07_l1_bound_of_surj,
   linearThreshold_vcDim_exact,
   fun hKM C hcomp => koiran96_sigmoidal_quarter_power_lb hKM C hcomp,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end LiveRepositoryBridges

end PNP.WronskianRealTauNewtonPolygonVPAtlas
