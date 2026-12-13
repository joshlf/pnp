/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Rank
import PNP.BoundedSlackGaussianRoundingCore
import PNP.GLMWZExtensionComplexityAndLogRankSep

/-!
# Bounded Integral Slack Matrices: Sub-Exponential Extension Complexity & `k`-Set-Packing

This module establishes the extension complexity and `k`-Set-Packing applications of
Dong and Rothvoss (*Polytopes with Bounded Integral Slack Matrices Have Sub-Exponential
Extension Complexity*, arXiv:2307.16159 / IPCO 2024, §4.3):

1. **Deterministic Communication Protocol -> Nonnegative Rank (`detComm_nat_to_hasNonnegRank`):**
   Every deterministic communication protocol `π : DetCommProtocol X Y Nat` of cost `c`
   induces an explicit rank-`(2 ^ c)` nonnegative factorization of the `{0, ..., Δ}` matrix (and
   of any nonnegative real scalar multiple thereof). Combining with
   `dr23_bounded_integral_cc_upper_bound` yields `dr23_bounded_integral_nonnegRank_ub`:
   `HasNonnegRank S (2 ^ dr23CCBound Δ (natMatRank M))`.
2. **Exact Yannakakis Converse (`hasNonnegRank_implies_lpExtension`):**
   For any nonempty polytope (`[Nonempty C]`), an exact nonnegative rank-`r` factorization
   `slackMatrix P = ∑ t : Fin r, vecMulVec (u t) (v t)` induces an LP extended formulation
   `LPExtension P r` of exact size `r` (avoiding `+ 2 |R|` inequality blowup and avoiding Farkas),
   via the finite-dimensional affine linear subspace `W_eq` of feasible `(Δx, Δy)` directions.
3. **Slack Rank Bound & Simplex Witness (`polytopeRep_slackMatrix_rank_le`, `simplexPolytope`):**
   Every `d`-dimensional `PolytopeRep R C d F` satisfies `(slackMatrix P).rank ≤ d + 1`.
   Moreover, `simplexPolytope d F` (`d ≥ 0`) has exact slack matrix `1` (`(d + 1) × (d + 1)`
   identity) and `(slackMatrix (simplexPolytope d F)).rank = d + 1 > d`, confirming that `d + 1`
   is sharp and refuting the naive `rank ≤ d` bound.
4. **Main Corollary & Sandwiched Polytopes (`dr23_corollary2_bounded_slack_extComplexity`,
   `dr23_lemma3_sandwiched_polytope`):**
   Every `d`-dimensional polytope whose slack matrix scales to `{0, ..., Δ}` admits an LP
   extension of size `2 ^ dr23CCBound Δ (d + 1) = 2^{O_Δ(√d · log d)}`, and likewise for
   sandwiched polytopes whose outer-inequality vs. inner-vertex cross-slack lies in `{0, ..., Δ}`.
5. **`k`-Set-Packing Application (`kSetPacking_sandwiched_extComplexity`):**
   Explicit `k`-Set-Packing polytope relaxation including element packing constraints, full
   box constraints `0 ≤ x_e ≤ 1`, and optional `Δ`-bounded valid cuts, admitting a
   `2^{O_Δ(√m · log m)}` sandwiched extended formulation.
-/

namespace PNP.BoundedSlackExtensionTheorem

open PNP.BoundedSlackRankAndProtocolCore
open PNP.BoundedSlackGaussianRoundingCore
open PNP.DeterministicQueryLiftingCore
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.GLMWZExtensionComplexityAndLogRankSep

/-! ## Section 1: Nonnegative Rank Algebra and Protocol-to-Nonnegative-Rank Reduction -/

/-- Padding a nonnegative rank-`r₁` factorization to any `r₂ ≥ r₁` by appending zero factors. -/
theorem hasNonnegRank_mono {X Y F : Type} [CommSemiring F] [Preorder F]
    {M : Matrix X Y F} {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) (h : HasNonnegRank M r₁) :
    HasNonnegRank M r₂ := by
  classical
  rcases h with ⟨u, v, hu, hv, hM⟩
  refine ⟨fun t x => if ht : t.1 < r₁ then u ⟨t.1, ht⟩ x else 0,
    fun t y => if ht : t.1 < r₁ then v ⟨t.1, ht⟩ y else 0, ?_, ?_, ?_⟩
  · intro t x
    by_cases ht : t.1 < r₁
    · simp only [eq_true ht, dite_true]; exact hu ⟨t.1, ht⟩ x
    · simp only [eq_false ht, dite_false]; exact le_rfl
  · intro t y
    by_cases ht : t.1 < r₁
    · simp only [eq_true ht, dite_true]; exact hv ⟨t.1, ht⟩ y
    · simp only [eq_false ht, dite_false]; exact le_rfl
  · ext x y
    rw [hM]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hsum : (∑ t : Fin r₂,
        (if ht : t.1 < r₁ then u ⟨t.1, ht⟩ x else 0) *
          (if ht : t.1 < r₁ then v ⟨t.1, ht⟩ y else 0)) =
        ∑ t : Fin r₂, if ht : t.1 < r₁ then u ⟨t.1, ht⟩ x * v ⟨t.1, ht⟩ y else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t.1 < r₁
      · simp only [eq_true ht, dite_true]
      · simp only [eq_false ht, dite_false, mul_zero]
    rw [hsum]
    let e : Fin r₁ ↪ Fin r₂ := Fin.castLEEmb hle
    have hsplit : (∑ t : Fin r₂, if ht : t.1 < r₁ then u ⟨t.1, ht⟩ x * v ⟨t.1, ht⟩ y else 0) =
        ∑ t : Fin r₁, u t x * v t y := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
      have hzero : ∑ t ∈ Finset.univ \ Finset.univ.map e,
          (if ht : t.1 < r₁ then u ⟨t.1, ht⟩ x * v ⟨t.1, ht⟩ y else 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hnot : t ∉ Finset.univ.map e := (Finset.mem_sdiff.mp ht).2
        have hnotlt : ¬ t.1 < r₁ := fun hlt =>
          hnot (Finset.mem_map.mpr ⟨⟨t.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [eq_false hnotlt, dite_false]
      have hmain : (∑ s : Fin r₁,
          if ht : (e s).1 < r₁ then u ⟨(e s).1, ht⟩ x * v ⟨(e s).1, ht⟩ y else 0) =
          ∑ s : Fin r₁, u s x * v s y := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have hs : (e s).1 < r₁ := s.isLt
        simp only [eq_true hs, dite_true]
        rfl
      rw [hzero, zero_add, hmain]
    exact hsplit.symm

/-- Entrywise sum of matrices of nonnegative ranks `r₁` and `r₂` has nonnegative rank
at most `r₁ + r₂`. -/
theorem hasNonnegRank_add {X Y F : Type} [CommSemiring F] [LE F]
    {M₁ M₂ : Matrix X Y F} {r₁ r₂ : Nat} (h₁ : HasNonnegRank M₁ r₁) (h₂ : HasNonnegRank M₂ r₂) :
    HasNonnegRank (M₁ + M₂) (r₁ + r₂) := by
  classical
  rcases h₁ with ⟨u₁, v₁, hu₁, hv₁, hM₁⟩
  rcases h₂ with ⟨u₂, v₂, hu₂, hv₂, hM₂⟩
  refine ⟨fun t x => if ht : t.1 < r₁ then u₁ ⟨t.1, ht⟩ x else u₂ ⟨t.1 - r₁, by omega⟩ x,
    fun t y => if ht : t.1 < r₁ then v₁ ⟨t.1, ht⟩ y else v₂ ⟨t.1 - r₁, by omega⟩ y, ?_, ?_, ?_⟩
  · intro t x
    by_cases ht : t.1 < r₁
    · simp only [eq_true ht, dite_true]; exact hu₁ ⟨t.1, ht⟩ x
    · simp only [eq_false ht, dite_false]; exact hu₂ _ x
  · intro t y
    by_cases ht : t.1 < r₁
    · simp only [eq_true ht, dite_true]; exact hv₁ ⟨t.1, ht⟩ y
    · simp only [eq_false ht, dite_false]; exact hv₂ _ y
  · ext x y
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [hM₁, hM₂]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      have ht : (Fin.castAdd r₂ t).1 < r₁ := t.isLt
      simp only [eq_true ht, dite_true]
      rfl
    · refine Finset.sum_congr rfl fun t _ => ?_
      have ht : ¬ (Fin.natAdd r₁ t).1 < r₁ := by simp
      simp only [eq_false ht, dite_false]
      congr 2 <;> exact Fin.ext (by simp)

/-- Scaling a matrix with `HasNonnegRank M r` by a nonnegative scalar `0 ≤ c` preserves
nonnegative rank `r`. -/
theorem hasNonnegRank_smul {X Y F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {M : Matrix X Y F} {r : Nat} (c : F) (hc : 0 ≤ c) (h : HasNonnegRank M r) :
    HasNonnegRank (c • M) r := by
  rcases h with ⟨u, v, hu, hv, hM⟩
  refine ⟨fun t x => c * u t x, v, fun t x => mul_nonneg hc (hu t x), hv, ?_⟩
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [hM]
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => (mul_assoc c (u t x) (v t y)).symm

private theorem detComm_rect_hasNonnegRank {X Y F : Type}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (π : DetCommProtocol X Y Nat) (Ax : X → Bool) (By : Y → Bool) :
    HasNonnegRank
      (Matrix.of fun x y => if Ax x = true ∧ By y = true then (π.eval x y : F) else 0)
      (2 ^ π.ccCost) := by
  induction π generalizing Ax By with
  | leaf out =>
      rw [show DetCommProtocol.ccCost (.leaf out : DetCommProtocol X Y Nat) = 0 from rfl,
        Nat.pow_zero]
      refine ⟨fun _ x => if Ax x = true then (out : F) else 0,
        fun _ y => if By y = true then 1 else 0, ?_, ?_, ?_⟩
      · intro _ x
        by_cases hx : Ax x = true
        · simp only [eq_true hx, ite_true]; exact Nat.cast_nonneg out
        · simp only [eq_false hx, ite_false]; exact le_rfl
      · intro _ y
        by_cases hy : By y = true
        · simp only [eq_true hy, ite_true]; exact zero_le_one
        · simp only [eq_false hy, ite_false]; exact le_rfl
      · ext x y
        simp only [Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
          Matrix.vecMulVec_apply, DetCommProtocol.eval]
        by_cases hx : Ax x = true <;> by_cases hy : By y = true
        · simp only [eq_true hx, eq_true hy, true_and, ite_true, mul_one]
        · simp only [eq_true hx, eq_false hy, and_false, ite_true, ite_false, mul_zero]
        · simp only [eq_false hx, eq_true hy, false_and, ite_false, zero_mul]
        · simp only [eq_false hx, eq_false hy, and_false, ite_false, zero_mul]
  | alice f l r ihl ihr =>
      let AxT : X → Bool := fun x => Ax x && f x
      let AxF : X → Bool := fun x => Ax x && !(f x)
      have hl := hasNonnegRank_mono
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left l.ccCost r.ccCost))
        (ihl AxF By)
      have hr := hasNonnegRank_mono
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right l.ccCost r.ccCost))
        (ihr AxT By)
      have hsum := hasNonnegRank_add hl hr
      have heq_rank : 2 ^ max l.ccCost r.ccCost + 2 ^ max l.ccCost r.ccCost =
          2 ^ (DetCommProtocol.alice f l r).ccCost := by
        simp only [DetCommProtocol.ccCost, Nat.pow_add, Nat.pow_one]
        ring
      rw [heq_rank] at hsum
      have hmat :
          (Matrix.of fun x y => if Ax x = true ∧ By y = true then
              ((DetCommProtocol.alice f l r).eval x y : F) else 0) =
            (Matrix.of fun x y => if AxF x = true ∧ By y = true then (l.eval x y : F) else 0) +
              (Matrix.of fun x y => if AxT x = true ∧ By y = true then (r.eval x y : F) else 0) := by
        ext x y
        simp only [Matrix.add_apply, Matrix.of_apply, DetCommProtocol.eval, AxF, AxT]
        by_cases h1 : Ax x = true <;> by_cases h2 : By y = true <;> by_cases h3 : f x = true <;>
          simp [h1, h2, h3]
      rw [hmat]
      exact hsum
  | bob g l r ihl ihr =>
      let ByT : Y → Bool := fun y => By y && g y
      let ByF : Y → Bool := fun y => By y && !(g y)
      have hl := hasNonnegRank_mono
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left l.ccCost r.ccCost))
        (ihl Ax ByF)
      have hr := hasNonnegRank_mono
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right l.ccCost r.ccCost))
        (ihr Ax ByT)
      have hsum := hasNonnegRank_add hl hr
      have heq_rank : 2 ^ max l.ccCost r.ccCost + 2 ^ max l.ccCost r.ccCost =
          2 ^ (DetCommProtocol.bob g l r).ccCost := by
        simp only [DetCommProtocol.ccCost, Nat.pow_add, Nat.pow_one]
        ring
      rw [heq_rank] at hsum
      have hmat :
          (Matrix.of fun x y => if Ax x = true ∧ By y = true then
              ((DetCommProtocol.bob g l r).eval x y : F) else 0) =
            (Matrix.of fun x y => if Ax x = true ∧ ByF y = true then (l.eval x y : F) else 0) +
              (Matrix.of fun x y => if Ax x = true ∧ ByT y = true then (r.eval x y : F) else 0) := by
        ext x y
        simp only [Matrix.add_apply, Matrix.of_apply, DetCommProtocol.eval, ByF, ByT]
        by_cases h1 : Ax x = true <;> by_cases h2 : By y = true <;> by_cases h3 : g y = true <;>
          simp [h1, h2, h3]
      rw [hmat]
      exact hsum

/-- Any deterministic communication protocol `π : DetCommProtocol X Y Nat` computing `M` with
cost at most `c` induces a nonnegative rank-`(2 ^ c)` factorization of `(fun x y => (M x y : F))`
over any linearly ordered field `F`. -/
theorem detComm_nat_to_hasNonnegRank {X Y F : Type}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {M : X → Y → Nat} {c : Nat} (hcc : HasCCCost M c) :
    HasNonnegRank (Matrix.of fun x y => (M x y : F)) (2 ^ c) := by
  rcases hcc with ⟨π, hcost, heval⟩
  have hrect := detComm_rect_hasNonnegRank (F := F) π (fun _ => true) (fun _ => true)
  have hmat :
      (Matrix.of fun x y => (M x y : F)) =
        Matrix.of (fun x y => if true = true ∧ true = true then (π.eval x y : F) else 0) := by
    ext x y
    simp only [Matrix.of_apply, and_self, ite_true, heval x y]
  rw [hmat]
  exact hasNonnegRank_mono (Nat.pow_le_pow_right (by decide : 0 < 2) hcost) hrect

/-- Explicit DR23 communication complexity / nonnegative-rank exponent `dr23CCBound Δ r`:
`O_Δ(√r · log r)` bits matching `dr23_bounded_integral_cc_upper_bound`. -/
def dr23CCBound (Δ r : Nat) : Nat :=
  40 * (dr23PhiCoeff Δ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) *
      Nat.sqrt r * Nat.clog 2 (r + 2) +
    160 * (dr23PhiCoeff Δ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) * Nat.clog 2 r +
    6 * Nat.clog 2 (Δ + 1)

/-- Monotonicity of `dr23CCBound Δ r` in the rank upper bound `r`. -/
theorem dr23CCBound_mono (Δ : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    dr23CCBound Δ r₁ ≤ dr23CCBound Δ r₂ := by
  dsimp only [dr23CCBound]
  have hsq : Nat.sqrt r₁ ≤ Nat.sqrt r₂ := Nat.sqrt_le_sqrt h
  have hc1 : Nat.clog 2 (r₁ + 2) ≤ Nat.clog 2 (r₂ + 2) := Nat.clog_mono_right 2 (by omega)
  have hc2 : Nat.clog 2 r₁ ≤ Nat.clog 2 r₂ := Nat.clog_mono_right 2 h
  gcongr

/-- **DR23 Bounded-Integral Nonnegative-Rank Upper Bound (`dr23_bounded_integral_nonnegRank_ub`):**
Any nonnegative real matrix `S = c • natToRealMat M` (`0 ≤ c`) whose integer entry matrix `M` lies
in `{0, ..., Δ}` has nonnegative rank at most `2 ^ dr23CCBound Δ (natMatRank M)`. -/
theorem dr23_bounded_integral_nonnegRank_ub {R C : Type} [Fintype R] [Fintype C]
    (M : R → C → Nat) (Δ : Nat) (hbd : ∀ i j, M i j ≤ Δ) (c : ℝ) (hc : 0 ≤ c) :
    HasNonnegRank (c • natToRealMat M) (2 ^ dr23CCBound Δ (natMatRank M)) := by
  have hcc := dr23_bounded_integral_cc_upper_bound M Δ hbd
  have hrk_nat : HasNonnegRank (Matrix.of fun i j => (M i j : ℝ))
      (2 ^ dr23CCBound Δ (natMatRank M)) :=
    detComm_nat_to_hasNonnegRank hcc
  have hmat_eq : (Matrix.of fun i j => (M i j : ℝ)) = natToRealMat M := by
    ext i j; rfl
  rw [hmat_eq] at hrk_nat
  exact hasNonnegRank_smul c hc hrk_nat

/-! ## Section 2: Exact Yannakakis Converse (`HasNonnegRank` -> `LPExtension` of Exact Size `r`) -/

private theorem fin_linear_eval {F : Type} [Field F] {k : Nat}
    (f : (Fin k → F) →ₗ[F] F) (z : Fin k → F) :
    f z = vecDot (fun l => f (Pi.single l 1)) z := by
  have hz : z = ∑ l : Fin k, z l • Pi.single l (1 : F) := by
    ext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single m]
    · simp
    · intro l _ hl
      simp [hl.symm]
    · intro hm
      exact False.elim (hm (Finset.mem_univ m))
  conv_lhs => rw [hz, map_sum]
  dsimp only [vecDot]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- **Exact Yannakakis Converse (`hasNonnegRank_implies_lpExtension`):**
For any polytope representation `P : PolytopeRep R C d F` with `[Nonempty C]`, any exact
nonnegative rank-`r` factorization of `slackMatrix P` yields a valid extended formulation
`LPExtension P r` with **exact** inequality count `r` (zero `+ 2 |R|` overhead, zero Farkas),
via the finite-dimensional affine linear subspace
`W_eq = {(Δx, Δy) ∈ F^d × F^r | ∀ i, ⟨a_i, Δx⟩ + ∑_t u_{t,i} Δy_t = 0}`. -/
theorem hasNonnegRank_implies_lpExtension {R C : Type} {d r : Nat} {F : Type}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (P : PolytopeRep R C d F) [Nonempty C]
    (hrk : HasNonnegRank (slackMatrix P) r) :
    Nonempty (LPExtension P r) := by
  classical
  let j₀ : C := Classical.arbitrary C
  rcases hrk with ⟨u, v, hu, hv, hfact⟩
  let W_eq : Submodule F ((Fin d → F) × (Fin r → F)) :=
    { carrier := {p | ∀ i : R, vecDot (P.lhs i) p.1 + ∑ t : Fin r, u t i * p.2 t = 0}
      zero_mem' := fun i => by
        simp only [Prod.fst_zero, Prod.snd_zero]
        have hdot0 : vecDot (P.lhs i) (0 : Fin d → F) = 0 := by
          dsimp only [vecDot]
          simp
        rw [hdot0, zero_add]
        exact Finset.sum_eq_zero fun t _ => mul_zero _
      add_mem' := fun {p q} hp hq i => by
        have hdot_add : vecDot (P.lhs i) (p.1 + q.1) =
            vecDot (P.lhs i) p.1 + vecDot (P.lhs i) q.1 := by
          dsimp only [vecDot]
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        have hsum_add : ∑ t : Fin r, u t i * (p.2 + q.2) t =
            (∑ t : Fin r, u t i * p.2 t) + ∑ t : Fin r, u t i * q.2 t := by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [Prod.fst_add, Prod.snd_add, hdot_add, hsum_add]
        calc (vecDot (P.lhs i) p.1 + vecDot (P.lhs i) q.1) +
              ((∑ t : Fin r, u t i * p.2 t) + ∑ t : Fin r, u t i * q.2 t)
            = (vecDot (P.lhs i) p.1 + ∑ t : Fin r, u t i * p.2 t) +
                (vecDot (P.lhs i) q.1 + ∑ t : Fin r, u t i * q.2 t) := by ring
          _ = 0 + 0 := by rw [hp i, hq i]
          _ = 0 := add_zero 0
      smul_mem' := fun c {p} hp i => by
        have hdot_smul : vecDot (P.lhs i) (c • p.1) = c * vecDot (P.lhs i) p.1 := by
          dsimp only [vecDot]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        have hsum_smul : ∑ t : Fin r, u t i * (c • p.2) t =
            c * ∑ t : Fin r, u t i * p.2 t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [Prod.smul_fst, Prod.smul_snd, hdot_smul, hsum_smul, ← mul_add, hp i, mul_zero] }
  let k : Nat := Module.finrank F W_eq
  let b := Module.finBasis F W_eq
  let e : (Fin k → F) ≃ₗ[F] W_eq := b.equivFun.symm
  let L : (Fin k → F) →ₗ[F] ((Fin d → F) × (Fin r → F)) := W_eq.subtype.comp e.toLinearMap
  let projRow : Fin d → Fin k → F := fun a l => (L (Pi.single l 1)).1 a
  let projShift : Fin d → F := P.verts j₀
  let A_Q : Fin r → Fin k → F := fun t l => -((L (Pi.single l 1)).2 t)
  let b_Q : Fin r → F := fun t => v t j₀
  have hproj_eval : ∀ (z : Fin k → F) (a : Fin d), vecDot (projRow a) z = (L z).1 a := by
    intro z a
    let fa : (Fin k → F) →ₗ[F] F := (LinearMap.proj a).comp ((LinearMap.fst F _ _).comp L)
    exact (fin_linear_eval fa z).symm
  have hAQ_eval : ∀ (z : Fin k → F) (t : Fin r), vecDot (A_Q t) z = -((L z).2 t) := by
    intro z t
    let ft : (Fin k → F) →ₗ[F] F := -((LinearMap.proj t).comp ((LinearMap.snd F _ _).comp L))
    exact (fin_linear_eval ft z).symm
  have hslack_fact : ∀ (i : R) (j : C),
      P.rhs i - vecDot (P.lhs i) (P.verts j) = ∑ t : Fin r, u t i * v t j := by
    intro i j
    have hij := congrArg (fun M : Matrix R C F => M i j) hfact
    simpa only [slackMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] using hij
  refine ⟨{
    dimQ := k
    A_Q := A_Q
    b_Q := b_Q
    projRow := projRow
    projShift := projShift
    z₀ := 0
    z₀_mem := fun t => by
      have hz0 : vecDot (A_Q t) (0 : Fin k → F) = 0 := by
        dsimp only [vecDot]; simp
      rw [hz0]
      exact hv t j₀
    projValid := fun z hz i => by
      have hy_nonneg : ∀ t : Fin r, 0 ≤ v t j₀ + (L z).2 t := by
        intro t
        have hzt := hz t
        rw [hAQ_eval z t] at hzt
        linarith
      have hLz_mem : (L z) ∈ W_eq := (e z).2
      have hW_eq := hLz_mem i
      have hproj_dot : vecDot (P.lhs i) (fun a => vecDot (projRow a) z + projShift a) =
          vecDot (P.lhs i) (L z).1 + vecDot (P.lhs i) (P.verts j₀) := by
        dsimp only [vecDot, projShift]
        calc ∑ a : Fin d, P.lhs i a * (vecDot (projRow a) z + P.verts j₀ a)
            = ∑ a : Fin d, (P.lhs i a * (L z).1 a + P.lhs i a * P.verts j₀ a) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [hproj_eval z a, mul_add]
          _ = (∑ a : Fin d, P.lhs i a * (L z).1 a) + ∑ a : Fin d, P.lhs i a * P.verts j₀ a :=
              Finset.sum_add_distrib
      have hdiff_eq : P.rhs i - vecDot (P.lhs i) (fun a => vecDot (projRow a) z + projShift a) =
          ∑ t : Fin r, u t i * (v t j₀ + (L z).2 t) := by
        rw [hproj_dot]
        have h0 : P.rhs i - vecDot (P.lhs i) (P.verts j₀) = ∑ t : Fin r, u t i * v t j₀ :=
          hslack_fact i j₀
        have h1 : vecDot (P.lhs i) (L z).1 = - ∑ t : Fin r, u t i * (L z).2 t := by
          linarith [hW_eq]
        calc P.rhs i - (vecDot (P.lhs i) (L z).1 + vecDot (P.lhs i) (P.verts j₀))
            = (P.rhs i - vecDot (P.lhs i) (P.verts j₀)) - vecDot (P.lhs i) (L z).1 := by ring
          _ = (∑ t : Fin r, u t i * v t j₀) + ∑ t : Fin r, u t i * (L z).2 t := by rw [h0, h1]; ring
          _ = ∑ t : Fin r, (u t i * v t j₀ + u t i * (L z).2 t) := Finset.sum_add_distrib.symm
          _ = ∑ t : Fin r, u t i * (v t j₀ + (L z).2 t) := by
              refine Finset.sum_congr rfl fun t _ => (mul_add _ _ _).symm
      have hdiff_nn : 0 ≤ P.rhs i - vecDot (P.lhs i) (fun a => vecDot (projRow a) z + projShift a) := by
        rw [hdiff_eq]
        exact Finset.sum_nonneg fun t _ => mul_nonneg (hu t i) (hy_nonneg t)
      linarith
    liftsVerts := fun j => by
      let p : (Fin d → F) × (Fin r → F) :=
        (fun a => P.verts j a - P.verts j₀ a, fun t => v t j - v t j₀)
      have hp : p ∈ W_eq := by
        intro i
        have hdot_p : vecDot (P.lhs i) p.1 =
            vecDot (P.lhs i) (P.verts j) - vecDot (P.lhs i) (P.verts j₀) := by
          dsimp only [vecDot, p]
          calc ∑ a : Fin d, P.lhs i a * (P.verts j a - P.verts j₀ a)
              = ∑ a : Fin d, (P.lhs i a * P.verts j a - P.lhs i a * P.verts j₀ a) := by
                refine Finset.sum_congr rfl fun a _ => mul_sub _ _ _
            _ = (∑ a : Fin d, P.lhs i a * P.verts j a) -
                  ∑ a : Fin d, P.lhs i a * P.verts j₀ a := by simp only [Finset.sum_sub_distrib]
        have hsum_p : ∑ t : Fin r, u t i * p.2 t =
            (∑ t : Fin r, u t i * v t j) - ∑ t : Fin r, u t i * v t j₀ := by
          dsimp only [p]
          calc ∑ t : Fin r, u t i * (v t j - v t j₀)
              = ∑ t : Fin r, (u t i * v t j - u t i * v t j₀) := by
                refine Finset.sum_congr rfl fun t _ => mul_sub _ _ _
            _ = (∑ t : Fin r, u t i * v t j) - ∑ t : Fin r, u t i * v t j₀ := by
                simp only [Finset.sum_sub_distrib]
        rw [hdot_p, hsum_p, ← hslack_fact i j, ← hslack_fact i j₀]
        ring
      let z : Fin k → F := e.symm ⟨p, hp⟩
      have hLz : L z = p := by
        have hez : e z = ⟨p, hp⟩ := e.apply_symm_apply ⟨p, hp⟩
        exact congrArg Subtype.val hez
      refine ⟨z, ?_, ?_⟩
      · intro t
        rw [hAQ_eval z t, hLz]
        dsimp only [p, b_Q]
        linarith [hv t j]
      · intro a
        rw [hproj_eval z a, hLz]
        dsimp only [p, projShift]
        ring
  }⟩

/-! ## Section 3: Slack Rank Bound (`rank(S) ≤ d + 1`) and Sharp Simplex Witness -/

/-- **Polytope Slack Rank Upper Bound (`polytopeRep_slackMatrix_rank_le`, Defect 3):**
Every `d`-dimensional `PolytopeRep R C d F` satisfies `(slackMatrix P).rank ≤ d + 1`, proved
from the explicit `(d + 1)`-column affine factorization
`S_{i,j} = b_i · 1 + ∑_{a : Fin d} (-A_{i,a}) · v_{j,a}`. -/
theorem polytopeRep_slackMatrix_rank_le {R C : Type} {d : Nat} {F : Type}
    [Fintype R] [Fintype C] [Field F] [LinearOrder F]
    (P : PolytopeRep R C d F) :
    (slackMatrix P).rank ≤ d + 1 := by
  let A : Matrix R (Unit ⊕ Fin d) F := Matrix.of fun i q => match q with
    | .inl () => P.rhs i
    | .inr a => -P.lhs i a
  let B : Matrix (Unit ⊕ Fin d) C F := Matrix.of fun q j => match q with
    | .inl () => 1
    | .inr a => P.verts j a
  have hmul : slackMatrix P = A * B := by
    ext i j
    simp only [slackMatrix, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, A, B, vecDot]
    rw [sub_eq_add_neg, mul_one]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hmul]
  calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card (Unit ⊕ Fin d) := Matrix.rank_le_card_width A
    _ = 1 + d := by simp
    _ = d + 1 := Nat.add_comm 1 d

/-- Scaling a real matrix by any nonzero scalar `c : ℝ` preserves `Matrix.rank`. -/
theorem matrix_rank_smul_eq {R C : Type} [Fintype R] [Fintype C]
    (M : Matrix R C ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • M).rank = M.rank := by
  classical
  have h1 : c • M = (Matrix.diagonal (fun _ : R => c)) * M := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have h2 : M = (Matrix.diagonal (fun _ : R => c⁻¹)) * (c • M) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    symm
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      calc c⁻¹ * (c * M i j) = (c⁻¹ * c) * M i j := by ring
        _ = 1 * M i j := by rw [inv_mul_cancel₀ hc]
        _ = M i j := one_mul _
    · intro k _ hk; simp [hk.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hle1 : (c • M).rank ≤ M.rank := by
    rw [h1]; exact Matrix.rank_mul_le_right _ _
  have hle2 : M.rank ≤ (c • M).rank := by
    nth_rw 1 [h2]
    exact Matrix.rank_mul_le_right _ _
  exact Nat.le_antisymm hle1 hle2

/-- Canonical `d`-simplex `simplexPolytope d F` in `F^d` (`0` and standard basis vectors
`e_0, ..., e_{d-1}`, with nonnegativity constraints `-x_i ≤ 0` and unit sum `∑ x_i ≤ 1`).
Its slack matrix is the exact `(d + 1) × (d + 1)` identity matrix. -/
def simplexPolytope (d : Nat) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    PolytopeRep (Fin (d + 1)) (Fin (d + 1)) d F where
  lhs i := if hi : i.1 < d then -Pi.single ⟨i.1, hi⟩ 1 else fun _ => 1
  rhs i := if i.1 < d then 0 else 1
  verts j := if hj : j.1 < d then Pi.single ⟨j.1, hj⟩ 1 else 0
  feasible i j := by
    by_cases hi : i.1 < d <;> by_cases hj : j.1 < d
    · simp only [eq_true hi, eq_true hj, dite_true, ite_true]
      dsimp only [vecDot]
      simp only [Pi.neg_apply, Pi.single_apply, neg_mul]
      rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · by_cases hij : i.1 = j.1
        · simp [hij]
        · simp [hij]
      · intro a _ ha
        have hne : a ≠ ⟨i.1, hi⟩ := ha
        simp [Fin.ext_iff, hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · simp only [eq_true hi, eq_false hj, dite_true, dite_false, ite_true]
      dsimp only [vecDot]
      simp
    · simp only [eq_false hi, eq_true hj, dite_false, dite_true, ite_false]
      dsimp only [vecDot]
      simp only [one_mul, Pi.single_apply]
      rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · simp
      · intro a _ ha
        simp [ha]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · simp only [eq_false hi, eq_false hj, dite_false, ite_false]
      dsimp only [vecDot]
      simp

/-- The slack matrix of `simplexPolytope d F` equals the exact `(d + 1) × (d + 1)`
identity matrix (`{0, 1}`-valued). -/
theorem simplexPolytope_slackMatrix (d : Nat) (F : Type)
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    slackMatrix (simplexPolytope d F) = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F) := by
  ext i j
  simp only [slackMatrix, Matrix.of_apply, Matrix.one_apply, simplexPolytope]
  by_cases hi : i.1 < d <;> by_cases hj : j.1 < d
  · simp only [eq_true hi, eq_true hj, dite_true, ite_true]
    dsimp only [vecDot]
    simp only [Pi.neg_apply, Pi.single_apply, neg_mul, Finset.sum_neg_distrib, zero_sub, neg_neg]
    rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · by_cases hij : i.1 = j.1
      · have hij_fin : i = j := Fin.ext hij
        simp [hij_fin]
      · have hij_fin : i ≠ j := fun heq => hij (congrArg Fin.val heq)
        simp [hij_fin, hij]
    · intro a _ ha
      simp [ha]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · have hne : i ≠ j := fun heq => hj (heq ▸ hi)
    simp only [eq_true hi, eq_false hj, dite_true, dite_false, ite_true, hne, ite_false]
    dsimp only [vecDot]
    simp
  · have hne : i ≠ j := fun heq => hi (heq ▸ hj)
    simp only [eq_false hi, eq_true hj, dite_false, dite_true, ite_false, hne]
    dsimp only [vecDot]
    simp only [one_mul, Pi.single_apply]
    rw [Finset.sum_eq_single ⟨j.1, hj⟩]
    · simp
    · intro a _ ha
      simp [ha]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · have heq : i = j := by ext; omega
    simp only [eq_false hj, dite_false, ite_false, heq, ite_true]
    dsimp only [vecDot]
    simp

/-- Sharpness witness for Defect 3: `(slackMatrix (simplexPolytope d F)).rank = d + 1 > d`. -/
theorem simplexPolytope_slackMatrix_rank_eq (d : Nat) (F : Type)
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (slackMatrix (simplexPolytope d F)).rank = d + 1 ∧
      d < (slackMatrix (simplexPolytope d F)).rank := by
  rw [simplexPolytope_slackMatrix, Matrix.rank_one, Fintype.card_fin]
  exact ⟨rfl, Nat.lt_succ_self d⟩

/-! ## Section 4: DR23 Corollary 2 & Lemma 3 (Bounded-Slack & Sandwiched Polytopes) -/

/-- **DR23 Main Extension Complexity Theorem (`dr23_corollary2_bounded_slack_extComplexity`):**
Let `P : PolytopeRep R C d ℝ` be a nonempty `d`-dimensional polytope (`[Fintype R] [Fintype C]
[Nonempty C]`) whose slack matrix satisfies `slackMatrix P = c • natToRealMat M` for some `0 ≤ c`
and `M : R → C → Nat` with entries bounded by `Δ`. Then `P` admits an LP extension of size
at most `2 ^ dr23CCBound Δ (d + 1) = 2^{O_Δ(√d · log d)}`. -/
theorem dr23_corollary2_bounded_slack_extComplexity {R C : Type} {d : Nat}
    [Fintype R] [Fintype C] [Nonempty C]
    (P : PolytopeRep R C d ℝ) (M : R → C → Nat) (Δ : Nat)
    (hbd : ∀ i j, M i j ≤ Δ) (c : ℝ) (hc : 0 ≤ c)
    (hs : slackMatrix P = c • natToRealMat M) :
    Nonempty (LPExtension P (2 ^ dr23CCBound Δ (d + 1))) := by
  by_cases hc0 : c = 0
  · have hzero : slackMatrix P = 0 := by rw [hs, hc0, zero_smul]
    have hrk0 : HasNonnegRank (slackMatrix P) 0 := by
      refine ⟨fun _ _ => 0, fun _ _ => 0, fun t => Fin.elim0 t, fun t => Fin.elim0 t, ?_⟩
      rw [hzero]
      simp
    exact hasNonnegRank_implies_lpExtension P
      (hasNonnegRank_mono (Nat.zero_le _) hrk0)
  · have hrk_le : natMatRank M ≤ d + 1 := by
      calc natMatRank M = (natToRealMat M).rank := rfl
        _ = (c • natToRealMat M).rank := (matrix_rank_smul_eq (natToRealMat M) hc0).symm
        _ = (slackMatrix P).rank := by rw [hs]
        _ ≤ d + 1 := polytopeRep_slackMatrix_rank_le P
    have hnnr : HasNonnegRank (slackMatrix P) (2 ^ dr23CCBound Δ (natMatRank M)) := by
      rw [hs]
      exact dr23_bounded_integral_nonnegRank_ub M Δ hbd c hc
    have hnnr_pad : HasNonnegRank (slackMatrix P) (2 ^ dr23CCBound Δ (d + 1)) :=
      hasNonnegRank_mono (Nat.pow_le_pow_right (by decide : 0 < 2) (dr23CCBound_mono Δ hrk_le)) hnnr
    exact hasNonnegRank_implies_lpExtension P hnnr_pad

/-- Exact unscaled integral specialization (`c = 1`) of `dr23_corollary2_bounded_slack_extComplexity`. -/
theorem dr23_unscaled_bounded_slack_extComplexity {R C : Type} {d : Nat}
    [Fintype R] [Fintype C] [Nonempty C]
    (P : PolytopeRep R C d ℝ) (M : R → C → Nat) (Δ : Nat)
    (hbd : ∀ i j, M i j ≤ Δ) (hs : slackMatrix P = natToRealMat M) :
    Nonempty (LPExtension P (2 ^ dr23CCBound Δ (d + 1))) :=
  dr23_corollary2_bounded_slack_extComplexity P M Δ hbd 1 zero_le_one
    (by simpa only [one_smul] using hs)

/-- **DR23 Lemma 3 (`dr23_lemma3_sandwiched_polytope`):**
Given outer constraints `(lhs_out, rhs_out)` and inner vertices `verts_in : C_in → Fin d → ℝ`
such that every `verts_in j` satisfies `⟨lhs_out i, verts_in j⟩ ≤ rhs_out i` with cross-slack
`rhs_out i - ⟨lhs_out i, verts_in j⟩ = c * (M i j : ℝ)` (`0 ≤ c`, `M i j ≤ Δ`), there exists
an LP extended formulation `E` of size `2 ^ dr23CCBound Δ (d + 1)` whose affine projection `π(Q)`
is **sandwiched** between `conv(verts_in)` and `{x | ∀ i, ⟨lhs_out i, x⟩ ≤ rhs_out i}`. -/
theorem dr23_lemma3_sandwiched_polytope {R_out C_in : Type} {d : Nat}
    [Fintype R_out] [Fintype C_in] [Nonempty C_in]
    (lhs_out : R_out → Fin d → ℝ) (rhs_out : R_out → ℝ)
    (verts_in : C_in → Fin d → ℝ)
    (hfeas : ∀ (i : R_out) (j : C_in), vecDot (lhs_out i) (verts_in j) ≤ rhs_out i)
    (M : R_out → C_in → Nat) (Δ : Nat)
    (hbd : ∀ i j, M i j ≤ Δ) (c : ℝ) (hc : 0 ≤ c)
    (hcslack : ∀ (i : R_out) (j : C_in),
      rhs_out i - vecDot (lhs_out i) (verts_in j) = c * (M i j : ℝ)) :
    let P_cross : PolytopeRep R_out C_in d ℝ :=
      { lhs := lhs_out, rhs := rhs_out, verts := verts_in, feasible := hfeas }
    ∃ (E : LPExtension P_cross (2 ^ dr23CCBound Δ (d + 1))),
      (∀ (z : Fin E.dimQ → ℝ), (∀ t, vecDot (E.A_Q t) z ≤ E.b_Q t) →
        ∀ i : R_out, vecDot (lhs_out i) (fun a => vecDot (E.projRow a) z + E.projShift a) ≤
          rhs_out i) ∧
      (∀ j : C_in, ∃ z : Fin E.dimQ → ℝ, (∀ t, vecDot (E.A_Q t) z ≤ E.b_Q t) ∧
        ∀ a : Fin d, vecDot (E.projRow a) z + E.projShift a = verts_in j a) := by
  intro P_cross
  have hslack_eq : slackMatrix P_cross = c • natToRealMat M := by
    ext i j
    simp only [slackMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, natToRealMat,
      P_cross, hcslack i j]
  obtain ⟨E⟩ := dr23_corollary2_bounded_slack_extComplexity P_cross M Δ hbd c hc hslack_eq
  exact ⟨E, E.projValid, E.liftsVerts⟩

/-! ## Section 5: `k`-Set-Packing Sandwiched Extension Complexity -/

/-- A `k`-Set-Packing instance with `m` sets of cardinality at most `k` over universe `Fin u`,
augmented with arbitrary extra valid nonnegative integer inequalities `extraLhs q · x ≤ extraRhs q`
whose right-hand sides are bounded by `Δ`. -/
structure KSetPackingInstance (u m k Δ : Nat) (E : Type) where
  -- Underlying sets `S_0, ..., S_{m-1} ⊆ {0, ..., u - 1}`.
  sets : Fin m → Finset (Fin u)
  -- Uniform set-size bound `|S_e| ≤ k`.
  card_le : ∀ e : Fin m, (sets e).card ≤ k
  -- Coefficients of extra valid integer inequalities.
  extraLhs : E → Fin m → Nat
  -- Right-hand sides of extra valid integer inequalities.
  extraRhs : E → Nat
  -- Bounded RHS guarantee `extraRhs q ≤ Δ`.
  extraRhs_le : ∀ q : E, extraRhs q ≤ Δ
  -- Validity on every `{0, 1}` pairwise-disjoint set packing.
  extraValid : ∀ (q : E) (x : Fin m → Bool),
    (∀ e₁ e₂ : Fin m, x e₁ = true → x e₂ = true → e₁ ≠ e₂ → Disjoint (sets e₁) (sets e₂)) →
    (∑ e : Fin m, if x e = true then extraLhs q e else 0) ≤ extraRhs q

/-- Characteristic subtype of valid pairwise-disjoint set packings `x : Fin m → Bool`. -/
abbrev ValidPacking {u m k Δ : Nat} {E : Type} (I : KSetPackingInstance u m k Δ E) : Type :=
  {x : Fin m → Bool //
    ∀ e₁ e₂ : Fin m, x e₁ = true → x e₂ = true → e₁ ≠ e₂ → Disjoint (I.sets e₁) (I.sets e₂)}

/-- Empty packing `x ≡ false` witnesses `[Nonempty (ValidPacking I)]`. -/
instance instNonemptyValidPacking {u m k Δ : Nat} {E : Type}
    (I : KSetPackingInstance u m k Δ E) : Nonempty (ValidPacking I) :=
  ⟨⟨fun _ => false, fun _ _ h1 => by simp at h1⟩⟩

/-- Facet index type for the `k`-Set-Packing LP relaxation:
- `Sum.inl a`: element packing constraint `∑_{e : a ∈ S_e} x_e ≤ 1` (`a : Fin u`)
- `Sum.inr (.inl e)`: lower box constraint `-x_e ≤ 0` (`0 ≤ x_e`) (`e : Fin m`)
- `Sum.inr (.inr (.inl e))`: upper box constraint `x_e ≤ 1` (`e : Fin m`)
- `Sum.inr (.inr (.inr q))`: extra bounded valid inequality (`q : E`). -/
abbrev PackingRow (u m : Nat) (E : Type) : Type :=
  Fin u ⊕ Fin m ⊕ Fin m ⊕ E

private def packingLhs {u m k Δ : Nat} {E : Type} (I : KSetPackingInstance u m k Δ E) :
    PackingRow u m E → Fin m → ℝ
  | .inl a => fun e => if a ∈ I.sets e then 1 else 0
  | .inr (.inl e₀) => -Pi.single e₀ 1
  | .inr (.inr (.inl e₀)) => Pi.single e₀ 1
  | .inr (.inr (.inr q)) => fun e => (I.extraLhs q e : ℝ)

private def packingRhs {u m k Δ : Nat} {E : Type} (I : KSetPackingInstance u m k Δ E) :
    PackingRow u m E → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr q)) => (I.extraRhs q : ℝ)

private def packingVert {u m k Δ : Nat} {E : Type} (I : KSetPackingInstance u m k Δ E)
    (j : ValidPacking I) (e : Fin m) : ℝ :=
  if j.1 e = true then 1 else 0

private theorem packing_elem_card_le_one {u m k Δ : Nat} {E : Type}
    (I : KSetPackingInstance u m k Δ E) (j : ValidPacking I) (a : Fin u) :
    (∑ e : Fin m, (if a ∈ I.sets e then 1 else 0) * (if j.1 e = true then 1 else 0)) ≤ 1 := by
  have hsub : (Finset.univ.filter fun e : Fin m => j.1 e = true ∧ a ∈ I.sets e).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    by_contra hne
    have h₁' := (Finset.mem_filter.mp h₁).2
    have h₂' := (Finset.mem_filter.mp h₂).2
    have hdisj := j.2 e₁ e₂ h₁'.1 h₂'.1 hne
    exact (Finset.disjoint_left.mp hdisj h₁'.2) h₂'.2
  calc (∑ e : Fin m, (if a ∈ I.sets e then 1 else 0) * (if j.1 e = true then 1 else 0))
      = (Finset.univ.filter fun e : Fin m => j.1 e = true ∧ a ∈ I.sets e).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases ha : a ∈ I.sets e <;> by_cases hj : j.1 e = true <;> simp [ha, hj]
    _ ≤ 1 := hsub

private def packingSlackNat {u m k Δ : Nat} {E : Type} (I : KSetPackingInstance u m k Δ E) :
    PackingRow u m E → ValidPacking I → Nat
  | .inl a, j =>
      1 - ∑ e : Fin m, (if a ∈ I.sets e then 1 else 0) * (if j.1 e = true then 1 else 0)
  | .inr (.inl e₀), j => if j.1 e₀ = true then 1 else 0
  | .inr (.inr (.inl e₀)), j => if j.1 e₀ = true then 0 else 1
  | .inr (.inr (.inr q)), j =>
      I.extraRhs q - ∑ e : Fin m, if j.1 e = true then I.extraLhs q e else 0

private theorem packing_feasible {u m k Δ : Nat} {E : Type}
    (I : KSetPackingInstance u m k Δ E) (i : PackingRow u m E) (j : ValidPacking I) :
    vecDot (packingLhs I i) (packingVert I j) ≤ packingRhs I i := by
  dsimp only [vecDot, packingVert]
  rcases i with a | e₀ | e₀ | q
  · dsimp only [packingLhs, packingRhs]
    have hnat := packing_elem_card_le_one I j a
    have hcast : ((∑ e : Fin m, (if a ∈ I.sets e then 1 else 0) *
        (if j.1 e = true then 1 else 0) : Nat) : ℝ) ≤ (1 : ℝ) := by
      exact_mod_cast hnat
    calc ∑ e : Fin m, (if a ∈ I.sets e then (1 : ℝ) else 0) * (if j.1 e = true then 1 else 0)
        = ((∑ e : Fin m, (if a ∈ I.sets e then 1 else 0) *
            (if j.1 e = true then 1 else 0) : Nat) : ℝ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases ha : a ∈ I.sets e <;> by_cases hj : j.1 e = true <;> simp [ha, hj]
      _ ≤ 1 := hcast
  · dsimp only [packingLhs, packingRhs]
    simp only [Pi.neg_apply, Pi.single_apply, neg_mul]
    rw [Finset.sum_eq_single e₀]
    · by_cases hj : j.1 e₀ = true
      · simp [hj]
      · simp [hj]
    · intro e _ he; simp [he]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ e₀))
  · dsimp only [packingLhs, packingRhs]
    simp only [Pi.single_apply]
    rw [Finset.sum_eq_single e₀]
    · by_cases hj : j.1 e₀ = true
      · simp [hj]
      · simp [hj]
    · intro e _ he; simp [he]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ e₀))
  · dsimp only [packingLhs, packingRhs]
    have hnat := I.extraValid q j.1 j.2
    have hcast : ((∑ e : Fin m, if j.1 e = true then I.extraLhs q e else 0 : Nat) : ℝ) ≤
        (I.extraRhs q : ℝ) := by
      exact_mod_cast hnat
    calc ∑ e : Fin m, (I.extraLhs q e : ℝ) * (if j.1 e = true then 1 else 0)
        = ((∑ e : Fin m, if j.1 e = true then I.extraLhs q e else 0 : Nat) : ℝ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hj : j.1 e = true <;> simp [hj]
      _ ≤ (I.extraRhs q : ℝ) := hcast

/-- Explicit `PolytopeRep` for the `k`-Set-Packing LP relaxation (including element constraints,
lower/upper box constraints `0 ≤ x_e ≤ 1`, and optional `Δ`-bounded extra cuts) evaluated over
the integral packing vertices `ValidPacking I`. -/
noncomputable def kSetPackingPolytope {u m k Δ : Nat} {E : Type}
    (I : KSetPackingInstance u m k Δ E) :
    PolytopeRep (PackingRow u m E) (ValidPacking I) m ℝ where
  lhs := packingLhs I
  rhs := packingRhs I
  verts := packingVert I
  feasible := packing_feasible I

/-- **DR23 `k`-Set-Packing Sandwiched Extension Complexity (`kSetPacking_sandwiched_extComplexity`):**
Every `k`-Set-Packing instance with universe `Fin u`, `m` sets, box constraints `0 ≤ x_e ≤ 1`,
and arbitrary `Δ`-bounded extra valid integer inequalities admits a sandwiched LP extended
formulation of size at most `2 ^ dr23CCBound (max 1 Δ) (m + 1) = 2^{O_Δ(√m · log m)}`. -/
theorem kSetPacking_sandwiched_extComplexity {u m k Δ : Nat} {E : Type}
    [Fintype E] (I : KSetPackingInstance u m k Δ E) :
    ∃ (ext : LPExtension (kSetPackingPolytope I) (2 ^ dr23CCBound (max 1 Δ) (m + 1))),
      (∀ (z : Fin ext.dimQ → ℝ), (∀ t, vecDot (ext.A_Q t) z ≤ ext.b_Q t) →
        ∀ i : PackingRow u m E,
          vecDot ((kSetPackingPolytope I).lhs i)
            (fun e => vecDot (ext.projRow e) z + ext.projShift e) ≤
              (kSetPackingPolytope I).rhs i) ∧
      (∀ j : ValidPacking I, ∃ z : Fin ext.dimQ → ℝ,
        (∀ t, vecDot (ext.A_Q t) z ≤ ext.b_Q t) ∧
        ∀ e : Fin m, vecDot (ext.projRow e) z + ext.projShift e =
          (kSetPackingPolytope I).verts j e) := by
  have hbd : ∀ i j, packingSlackNat I i j ≤ max 1 Δ := by
    intro i j
    rcases i with a | e₀ | e₀ | q
    · dsimp only [packingSlackNat]
      exact (Nat.sub_le _ _).trans (le_max_left 1 Δ)
    · dsimp only [packingSlackNat]
      by_cases hj : j.1 e₀ = true
      · simp [hj]
      · simp [hj]
    · dsimp only [packingSlackNat]
      by_cases hj : j.1 e₀ = true
      · simp [hj]
      · simp [hj]
    · dsimp only [packingSlackNat]
      exact (Nat.sub_le _ _).trans ((I.extraRhs_le q).trans (le_max_right 1 Δ))
  have hcslack : ∀ i j,
      packingRhs I i - vecDot (packingLhs I i) (packingVert I j) =
        1 * (packingSlackNat I i j : ℝ) := by
    intro i j
    rw [one_mul]
    dsimp only [vecDot, packingVert]
    rcases i with a | e₀ | e₀ | q
    · dsimp only [packingRhs, packingLhs, packingSlackNat]
      have hnat := packing_elem_card_le_one I j a
      have hcast : ((1 - ∑ e : Fin m, (if a ∈ I.sets e then 1 else 0) *
          (if j.1 e = true then 1 else 0) : Nat) : ℝ) =
          1 - ((∑ e : Fin m, (if a ∈ I.sets e then 1 else 0) *
            (if j.1 e = true then 1 else 0) : Nat) : ℝ) := by
        rw [Nat.cast_sub hnat, Nat.cast_one]
      rw [hcast, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases ha : a ∈ I.sets e <;> by_cases hj : j.1 e = true <;> simp [ha, hj]
    · dsimp only [packingRhs, packingLhs, packingSlackNat]
      simp only [Pi.neg_apply, Pi.single_apply, neg_mul, Finset.sum_neg_distrib, zero_sub, neg_neg]
      rw [Finset.sum_eq_single e₀]
      · by_cases hj : j.1 e₀ = true <;> simp [hj]
      · intro e _ he; simp [he]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ e₀))
    · dsimp only [packingRhs, packingLhs, packingSlackNat]
      simp only [Pi.single_apply]
      rw [Finset.sum_eq_single e₀]
      · by_cases hj : j.1 e₀ = true <;> simp [hj]
      · intro e _ he; simp [he]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ e₀))
    · dsimp only [packingRhs, packingLhs, packingSlackNat]
      have hnat := I.extraValid q j.1 j.2
      have hcast : ((I.extraRhs q - ∑ e : Fin m, if j.1 e = true then I.extraLhs q e else 0 : Nat) : ℝ) =
          (I.extraRhs q : ℝ) -
            ((∑ e : Fin m, if j.1 e = true then I.extraLhs q e else 0 : Nat) : ℝ) :=
        Nat.cast_sub hnat
      rw [hcast, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hj : j.1 e = true <;> simp [hj]
  obtain ⟨ext, h1, h2⟩ := dr23_lemma3_sandwiched_polytope (packingLhs I) (packingRhs I)
    (packingVert I) (packing_feasible I) (packingSlackNat I) (max 1 Δ) hbd 1 zero_le_one hcslack
  exact ⟨ext, h1, h2⟩

end PNP.BoundedSlackExtensionTheorem
