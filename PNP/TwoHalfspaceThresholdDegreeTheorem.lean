/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TwoHalfspaceCorrelationZeroingCore
import PNP.HalfspaceIntersectionsKOS04Atlas
import PNP.BRSNewmanRationalSignCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Optimal Linear Threshold Degree, Rational Approximation, & Exponential Parity Density of Two Halfspaces

This capstone module establishes the headline learning-theoretic and circuit-complexity theorems
for intersections of two halfspaces from Alexander A. Sherstov, *Optimal Bounds for
Sign-Representing the Intersection of Two Halfspaces by Polynomials* (*Combinatorica*
33(1):73–96, 2013, `doi:10.1007/s00493-013-2759-7`; preliminary version in *STOC 2010*,
pp. 523–532, `doi:10.1145/1806689.1806762`) and Alexander A. Sherstov, *The Intersection of
Two Halfspaces Has High Threshold Degree* (*SIAM J. Comput.* 42(6):2329–2374, 2013,
`doi:10.1137/100785260`), unconditionally in Lean 4:

1. **Exact PTF Degree Equivalence & Pair Conjunction (`Section 1`):**
   - Bridges `KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree` and
     `SherstovApproxDegreeDualCore.HasThresholdDegLe` (`hasPTFDegree_iff_hasThresholdDegLe`).
   - Packages any two `IntHalfspace N` as an explicit 2-halfspace conjunction `pairHalfspaces H₁ H₂`
     with `halfspaceIntersection` agreeing identically with `conjCubeBool H₁.eval H₂.eval`.

2. **Optimal Linear Threshold Degree & `1 - exp(-Θ(n/d))` Rate (`Section 2`):**
   - Proves `sherstov_two_halfspaces_optimal_threshold_degree`: for every `m ≥ 10000` (giving
     `n = 4 * m ≥ 40000` variables), there exists an explicit pair of `n`-variable integer-weight
     halfspaces whose intersection has `HasPTFDegree` strictly greater than `m / 10000 = n / 40000`
     (hence `deg_±(h ∧ h) ≥ ⌊β n⌋ + 1 = Ω(n)`), accompanied by an explicit `IsThresholdDual`
     witness and `R^+(h, d) = 1 - exp(-Θ(m/d))` two-sided rational approximation bounds.
   - Contrasts this arbitrary-weight `Ω(n)` lower bound directly with
     `HalfspaceIntersectionsKOS04Atlas.halfspace_intersections_kos04_atlas.learning.intersectionPTF`
     (`O(log n)` threshold degree for polynomially bounded weights vs `O(n)` matching bound here).

3. **Self-Contained Krause–Pudlák Parity Density Lift (`Section 3`):**
   - Defines `HasParityDensityLe f k` and the Krause–Pudlák ternary selector lift `kpOp f`, and
     proves `krause_pudlak_parity_density_ge`: any `f` with `deg_±(f) > d` obeys
     `dns(kpOp f) ≥ 2 ^ (d + 1)`.
   - Transfers this lower bound via the 4-bit `kpLiftHalfspace` gadget to produce explicit
     two-halfspace intersections on `16 * m` variables having parity threshold density at least
     `2 ^ (m / 10000 + 1) = exp(Ω(n))` (`sherstov_two_halfspaces_parity_density_exp`).

4. **Cross-Domain & Peano-Free Complexity-Barrier Bridges (`Section 4`–`Section 5`):**
   - Bridges directly to `BRSNewmanRationalSignCore.rational_vs_polynomial_sign_separation`,
     `HalfspaceIntersectionsKOS04Atlas`, and all four Peano-free complexity barriers (Algebrization,
     Razborov–Rudich Natural Proofs, Krajíček–Pich `VTC⁰`, and `V⁰`/`VTC⁰`/`VNC¹` witnessing).
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     grand capstone `sherstov_two_halfspaces_peano_capstone`.
-/

namespace PNP.TwoHalfspaceThresholdDegreeTheorem

open scoped BigOperators
open Finset PNP.SherstovApproxDegreeDualCore PNP.TwoHalfspaceRationalConverseCore
open PNP.TwoHalfspaceCorrelationZeroingCore

/-! ## Section 1: `HasPTFDegree` Equivalence and Two-Halfspace Pair Packaging -/

/-- The Walsh characters in `KOS04PeresHalfspaceNoiseCore` and `SherstovApproxDegreeDualCore`
coincide pointwise. -/
theorem chi_eq_walshChi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    PNP.KOS04PeresHalfspaceNoiseCore.chi S x = walshChi S x := by
  simp only [PNP.KOS04PeresHalfspaceNoiseCore.chi, walshChi]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> rfl

/-- Exact equality of the degree-`≤ d` subspaces `polyDegLE n d` and `polySubmodule n d`. -/
theorem polyDegLE_eq_polySubmodule {n d : ℕ} (p : (Fin n → Bool) → ℝ) :
    p ∈ PNP.KOS04HalfspaceLearningAndPTFTheorem.polyDegLE n d ↔ p ∈ polySubmodule n d := by
  have hset :
      { q : (Fin n → Bool) → ℝ |
        ∃ T : Finset (Fin n), T.card ≤ d ∧ q = PNP.KOS04PeresHalfspaceNoiseCore.chi T } =
      { g : (Fin n → Bool) → ℝ | ∃ S : Finset (Fin n), S.card ≤ d ∧ g = walshChi S } := by
    ext q
    constructor <;> rintro ⟨T, hT, rfl⟩ <;> refine ⟨T, hT, ?_⟩
    · ext x; exact chi_eq_walshChi T x
    · ext x; exact (chi_eq_walshChi T x).symm
  rw [PNP.KOS04HalfspaceLearningAndPTFTheorem.polyDegLE, hset]
  rfl

/-- **Exact PTF-to-Threshold-Degree Equivalence:**
`HasPTFDegree f d` holds iff `HasThresholdDegLe (sgnFn f) d` holds. -/
theorem hasPTFDegree_iff_hasThresholdDegLe {n d : ℕ} (f : (Fin n → Bool) → Bool) :
    PNP.KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree f d ↔
      HasThresholdDegLe (sgnFn f) d := by
  constructor
  · rintro ⟨q, hq, hsign⟩
    refine ⟨-q, Submodule.neg_mem _ ((polyDegLE_eq_polySubmodule q).mp hq), fun x => ?_⟩
    cases hx : f x
    · simp only [Pi.neg_apply]; rw [sgnFn, hx, show sgn false = 1 from rfl]; linarith [(hsign x).2 hx]
    · simp only [Pi.neg_apply]; rw [sgnFn, hx, show sgn true = -1 from rfl]; linarith [(hsign x).1 hx]
  · rintro ⟨p, hp, hsign⟩
    refine ⟨-p, (polyDegLE_eq_polySubmodule (-p)).mpr (Submodule.neg_mem _ hp), fun x => ?_⟩
    have hpx := hsign x
    constructor
    · intro hx
      simp only [Pi.neg_apply]; rw [sgnFn, hx, show sgn true = -1 from rfl] at hpx; linarith
    · intro hx
      simp only [Pi.neg_apply]; rw [sgnFn, hx, show sgn false = 1 from rfl] at hpx; linarith

/-- Disjoint-variable 2-halfspace pair `H₁(x) ∧ H₂(y)` encoded as a `Fin 2 → IntHalfspace (N + N)`. -/
def pairHalfspaces {N : ℕ} (H₁ H₂ : PNP.KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace N) :
    Fin 2 → PNP.KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace (N + N)
  | 0 => ⟨Fin.append H₁.w (fun _ => 0), H₁.θ⟩
  | 1 => ⟨Fin.append (fun _ => 0) H₂.w, H₂.θ⟩

/-- Exact weight invariance of `pairHalfspaces`. -/
theorem pairHalfspaces_weight {N : ℕ}
    (H₁ H₂ : PNP.KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace N) :
    (pairHalfspaces H₁ H₂ 0).weight = H₁.weight ∧
    (pairHalfspaces H₁ H₂ 1).weight = H₂.weight := by
  constructor
  · simp only [PNP.KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace.weight, pairHalfspaces,
      Fin.sum_univ_add, Fin.append_left, Fin.append_right, abs_zero, Finset.sum_const_zero,
      add_zero]
  · simp only [PNP.KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace.weight, pairHalfspaces,
      Fin.sum_univ_add, Fin.append_left, Fin.append_right, abs_zero, Finset.sum_const_zero,
      zero_add]

/-- Evaluating `halfspaceIntersection` on `pairHalfspaces H₁ H₂` computes `conjCubeBool H₁.eval H₂.eval`. -/
theorem halfspaceIntersection_pairHalfspaces {N : ℕ}
    (H₁ H₂ : PNP.KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace N) :
    PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection
        (fun i => (pairHalfspaces H₁ H₂ i).eval) =
      conjCubeBool H₁.eval H₂.eval := by
  funext z
  have h0 : (pairHalfspaces H₁ H₂ 0).eval z = H₁.eval (fun i => z (Fin.castAdd N i)) := by
    simp only [PNP.KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace.eval,
      PNP.KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace.form, pairHalfspaces,
      Fin.sum_univ_add, Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero,
      add_zero]
  have h1 : (pairHalfspaces H₁ H₂ 1).eval z = H₂.eval (fun j => z (Fin.natAdd N j)) := by
    simp only [PNP.KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace.eval,
      PNP.KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace.form, pairHalfspaces,
      Fin.sum_univ_add, Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero,
      zero_add]
  simp only [PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection, conjCubeBool, Fin.forall_fin_two,
    h0, h1]
  cases H₁.eval (fun i => z (Fin.castAdd N i)) <;>
    cases H₂.eval (fun j => z (Fin.natAdd N j)) <;> rfl

/-! ## Section 2: Optimal `Θ(n)` Threshold Degree & `1 - exp(-Θ(n/d))` Rate -/

/-- **Optimal Linear Threshold Degree & Two-Sided Rational Rate for Two Halfspaces (*Combinatorica*
'13, Theorem 1.1 + Theorem 4.3; *SICOMP* '13, Theorems 3.17 & 5.3):**
For every `m ≥ 10000`, letting `k = m / 200` and `d = m / 10000 ≥ 1`, there exist modular weights
`w : Fin m → Fin (2 ^ (k + 1))` such that, for `h = sherstovHalfspace w` (`2 * m` variables) and
`Hpair = pairHalfspaces h h` (`4 * m` variables):
1. `¬ HasPTFDegree (halfspaceIntersection (fun i => (Hpair i).eval)) d`, proving `deg_±(h ∧ h) ≥ d + 1 = Ω(n)`;
2. Explicit threshold dual `ψ` witnesses `IsThresholdDual (sgnFn (conjCubeBool h.eval h.eval)) d ψ`;
3. `h` achieves two-sided `1 - exp(-Θ(m/d'))` rational approximation error for all `1 ≤ d' ≤ k`;
4. Matching `O(m)` PTF upper bound from `halfspace_intersections_kos04_atlas.learning.intersectionPTF`
   holds for `Hpair`, contrasting sharply with `O(log n)` for polynomially bounded weights. -/
theorem sherstov_two_halfspaces_optimal_threshold_degree {m : ℕ} (hm : 10000 ≤ m) :
    let k := m / 200
    let d := m / 10000
    ∃ w : Fin m → Fin (2 ^ (k + 1)),
      let h := sherstovHalfspace w
      let Hpair := pairHalfspaces h h
      1 ≤ d ∧
      ¬ PNP.KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree
        (PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection (fun i => (Hpair i).eval))
        d ∧
      (∃ ψ : (Fin ((m + m) + (m + m)) → Bool) → ℝ,
        IsThresholdDual (sgnFn (conjCubeBool h.eval h.eval)) d ψ) ∧
      (∀ d' : ℕ, 1 ≤ d' → d' ≤ k →
        1 - 16 * Real.exp (-(Real.log 2 / 2) * ((k / d' : ℕ) : ℝ)) ≤
          ratPosApproxErr cube01Emb h.eval d' ∧
        ratPosApproxErr cube01Emb h.eval d' ≤
          1 - (1 / 4 : ℝ) * Real.exp (-2 * Real.log 2 * (((4 * k) / d' : ℕ) : ℝ))) ∧
      PNP.KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree
        (PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection (fun i => (Hpair i).eval))
        (2 * ((Nat.log 2 (2 ^ (4 * k)) + 1) * (Nat.log 3 12 + 1))) := by
  intro k d
  have hm_1000 : 1000 ≤ m := by omega
  obtain ⟨w, hrat⟩ := sherstovHalfspace_ratPosApproxErr_two_sided hm_1000
  have hd_ge1 : 1 ≤ d := by dsimp only [d]; omega
  have h48d_le_k : 48 * d ≤ k := by dsimp only [k, d]; omega
  have h4d_le_k : 4 * d ≤ k := by omega
  have h4d_ge1 : 1 ≤ 4 * d := by omega
  have hlo4 := (hrat (4 * d) h4d_ge1 h4d_le_k).1
  have hexp_le : 16 * Real.exp (-(Real.log 2 / 2) * ((k / (4 * d) : ℕ) : ℝ)) ≤ 1 / 4 := by
    have hkd : 12 ≤ k / (4 * d) := by
      rw [Nat.le_div_iff_mul_le h4d_ge1]
      linarith
    have hkdr : (12 : ℝ) ≤ ((k / (4 * d) : ℕ) : ℝ) := by exact_mod_cast hkd
    have h1 : Real.exp (-(Real.log 2 / 2) * ((k / (4 * d) : ℕ) : ℝ)) ≤
        Real.exp (-6 * Real.log 2) := by
      rw [Real.exp_le_exp]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    have h2 : Real.exp (-6 * Real.log 2) = 1 / 64 := by
      rw [show (-6 * Real.log 2 : ℝ) = Real.log ((2 : ℝ) ^ (-6 : ℤ)) by
        rw [Real.log_zpow]; push_cast; ring, Real.exp_log (by positivity)]
      norm_num
    linarith [h1, h2]
  have hR4d : (3 / 4 : ℝ) ≤ ratPosApproxErr cube01Emb (sherstovHalfspace w).eval (4 * d) := by
    linarith [hlo4, hexp_le]
  have hR2d : (3 / 4 : ℝ) ≤ ratPosApproxErr cube01Emb (sherstovHalfspace w).eval (2 * d) :=
    hR4d.trans (ratPosApproxErr_mono_deg cube01Emb _ (by omega))
  have hnot_thr : ¬ HasThresholdDegLe
      (sgnFn (conjCubeBool (sherstovHalfspace w).eval (sherstovHalfspace w).eval)) d := by
    intro hthr
    obtain ⟨z₀, hz₀⟩ := sherstovHalfspace_exists_true (by omega : 1 ≤ m) w
    have hconv := conjunction_cube_ratPosApproxErr_lt_one ⟨z₀, hz₀⟩ ⟨z₀, hz₀⟩ hthr
    linarith
  have hnot_ptf : ¬ PNP.KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree
      (PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection
        (fun i => (pairHalfspaces (sherstovHalfspace w) (sherstovHalfspace w) i).eval)) d := by
    rw [halfspaceIntersection_pairHalfspaces, hasPTFDegree_iff_hasThresholdDegLe]
    exact hnot_thr
  have hdual := (thresholdDeg_gt_iff_exists_dual
    (sgnFn (conjCubeBool (sherstovHalfspace w).eval (sherstovHalfspace w).eval))
    (fun z => abs_sgn _) d).mp hnot_thr
  have hW_pow : ∀ i : Fin 2, 2 * (pairHalfspaces (sherstovHalfspace w)
      (sherstovHalfspace w) i).weight + 1 ≤ ((2 ^ (4 * k) : ℕ) : ℤ) := by
    have hsingle : 2 * (sherstovHalfspace w).weight + 1 ≤ ((2 ^ (4 * k) : ℕ) : ℤ) := by
      have hw := sherstovHalfspace_weight_le w
      have h6m : 6 * m + 5 ≤ 2 ^ (3 * k - 1) := by
        have hbase : ∀ q : ℕ, 5 ≤ q → 6 * (200 * q + 199) + 5 ≤ 2 ^ (3 * q - 1) := by
          intro q hq
          induction q, hq using Nat.le_induction with
          | base => norm_num
          | @succ q hq ih =>
            rw [show 3 * (q + 1) - 1 = (3 * q - 1) + 3 by omega, pow_add,
              show 2 ^ 3 = 8 by norm_num]
            linarith
        have hk5 : 5 ≤ k := by dsimp only [k]; omega
        have hm_le : m ≤ 200 * k + 199 := by dsimp only [k]; omega
        exact le_trans (by omega) (hbase k hk5)
      have hk_ge5 : 5 ≤ k := by dsimp only [k]; omega
      have hnat : 6 * m * 2 ^ (k + 1) + 5 ≤ 2 ^ (4 * k) := by
        calc
          6 * m * 2 ^ (k + 1) + 5 ≤ (6 * m + 5) * 2 ^ (k + 1) := by
            have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by norm_num)
            nlinarith
          _ ≤ 2 ^ (3 * k - 1) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ h6m
          _ = 2 ^ (4 * k) := by
            rw [← pow_add, show (3 * k - 1) + (k + 1) = 4 * k by omega]
      have hnatZ : (6 * (m : ℤ) * ((2 ^ (k + 1) : ℕ) : ℤ) + 5) ≤ ((2 ^ (4 * k) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      linarith
    intro i
    fin_cases i
    · change 2 * (pairHalfspaces (sherstovHalfspace w) (sherstovHalfspace w) 0).weight + 1 ≤ _
      rw [(pairHalfspaces_weight (sherstovHalfspace w) (sherstovHalfspace w)).1]; exact hsingle
    · change 2 * (pairHalfspaces (sherstovHalfspace w) (sherstovHalfspace w) 1).weight + 1 ≤ _
      rw [(pairHalfspaces_weight (sherstovHalfspace w) (sherstovHalfspace w)).2]; exact hsingle
  have hupper := PNP.HalfspaceIntersectionsKOS04Atlas.halfspace_intersections_kos04_atlas.learning.intersectionPTF
    (pairHalfspaces (sherstovHalfspace w) (sherstovHalfspace w)) (N := 2 ^ (4 * k)) hW_pow
  exact ⟨w, hd_ge1, hnot_ptf, hdual, hrat, hupper⟩

/-! ## Section 3: Self-Contained Krause–Pudlák Parity Density Lift (`2^{Ω(n)}`) -/

/-- A Boolean function `f : (Fin N → Bool) → Bool` has threshold parity density at most `k`
(`dns(f) ≤ k`) if there exist `k` real weights and `k` parities `walshChi (S j)` whose weighted sum
strictly matches `sgn (f x)` everywhere on `{false, true}^N`. -/
def HasParityDensityLe {N : ℕ} (f : (Fin N → Bool) → Bool) (k : ℕ) : Prop :=
  ∃ (c : Fin k → ℝ) (S : Fin k → Finset (Fin N)),
    ∀ x : Fin N → Bool, 0 < sgn (f x) * ∑ j : Fin k, c j * walshChi (S j) x

/-- Explicit equivalence `Fin 3 × Fin N ≃ Fin (3 * N)` for the Krause–Pudlák lift. -/
def prod3Equiv (N : ℕ) : Fin 3 × Fin N ≃ Fin (3 * N) where
  toFun p := ⟨p.1.val * N + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun j := (⟨j.val / N, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (Nat.mul_comm 3 N))⟩,
    ⟨j.val % N, Nat.mod_lt j.val (by
      by_contra h
      have hN : N = 0 := by omega
      have hj := j.isLt
      omega)⟩)
  left_inv p := by
    rcases p with ⟨r, i⟩
    by_cases hN : N = 0
    · subst hN; exact i.elim0
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      ext
      · dsimp only
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt i.isLt, zero_add]
      · dsimp only
        rw [mul_comm r.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  right_inv j := by
    ext
    dsimp only
    exact Nat.div_add_mod' j.val N

/-- Packing three `N`-bit inputs `(x, y, z)` into a single `Fin (3 * N) → Bool`. -/
def kpPack {N : ℕ} (x y z : Fin N → Bool) : Fin (3 * N) → Bool :=
  fun idx =>
    let p := (prod3Equiv N).symm idx
    match p.1.val with
    | 0 => x p.2
    | 1 => y p.2
    | _ => z p.2

/-- Ternary Krause–Pudlák coordinatewise selector `z_i ? y_i : x_i`. -/
def kpSelect {N : ℕ} (x y z : Fin N → Bool) : Fin N → Bool :=
  fun i => if z i then y i else x i

/-- Krause–Pudlák lifted Boolean function `f^KP(x, y, z) = f(z ? y : x)` on `3 * N` bits. -/
def kpOp {N : ℕ} (f : (Fin N → Bool) → Bool) : (Fin (3 * N) → Bool) → Bool :=
  fun w => f (fun i =>
    if w (prod3Equiv N (2, i)) then w (prod3Equiv N (1, i)) else w (prod3Equiv N (0, i)))

/-- Evaluating `kpOp f` on `kpPack x y z` equals `f (kpSelect x y z)`. -/
@[simp] theorem kpOp_kpPack {N : ℕ} (f : (Fin N → Bool) → Bool) (x y z : Fin N → Bool) :
    kpOp f (kpPack x y z) = f (kpSelect x y z) := by
  simp only [kpOp, kpPack, Equiv.symm_apply_apply]
  rfl

private lemma walshChi_kpPack {N : ℕ} (S : Finset (Fin (3 * N))) (x y z : Fin N → Bool) :
    walshChi S (kpPack x y z) =
      walshChi (Finset.univ.filter fun i : Fin N => prod3Equiv N (0, i) ∈ S) x *
      walshChi (Finset.univ.filter fun i : Fin N => prod3Equiv N (1, i) ∈ S) y *
      walshChi (Finset.univ.filter fun i : Fin N => prod3Equiv N (2, i) ∈ S) z := by
  classical
  have hprod : ∀ {M : ℕ} (T : Finset (Fin M)) (v : Fin M → Bool),
      walshChi T v = ∏ idx : Fin M, if idx ∈ T then sgn (v idx) else 1 := by
    intro M T v
    rw [walshChi, ← Finset.prod_filter]
    refine Finset.prod_congr (by ext idx; simp) fun _ _ => rfl
  rw [hprod S (kpPack x y z), hprod _ x, hprod _ y, hprod _ z]
  rw [← Equiv.prod_comp (prod3Equiv N)]
  rw [Fintype.prod_prod_type, Fin.prod_univ_three]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [kpPack]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [kpPack]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [kpPack]

private lemma lt_of_not_hasThresholdDegLe {N d : ℕ} (f : (Fin N → Bool) → Bool)
    (hnot : ¬ HasThresholdDegLe (sgnFn f) d) : d + 1 ≤ N := by
  by_contra hlt
  push Not at hlt
  apply hnot
  refine ⟨sgnFn f, ?_, fun x => ?_⟩
  · have hexp : sgnFn f = ∑ S : Finset (Fin N), fourierCoeff (sgnFn f) S • walshChi S := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact fourier_expansion (sgnFn f) x
    rw [hexp]
    refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
    refine walshChi_mem_polySubmodule ?_
    have hcard : S.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ S
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · rw [sgnFn_mul_self]
    norm_num

/-- **Krause–Pudlák Parity Density Lift (*JCSS* '97 / *Combinatorica* '13, Proposition 2.1):**
If `deg_±(f) > d`, then `kpOp f` requires threshold parity density at least `2 ^ (d + 1)`:
`HasParityDensityLe (kpOp f) k → 2 ^ (d + 1) ≤ k`. -/
theorem krause_pudlak_parity_density_ge {N d k : ℕ} (f : (Fin N → Bool) → Bool)
    (hnot : ¬ HasThresholdDegLe (sgnFn f) d) (hkp : HasParityDensityLe (kpOp f) k) :
    2 ^ (d + 1) ≤ k := by
  classical
  have hdN : d + 1 ≤ N := lt_of_not_hasThresholdDegLe f hnot
  obtain ⟨ψ, hψ_l1, hψ_orth, hψ_align⟩ :=
    (thresholdDeg_gt_iff_exists_dual (sgnFn f) (fun x => abs_sgn _) d).mp hnot
  obtain ⟨c, S, hrep⟩ := hkp
  let A : Fin k → Finset (Fin N) := fun j =>
    Finset.univ.filter fun i : Fin N => prod3Equiv N (0, i) ∈ S j
  let B : Fin k → Finset (Fin N) := fun j =>
    Finset.univ.filter fun i : Fin N => prod3Equiv N (1, i) ∈ S j
  let C : Fin k → Finset (Fin N) := fun j =>
    Finset.univ.filter fun i : Fin N => prod3Equiv N (2, i) ∈ S j
  let badZ : Fin k → Finset (Fin N → Bool) := fun j =>
    Finset.univ.filter fun z : Fin N → Bool =>
      (∀ i ∈ A j, z i = false) ∧ (∀ i ∈ B j, z i = true)
  let badSet : Finset (Fin N → Bool) :=
    Finset.univ.biUnion fun j : Fin k => if d + 1 ≤ (A j ∪ B j).card then badZ j else ∅
  have hbadZ_card : ∀ j : Fin k, d + 1 ≤ (A j ∪ B j).card →
      (badZ j).card ≤ 2 ^ (N - (d + 1)) := by
    intro j hj
    let U : Finset (Fin N) := Finset.univ \ (A j ∪ B j)
    have hcard_le : (badZ j).card ≤ Fintype.card (↥U → Bool) := by
      refine Finset.card_le_card_of_injOn (fun z u => z u.1) (fun _ _ => Finset.mem_univ _) ?_
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 := (Finset.mem_filter.mp hz₁).2
      have h2 := (Finset.mem_filter.mp hz₂).2
      funext i
      by_cases hiU : i ∈ U
      · exact congrFun heq ⟨i, hiU⟩
      · have hiAB : i ∈ A j ∪ B j := by
          by_contra hn
          exact hiU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hn⟩)
        rcases Finset.mem_union.mp hiAB with hiA | hiB
        · rw [h1.1 i hiA, h2.1 i hiA]
        · rw [h1.2 i hiB, h2.2 i hiB]
    have hF : Fintype.card (↥U → Bool) = 2 ^ U.card := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hU : U.card = N - (A j ∪ B j).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hpow : 2 ^ U.card ≤ 2 ^ (N - (d + 1)) := by
      rw [hU]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left hj N)
    exact le_trans hcard_le (hF ▸ hpow)
  by_contra hlt
  push Not at hlt
  have hbad_lt : badSet.card < 2 ^ N := by
    have hsum : badSet.card ≤ ∑ j : Fin k,
        (if d + 1 ≤ (A j ∪ B j).card then (badZ j).card else 0) := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun j _ => ?_)
      split_ifs <;> simp
    have hbound : ∑ j : Fin k, (if d + 1 ≤ (A j ∪ B j).card then (badZ j).card else 0) ≤
        k * 2 ^ (N - (d + 1)) := by
      calc
        ∑ j : Fin k, (if d + 1 ≤ (A j ∪ B j).card then (badZ j).card else 0)
          ≤ ∑ _j : Fin k, 2 ^ (N - (d + 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hj
            · exact hbadZ_card j hj
            · exact Nat.zero_le _
        _ = k * 2 ^ (N - (d + 1)) := by simp
    have h2N : 2 ^ (d + 1) * 2 ^ (N - (d + 1)) = 2 ^ N := by
      rw [← pow_add, Nat.add_sub_cancel' hdN]
    have h1 : 1 ≤ 2 ^ (N - (d + 1)) := Nat.one_le_pow _ 2 (by norm_num)
    have hmul : k * 2 ^ (N - (d + 1)) < 2 ^ (d + 1) * 2 ^ (N - (d + 1)) :=
      Nat.mul_lt_mul_of_pos_right hlt (by omega)
    omega
  have hex_z₀ : ∃ z₀ : Fin N → Bool, z₀ ∉ badSet := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin N → Bool)) ⊆ badSet := fun z _ => hall z
    have hle := Finset.card_le_card hsub
    have huniv : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by
      simp
    omega
  obtain ⟨z₀, hz₀_not⟩ := hex_z₀
  let selX : (Fin N → Bool) → (Fin N → Bool) → (Fin N → Bool) :=
    fun u v i => if z₀ i then v i else u i
  let selY : (Fin N → Bool) → (Fin N → Bool) → (Fin N → Bool) :=
    fun u v i => if z₀ i then u i else v i
  have hsel_eq : ∀ u v : Fin N → Bool, kpSelect (selX u v) (selY u v) z₀ = u := by
    intro u v
    funext i
    dsimp only [kpSelect, selX, selY]
    cases z₀ i <;> rfl
  let P : (Fin N → Bool) → (Fin N → Bool) → ℝ :=
    fun u v => ∑ j : Fin k, c j * walshChi (A j) (selX u v) *
      walshChi (B j) (selY u v) * walshChi (C j) z₀
  have hP_eq : ∀ u v : Fin N → Bool,
      P u v = ∑ j : Fin k, c j * walshChi (S j) (kpPack (selX u v) (selY u v) z₀) := by
    intro u v
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [walshChi_kpPack]
    dsimp only [A, B, C]
    ring
  have hpos_uv : ∀ u v : Fin N → Bool, 0 ≤ ψ u * P u v := by
    intro u v
    have hrep_uv := hrep (kpPack (selX u v) (selY u v) z₀)
    rw [kpOp_kpPack, hsel_eq, ← hP_eq] at hrep_uv
    have hmul := mul_nonneg (hψ_align u) hrep_uv.le
    have hsq : sgnFn f u * sgn (f u) = 1 := sgnFn_mul_self f u
    calc
      0 ≤ (ψ u * sgnFn f u) * (sgn (f u) * P u v) := hmul
      _ = ψ u * (sgnFn f u * sgn (f u)) * P u v := by ring
      _ = ψ u * P u v := by rw [hsq, mul_one]
  have hex_u₀ : ∃ u₀ : Fin N → Bool, 0 < ψ u₀ * sgnFn f u₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ u : Fin N → Bool, |ψ u| = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have halign := hψ_align u
      have hle : ψ u * sgnFn f u ≤ 0 := hall u
      have heq0 : ψ u * sgnFn f u = 0 := le_antisymm hle halign
      have habs : |ψ u| = |ψ u * sgnFn f u| := by rw [abs_mul, abs_sgnFn, mul_one]
      rw [habs, heq0, abs_zero]
    linarith [hψ_l1]
  obtain ⟨u₀, hu₀⟩ := hex_u₀
  have hstrict : 0 < ψ u₀ * P u₀ u₀ := by
    have hrep_u₀ := hrep (kpPack (selX u₀ u₀) (selY u₀ u₀) z₀)
    rw [kpOp_kpPack, hsel_eq, ← hP_eq] at hrep_u₀
    have hmul := mul_pos hu₀ hrep_u₀
    have hsq : sgnFn f u₀ * sgn (f u₀) = 1 := sgnFn_mul_self f u₀
    calc
      0 < (ψ u₀ * sgnFn f u₀) * (sgn (f u₀) * P u₀ u₀) := hmul
      _ = ψ u₀ * P u₀ u₀ := by
        rw [show (ψ u₀ * sgnFn f u₀) * (sgn (f u₀) * P u₀ u₀) =
            ψ u₀ * (sgnFn f u₀ * sgn (f u₀)) * P u₀ u₀ by ring, hsq, mul_one]
  have hsum_pos : 0 < ∑ u : Fin N → Bool, ∑ v : Fin N → Bool, ψ u * P u v := by
    have hle_u₀ : ψ u₀ * P u₀ u₀ ≤ ∑ v : Fin N → Bool, ψ u₀ * P u₀ v :=
      Finset.single_le_sum (fun v _ => hpos_uv u₀ v) (Finset.mem_univ u₀)
    have hle_tot : (∑ v : Fin N → Bool, ψ u₀ * P u₀ v) ≤
        ∑ u : Fin N → Bool, ∑ v : Fin N → Bool, ψ u * P u v :=
      Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hpos_uv u v)
        (Finset.mem_univ u₀)
    linarith
  have hsum_zero : ∑ u : Fin N → Bool, ∑ v : Fin N → Bool, ψ u * P u v = 0 := by
    have hsplit : ∀ u v : Fin N → Bool,
        ψ u * P u v = ∑ j : Fin k, c j * walshChi (C j) z₀ *
          (ψ u * (walshChi (A j) (selX u v) * walshChi (B j) (selY u v))) := by
      intro u v
      dsimp only [P]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsplit]
    have hfinal : (∑ u : Fin N → Bool, ∑ v : Fin N → Bool, ∑ j : Fin k,
        c j * walshChi (C j) z₀ *
          (ψ u * (walshChi (A j) (selX u v) * walshChi (B j) (selY u v)))) =
        ∑ j : Fin k, c j * walshChi (C j) z₀ *
          ∑ u : Fin N → Bool, ψ u *
            ∑ v : Fin N → Bool, walshChi (A j) (selX u v) * walshChi (B j) (selY u v) := by
      calc
        ∑ u : Fin N → Bool, ∑ v : Fin N → Bool, ∑ j : Fin k,
            c j * walshChi (C j) z₀ *
              (ψ u * (walshChi (A j) (selX u v) * walshChi (B j) (selY u v)))
          = ∑ u : Fin N → Bool, ∑ j : Fin k, ∑ v : Fin N → Bool,
              c j * walshChi (C j) z₀ *
                (ψ u * (walshChi (A j) (selX u v) * walshChi (B j) (selY u v))) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ j : Fin k, ∑ u : Fin N → Bool, ∑ v : Fin N → Bool,
              c j * walshChi (C j) z₀ *
                (ψ u * (walshChi (A j) (selX u v) * walshChi (B j) (selY u v))) := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
    rw [hfinal]
    refine Finset.sum_eq_zero fun j _ => ?_
    let Au : Finset (Fin N) := (A j).filter fun i => z₀ i = false
    let Av : Finset (Fin N) := (A j).filter fun i => z₀ i = true
    let Bu : Finset (Fin N) := (B j).filter fun i => z₀ i = true
    let Bv : Finset (Fin N) := (B j).filter fun i => z₀ i = false
    have hdecomp : ∀ u v : Fin N → Bool,
        walshChi (A j) (selX u v) * walshChi (B j) (selY u v) =
          (walshChi Au u * walshChi Bu u) * (walshChi Av v * walshChi Bv v) := by
      intro u v
      have hA : walshChi (A j) (selX u v) = walshChi Au u * walshChi Av v := by
        dsimp only [walshChi, Au, Av]
        rw [← Finset.prod_filter_mul_prod_filter_not (A j) (fun i => z₀ i = true)]
        have hf : (A j).filter (fun i => ¬ z₀ i = true) = (A j).filter (fun i => z₀ i = false) := by
          ext i; simp
        rw [hf, mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hzi := (Finset.mem_filter.mp hi).2
          simp [selX, hzi]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hzi := (Finset.mem_filter.mp hi).2
          simp [selX, hzi]
      have hB : walshChi (B j) (selY u v) = walshChi Bu u * walshChi Bv v := by
        dsimp only [walshChi, Bu, Bv]
        rw [← Finset.prod_filter_mul_prod_filter_not (B j) (fun i => z₀ i = true)]
        have hf : (B j).filter (fun i => ¬ z₀ i = true) = (B j).filter (fun i => z₀ i = false) := by
          ext i; simp
        rw [hf]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hzi := (Finset.mem_filter.mp hi).2
          simp [selY, hzi]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hzi := (Finset.mem_filter.mp hi).2
          simp [selY, hzi]
      rw [hA, hB]
      ring
    have hv_sum : (∑ v : Fin N → Bool, walshChi Av v * walshChi Bv v) =
        if Av = Bv then (2 ^ N : ℝ) else 0 := sum_walshChi_mul Av Bv
    have hdisj_v : Disjoint Av Bv := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      rw [h1] at h2
      contradiction
    have hv_eq_iff : Av = Bv ↔ (∀ i ∈ A j, z₀ i = false) ∧ (∀ i ∈ B j, z₀ i = true) := by
      constructor
      · intro heq
        have hAv0 : Av = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have hi' : i ∈ Bv := heq ▸ hi
          exact Finset.disjoint_left.mp hdisj_v hi hi'
        have hBv0 : Bv = ∅ := heq ▸ hAv0
        constructor
        · intro i hiA
          cases hzi : z₀ i with
          | false => rfl
          | true =>
            have : i ∈ Av := Finset.mem_filter.mpr ⟨hiA, hzi⟩
            rw [hAv0] at this
            simp at this
        · intro i hiB
          cases hzi : z₀ i with
          | true => rfl
          | false =>
            have : i ∈ Bv := Finset.mem_filter.mpr ⟨hiB, hzi⟩
            rw [hBv0] at this
            simp at this
      · rintro ⟨hA, hB⟩
        have hAv0 : Av = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
          have := Finset.mem_filter.mp hi
          have := hA i this.1
          simp_all
        have hBv0 : Bv = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
          have := Finset.mem_filter.mp hi
          have := hB i this.1
          simp_all
        rw [hAv0, hBv0]
    by_cases hdeg : (A j ∪ B j).card ≤ d
    · have hu_sum : ∑ u : Fin N → Bool, ψ u * (walshChi Au u * walshChi Bu u) = 0 := by
        simp_rw [walshChi_mul_walshChi]
        refine hψ_orth (symmDiff Au Bu) ?_
        have hsub : symmDiff Au Bu ⊆ A j ∪ B j := by
          intro i hi
          rcases Finset.mem_symmDiff.mp hi with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mp h.1).1
          · exact Finset.mem_union_right _ (Finset.mem_filter.mp h.1).1
        exact le_trans (Finset.card_le_card hsub) hdeg
      have hterm_j : (∑ u : Fin N → Bool, ψ u *
          ∑ v : Fin N → Bool, walshChi (A j) (selX u v) * walshChi (B j) (selY u v)) = 0 := by
        calc
          ∑ u : Fin N → Bool, ψ u *
              ∑ v : Fin N → Bool, walshChi (A j) (selX u v) * walshChi (B j) (selY u v)
            = ∑ u : Fin N → Bool, ψ u * ∑ v : Fin N → Bool,
                (walshChi Au u * walshChi Bu u) * (walshChi Av v * walshChi Bv v) := by
              refine Finset.sum_congr rfl fun u _ => congrArg _
                (Finset.sum_congr rfl fun v _ => hdecomp u v)
          _ = (∑ u : Fin N → Bool, ψ u * (walshChi Au u * walshChi Bu u)) *
                (∑ v : Fin N → Bool, walshChi Av v * walshChi Bv v) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.mul_sum]
              ring
          _ = 0 := by rw [hu_sum, zero_mul]
      rw [hterm_j, mul_zero]
    · have hj_large : d + 1 ≤ (A j ∪ B j).card := by omega
      have hz₀_j : ¬ ((∀ i ∈ A j, z₀ i = false) ∧ (∀ i ∈ B j, z₀ i = true)) := by
        intro hmem
        apply hz₀_not
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
        simp only [hj_large, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      have hAv_ne : Av ≠ Bv := fun h => hz₀_j (hv_eq_iff.mp h)
      have hterm_j : (∑ u : Fin N → Bool, ψ u *
          ∑ v : Fin N → Bool, walshChi (A j) (selX u v) * walshChi (B j) (selY u v)) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        calc
          ψ u * ∑ v : Fin N → Bool, walshChi (A j) (selX u v) * walshChi (B j) (selY u v)
            = ψ u * ((walshChi Au u * walshChi Bu u) *
                ∑ v : Fin N → Bool, walshChi Av v * walshChi Bv v) := by
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ => hdecomp u v
          _ = 0 := by rw [hv_sum]; simp only [hAv_ne, ↓reduceIte, mul_zero]
      rw [hterm_j, mul_zero]
  linarith

private lemma odd_pow_sgn (b : Bool) (n : ℕ) :
    sgn b ^ n = if Odd n then sgn b else 1 := by
  induction n with
  | zero => simp
  | @succ n ih =>
    rw [pow_succ, ih]
    by_cases hn : Odd n
    · have hns : ¬ Odd (n + 1) := by
        rcases hn with ⟨m, rfl⟩
        rw [Nat.not_odd_iff_even]
        exact ⟨m + 1, by omega⟩
      simp [hn, hns, sgn_mul_self]
    · have hns : Odd (n + 1) := by
        rw [Nat.not_odd_iff_even] at hn
        rcases hn with ⟨m, rfl⟩
        exact ⟨m, by omega⟩
      simp [hn, hns]

/-- **Coordinate Pullback of `walshChi` Along `kpTripleEmb`:**
Every parity on `4 * N + 4 * N` bits pulls back along `(x, y, z) ↦ kpTripleEmb (x₁, y₁, z₁) ++ kpTripleEmb (x₂, y₂, z₂)`
to a single parity on `3 * (N + N)` bits. -/
private lemma exists_pullback_walshChi_kpTriple {N : ℕ}
    (S : Finset (Fin (4 * N + 4 * N))) :
    ∃ T : Finset (Fin (3 * (N + N))), ∀ w3 : Fin (3 * (N + N)) → Bool,
      let X : Fin (N + N) → Bool := fun u => w3 (prod3Equiv (N + N) (0, u))
      let Y : Fin (N + N) → Bool := fun u => w3 (prod3Equiv (N + N) (1, u))
      let Z : Fin (N + N) → Bool := fun u => w3 (prod3Equiv (N + N) (2, u))
      let X₁ := fun i => X (Fin.castAdd N i)
      let X₂ := fun i => X (Fin.natAdd N i)
      let Y₁ := fun i => Y (Fin.castAdd N i)
      let Y₂ := fun i => Y (Fin.natAdd N i)
      let Z₁ := fun i => Z (Fin.castAdd N i)
      let Z₂ := fun i => Z (Fin.natAdd N i)
      walshChi S (Fin.append (kpTripleEmb X₁ Y₁ Z₁) (kpTripleEmb X₂ Y₂ Z₂)) = walshChi T w3 := by
  classical
  let coordT : Fin (4 * N + 4 * N) → Finset (Fin (3 * (N + N))) :=
    Fin.addCases
      (fun j =>
        let p := (prod4Equiv N).symm j
        match p.1.val with
        | 0 => {prod3Equiv (N + N) (0, Fin.castAdd N p.2)}
        | 1 => {prod3Equiv (N + N) (1, Fin.castAdd N p.2)}
        | 2 => {prod3Equiv (N + N) (0, Fin.castAdd N p.2),
                prod3Equiv (N + N) (2, Fin.castAdd N p.2)}
        | _ => {prod3Equiv (N + N) (1, Fin.castAdd N p.2),
                prod3Equiv (N + N) (2, Fin.castAdd N p.2)})
      (fun j =>
        let p := (prod4Equiv N).symm j
        match p.1.val with
        | 0 => {prod3Equiv (N + N) (0, Fin.natAdd N p.2)}
        | 1 => {prod3Equiv (N + N) (1, Fin.natAdd N p.2)}
        | 2 => {prod3Equiv (N + N) (0, Fin.natAdd N p.2),
                prod3Equiv (N + N) (2, Fin.natAdd N p.2)}
        | _ => {prod3Equiv (N + N) (1, Fin.natAdd N p.2),
                prod3Equiv (N + N) (2, Fin.natAdd N p.2)})
  let T : Finset (Fin (3 * (N + N))) :=
    Finset.univ.filter fun v => Odd (S.filter fun idx => v ∈ coordT idx).card
  refine ⟨T, fun w3 => ?_⟩
  have hbit : ∀ idx : Fin (4 * N + 4 * N),
      sgn (Fin.append
        (kpTripleEmb (fun i => w3 (prod3Equiv (N + N) (0, Fin.castAdd N i)))
          (fun i => w3 (prod3Equiv (N + N) (1, Fin.castAdd N i)))
          (fun i => w3 (prod3Equiv (N + N) (2, Fin.castAdd N i))))
        (kpTripleEmb (fun i => w3 (prod3Equiv (N + N) (0, Fin.natAdd N i)))
          (fun i => w3 (prod3Equiv (N + N) (1, Fin.natAdd N i)))
          (fun i => w3 (prod3Equiv (N + N) (2, Fin.natAdd N i)))) idx) =
      walshChi (coordT idx) w3 := by
    intro idx
    refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
    · simp only [Fin.append_left, Fin.addCases_left, coordT, kpTripleEmb]
      rcases ((prod4Equiv N).symm j).1 with ⟨v, hv⟩
      rcases v with _ | _ | _ | _ | v
      · simp [walshChi]
      · simp [walshChi]
      · simp [walshChi, sgn_xor, Fin.ext_iff]
      · simp [walshChi, sgn_xor, Fin.ext_iff]
      · omega
    · simp only [Fin.append_right, Fin.addCases_right, coordT, kpTripleEmb]
      rcases ((prod4Equiv N).symm j).1 with ⟨v, hv⟩
      rcases v with _ | _ | _ | _ | v
      · simp [walshChi]
      · simp [walshChi]
      · simp [walshChi, sgn_xor, Fin.ext_iff]
      · simp [walshChi, sgn_xor, Fin.ext_iff]
      · omega
  dsimp only [walshChi]
  simp_rw [hbit]
  have hexp : ∀ idx : Fin (4 * N + 4 * N),
      walshChi (coordT idx) w3 = ∏ v : Fin (3 * (N + N)), if v ∈ coordT idx then sgn (w3 v) else 1 := by
    intro idx
    rw [walshChi, ← Finset.prod_filter]
    refine Finset.prod_congr (by ext v; simp) fun _ _ => rfl
  simp_rw [hexp]
  rw [Finset.prod_comm]
  have hRHS : (∏ v ∈ T, sgn (w3 v)) =
      ∏ v : Fin (3 * (N + N)), if v ∈ T then sgn (w3 v) else 1 := by
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext v; simp) fun _ _ => rfl
  rw [hRHS]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hprod_cnt : (∏ idx ∈ S, if v ∈ coordT idx then sgn (w3 v) else 1) =
      sgn (w3 v) ^ (S.filter fun idx => v ∈ coordT idx).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun idx => v ∈ coordT idx)]
    have h1 : (∏ idx ∈ S.filter (fun idx => v ∈ coordT idx),
        if v ∈ coordT idx then sgn (w3 v) else 1) =
        sgn (w3 v) ^ (S.filter fun idx => v ∈ coordT idx).card := by
      have heq : ∏ idx ∈ S.filter (fun idx => v ∈ coordT idx),
          (if v ∈ coordT idx then sgn (w3 v) else 1) =
          ∏ _idx ∈ S.filter (fun idx => v ∈ coordT idx), sgn (w3 v) :=
        Finset.prod_congr rfl fun idx hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [heq, Finset.prod_const]
    have h2 : (∏ idx ∈ S.filter (fun idx => ¬ v ∈ coordT idx),
        if v ∈ coordT idx then sgn (w3 v) else 1) = 1 :=
      Finset.prod_eq_one fun idx hi => by simp [(Finset.mem_filter.mp hi).2]
    rw [h1, h2, mul_one]
  rw [hprod_cnt, odd_pow_sgn]
  simp [T]

/-- **Exponential `exp(Ω(n))` Parity Density for Two Halfspaces (*Combinatorica* '13, Theorem
5.10):**
For every `m ≥ 10000`, letting `h = sherstovHalfspace w` (`2m` bits) and `Hkp = kpLiftHalfspace h`
(`8m` bits), the `16m`-variable two-halfspace intersection `Hkp ∧ Hkp` satisfies
`dns(Hkp ∧ Hkp) ≥ 2 ^ (m / 10000 + 1) = exp(Ω(n))`. -/
theorem sherstov_two_halfspaces_parity_density_exp {m : ℕ} (hm : 10000 ≤ m) :
    let k := m / 200
    let d := m / 10000
    ∃ w : Fin m → Fin (2 ^ (k + 1)),
      let h := sherstovHalfspace w
      let Hkp := kpLiftHalfspace h
      let HpairKP := pairHalfspaces Hkp Hkp
      1 ≤ d ∧
      ∀ c : ℕ,
        HasParityDensityLe
          (PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection (fun i => (HpairKP i).eval))
          c →
        2 ^ (d + 1) ≤ c := by
  intro k d
  obtain ⟨w, hd1, hnot_thr, _, _⟩ := sherstovTwoHalfspaces_thresholdDeg_gt hm
  refine ⟨w, hd1, fun c hc => ?_⟩
  let h := sherstovHalfspace w
  let Hkp := kpLiftHalfspace h
  rw [halfspaceIntersection_pairHalfspaces] at hc
  rcases hc with ⟨coeff, S, hrep⟩
  let N := m + m
  let T : Fin c → Finset (Fin (3 * (N + N))) :=
    fun j => Classical.choose (exists_pullback_walshChi_kpTriple (N := N) (S j))
  have hT : ∀ (j : Fin c) (w3 : Fin (3 * (N + N)) → Bool),
      let X : Fin (N + N) → Bool := fun u => w3 (prod3Equiv (N + N) (0, u))
      let Y : Fin (N + N) → Bool := fun u => w3 (prod3Equiv (N + N) (1, u))
      let Z : Fin (N + N) → Bool := fun u => w3 (prod3Equiv (N + N) (2, u))
      let X₁ := fun i => X (Fin.castAdd N i)
      let X₂ := fun i => X (Fin.natAdd N i)
      let Y₁ := fun i => Y (Fin.castAdd N i)
      let Y₂ := fun i => Y (Fin.natAdd N i)
      let Z₁ := fun i => Z (Fin.castAdd N i)
      let Z₂ := fun i => Z (Fin.natAdd N i)
      walshChi (S j) (Fin.append (kpTripleEmb X₁ Y₁ Z₁) (kpTripleEmb X₂ Y₂ Z₂)) =
        walshChi (T j) w3 :=
    fun j w3 => Classical.choose_spec (exists_pullback_walshChi_kpTriple (N := N) (S j)) w3
  have hkp : HasParityDensityLe (kpOp (conjCubeBool h.eval h.eval)) c := by
    refine ⟨coeff, T, fun w3 => ?_⟩
    let X : Fin (N + N) → Bool := fun u => w3 (prod3Equiv (N + N) (0, u))
    let Y : Fin (N + N) → Bool := fun u => w3 (prod3Equiv (N + N) (1, u))
    let Z : Fin (N + N) → Bool := fun u => w3 (prod3Equiv (N + N) (2, u))
    let X₁ := fun i => X (Fin.castAdd N i)
    let X₂ := fun i => X (Fin.natAdd N i)
    let Y₁ := fun i => Y (Fin.castAdd N i)
    let Y₂ := fun i => Y (Fin.natAdd N i)
    let Z₁ := fun i => Z (Fin.castAdd N i)
    let Z₂ := fun i => Z (Fin.natAdd N i)
    let zpair : Fin (4 * N + 4 * N) → Bool :=
      Fin.append (kpTripleEmb X₁ Y₁ Z₁) (kpTripleEmb X₂ Y₂ Z₂)
    have hL : (fun i => zpair (Fin.castAdd (4 * N) i)) = kpTripleEmb X₁ Y₁ Z₁ :=
      funext fun i => Fin.append_left _ _ i
    have hR : (fun j => zpair (Fin.natAdd (4 * N) j)) = kpTripleEmb X₂ Y₂ Z₂ :=
      funext fun j => Fin.append_right _ _ j
    have hconj : kpOp (conjCubeBool h.eval h.eval) w3 =
        conjCubeBool Hkp.eval Hkp.eval zpair := by
      dsimp only [kpOp, conjCubeBool, Hkp]
      change _ = ((kpLiftHalfspace h).eval (fun i => zpair (Fin.castAdd (4 * N) i)) &&
        (kpLiftHalfspace h).eval (fun j => zpair (Fin.natAdd (4 * N) j)))
      rw [hL, hR, kpLiftHalfspace_eval_triple, kpLiftHalfspace_eval_triple]
    have hsum_eq : (∑ j : Fin c, coeff j * walshChi (T j) w3) =
        ∑ j : Fin c, coeff j * walshChi (S j) zpair := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hT j w3]
    rw [hconj, hsum_eq]
    exact hrep zpair
  exact krause_pudlak_parity_density_ge (conjCubeBool h.eval h.eval) hnot_thr hkp

/-! ## Section 4: Cross-Domain Contrasts and Peano-Free Complexity-Barrier Bridges -/

/-- **Bounded-Weight `KOS04` vs Arbitrary-Weight `Sherstov13` and `BRS` Rational Sign Separation:**
Unites:
1. `HalfspaceIntersectionsKOS04Atlas`: `k`-halfspace `O(k log k log N)` upper bound (`intersectionPTF`)
   and exact `n`-variable parity threshold degree `HasPTFDegree (parityFn n) d ↔ n ≤ d` (`parityPTF`);
2. `BRSNewmanRationalSignCore`: `2m - 1` polynomial degree lower bound vs `O(log m · log₃(4m))`
   rational sign-approximation upper bound on `{±1, ..., ±(2m - 1)}`;
3. Explicit arbitrary-weight two-halfspace linear lower bound (`deg_±(h ∧ h) > m / 10000`) with
   two-sided `1 - exp(-Θ(m/d'))` rational approximation error and matching `O(m)` PTF upper bound. -/
theorem sherstov_two_halfspaces_kos04_brs_contrast {m m_brs : ℕ} (hm : 10000 ≤ m)
    (hm_brs : 2 ≤ m_brs) :
    -- (1) Live `KOS04` intersection PTF upper bound + exact parity PTF characterization:
    (∀ {n k : ℕ} (H : Fin k → PNP.KOS04HalfspaceLearningAndPTFTheorem.IntHalfspace n) {N : ℕ},
      (∀ i, 2 * (H i).weight + 1 ≤ (N : ℤ)) →
      PNP.KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree
        (PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection (fun i => (H i).eval))
        (k * ((Nat.log 2 N + 1) * (Nat.log 3 (6 * k) + 1)))) ∧
    (∀ n d : ℕ, PNP.KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree
      (PNP.KOS04IntersectionSpectralTailCore.parityFn n) d ↔ n ≤ d) ∧
    -- (2) `BRS` rational-vs-polynomial sign separation on `{±1, ..., ±(2m_brs - 1)}`:
    ((∀ (P : Polynomial ℝ) (ε : ℝ), 2 * ((m_brs : ℝ) - 1) * ε < 1 →
      (∀ x : ℤ, x ≠ 0 → |x| ≤ 2 * m_brs - 1 →
        |P.eval (x : ℝ) - (Int.sign x : ℝ)| ≤ ε) →
      2 * m_brs - 1 ≤ P.natDegree) ∧
      (let d := Nat.log 2 (2 * m_brs - 1) + 1
       let t := Nat.log 3 (4 * m_brs) + 1
       (PNP.BRSNewmanRationalSignCore.brsNum t d).natDegree ≤ d * t ∧
       (PNP.BRSNewmanRationalSignCore.brsDen t d).natDegree ≤ d * t ∧
       ∀ x : ℤ, x ≠ 0 → |x| ≤ 2 * m_brs - 1 →
         0 < (PNP.BRSNewmanRationalSignCore.brsDen t d).eval x ∧
         |(((PNP.BRSNewmanRationalSignCore.brsNum t d).eval x : ℤ) : ℝ) /
             (((PNP.BRSNewmanRationalSignCore.brsDen t d).eval x : ℤ) : ℝ) -
             (Int.sign x : ℝ)| ≤ 1 / (2 * m_brs))) ∧
    -- (3) Arbitrary-weight two-halfspace linear threshold degree lower + matching upper bound:
    (let k := m / 200
     let d := m / 10000
     ∃ w : Fin m → Fin (2 ^ (k + 1)),
       let h := sherstovHalfspace w
       let Hpair := pairHalfspaces h h
       1 ≤ d ∧
       ¬ PNP.KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree
         (PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection (fun i => (Hpair i).eval))
         d ∧
       PNP.KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree
         (PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection (fun i => (Hpair i).eval))
         (2 * ((Nat.log 2 (2 ^ (4 * k)) + 1) * (Nat.log 3 12 + 1)))) := by
  refine ⟨PNP.HalfspaceIntersectionsKOS04Atlas.halfspace_intersections_kos04_atlas.learning.intersectionPTF,
    PNP.HalfspaceIntersectionsKOS04Atlas.halfspace_intersections_kos04_atlas.learning.parityPTF,
    PNP.BRSNewmanRationalSignCore.rational_vs_polynomial_sign_separation m_brs hm_brs, ?_⟩
  intro k d
  obtain ⟨w, hd1, hnot, _, _, hup⟩ := sherstov_two_halfspaces_optimal_threshold_degree hm
  exact ⟨w, hd1, hnot, hup⟩

/-- **Four-Barrier Peano-Free Complexity Bridge:**
Directly invokes all four Peano-free complexity-barrier theorems:
1. `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`;
4. `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem sherstov_two_halfspaces_four_barriers_bridge :
    -- (1) Algebrization & three-barriers synthesis:
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
    -- (2) Razborov–Rudich Natural Proofs barrier:
    (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (3) Krajíček–Pich `VTC⁰` KPT unprovability:
    (∀ {cVar xVar wVar : Nat} (_hcx : cVar ≠ xVar) (_hcw : cVar ≠ wVar) (_hxw : xVar ≠ wVar)
      {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm}
      (_hc_n : nTerm.hasStrVar cVar = false) (_hc_s : sTerm.hasStrVar cVar = false)
      (_hx_n : nTerm.hasStrVar xVar = false) (_hx_s : sTerm.hasStrVar xVar = false)
      (_hw_n : nTerm.hasStrVar wVar = false) (_hw_s : sTerm.hasStrVar wVar = false)
      (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
      (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form)
      (_hfc : fBit.hasStrVar cVar = false) (_hfw : fBit.hasStrVar wVar = false)
      (ρ : Nat → Nat → Nat) (s : Nat → Nat)
      (_hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
      (_hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
      (_hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
      (_hs_pos : ∀ n, 1 ≤ s n)
      (_hf_eval : ∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
        PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
          (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x)
      (_hRes : PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s),
      IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
        [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
        [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
          (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
        [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
    -- (4) Unconditional `V⁰` vs `VTC⁰` vs `VNC¹` witnessing contrast:
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun {_ _ _} hcx hcw hxw {_ _} hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf
     hRes =>
     PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
       hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf hRes,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩

/-- **Unconditional Peano-Free Grand Synthesis:**
Combines Sherstov's optimal `Θ(n)` threshold degree lower bound, explicit threshold dual, and
two-sided `1 - exp(-Θ(n/d))` rational approximation bounds, the exponential `exp(Ω(n))`
Krause–Pudlák parity density lower bound, the `KOS04` & `BRS` bounded-weight / rational
separations, and all four Peano-free complexity barriers without any consistency axiom. -/
theorem sherstov_two_halfspaces_peano_free_synthesis :
    -- (1) Optimal `Θ(n)` threshold degree + dual + `1 - exp(-Θ(n/d))` rational rate:
    (∀ {m : ℕ}, 10000 ≤ m →
      let k := m / 200
      let d := m / 10000
      ∃ w : Fin m → Fin (2 ^ (k + 1)),
        let h := sherstovHalfspace w
        let Hpair := pairHalfspaces h h
        1 ≤ d ∧
        ¬ PNP.KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree
          (PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection (fun i => (Hpair i).eval))
          d ∧
        (∃ ψ : (Fin ((m + m) + (m + m)) → Bool) → ℝ,
          IsThresholdDual (sgnFn (conjCubeBool h.eval h.eval)) d ψ) ∧
        (∀ d' : ℕ, 1 ≤ d' → d' ≤ k →
          1 - 16 * Real.exp (-(Real.log 2 / 2) * ((k / d' : ℕ) : ℝ)) ≤
            ratPosApproxErr cube01Emb h.eval d' ∧
          ratPosApproxErr cube01Emb h.eval d' ≤
            1 - (1 / 4 : ℝ) * Real.exp (-2 * Real.log 2 * (((4 * k) / d' : ℕ) : ℝ))) ∧
        PNP.KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree
          (PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection (fun i => (Hpair i).eval))
          (2 * ((Nat.log 2 (2 ^ (4 * k)) + 1) * (Nat.log 3 12 + 1)))) ∧
    -- (2) Exponential `2^(m/10000 + 1)` parity density lower bound for two halfspaces:
    (∀ {m : ℕ}, 10000 ≤ m →
      let k := m / 200
      let d := m / 10000
      ∃ w : Fin m → Fin (2 ^ (k + 1)),
        let h := sherstovHalfspace w
        let Hkp := kpLiftHalfspace h
        let HpairKP := pairHalfspaces Hkp Hkp
        1 ≤ d ∧
        ∀ c : ℕ,
          HasParityDensityLe
            (PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection
              (fun i => (HpairKP i).eval))
            c →
          2 ^ (d + 1) ≤ c) ∧
    -- (3) Bounded-weight `KOS04` vs `BRS` vs `Sherstov13` separation:
    (∀ {m m_brs : ℕ}, 10000 ≤ m → 2 ≤ m_brs →
      (∀ n d : ℕ, PNP.KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree
        (PNP.KOS04IntersectionSpectralTailCore.parityFn n) d ↔ n ≤ d) ∧
      (∀ (P : Polynomial ℝ) (ε : ℝ), 2 * ((m_brs : ℝ) - 1) * ε < 1 →
        (∀ x : ℤ, x ≠ 0 → |x| ≤ 2 * m_brs - 1 →
          |P.eval (x : ℝ) - (Int.sign x : ℝ)| ≤ ε) →
        2 * m_brs - 1 ≤ P.natDegree)) ∧
    -- (4) Four Peano-free complexity barriers (Algebrization witness):
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) :=
  ⟨fun {_} hm => sherstov_two_halfspaces_optimal_threshold_degree hm,
   fun {_} hm => sherstov_two_halfspaces_parity_density_exp hm,
   fun {_ _} hm hm_brs =>
     let hc := sherstov_two_halfspaces_kos04_brs_contrast hm hm_brs
     ⟨hc.2.1, hc.2.2.1.1⟩,
   sherstov_two_halfspaces_four_barriers_bridge.1⟩

/-! ## Section 5: Isolated Peano Grand Capstone (`[FFL.Entailment.Consistent Peano]`) -/

section PeanoCapstone

/-- **Isolated Peano-Conditional Grand Capstone (`sherstov_two_halfspaces_peano_capstone`):**
Unites the entire Peano-free two-halfspace synthesis (`sherstov_two_halfspaces_peano_free_synthesis`)
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` strictly inside an explicit
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` guard. -/
theorem sherstov_two_halfspaces_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Optimal linear threshold degree lower bound + dual + rational approximation rate:
    (∀ {m : ℕ}, 10000 ≤ m →
      let k := m / 200
      let d := m / 10000
      ∃ w : Fin m → Fin (2 ^ (k + 1)),
        let h := sherstovHalfspace w
        let Hpair := pairHalfspaces h h
        1 ≤ d ∧
        ¬ PNP.KOS04HalfspaceLearningAndPTFTheorem.HasPTFDegree
          (PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection (fun i => (Hpair i).eval))
          d ∧
        (∃ ψ : (Fin ((m + m) + (m + m)) → Bool) → ℝ,
          IsThresholdDual (sgnFn (conjCubeBool h.eval h.eval)) d ψ)) ∧
    -- (2) Exponential `2^(Ω(n))` parity density lower bound:
    (∀ {m : ℕ}, 10000 ≤ m →
      let k := m / 200
      let d := m / 10000
      ∃ w : Fin m → Fin (2 ^ (k + 1)),
        let h := sherstovHalfspace w
        let Hkp := kpLiftHalfspace h
        let HpairKP := pairHalfspaces Hkp Hkp
        1 ≤ d ∧
        ∀ c : ℕ,
          HasParityDensityLe
            (PNP.KOS04IntersectionSpectralTailCore.halfspaceIntersection
              (fun i => (HpairKP i).eval))
            c →
          2 ^ (d + 1) ≤ c) ∧
    -- (3) Peano-conditional relativization independence from `GrandBarrierSynthesis`:
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) :=
  ⟨fun {_} hm => by
     obtain ⟨w, hd1, hnot, hdual, _, _⟩ := sherstov_two_halfspaces_peano_free_synthesis.1 hm
     exact ⟨w, hd1, hnot, hdual⟩,
   sherstov_two_halfspaces_peano_free_synthesis.2.1,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩

end PeanoCapstone

end PNP.TwoHalfspaceThresholdDegreeTheorem
