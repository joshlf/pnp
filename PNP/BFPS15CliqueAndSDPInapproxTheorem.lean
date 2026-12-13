/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFPS15NestedPolyhedraFactorCore
import PNP.BFPS15HighErrorRazborovUDISJCore
import PNP.LRSSDPExtendedFormulationLB
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.QuantumPinskerSDPEntropyCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Polyhedral Inapproximability of `CUT`, `CLIQUE`, and Spectrahedra (`BFPS15` `Prop 3`, `Thms 6–10`)

This module formalizes the unconditional approximate extended-formulation lower bounds of
Gábor Braun, Samuel Fiorini, Sebastian Pokutta, and David Steurer,
*"Approximation Limits of Linear Programs (Beyond Hierarchies)"* (*FOCS '12*, pp. 480–489,
`doi:10.1109/focs.2012.10`; *Math. Oper. Res.* 40(3):756–772, 2015,
`doi:10.1287/moor.2014.0694`; `arXiv:1204.0957v3`):

1. **Unconditional `Proposition 3` (Section 1):**
   Instantiates the cut-cone/correlation-cone homogenization reduction of
   `PNP.BFPS15NestedPolyhedraFactorCore` with `Theorem 5` of
   `PNP.BFPS15HighErrorRazborovUDISJCore` at `ρ = 1`, proving that every `ρ`-approximate EF of
   `CUT(n)` (`ρ ≥ 1`, arbitrary!) has size `2 ^ Ω(n)` independent of `ρ`.
2. **The Hard Pair `(COR(n), Q(n))` & `Theorem 6` (Section 2):**
   Defines `COR(n) = conv({b bᵀ})` and `Q(n) = {x ∈ ℝ^{n×n} | ∀ a ∈ {0,1}ⁿ, ⟨2 diag(a) - aaᵀ, x⟩ ≤ 1}`,
   proves that the slack matrix of `(COR(n), ρ Q(n))` equals `(1 - aᵀ b)² + ρ - 1` (a `ρ`-extension
   of `UDISJ_n`), and derives explicit non-asymptotic and asymptotic lower bounds `xc(COR(n), ρ Q(n))`
   for both constant `ρ` (`2 ^ Ω(n)`) and polynomial `ρ = O(n ^ β)` (`2 ^ Ω(n ^ (1 - 2β))`).
3. **Repaired `CLIQUE` Linear Encoding (`[BFPS15-E2, E2b]`), `Lemma 7`, & `Theorem 8` (Section 3):**
   Formalizes the faithful linear encoding `cliqueEncoding n` of maximum clique on graphs
   `V(G) ⊆ [n]` with symmetric weights `w^G` and exact clique number `ω(G)`. Explicitly refutes
   two inaccuracies in `§4.2` of the paper:
   - `[BFPS15-E2]`: `Q_{all}` defined by `⟨w^G, x⟩ ≤ ω(G)` does NOT imply `x_{ij} ≥ 0` for `i ≠ j`
     (refuted by the `2 × 2` skew-symmetric witness `[[0, -1], [1, 0]]`);
   - `[BFPS15-E2b]`: when `V(G) ⊊ [n]`, `b bᵀ` can attain `ω(G)` without `b` being a clique of `G`
     (refuted at `n = 3`, `V(G) = {0, 1}`, `b = (1, 1, 1)`), repaired to the exact `↔` theorem that
     `b bᵀ` maximizes `⟨w^G, ·⟩` iff `{i ∈ V(G) | b i = true}` is a maximum clique of `G`.
   Proves `Lemma 7` (`Q_{all} ⊆ Q(n)`) and `Theorem 8` (an explicit `2 n²`-size `n`-approximate EF
   via `[0, 1]^{n×n}` versus `2 ^ Ω(n ^ (2ε))` size for every `n^{1/2 - ε}`-approximate EF).
4. **Spectrahedron `Lemma 9`, Exponential SDP-vs-LP Separation `Theorem 10`, & `LRSSDP` Upgrade
   (Section 4):**
   Constructs the explicit `(n + 1)`-dimensional spectrahedron `S` via
   `LRSSDPExtendedFormulationLB.outerProd_isPSD`, proves `COR(n) ⊆ S ⊆ Q(n)` (`Lemma 9`),
   proves `S_{ρ - 1} ⊆ ρ Q(n)` via `‖2 diag(a) - aaᵀ‖_∞ ≤ 1`, and proves `Theorem 10` (every
   polyhedron `S ⊆ K ⊆ S_{ρ - 1}` requires `xc(K) = 2 ^ Ω(n ^ (1 - 2β))`), upgrading the finite
   `4 × 4` separation `LRSSDPExtendedFormulationLB.sepMat4_psd_rank_two_vs_nn_rank_ge_four` to an
   asymptotic exponential separation between approximate LP and exact SDP extended formulations.
-/

set_option autoImplicit false

namespace PNP.BFPS15CliqueAndSDPInapproxTheorem

open Classical
open PNP.BFPS15NestedPolyhedraFactorCore
open PNP.BFPS15HighErrorRazborovUDISJCore
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.LRSSDPExtendedFormulationLB
open PNP.QuantumPinskerSDPEntropyCore (RMat IsPSDMat matInner)

-- Helper: absorb an additive `+ 1` on the RHS when the exponent has `≥ 1` slack (`2^x ≥ 2^y + 1`).
private theorem two_rpow_le_of_add_one {x y : ℝ} {r : Nat}
    (hy : 0 ≤ y) (hxy : y + 1 ≤ x) (h : (2 : ℝ) ^ x ≤ (r : ℝ) + 1) :
    (2 : ℝ) ^ y ≤ (r : ℝ) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ y := Real.one_le_rpow (by norm_num) hy
  have h2 : (2 : ℝ) ^ (y + 1) ≤ (2 : ℝ) ^ x :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hxy
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at h2
  linarith

/-! ## Section 1: Unconditional `Proposition 3` (`CUT(n)` Approximate EF Exponential LB) -/

section Prop3Unconditional

/-- **`BFPS15` Proposition 3 (Explicit Non-Asymptotic Form):**
For EVERY `n ≥ 5`, EVERY approximation factor `ρ ≥ 1` (arbitrarily large!), and EVERY size-`r`
`ρ`-approximate extended formulation of `CUT(n)`, letting `ℓ := (n - 1) / 4 ≥ 1`,
`(1 / (4 * (2 * ℓ + 1))) * 2 ^ (ℓ / 45) ≤ r + 1`. -/
theorem bfps15_prop3_max_cut_approx_ef_explicit {n r : Nat} (hn : 5 ≤ n) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hEF : HasCutApproxEF n ρ r) :
    (1 / (4 * (2 * (((n - 1) / 4 : Nat) : ℝ) + 1))) *
      (2 : ℝ) ^ ((((n - 1) / 4 : Nat) : ℝ) / 45) ≤ (r : ℝ) + 1 := by
  have hsplit : n = (n - 2) + 2 := by omega
  have hEF' : HasCutApproxEF ((n - 2) + 2) ρ r := hsplit ▸ hEF
  have hrk : HasNonnegRank (udisjSqMat (n - 2)) (r + 1) :=
    bfps15_prop3_cut_approx_ef_yields_udisjSq_nonnegRank hρ hEF'
  have h5 := bfps15_theorem5_explicit (n := n - 2) (by omega) le_rfl
    (udisjSqMat_is_one_extension (n - 2)) hrk
  have hdiv : (n - 2 + 1) / 4 = (n - 1) / 4 := by congr 1; omega
  rw [hdiv] at h5
  have hsimp : (1 / (4 * (1 : ℝ) * (2 * (((n - 1) / 4 : Nat) : ℝ) + 1))) *
      (2 : ℝ) ^ ((((n - 1) / 4 : Nat) : ℝ) / (45 * (1 : ℝ) ^ 2)) =
      (1 / (4 * (2 * (((n - 1) / 4 : Nat) : ℝ) + 1))) *
        (2 : ℝ) ^ ((((n - 1) / 4 : Nat) : ℝ) / 45) := by ring_nf
  rw [hsimp] at h5
  push_cast at h5
  exact h5

/-- **`BFPS15` Proposition 3 (Unconditional `2 ^ Ω(n)` Lower Bound Independent of `ρ`):**
There exists an explicit constant `N₀` such that for ALL `n ≥ N₀` and ALL `ρ ≥ 1`, every size-`r`
`ρ`-approximate extended formulation of `CUT(n)` satisfies `2 ^ (n / 500) ≤ r`. -/
theorem bfps15_prop3_max_cut_approx_ef_exp_lb :
    ∃ N₀ : Nat, ∀ {n r : Nat} {ρ : ℝ}, N₀ ≤ n → 1 ≤ ρ → HasCutApproxEF n ρ r →
      (2 : ℝ) ^ ((n : ℝ) / 500) ≤ (r : ℝ) := by
  obtain ⟨M₀, hM₀⟩ := bfps15_theorem5_part_i (ρ := 1) le_rfl
  refine ⟨max (M₀ + 2) 5000, fun {n r ρ} hn hρ hEF => ?_⟩
  have hn5000 : 5000 ≤ n := le_trans (le_max_right _ _) hn
  have hsplit : n = (n - 2) + 2 := by omega
  have hEF' : HasCutApproxEF ((n - 2) + 2) ρ r := hsplit ▸ hEF
  have hrk : HasNonnegRank (udisjSqMat (n - 2)) (r + 1) :=
    bfps15_prop3_cut_approx_ef_yields_udisjSq_nonnegRank hρ hEF'
  have hm : M₀ ≤ n - 2 := by have := le_trans (le_max_left _ _) hn; omega
  have h5 := hM₀ hm (udisjSqMat_is_one_extension (n - 2)) hrk
  have h400 : ((n - 2 : Nat) : ℝ) / (400 * (1 : ℝ) ^ 2) = ((n : ℝ) - 2) / 400 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  rw [h400] at h5
  push_cast at h5
  refine two_rpow_le_of_add_one (by positivity) ?_ h5
  have hnR : (5000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5000
  linarith

end Prop3Unconditional

/-! ## Section 2: The Hard Pair `(COR(n), Q(n))` & `Theorem 6` -/

section Theorem6HardPair

/-- Correlation polytope `COR(n) = conv({b bᵀ | b ∈ {0, 1}ⁿ}) ⊆ ℝ^{n × n}`. -/
noncomputable def corPolytope (n : Nat) : InnerPolyhedron (n * n) (2 ^ n) 0 where
  verts j := corrVec n ((boolVecEquiv n).symm j)
  rays := Fin.elim0

/-- Constraint matrix `2 diag(a) - a aᵀ ∈ ℝ^{n × n}` flattened along `pairEquiv n` (`BFPS15` §4.1). -/
noncomputable def hardConstraintVec (n : Nat) (a : Fin n → Bool) (p : Fin (n * n)) : ℝ :=
  let i := ((pairEquiv n).symm p).1
  let j := ((pairEquiv n).symm p).2
  (if i = j then 2 * boolToReal (a i) else 0) - boolToReal (a i) * boolToReal (a j)

/-- Outer polyhedron `Q(n) = {x ∈ ℝ^{n × n} | ∀ a ∈ {0, 1}ⁿ, ⟨2 diag(a) - a aᵀ, x⟩ ≤ 1}`. -/
noncomputable def hardOuterQ (n : Nat) : OuterPolyhedron (n * n) (2 ^ n) where
  A i := hardConstraintVec n ((boolVecEquiv n).symm i)
  b _ := 1

/-- Exact slack matrix of `(COR(n), ρ Q(n))`: `S_{a, b} = (1 - aᵀ b)² + ρ - 1`. -/
def corHardSlackMat (n : Nat) (ρ : ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun a b => (1 - boolDot a b) ^ 2 + (ρ - 1)

/-- Entrywise `ℓ_∞` bound `|2 diag(a) - a aᵀ|_{ij} ≤ 1` (`[BFPS15-E4]`, used in `Theorem 10`). -/
theorem hardConstraintVec_abs_le_one (n : Nat) (a : Fin n → Bool) (p : Fin (n * n)) :
    |hardConstraintVec n a p| ≤ 1 := by
  unfold hardConstraintVec boolToReal
  dsimp only
  by_cases hij : ((pairEquiv n).symm p).1 = ((pairEquiv n).symm p).2
  · rw [hij]; cases a ((pairEquiv n).symm p).2 <;> norm_num
  · simp only [hij, ↓reduceIte]
    cases a ((pairEquiv n).symm p).1 <;> cases a ((pairEquiv n).symm p).2 <;> norm_num

/-- Exact Frobenius pairing `⟨2 diag(a) - a aᵀ, b bᵀ⟩ = 1 - (1 - aᵀ b)²`. -/
theorem vecDot_hardConstraint_corrVec (n : Nat) (a b : Fin n → Bool) :
    vecDot (hardConstraintVec n a) (corrVec n b) = 1 - (1 - boolDot a b) ^ 2 := by
  unfold vecDot hardConstraintVec corrVec corrPolytopeVertex
  rw [← Equiv.sum_comp (pairEquiv n)]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hpt : ∀ i j : Fin n,
      ((if i = j then 2 * boolToReal (a i) else 0) - boolToReal (a i) * boolToReal (a j)) *
        (((if b i then (1 : ℚ) else 0) * (if b j then (1 : ℚ) else 0) : ℚ) : ℝ) =
      (if i = j then 2 * (boolToReal (a i) * boolToReal (b i)) else 0) -
        (boolToReal (a i) * boolToReal (b i)) * (boolToReal (a j) * boolToReal (b j)) := by
    intro i j
    unfold boolToReal
    by_cases hij : i = j
    · subst hij; cases a i <;> cases b i <;> norm_num
    · simp only [hij, ↓reduceIte]; cases a i <;> cases a j <;> cases b i <;> cases b j <;> norm_num
  have hrew : (∑ i : Fin n, ∑ j : Fin n,
      ((if i = j then 2 * boolToReal (a i) else 0) - boolToReal (a i) * boolToReal (a j)) *
        (((if b i then (1 : ℚ) else 0) * (if b j then (1 : ℚ) else 0) : ℚ) : ℝ)) =
      (∑ i : Fin n, ∑ j : Fin n,
        (if i = j then 2 * (boolToReal (a i) * boolToReal (b i)) else 0)) -
      (∑ i : Fin n, ∑ j : Fin n,
        (boolToReal (a i) * boolToReal (b i)) * (boolToReal (a j) * boolToReal (b j))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hpt i j
  rw [hrew]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n,
      (if i = j then 2 * (boolToReal (a i) * boolToReal (b i)) else 0)) = 2 * boolDot a b := by
    unfold boolDot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hquad : (∑ i : Fin n, ∑ j : Fin n,
      (boolToReal (a i) * boolToReal (b i)) * (boolToReal (a j) * boolToReal (b j))) =
      (boolDot a b) ^ 2 := by
    unfold boolDot
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hdiag, hquad]
  ring

/-- `COR(n) ⊆ Q(n)` (`NestedPolyhedra (corPolytope n) (hardOuterQ n)`). -/
theorem cor_nested_hardOuterQ (n : Nat) :
    NestedPolyhedra (corPolytope n) (hardOuterQ n) where
  vert_mem j i := by
    dsimp only [corPolytope, hardOuterQ]
    rw [vecDot_hardConstraint_corrVec]
    nlinarith [sq_nonneg (1 - boolDot ((boolVecEquiv n).symm i) ((boolVecEquiv n).symm j))]
  ray_mem l := Fin.elim0 l

/-- For every `ρ ≥ 1`, `COR(n) ⊆ ρ Q(n)`. -/
theorem cor_nested_dilateHardOuterQ (n : Nat) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    NestedPolyhedra (corPolytope n) (dilateOuter (hardOuterQ n) ρ) :=
  nestedPolyhedra_dilate_ge_one (cor_nested_hardOuterQ n) (fun _ => by dsimp only [hardOuterQ]; norm_num) hρ

/-- Reindexing the slack matrix of `(COR(n), ρ Q(n))` recovers `corHardSlackMat n ρ`. -/
theorem slackMat_cor_dilateHardOuterQ (n : Nat) (ρ : ℝ) :
    (slackMat (corPolytope n) (dilateOuter (hardOuterQ n) ρ)).submatrix
      (boolVecEquiv n) (fun b => Sum.inl (boolVecEquiv n b)) = corHardSlackMat n ρ := by
  ext a b
  simp only [Matrix.submatrix_apply, slackMat, dilateOuter, corPolytope, hardOuterQ,
    corHardSlackMat, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [vecDot_hardConstraint_corrVec]
  ring

/-- For every `ρ ≥ 1`, `corHardSlackMat n ρ` is a `ρ`-extension of `UDISJ_n`. -/
theorem corHardSlackMat_isRhoExtension (n : Nat) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    IsRhoExtensionUDISJ n ρ (corHardSlackMat n ρ) where
  nonneg a b := by
    simp only [corHardSlackMat, Matrix.of_apply]
    linarith [sq_nonneg (1 - boolDot a b)]
  on_disj a b h := by simp [corHardSlackMat, h]
  on_uniq a b h := by simp [corHardSlackMat, h]

/-- Any size-`r` EF `COR(n) ⊆ K ⊆ ρ Q(n)` induces `HasNonnegRank (corHardSlackMat n ρ) (r + 1)`. -/
theorem hasNestedEF_hard_pair_yields_nonnegRank {n r : Nat} {ρ : ℝ}
    (hEF : HasNestedEF (corPolytope n) (dilateOuter (hardOuterQ n) ρ) r) :
    HasNonnegRank (corHardSlackMat n ρ) (r + 1) := by
  have h1 := hasNonnegRank_succ_of_hasNestedEF (by positivity : 0 < 2 ^ n) hEF
  have hsub := hasNonnegRank_submatrix h1 (boolVecEquiv n) (fun b => Sum.inl (boolVecEquiv n b))
  rwa [slackMat_cor_dilateHardOuterQ] at hsub

/-- **`BFPS15` Theorem 6 (Explicit Non-Asymptotic Lower Bound for the Hard Pair):**
For ALL `n ≥ 3`, ALL `ρ ≥ 1`, and ANY size-`r` EF `COR(n) ⊆ K ⊆ ρ Q(n)`, letting
`ℓ := (n + 1) / 4`, `(1 / (4 * ρ * (2 * ℓ + 1))) * 2 ^ (ℓ / (45 * ρ²)) ≤ r + 1`. -/
theorem bfps15_theorem6_hard_pair_explicit {n r : Nat} (hn : 3 ≤ n) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hEF : HasNestedEF (corPolytope n) (dilateOuter (hardOuterQ n) ρ) r) :
    (1 / (4 * ρ * (2 * (((n + 1) / 4 : Nat) : ℝ) + 1))) *
      (2 : ℝ) ^ ((((n + 1) / 4 : Nat) : ℝ) / (45 * ρ ^ 2)) ≤ (r : ℝ) + 1 := by
  have hrk := hasNestedEF_hard_pair_yields_nonnegRank hEF
  have h5 := bfps15_theorem5_explicit hn hρ (corHardSlackMat_isRhoExtension n hρ) hrk
  push_cast at h5
  exact h5

/-- **`BFPS15` Theorem 6(i) (Constant Approximation `ρ ≥ 1`):**
For every fixed `ρ ≥ 1`, there exists `N₀` such that for all `n ≥ N₀`, every size-`r` EF
`COR(n) ⊆ K ⊆ ρ Q(n)` (and in particular `nestedXC (corPolytope n) (dilateOuter (hardOuterQ n) ρ)`)
satisfies `2 ^ (n / (500 * ρ²)) ≤ r`. -/
theorem bfps15_theorem6_part_i {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ N₀ : Nat, ∀ {n : Nat}, N₀ ≤ n →
      (∀ {r : Nat}, HasNestedEF (corPolytope n) (dilateOuter (hardOuterQ n) ρ) r →
        (2 : ℝ) ^ ((n : ℝ) / (500 * ρ ^ 2)) ≤ (r : ℝ)) ∧
      (2 : ℝ) ^ ((n : ℝ) / (500 * ρ ^ 2)) ≤
        (nestedXC (corPolytope n) (dilateOuter (hardOuterQ n) ρ) : ℝ) := by
  obtain ⟨M₀, hM₀⟩ := bfps15_theorem5_part_i hρ
  let N₀ : Nat := max M₀ (Nat.ceil (2000 * ρ ^ 2) + 1)
  refine ⟨N₀, fun {n} hn => ?_⟩
  have hEF_lb : ∀ {r : Nat}, HasNestedEF (corPolytope n) (dilateOuter (hardOuterQ n) ρ) r →
      (2 : ℝ) ^ ((n : ℝ) / (500 * ρ ^ 2)) ≤ (r : ℝ) := by
    intro r hEF
    have h5 := hM₀ (le_trans (le_max_left _ _) hn) (corHardSlackMat_isRhoExtension n hρ)
      (hasNestedEF_hard_pair_yields_nonnegRank hEF)
    push_cast at h5
    refine two_rpow_le_of_add_one (by positivity) ?_ h5
    have hρ_pos : 0 < ρ := by linarith
    have hn_big : 2000 * ρ ^ 2 ≤ (n : ℝ) := by
      have h1 : Nat.ceil (2000 * ρ ^ 2) ≤ n := by
        have := le_trans (le_max_right M₀ _) hn; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hdiff : (n : ℝ) / (400 * ρ ^ 2) - (n : ℝ) / (500 * ρ ^ 2) =
        (n : ℝ) / (2000 * ρ ^ 2) := by field_simp [hρ_pos.ne']; ring
    have hge1 : (1 : ℝ) ≤ (n : ℝ) / (2000 * ρ ^ 2) := (one_le_div (by positivity)).mpr hn_big
    linarith
  refine ⟨hEF_lb, ?_⟩
  have hPQ := cor_nested_dilateHardOuterQ n hρ
  have hspec := nonnegRank_spec (slackMat (corPolytope n) (dilateOuter (hardOuterQ n) ρ))
    (slackMat_nonneg hPQ)
  have hmem : HasNestedEF (corPolytope n) (dilateOuter (hardOuterQ n) ρ)
      (nestedXC (corPolytope n) (dilateOuter (hardOuterQ n) ρ)) :=
    Nat.sInf_mem (s := {r : Nat | HasNestedEF (corPolytope n) (dilateOuter (hardOuterQ n) ρ) r})
      ⟨_, hasNestedEF_of_hasNonnegRank hspec.1⟩
  exact hEF_lb hmem

/-- **`BFPS15` Theorem 6(ii) (Polynomial Approximation `ρ ≤ C n ^ β`, `0 ≤ β < 1/2`):**
For any `C ≥ 1` and `0 ≤ β < 1/2`, there exists `N₀` such that for all `n ≥ N₀` and all
`1 ≤ ρ ≤ C * n ^ β`, every size-`r` EF `COR(n) ⊆ K ⊆ ρ Q(n)` (and hence `nestedXC`) satisfies
`2 ^ (n ^ (1 - 2β) / (500 * C²)) ≤ r`. -/
theorem bfps15_theorem6_part_ii {C β : ℝ} (hC : 1 ≤ C) (hβ0 : 0 ≤ β) (hβ : β < 1 / 2) :
    ∃ N₀ : Nat, ∀ {n : Nat} {ρ : ℝ}, N₀ ≤ n → 1 ≤ ρ → ρ ≤ C * (n : ℝ) ^ β →
      (∀ {r : Nat}, HasNestedEF (corPolytope n) (dilateOuter (hardOuterQ n) ρ) r →
        (2 : ℝ) ^ ((n : ℝ) ^ (1 - 2 * β) / (500 * C ^ 2)) ≤ (r : ℝ)) ∧
      (2 : ℝ) ^ ((n : ℝ) ^ (1 - 2 * β) / (500 * C ^ 2)) ≤
        (nestedXC (corPolytope n) (dilateOuter (hardOuterQ n) ρ) : ℝ) := by
  obtain ⟨M₀, hM₀⟩ := bfps15_theorem5_part_ii hC hβ0 hβ
  have hgap : 0 < 1 - 2 * β := by linarith
  have hC_pos : 0 < C := by linarith
  let N₁ : Nat := Nat.ceil ((2000 * C ^ 2) ^ (1 / (1 - 2 * β))) + 1
  refine ⟨max M₀ N₁, fun {n ρ} hn hρ1 hρC => ?_⟩
  have hEF_lb : ∀ {r : Nat}, HasNestedEF (corPolytope n) (dilateOuter (hardOuterQ n) ρ) r →
      (2 : ℝ) ^ ((n : ℝ) ^ (1 - 2 * β) / (500 * C ^ 2)) ≤ (r : ℝ) := by
    intro r hEF
    have h5 := hM₀ (le_trans (le_max_left _ _) hn) hρ1 hρC (corHardSlackMat_isRhoExtension n hρ1)
      (hasNestedEF_hard_pair_yields_nonnegRank hEF)
    push_cast at h5
    refine two_rpow_le_of_add_one (by positivity) ?_ h5
    have hn_big : (2000 * C ^ 2) ^ (1 / (1 - 2 * β)) ≤ (n : ℝ) := by
      have h1 : Nat.ceil ((2000 * C ^ 2) ^ (1 / (1 - 2 * β))) ≤ n := by
        have := le_trans (le_max_right M₀ _) hn; dsimp only [N₁] at this; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hpow_ge : 2000 * C ^ 2 ≤ (n : ℝ) ^ (1 - 2 * β) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hn_big hgap.le
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2000 * C ^ 2),
        one_div_mul_cancel hgap.ne', Real.rpow_one] at h1
      exact h1
    have hdiff : (n : ℝ) ^ (1 - 2 * β) / (400 * C ^ 2) - (n : ℝ) ^ (1 - 2 * β) / (500 * C ^ 2) =
        (n : ℝ) ^ (1 - 2 * β) / (2000 * C ^ 2) := by field_simp [hC_pos.ne']; ring
    have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * β) / (2000 * C ^ 2) :=
      (one_le_div (by positivity)).mpr hpow_ge
    linarith
  refine ⟨hEF_lb, ?_⟩
  have hPQ := cor_nested_dilateHardOuterQ n hρ1
  have hspec := nonnegRank_spec (slackMat (corPolytope n) (dilateOuter (hardOuterQ n) ρ))
    (slackMat_nonneg hPQ)
  have hmem : HasNestedEF (corPolytope n) (dilateOuter (hardOuterQ n) ρ)
      (nestedXC (corPolytope n) (dilateOuter (hardOuterQ n) ρ)) :=
    Nat.sInf_mem (s := {r : Nat | HasNestedEF (corPolytope n) (dilateOuter (hardOuterQ n) ρ) r})
      ⟨_, hasNestedEF_of_hasNonnegRank hspec.1⟩
  exact hEF_lb hmem

end Theorem6HardPair

/-! ## Section 3: Repaired `CLIQUE` Encoding (`[BFPS15-E2, E2b]`), `Lemma 7`, & `Theorem 8` -/

section CliqueInapprox

/-- Finite undirected graph object `G` supported on a vertex subset `G.1 ⊆ Fin n` with
symmetrized loopless adjacency induced by `G.2`. -/
abbrev GraphObj (n : Nat) := Finset (Fin n) × (Fin n → Fin n → Bool)

/-- Symmetrized loopless edge predicate on `G : GraphObj n`. -/
def hasEdge {n : Nat} (G : GraphObj n) (i j : Fin n) : Bool :=
  decide (i ∈ G.1 ∧ j ∈ G.1 ∧ i ≠ j) && (G.2 i j || G.2 j i)

/-- Symmetry of `hasEdge`. -/
theorem hasEdge_symm {n : Nat} (G : GraphObj n) (i j : Fin n) :
    hasEdge G i j = hasEdge G j i := by
  unfold hasEdge
  by_cases hi : i ∈ G.1 <;> by_cases hj : j ∈ G.1 <;> by_cases hij : i = j
  · subst hij; simp [hi]
  · simp [hi, hj, hij, Ne.symm hij, Bool.or_comm]
  all_goals simp [hi, hj]

/-- Looplessness of `hasEdge`. -/
theorem hasEdge_irrefl {n : Nat} (G : GraphObj n) (i : Fin n) :
    hasEdge G i i = false := by
  simp [hasEdge]

/-- Clique predicate `IsClique G K`: `K ⊆ V(G)` and every distinct pair in `K` is an edge of `G`. -/
def IsClique {n : Nat} (G : GraphObj n) (K : Finset (Fin n)) : Prop :=
  K ⊆ G.1 ∧ ∀ i ∈ K, ∀ j ∈ K, i ≠ j → hasEdge G i j = true

/-- The empty vertex set is always a clique. -/
theorem isClique_empty {n : Nat} (G : GraphObj n) : IsClique G ∅ :=
  ⟨Finset.empty_subset _, fun _ hi => (Finset.notMem_empty _ hi).elim⟩

/-- Every singleton `{v}` with `v ∈ G.1` is a clique. -/
theorem isClique_singleton {n : Nat} (G : GraphObj n) {v : Fin n} (hv : v ∈ G.1) :
    IsClique G {v} := by
  refine ⟨Finset.singleton_subset_iff.mpr hv, fun i hi j hj hne => ?_⟩
  rw [Finset.mem_singleton] at hi hj
  exact absurd (hi.trans hj.symm) hne

/-- Clique number `ω(G) = max { |K| | IsClique G K }` of `G : GraphObj n`. -/
noncomputable def cliqueNumber {n : Nat} (G : GraphObj n) : Nat :=
  (Finset.univ.filter fun K : Finset (Fin n) => IsClique G K).sup Finset.card

/-- Every clique `K` of `G` has cardinality at most `cliqueNumber G`. -/
theorem card_le_cliqueNumber {n : Nat} {G : GraphObj n} {K : Finset (Fin n)}
    (hK : IsClique G K) : K.card ≤ cliqueNumber G :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩)

/-- Every graph `G` possesses a clique attaining `cliqueNumber G`. -/
theorem exists_max_clique {n : Nat} (G : GraphObj n) :
    ∃ K : Finset (Fin n), IsClique G K ∧ K.card = cliqueNumber G := by
  let S := Finset.univ.filter fun K : Finset (Fin n) => IsClique G K
  have hSne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isClique_empty G⟩⟩
  obtain ⟨K, hKS, hKmax⟩ := Finset.exists_max_image S Finset.card hSne
  refine ⟨K, (Finset.mem_filter.mp hKS).2, le_antisymm (card_le_cliqueNumber (Finset.mem_filter.mp hKS).2) ?_⟩
  exact Finset.sup_le fun K' hK' => hKmax K' hK'

/-- `cliqueNumber G` is bounded above by `|V(G)|` and hence by `n`. -/
theorem cliqueNumber_le_card {n : Nat} (G : GraphObj n) :
    cliqueNumber G ≤ G.1.card ∧ G.1.card ≤ n := by
  obtain ⟨K, hK, hKc⟩ := exists_max_clique G
  refine ⟨hKc ▸ Finset.card_le_card hK.1, ?_⟩
  calc G.1.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

/-- Admissible objective vector `w^G ∈ ℝ^{n × n}` for `G : GraphObj n` (`BFPS15` §4.2):
`w^G_{ii} = 1` for `i ∈ V(G)`, `w^G_{ij} = -1` for non-edges `i ≠ j` in `V(G)`, and `0` elsewhere. -/
noncomputable def cliqueWeightVec {n : Nat} (G : GraphObj n) (p : Fin (n * n)) : ℝ :=
  let i := ((pairEquiv n).symm p).1
  let j := ((pairEquiv n).symm p).2
  if i ∈ G.1 ∧ j ∈ G.1 then
    if i = j then 1 else if hasEdge G i j = true then 0 else -1
  else 0

/-- Symmetry of `cliqueWeightVec G`: `w^G_{ij} = w^G_{ji}`. -/
theorem cliqueWeightVec_symm {n : Nat} (G : GraphObj n) (i j : Fin n) :
    cliqueWeightVec G (pairEquiv n (i, j)) = cliqueWeightVec G (pairEquiv n (j, i)) := by
  unfold cliqueWeightVec
  simp only [Equiv.symm_apply_apply]
  by_cases hi : i ∈ G.1 <;> by_cases hj : j ∈ G.1 <;> by_cases hij : i = j
  · subst hij; simp [hi]
  · simp [hi, hj, hij, Ne.symm hij, hasEdge_symm G i j]
  all_goals simp [hi, hj]

/-- Exact evaluation of `⟨w^G, b bᵀ⟩` in terms of `S = {i ∈ V(G) | b i = true}`:
`⟨w^G, b bᵀ⟩ = |S| - |{(i, j) ∈ S × S | i ≠ j ∧ ¬ hasEdge G i j}|`. -/
theorem vecDot_cliqueWeight_corrVec {n : Nat} (G : GraphObj n) (b : Fin n → Bool) :
    let S := G.1.filter fun i => b i = true
    vecDot (cliqueWeightVec G) (corrVec n b) =
      (S.card : ℝ) -
        (((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ hasEdge G p.1 p.2 = false).card : ℝ) := by
  intro S
  unfold vecDot cliqueWeightVec corrVec corrPolytopeVertex
  rw [← Equiv.sum_comp (pairEquiv n)]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hpt : ∀ i j : Fin n,
      (if i ∈ G.1 ∧ j ∈ G.1 then
          if i = j then (1 : ℝ) else if hasEdge G i j = true then 0 else -1
        else 0) *
      (((if b i then (1 : ℚ) else 0) * (if b j then (1 : ℚ) else 0) : ℚ) : ℝ) =
      (if i ∈ S ∧ i = j then (1 : ℝ) else 0) -
      (if (i, j) ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ hasEdge G p.1 p.2 = false)
        then (1 : ℝ) else 0) := by
    intro i j
    simp only [Finset.mem_filter, Finset.mem_product, S]
    by_cases hi : i ∈ G.1 <;> by_cases hj : j ∈ G.1 <;>
      by_cases hbi : b i = true <;> by_cases hbj : b j = true <;>
      by_cases hij : i = j
    · subst hij; simp [hi, hbi]
    · cases hasEdge G i j <;> simp [hi, hj, hbi, hbj, hij]
    all_goals simp [hi, hj, hbi, hbj, hij]
  have hrew : (∑ i : Fin n, ∑ j : Fin n,
      (if i ∈ G.1 ∧ j ∈ G.1 then
          if i = j then (1 : ℝ) else if hasEdge G i j = true then 0 else -1
        else 0) *
      (((if b i then (1 : ℚ) else 0) * (if b j then (1 : ℚ) else 0) : ℚ) : ℝ)) =
      (∑ i : Fin n, ∑ j : Fin n, if i ∈ S ∧ i = j then (1 : ℝ) else 0) -
      (∑ i : Fin n, ∑ j : Fin n,
        if (i, j) ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ hasEdge G p.1 p.2 = false)
        then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hpt i j
  rw [hrew]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, if i ∈ S ∧ i = j then (1 : ℝ) else 0) = (S.card : ℝ) := by
    have hinner : ∀ i : Fin n, (∑ j : Fin n, if i ∈ S ∧ i = j then (1 : ℝ) else 0) =
        if i ∈ S then 1 else 0 := fun i => by
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi]
    simp_rw [hinner, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : (∑ i : Fin n, ∑ j : Fin n,
      if (i, j) ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ hasEdge G p.1 p.2 = false)
      then (1 : ℝ) else 0) =
      (((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ hasEdge G p.1 p.2 = false).card : ℝ) := by
    rw [← Fintype.sum_prod_type (f := fun q : Fin n × Fin n =>
      if q ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ hasEdge G p.1 p.2 = false) then (1 : ℝ) else 0)]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1, h2]

-- Helper: deleting an endpoint of a non-edge in `S = {i ∈ V(G) | b i = true}` strictly increases
-- `⟨w^G, b bᵀ⟩` by at least `1`.
private theorem clique_greedy_delete_step {n : Nat} (G : GraphObj n) (b : Fin n → Bool)
    {u v : Fin n} (hu : u ∈ G.1) (hv : v ∈ G.1) (hbu : b u = true) (hbv : b v = true)
    (huv : u ≠ v) (hno : hasEdge G u v = false) :
    let b' : Fin n → Bool := fun k => if k = u then false else b k
    vecDot (cliqueWeightVec G) (corrVec n b) + 1 ≤ vecDot (cliqueWeightVec G) (corrVec n b') ∧
    (G.1.filter fun i => b' i = true).card + 1 = (G.1.filter fun i => b i = true).card := by
  intro b'
  let S := G.1.filter fun i => b i = true
  let S' := G.1.filter fun i => b' i = true
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, hbu⟩
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, hbv⟩
  have hS'_eq : S' = S.erase u := by
    ext k; simp only [S', S, b', Finset.mem_filter, Finset.mem_erase]
    by_cases hku : k = u
    · subst hku; simp
    · simp [hku]
  have hcard : S'.card + 1 = S.card := by
    rw [hS'_eq, Finset.card_erase_add_one huS]
  let E := (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ hasEdge G p.1 p.2 = false
  let E' := (S' ×ˢ S').filter fun p => p.1 ≠ p.2 ∧ hasEdge G p.1 p.2 = false
  have hsub : E' ⊆ E := by
    intro p hp
    simp only [E', E, hS'_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp ⊢
    exact ⟨⟨hp.1.1.2, hp.1.2.2⟩, hp.2⟩
  have huvE : (u, v) ∈ E :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hvS⟩, huv, hno⟩
  have hvuE : (v, u) ∈ E :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvS, huS⟩, huv.symm, by rw [hasEdge_symm, hno]⟩
  have huv_nE' : (u, v) ∉ E' := fun h => by
    simp only [E', hS'_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h
    exact h.1.1.1 rfl
  have hvu_nE' : (v, u) ∉ E' := fun h => by
    simp only [E', hS'_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h
    exact h.1.2.1 rfl
  have hpair_sub : ({(u, v), (v, u)} : Finset (Fin n × Fin n)) ⊆ E \ E' := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨huvE, huv_nE'⟩
    · exact Finset.mem_sdiff.mpr ⟨hvuE, hvu_nE'⟩
  have hpair_card : ({(u, v), (v, u)} : Finset (Fin n × Fin n)).card = 2 := by
    rw [Finset.card_pair]
    intro heq
    exact huv (congrArg Prod.fst heq)
  have hE_gap : E'.card + 2 ≤ E.card := by
    have hdiff := Finset.card_sdiff_add_card_eq_card hsub
    have h2le : 2 ≤ (E \ E').card := hpair_card ▸ Finset.card_le_card hpair_sub
    omega
  rw [vecDot_cliqueWeight_corrVec, vecDot_cliqueWeight_corrVec]
  have hcardR : (S'.card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hcard
  have hER : (E'.card : ℝ) + 2 ≤ (E.card : ℝ) := by exact_mod_cast hE_gap
  exact ⟨by dsimp only [S, S', E, E'] at hcardR hER ⊢; linarith, hcard⟩

/-- Upper bound & strict inequality for non-cliques:
for EVERY `G : GraphObj n` and `b : Fin n → Bool`, `⟨w^G, b bᵀ⟩ ≤ ω(G)`, and if
`S = {i ∈ V(G) | b i = true}` is NOT a clique of `G`, then `⟨w^G, b bᵀ⟩ + 1 ≤ ω(G)`. -/
theorem vecDot_cliqueWeight_le_cliqueNumber {n : Nat} (G : GraphObj n) (b : Fin n → Bool) :
    vecDot (cliqueWeightVec G) (corrVec n b) ≤ (cliqueNumber G : ℝ) ∧
    (¬ IsClique G (G.1.filter fun i => b i = true) →
      vecDot (cliqueWeightVec G) (corrVec n b) + 1 ≤ (cliqueNumber G : ℝ)) := by
  suffices hstrong : ∀ m : Nat, ∀ b : Fin n → Bool,
      (G.1.filter fun i => b i = true).card ≤ m →
      vecDot (cliqueWeightVec G) (corrVec n b) ≤ (cliqueNumber G : ℝ) ∧
      (¬ IsClique G (G.1.filter fun i => b i = true) →
        vecDot (cliqueWeightVec G) (corrVec n b) + 1 ≤ (cliqueNumber G : ℝ)) by
    exact hstrong _ b le_rfl
  intro m
  induction m with
  | zero =>
      intro b hcard
      have hemp : G.1.filter (fun i => b i = true) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hcl : IsClique G (G.1.filter fun i => b i = true) := hemp ▸ isClique_empty G
      refine ⟨?_, fun hnot => absurd hcl hnot⟩
      rw [vecDot_cliqueWeight_corrVec]
      have h0 : ((G.1.filter fun i => b i = true).card : ℝ) = 0 := by rw [hemp]; simp
      have hne : (0 : ℝ) ≤ ((((G.1.filter fun i => b i = true) ×ˢ
          (G.1.filter fun i => b i = true)).filter
          fun p => p.1 ≠ p.2 ∧ hasEdge G p.1 p.2 = false).card : ℝ) := Nat.cast_nonneg _
      have hcn : (0 : ℝ) ≤ (cliqueNumber G : ℝ) := Nat.cast_nonneg _
      linarith
  | succ m ih =>
      intro b hcard
      let S := G.1.filter fun i => b i = true
      by_cases hcl : IsClique G S
      · refine ⟨?_, fun hnot => absurd hcl hnot⟩
        rw [vecDot_cliqueWeight_corrVec]
        have hle : (S.card : ℝ) ≤ (cliqueNumber G : ℝ) :=
          Nat.cast_le.mpr (card_le_cliqueNumber hcl)
        have hnn : (0 : ℝ) ≤ (((S ×ˢ S).filter
            fun p => p.1 ≠ p.2 ∧ hasEdge G p.1 p.2 = false).card : ℝ) := Nat.cast_nonneg _
        linarith
      · have hnot_all : ¬ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → hasEdge G i j = true := fun hall =>
          hcl ⟨Finset.filter_subset _ _, hall⟩
        push Not at hnot_all
        obtain ⟨u, huS, v, hvS, huv, hno⟩ := hnot_all
        have hnoF : hasEdge G u v = false := Bool.eq_false_iff.mpr hno
        have hu := (Finset.mem_filter.mp huS).1
        have hbu := (Finset.mem_filter.mp huS).2
        have hv := (Finset.mem_filter.mp hvS).1
        have hbv := (Finset.mem_filter.mp hvS).2
        have hstep := clique_greedy_delete_step G b hu hv hbu hbv huv hnoF
        let b' : Fin n → Bool := fun k => if k = u then false else b k
        have hstep_c := hstep.2
        dsimp only at hstep_c
        have hih := (ih b' (by dsimp only [b']; omega)).1
        exact ⟨by linarith [hstep.1], fun _ => by linarith [hstep.1]⟩

/-- **Repaired `[BFPS15-E2b]` Exact Maximizer Characterization:**
A feasible vector `b bᵀ` maximizes `⟨w^G, x⟩` (attaining `ω(G)`) IF AND ONLY IF the restricted
subset `{i ∈ V(G) | b i = true}` is a maximum clique of `G` (regardless of `b` outside `V(G)`). -/
theorem bfps15_e2b_clique_maximizer_iff {n : Nat} (G : GraphObj n) (b : Fin n → Bool) :
    vecDot (cliqueWeightVec G) (corrVec n b) = (cliqueNumber G : ℝ) ↔
      IsClique G (G.1.filter fun i => b i = true) ∧
      (G.1.filter fun i => b i = true).card = cliqueNumber G := by
  let S := G.1.filter fun i => b i = true
  constructor
  · intro heq
    have hcl : IsClique G S := by
      by_contra hnot
      have hlt := (vecDot_cliqueWeight_le_cliqueNumber G b).2 hnot
      linarith
    have hzero : ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ hasEdge G p.1 p.2 = false) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have ht := hcl.2 p.1 hp.1.1 p.2 hp.1.2 hp.2.1
      rw [ht] at hp
      exact Bool.noConfusion hp.2.2
    rw [vecDot_cliqueWeight_corrVec, hzero] at heq
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at heq
    exact ⟨hcl, by exact_mod_cast heq⟩
  · rintro ⟨hcl, hcard⟩
    have hzero : ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ hasEdge G p.1 p.2 = false) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have ht := hcl.2 p.1 hp.1.1 p.2 hp.1.2 hp.2.1
      rw [ht] at hp
      exact Bool.noConfusion hp.2.2
    rw [vecDot_cliqueWeight_corrVec, hzero]
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero]
    exact_mod_cast hcard

/-- Canonical equivalence indexing all `GraphObj n` by `Fin (Fintype.card (GraphObj n))`. -/
noncomputable def graphEquiv (n : Nat) : GraphObj n ≃ Fin (Fintype.card (GraphObj n)) :=
  Fintype.equivFin (GraphObj n)

/-- **Repaired Faithful Linear Encoding of `CLIQUE` (`[BFPS15-E2, E2b]`):**
Inner vertices are `COR(n)` (`b bᵀ`), admissible objectives are `{w^G | V(G) ⊆ [n]}`, exact
maxima are `ω(G)`, and the outer polyhedron is `Q_{all} = {x | ∀ G, ⟨w^G, x⟩ ≤ ω(G)}` without
the spurious `x_{ij} ≥ 0` inequalities. -/
noncomputable def cliqueEncoding (n : Nat) :
    MaxLinearEncoding (n * n) (2 ^ n) (Fintype.card (GraphObj n)) where
  verts j := corrVec n ((boolVecEquiv n).symm j)
  objs i := cliqueWeightVec ((graphEquiv n).symm i)
  opt i := (cliqueNumber ((graphEquiv n).symm i) : ℝ)
  le_opt i j := (vecDot_cliqueWeight_le_cliqueNumber _ _).1
  exists_attains i := by
    let G := (graphEquiv n).symm i
    obtain ⟨K, hK, hKc⟩ := exists_max_clique G
    let b : Fin n → Bool := fun v => decide (v ∈ K)
    refine ⟨boolVecEquiv n b, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have hfilt : G.1.filter (fun v => b v = true) = K := by
      ext v; simp only [Finset.mem_filter, b, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hv => ⟨hK.1 hv, hv⟩⟩
    exact (bfps15_e2b_clique_maximizer_iff G b).mpr ⟨hfilt ▸ hK, hfilt ▸ hKc⟩

/-- **`[BFPS15-E2]` Explicit Refutation (`n = 2`):**
The skew-symmetric matrix `x = [[0, -1], [1, 0]]` satisfies `⟨w^G, x⟩ = 0 ≤ ω(G)` for EVERY graph
`G` supported on `Fin 2` (so `x ∈ Q_{all}`), yet has negative off-diagonal entry `x_{01} = -1 < 0`. -/
theorem bfps15_e2_qall_allows_neg_offdiag :
    ∃ x : Fin (2 * 2) → ℝ,
      InOuterPolyhedron (cliqueEncoding 2).outerQ x ∧
      x (pairEquiv 2 (0, 1)) = -1 := by
  let x : Fin (2 * 2) → ℝ := fun p =>
    let ij := (pairEquiv 2).symm p
    if ij = (0, 1) then -1 else if ij = (1, 0) then 1 else 0
  refine ⟨x, fun i => ?_, by simp [x]⟩
  dsimp only [cliqueEncoding, MaxLinearEncoding.outerQ]
  let G := (graphEquiv 2).symm i
  have hzero : vecDot (cliqueWeightVec G) x = 0 := by
    unfold vecDot
    rw [← Equiv.sum_comp (pairEquiv 2)]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : x (pairEquiv 2 (0, 0)) = 0 := by simp [x]
    have h01 : x (pairEquiv 2 (0, 1)) = -1 := by simp [x]
    have h10 : x (pairEquiv 2 (1, 0)) = 1 := by simp [x]
    have h11 : x (pairEquiv 2 (1, 1)) = 0 := by simp [x]
    rw [h00, h01, h10, h11, cliqueWeightVec_symm G 0 1]
    ring
  rw [hzero]
  exact Nat.cast_nonneg _

/-- **`[BFPS15-E2b]` Explicit Refutation (`n = 3`):**
For `G = ({0, 1}, {(0, 1)})` supported on `{0, 1} ⊊ Fin 3`, the all-ones vector `b = (1, 1, 1)`
attains `⟨w^G, b bᵀ⟩ = ω(G) = 2`, yet `{i | b i = true} = {0, 1, 2}` is NOT a clique of `G`. -/
theorem bfps15_e2b_nonclique_maximizer_witness :
    let G : GraphObj 3 := ({(0 : Fin 3), 1}, fun _ _ => true)
    let b : Fin 3 → Bool := fun _ => true
    cliqueNumber G = 2 ∧
    vecDot (cliqueWeightVec G) (corrVec 3 b) = (cliqueNumber G : ℝ) ∧
    ¬ IsClique G (Finset.univ.filter fun i => b i = true) := by
  intro G b
  have hcl01 : IsClique G {(0 : Fin 3), 1} := by
    refine ⟨subset_rfl, fun i hi j hj hne => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  have hcn : cliqueNumber G = 2 := by
    have hge : 2 ≤ cliqueNumber G := by
      have h := card_le_cliqueNumber hcl01
      have hc : ({(0 : Fin 3), 1} : Finset (Fin 3)).card = 2 := by decide
      omega
    have hle : cliqueNumber G ≤ 2 := by
      have h := (cliqueNumber_le_card G).1
      have hc : G.1.card = 2 := by decide
      omega
    omega
  have hfilt : G.1.filter (fun i => b i = true) = {(0 : Fin 3), 1} := by
    ext i; simp [G, b]
  have hmax : vecDot (cliqueWeightVec G) (corrVec 3 b) = (cliqueNumber G : ℝ) :=
    (bfps15_e2b_clique_maximizer_iff G b).mpr ⟨hfilt ▸ hcl01, by rw [hfilt, hcn]; decide⟩
  have hnot : ¬ IsClique G (Finset.univ.filter fun i => b i = true) := fun h => by
    have h2 : (2 : Fin 3) ∈ G.1 := h.1 (by simp [b])
    simp [G] at h2
  exact ⟨hcn, hmax, hnot⟩

/-- **`BFPS15` Lemma 7 (`Q_{all} ⊆ Q(n)` and `ρ Q_{all} ⊆ ρ Q(n)`):**
Every point `x ∈ ρ Q_{all}` (for any `ρ ≥ 0`) belongs to `ρ Q(n)`, witnessed by the edgeless
graphs `G_a` with vertex set `{k | a k = true}` and `ω(G_a) = 1`. -/
theorem bfps15_lemma7_qall_subset_hardOuterQ {n : Nat} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {x : Fin (n * n) → ℝ}
    (hx : InOuterPolyhedron (dilateOuter (cliqueEncoding n).outerQ ρ) x) :
    InOuterPolyhedron (dilateOuter (hardOuterQ n) ρ) x := by
  intro i
  dsimp only [dilateOuter, hardOuterQ]
  let a := (boolVecEquiv n).symm i
  by_cases ha : ∃ k : Fin n, a k = true
  · obtain ⟨k₀, hk₀⟩ := ha
    let V : Finset (Fin n) := Finset.univ.filter fun k => a k = true
    let G : GraphObj n := (V, fun _ _ => false)
    have hedgeF : ∀ u v : Fin n, hasEdge G u v = false := fun u v => by simp [hasEdge, G]
    have hcn1 : cliqueNumber G = 1 := by
      have hge1 : 1 ≤ cliqueNumber G := by
        have hkV : k₀ ∈ G.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩
        exact card_le_cliqueNumber (isClique_singleton G hkV)
      have hle1 : cliqueNumber G ≤ 1 := by
        obtain ⟨K, hK, hKc⟩ := exists_max_clique G
        rw [← hKc]
        by_contra hgt
        have h2 : 1 < K.card := by omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
        have ht := hK.2 u hu v hv huv
        rw [hedgeF] at ht
        exact Bool.noConfusion ht
      omega
    have hw_eq : cliqueWeightVec G = hardConstraintVec n a := by
      funext p
      unfold cliqueWeightVec hardConstraintVec boolToReal
      have hmem : ∀ u : Fin n, u ∈ G.1 ↔ a u = true := fun u => by simp [G, V]
      simp only [hmem, hedgeF, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : a ((pairEquiv n).symm p).1 = true <;>
        by_cases hv : a ((pairEquiv n).symm p).2 = true <;>
        by_cases heq : ((pairEquiv n).symm p).1 = ((pairEquiv n).symm p).2 <;>
        simp [hu, hv, heq] <;> norm_num
    have hxG := hx (graphEquiv n G)
    dsimp only [dilateOuter, cliqueEncoding, MaxLinearEncoding.outerQ] at hxG
    rw [Equiv.symm_apply_apply, hw_eq, hcn1] at hxG
    simpa only [Nat.cast_one] using hxG
  · push Not at ha
    have haF : ∀ k : Fin n, a k = false := fun k => Bool.eq_false_iff.mpr (ha k)
    have hzero : hardConstraintVec n a = fun _ => 0 := by
      funext p; simp [hardConstraintVec, boolToReal, haF]
    rw [hzero]
    have hdot0 : vecDot (fun _ : Fin (n * n) => (0 : ℝ)) x = 0 := by simp [vecDot]
    linarith

/-- **`BFPS15` Theorem 8 (Upper Bound: `2 n²`-Size `n`-Approximate EF of `CLIQUE`):**
For every `n ≥ 1`, the unit hypercube `[0, 1]^{n × n}` gives an explicit size-`(2 n²)`
`n`-approximate extended formulation of `cliqueEncoding n`. -/
theorem bfps15_theorem8_clique_n_approx_ub {n : Nat} (_hn : 1 ≤ n) :
    IsMaxApproxEF (cliqueEncoding n) (n : ℝ) (2 * (n * n)) := by
  let m := n * n
  let K : ExtendedFormulation m (2 * m) :=
    { q := 2 * m
      E := fun s p =>
        if s.val < m then (if s.val = p.val then 1 else 0)
        else (if s.val - m = p.val then 1 else 0)
      F := fun s t =>
        if s.val < m then (if t.val = s.val then -1 else 0)
        else (if t.val = s.val then 1 else 0)
      g := fun s => if s.val < m then 0 else 1 }
  have hKq : K.q = 2 * m := rfl
  have hK_iff : ∀ x : Fin m → ℝ, EFProj K x ↔ ∀ p : Fin m, 0 ≤ x p ∧ x p ≤ 1 := by
    intro x
    constructor
    · rintro ⟨y, hy, heq⟩ p
      let s1 : Fin K.q := ⟨p.val, by rw [hKq]; omega⟩
      let s2 : Fin K.q := ⟨m + p.val, by rw [hKq]; omega⟩
      have hs1 := heq s1
      have hs2 := heq s2
      have hE1 : vecDot (K.E s1) x = x p := by
        unfold vecDot K
        simp only [s1, p.isLt, ↓reduceIte]
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hne
          have hne' : p.val ≠ q.val := fun h => hne (Fin.ext h).symm
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ p) h
      have hF1 : vecDot (K.F s1) y = -y ⟨p.val, by omega⟩ := by
        unfold vecDot K
        simp only [s1, p.isLt, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨p.val, by omega⟩]
        · simp
        · intro t _ hne
          have hne' : t.val ≠ p.val := fun h => hne (Fin.ext h)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hE2 : vecDot (K.E s2) x = x p := by
        unfold vecDot K
        have hnot : ¬ (m + p.val < m) := by omega
        simp only [s2, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hne
          have hne' : p.val ≠ q.val := fun h => hne (Fin.ext h).symm
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ p) h
      have hF2 : vecDot (K.F s2) y = y ⟨m + p.val, by omega⟩ := by
        unfold vecDot K
        have hnot : ¬ (m + p.val < m) := by omega
        simp only [s2, hnot, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨m + p.val, by omega⟩]
        · simp
        · intro t _ hne
          have hne' : t.val ≠ m + p.val := fun h => hne (Fin.ext h)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hg1 : K.g s1 = 0 := by simp [K, s1, p.isLt]
      have hg2 : K.g s2 = 1 := by
        have hnot : ¬ (m + p.val < m) := by omega
        simp [K, s2, hnot]
      rw [hE1, hF1, hg1] at hs1
      rw [hE2, hF2, hg2] at hs2
      exact ⟨by linarith [hy ⟨p.val, by omega⟩], by linarith [hy ⟨m + p.val, by omega⟩]⟩
    · intro hx
      let y : Fin (2 * m) → ℝ := fun t =>
        if ht : t.val < m then x ⟨t.val, ht⟩ else 1 - x ⟨t.val - m, by omega⟩
      refine ⟨y, fun t => ?_, fun s => ?_⟩
      · dsimp only [y]; split_ifs with ht
        · exact (hx ⟨t.val, ht⟩).1
        · linarith [(hx ⟨t.val - m, by omega⟩).2]
      · have hs_lt : s.val < 2 * m := s.isLt
        by_cases hs : s.val < m
        · let p₀ : Fin m := ⟨s.val, hs⟩
          have hE : vecDot (K.E s) x = x p₀ := by
            unfold vecDot K; simp only [hs, ↓reduceIte]
            rw [Finset.sum_eq_single p₀]
            · simp [p₀]
            · intro q _ hne
              have hne' : s.val ≠ q.val := fun h => hne (Fin.ext h.symm)
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ p₀) h
          have hF : vecDot (K.F s) y = -x p₀ := by
            unfold vecDot K; simp only [hs, ↓reduceIte]
            rw [Finset.sum_eq_single ⟨s.val, hs_lt⟩]
            · simp [y, hs, p₀]
            · intro t _ hne
              have hne' : t.val ≠ s.val := fun h => hne (Fin.ext h)
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          have hg : K.g s = 0 := by simp [K, hs]
          rw [hE, hF, hg]; ring
        · let p₀ : Fin m := ⟨s.val - m, by omega⟩
          have hE : vecDot (K.E s) x = x p₀ := by
            unfold vecDot K; simp only [hs, ↓reduceIte]
            rw [Finset.sum_eq_single p₀]
            · simp [p₀]
            · intro q _ hne
              have hne' : s.val - m ≠ q.val := fun h => hne (Fin.ext h.symm)
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ p₀) h
          have hF : vecDot (K.F s) y = 1 - x p₀ := by
            unfold vecDot K; simp only [hs, ↓reduceIte]
            rw [Finset.sum_eq_single ⟨s.val, hs_lt⟩]
            · simp [y, hs, p₀]
            · intro t _ hne
              have hne' : t.val ≠ s.val := fun h => hne (Fin.ext h)
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          have hg : K.g s = 1 := by simp [K, hs]
          rw [hE, hF, hg]; ring
  refine ⟨K, fun x hx => (hK_iff x).mpr fun p => ?_, fun x hx i => ?_⟩
  · rcases hx with ⟨α, _, hα, hsum, _, hx_eq⟩
    rw [hx_eq p]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, MaxLinearEncoding.innerP,
      cliqueEncoding]
    have hcor : ∀ j : Fin (2 ^ n), 0 ≤ corrVec n ((boolVecEquiv n).symm j) p ∧
        corrVec n ((boolVecEquiv n).symm j) p ≤ 1 := fun j => by
      unfold corrVec corrPolytopeVertex
      cases (boolVecEquiv n).symm j ((pairEquiv n).symm p).1 <;>
        cases (boolVecEquiv n).symm j ((pairEquiv n).symm p).2 <;> norm_num
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hα j) (hcor j).1, ?_⟩
    calc ∑ j : Fin (2 ^ n), α j * corrVec n ((boolVecEquiv n).symm j) p
        ≤ ∑ j : Fin (2 ^ n), α j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcor j).2 (hα j)
      _ = 1 := by simp [hsum]
  · have hxb := (hK_iff x).mp hx
    dsimp only [dilateOuter, cliqueEncoding, MaxLinearEncoding.outerQ]
    let G := (graphEquiv n).symm i
    by_cases hV : G.1.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hV
      have hcn1 : (1 : ℝ) ≤ (cliqueNumber G : ℝ) :=
        Nat.one_le_cast.mpr (card_le_cliqueNumber (isClique_singleton G hv₀))
      have hle_n : vecDot (cliqueWeightVec G) x ≤ (n : ℝ) := by
        unfold vecDot
        rw [← Equiv.sum_comp (pairEquiv n), Fintype.sum_prod_type]
        calc ∑ u : Fin n, ∑ v : Fin n, cliqueWeightVec G (pairEquiv n (u, v)) * x (pairEquiv n (u, v))
            ≤ ∑ u : Fin n, ∑ v : Fin n, if u = v then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
              unfold cliqueWeightVec
              simp only [Equiv.symm_apply_apply]
              have hxp := hxb (pairEquiv n (u, v))
              by_cases huv : u = v
              · subst huv; simp only [↓reduceIte]; split_ifs <;> linarith
              · simp only [huv, ↓reduceIte]; split_ifs <;> linarith
          _ = (n : ℝ) := by simp
      have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hV
      have hw0 : cliqueWeightVec G = fun _ => 0 := by
        funext p; unfold cliqueWeightVec; rw [hV]; simp
      rw [hw0]
      have hdot0 : vecDot (fun _ : Fin (n * n) => (0 : ℝ)) x = 0 := by simp [vecDot]
      rw [hdot0]
      positivity

/-- **`BFPS15` Theorem 8 (Polyhedral Inapproximability of `CLIQUE`):**
1. For every `n ≥ 1`, `CLIQUE` admits a `2 n²`-size `n`-approximate EF (`[0, 1]^{n × n}`).
2. For every `0 < ε < 1/2`, there exists `N₀` such that for ALL `n ≥ N₀`, every
   `n^{1/2 - ε}`-approximate EF of `CLIQUE` has size at least `2 ^ (n ^ (2ε) / 500)`. -/
theorem bfps15_theorem8_clique_inapprox :
    (∀ {n : Nat}, 1 ≤ n → IsMaxApproxEF (cliqueEncoding n) (n : ℝ) (2 * (n * n))) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      ∃ N₀ : Nat, ∀ {n r : Nat}, N₀ ≤ n →
        IsMaxApproxEF (cliqueEncoding n) ((n : ℝ) ^ (1 / 2 - ε)) r →
        (2 : ℝ) ^ ((n : ℝ) ^ (2 * ε) / 500) ≤ (r : ℝ)) := by
  refine ⟨fun hn => bfps15_theorem8_clique_n_approx_ub hn, fun {ε} hε0 hε1 => ?_⟩
  obtain ⟨N₀, hN₀⟩ := bfps15_theorem6_part_ii (C := 1) (β := 1 / 2 - ε) le_rfl (by linarith) (by linarith)
  refine ⟨max N₀ 1, fun {n r} hn hEF => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hρ1 : 1 ≤ (n : ℝ) ^ (1 / 2 - ε) := Real.one_le_rpow hn_ge1 (by linarith)
  have hρC : (n : ℝ) ^ (1 / 2 - ε) ≤ 1 * (n : ℝ) ^ (1 / 2 - ε) := by rw [one_mul]
  have hhard : HasNestedEF (corPolytope n) (dilateOuter (hardOuterQ n) ((n : ℝ) ^ (1 / 2 - ε))) r := by
    rcases hEF with ⟨K, hPK, hKQ⟩
    exact ⟨K, hPK, fun x hx => bfps15_lemma7_qall_subset_hardOuterQ (by linarith) (hKQ x hx)⟩
  have hlb := (hN₀ (le_trans (le_max_left _ _) hn) hρ1 hρC).1 hhard
  have hexp : 1 - 2 * (1 / 2 - ε) = 2 * ε := by ring
  have hden : 500 * (1 : ℝ) ^ 2 = 500 := by norm_num
  rwa [hexp, hden] at hlb

end CliqueInapprox

/-! ## Section 4: Spectrahedron (`Lemma 9`), Exponential SDP-vs-LP Separation (`Theorem 10`), & `LRSSDP` -/

section SpectrahedronAndTheorem10

/-- A size-`r` semidefinite extended formulation (`BFPS15` §4.3): linear equations
`⟨E_s, x⟩ + ⟨F_s, Y⟩ = g_s` with `Y ∈ 𝕊^r_+` (`IsPSDMat Y`). -/
structure SemidefiniteEF (d r : Nat) where
  -- Number of linear equality constraints.
  q : Nat
  -- Linear coefficients on `x ∈ ℝ^d`.
  E : Fin q → Fin d → ℝ
  -- Symmetric matrix coefficients on `Y ∈ 𝕊^r_+`.
  F : Fin q → RMat r
  -- Right-hand side scalars `g ∈ ℝ^q`.
  g : Fin q → ℝ

/-- Projection `S = {x ∈ ℝ^d | ∃ Y ∈ 𝕊^r_+, ∀ s, ⟨E_s, x⟩ + ⟨F_s, Y⟩ = g_s}` of a
semidefinite extended formulation. -/
def SDPEFProj {d r : Nat} (S : SemidefiniteEF d r) (x : Fin d → ℝ) : Prop :=
  ∃ Y : RMat r, IsPSDMat Y ∧ ∀ s : Fin S.q, vecDot (S.E s) x + matInner (S.F s) Y = S.g s

/-- Explicit `(n + 1)`-dimensional spectrahedron `S` (`BFPS15` Eq. (20)):
`⟨2 diag(a) - a aᵀ, x⟩ + ⟨T_a, Y⟩ = 1` (`a ∈ {0, 1}ⁿ`), `Y ∈ 𝕊^{n+1}_+`. -/
noncomputable def hardSpectrahedron (n : Nat) : SemidefiniteEF (n * n) (n + 1) where
  q := 2 ^ n
  E i := hardConstraintVec n ((boolVecEquiv n).symm i)
  F i u v := vecTa ((boolVecEquiv n).symm i) u * vecTa ((boolVecEquiv n).symm i) v
  g _ := 1

/-- Exact Frobenius pairing `⟨T_a, U_b⟩ = (1 - aᵀ b)²` (`BFPS15` Eq. (4)). -/
theorem matInner_Ta_Ub {n : Nat} (a b : Fin n → Bool) :
    matInner (fun u v => vecTa a u * vecTa a v) (fun u v => vecUb b u * vecUb b v) =
      (1 - boolDot a b) ^ 2 := by
  unfold matInner
  have hsq : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      (vecTa a u * vecTa a v) * (vecUb b u * vecUb b v)) =
      (∑ u : Fin (n + 1), vecTa a u * vecUb b u) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsq, Fin.sum_univ_succ]
  unfold vecTa vecUb boolDot
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Explicit `(n + 1)`-dimensional `LRSSDP.PSDFactorization` of the reindexed squared unique
disjointness matrix `udisjSqMat n` (`BFPS15` Lemma 9). -/
noncomputable def bfps15_lemma9_udisjSq_psdFactor (n : Nat) :
    PSDFactorization
      (fun i j : Fin (2 ^ n) => udisjSqMat n ((boolVecEquiv n).symm i) ((boolVecEquiv n).symm j))
      (n + 1) where
  A i u v := vecTa ((boolVecEquiv n).symm i) u * vecTa ((boolVecEquiv n).symm i) v
  B j u v := vecUb ((boolVecEquiv n).symm j) u * vecUb ((boolVecEquiv n).symm j) v
  A_psd i := outerProd_isPSD (vecTa ((boolVecEquiv n).symm i))
  B_psd j := outerProd_isPSD (vecUb ((boolVecEquiv n).symm j))
  factor i j := by
    rw [matInner_Ta_Ub]
    rfl

/-- **`BFPS15` Lemma 9 (Existence of a Small Spectrahedron Sandwiched Between `COR(n)` and `Q(n)`):**
The explicit `(n + 1)`-dimensional spectrahedron `hardSpectrahedron n` satisfies
`COR(n) ⊆ S ⊆ Q(n)` (and `xc_SDP(S) ≤ n + 1`). -/
theorem bfps15_lemma9_spectrahedron (n : Nat) :
    (∀ x, InInnerPolyhedron (corPolytope n) x → SDPEFProj (hardSpectrahedron n) x) ∧
    (∀ x, SDPEFProj (hardSpectrahedron n) x → InOuterPolyhedron (hardOuterQ n) x) := by
  constructor
  · rintro x ⟨α, _, hα, hsum, _, hx_eq⟩
    let Y : RMat (n + 1) := fun u v =>
      ∑ j : Fin (2 ^ n), α j *
        (vecUb ((boolVecEquiv n).symm j) u * vecUb ((boolVecEquiv n).symm j) v)
    have hY_psd : IsPSDMat Y := by
      constructor
      · intro u v
        dsimp only [Y]
        exact Finset.sum_congr rfl fun j _ => by ring
      · intro w
        have hrew : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1), w u * Y u v * w v) =
            ∑ j : Fin (2 ^ n), α j *
              (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
                w u * (vecUb ((boolVecEquiv n).symm j) u * vecUb ((boolVecEquiv n).symm j) v) * w v) := by
          have h1 : ∀ u : Fin (n + 1), (∑ v : Fin (n + 1), w u * Y u v * w v) =
              ∑ j : Fin (2 ^ n), α j * (∑ v : Fin (n + 1),
                w u * (vecUb ((boolVecEquiv n).symm j) u * vecUb ((boolVecEquiv n).symm j) v) * w v) := by
            intro u
            simp_rw [Y, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun v _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        rw [hrew]
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (hα j) ((outerProd_isPSD (vecUb ((boolVecEquiv n).symm j))).2 w)
    refine ⟨Y, hY_psd, fun i => ?_⟩
    have hxeq : x = fun p => ∑ j : Fin (2 ^ n), α j * (corPolytope n).verts j p := by
      funext p
      have hp := hx_eq p
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hp
      exact hp
    have hE : vecDot ((hardSpectrahedron n).E i) x =
        ∑ j : Fin (2 ^ n), α j * (1 - (1 - boolDot ((boolVecEquiv n).symm i) ((boolVecEquiv n).symm j)) ^ 2) := by
      rw [hxeq]
      unfold vecDot
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpull : (∑ p : Fin (n * n), (hardSpectrahedron n).E i p * (α j * (corPolytope n).verts j p)) =
          α j * vecDot ((hardSpectrahedron n).E i) ((corPolytope n).verts j) := by
        unfold vecDot; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [hpull]
      dsimp only [hardSpectrahedron, corPolytope]
      rw [vecDot_hardConstraint_corrVec]
    have hF : matInner ((hardSpectrahedron n).F i) Y =
        ∑ j : Fin (2 ^ n), α j * (1 - boolDot ((boolVecEquiv n).symm i) ((boolVecEquiv n).symm j)) ^ 2 := by
      unfold matInner
      have h1 : ∀ u : Fin (n + 1), (∑ v : Fin (n + 1), (hardSpectrahedron n).F i u v * Y u v) =
          ∑ j : Fin (2 ^ n), α j * (∑ v : Fin (n + 1),
            (hardSpectrahedron n).F i u v *
              (vecUb ((boolVecEquiv n).symm j) u * vecUb ((boolVecEquiv n).symm j) v)) := by
        intro u
        simp_rw [Y, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun v _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      exact matInner_Ta_Ub ((boolVecEquiv n).symm i) ((boolVecEquiv n).symm j)
    rw [hE, hF, ← Finset.sum_add_distrib]
    have hones : (∑ j : Fin (2 ^ n),
        (α j * (1 - (1 - boolDot ((boolVecEquiv n).symm i) ((boolVecEquiv n).symm j)) ^ 2) +
         α j * (1 - boolDot ((boolVecEquiv n).symm i) ((boolVecEquiv n).symm j)) ^ 2)) =
        ∑ j : Fin (2 ^ n), α j :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hones, hsum]
    rfl
  · rintro x ⟨Y, hY, heq⟩ i
    have hi := heq i
    dsimp only [hardSpectrahedron] at hi
    have hnn : 0 ≤ matInner (fun u v =>
        vecTa ((boolVecEquiv n).symm i) u * vecTa ((boolVecEquiv n).symm i) v) Y := by
      unfold matInner
      have hrew : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
          (vecTa ((boolVecEquiv n).symm i) u * vecTa ((boolVecEquiv n).symm i) v) * Y u v) =
          ∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
            vecTa ((boolVecEquiv n).symm i) u * Y u v * vecTa ((boolVecEquiv n).symm i) v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [hrew]
      exact hY.2 (vecTa ((boolVecEquiv n).symm i))
    dsimp only [hardOuterQ]
    linarith

/-- Closed `ℓ₁`-neighborhood `S_ε := {x ∈ ℝ^d | ∃ x₀ ∈ S, ‖x - x₀‖₁ ≤ ε}` (`BFPS15` §4.3). -/
def L1Neighborhood {d : Nat} (S : (Fin d → ℝ) → Prop) (ε : ℝ) (x : Fin d → ℝ) : Prop :=
  ∃ x₀ : Fin d → ℝ, S x₀ ∧ (∑ p : Fin d, |x p - x₀ p|) ≤ ε

/-- `ℓ₁`-neighborhood inclusion `S_{ρ - 1} ⊆ ρ Q(n)` for `ρ ≥ 1` (`BFPS15` Theorem 10 proof). -/
theorem l1Neighborhood_hardSpectrahedron_subset_dilateQ {n : Nat} {ρ : ℝ}
    {x : Fin (n * n) → ℝ}
    (hx : L1Neighborhood (SDPEFProj (hardSpectrahedron n)) (ρ - 1) x) :
    InOuterPolyhedron (dilateOuter (hardOuterQ n) ρ) x := by
  rcases hx with ⟨x₀, hx₀S, hl1⟩
  have hx₀Q : InOuterPolyhedron (hardOuterQ n) x₀ :=
    (bfps15_lemma9_spectrahedron n).2 x₀ hx₀S
  intro i
  dsimp only [dilateOuter, hardOuterQ]
  let a := (boolVecEquiv n).symm i
  have hsplit : vecDot (hardConstraintVec n a) x =
      vecDot (hardConstraintVec n a) x₀ +
      ∑ p : Fin (n * n), hardConstraintVec n a p * (x p - x₀ p) := by
    unfold vecDot
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hholder : (∑ p : Fin (n * n), hardConstraintVec n a p * (x p - x₀ p)) ≤
      ∑ p : Fin (n * n), |x p - x₀ p| := by
    refine Finset.sum_le_sum fun p _ => ?_
    calc hardConstraintVec n a p * (x p - x₀ p)
        ≤ |hardConstraintVec n a p * (x p - x₀ p)| := le_abs_self _
      _ = |hardConstraintVec n a p| * |x p - x₀ p| := abs_mul _ _
      _ ≤ 1 * |x p - x₀ p| :=
          mul_le_mul_of_nonneg_right (hardConstraintVec_abs_le_one n a p) (abs_nonneg _)
      _ = |x p - x₀ p| := one_mul _
  have hx₀i : vecDot (hardConstraintVec n a) x₀ ≤ 1 := hx₀Q i
  linarith

/-- **`BFPS15` Theorem 10 (Polyhedral Inapproximability of SDPs — Explicit Form):**
For ALL `n ≥ 3`, ALL `ρ ≥ 1`, and ANY size-`r` LP extended formulation `K` satisfying
`S ⊆ K ⊆ S_{ρ - 1}` (where `S` is the explicit `(n + 1)`-dimensional spectrahedron
`hardSpectrahedron n`), `(1 / (4 * ρ * (2 * ℓ + 1))) * 2 ^ (ℓ / (45 * ρ²)) ≤ r + 1`. -/
theorem bfps15_theorem10_sdp_lp_inapprox_explicit {n r : Nat} (hn : 3 ≤ n) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (K : ExtendedFormulation (n * n) r)
    (hSK : ∀ x, SDPEFProj (hardSpectrahedron n) x → EFProj K x)
    (hKSρ : ∀ x, EFProj K x → L1Neighborhood (SDPEFProj (hardSpectrahedron n)) (ρ - 1) x) :
    (1 / (4 * ρ * (2 * (((n + 1) / 4 : Nat) : ℝ) + 1))) *
      (2 : ℝ) ^ ((((n + 1) / 4 : Nat) : ℝ) / (45 * ρ ^ 2)) ≤ (r : ℝ) + 1 := by
  have hEF : HasNestedEF (corPolytope n) (dilateOuter (hardOuterQ n) ρ) r :=
    ⟨K, fun x hx => hSK x ((bfps15_lemma9_spectrahedron n).1 x hx),
      fun x hx => l1Neighborhood_hardSpectrahedron_subset_dilateQ (hKSρ x hx)⟩
  exact bfps15_theorem6_hard_pair_explicit hn hρ hEF

/-- **`BFPS15` Theorem 10 (Asymptotic Parts `(i)` & `(ii)`):**
For every `n`, the explicit `(n + 1)`-dimensional spectrahedron `S = hardSpectrahedron n`
(`xc_SDP(S) ≤ n + 1`) resists polyhedral approximation in `ℓ₁`-distance:
- `(i)` for fixed `ρ ≥ 1`, every LP EF `S ⊆ K ⊆ S_{ρ - 1}` has size `r ≥ 2 ^ (n / (500 * ρ²))`;
- `(ii)` for `1 ≤ ρ ≤ C n ^ β` (`C ≥ 1`, `0 ≤ β < 1/2`), every LP EF `S ⊆ K ⊆ S_{ρ - 1}` has
  size `r ≥ 2 ^ (n ^ (1 - 2β) / (500 * C²))`. -/
theorem bfps15_theorem10_sdp_lp_inapprox :
    (∀ {ρ : ℝ}, 1 ≤ ρ → ∃ N₀ : Nat, ∀ {n r : Nat}, N₀ ≤ n →
      ∀ (K : ExtendedFormulation (n * n) r),
        (∀ x, SDPEFProj (hardSpectrahedron n) x → EFProj K x) →
        (∀ x, EFProj K x → L1Neighborhood (SDPEFProj (hardSpectrahedron n)) (ρ - 1) x) →
        (2 : ℝ) ^ ((n : ℝ) / (500 * ρ ^ 2)) ≤ (r : ℝ)) ∧
    (∀ {C β : ℝ}, 1 ≤ C → 0 ≤ β → β < 1 / 2 → ∃ N₀ : Nat, ∀ {n r : Nat} {ρ : ℝ},
      N₀ ≤ n → 1 ≤ ρ → ρ ≤ C * (n : ℝ) ^ β →
      ∀ (K : ExtendedFormulation (n * n) r),
        (∀ x, SDPEFProj (hardSpectrahedron n) x → EFProj K x) →
        (∀ x, EFProj K x → L1Neighborhood (SDPEFProj (hardSpectrahedron n)) (ρ - 1) x) →
        (2 : ℝ) ^ ((n : ℝ) ^ (1 - 2 * β) / (500 * C ^ 2)) ≤ (r : ℝ)) := by
  constructor
  · intro ρ hρ
    obtain ⟨N₀, hN₀⟩ := bfps15_theorem6_part_i hρ
    refine ⟨N₀, fun {n r} hn K hSK hKSρ => (hN₀ hn).1 ?_⟩
    exact ⟨K, fun x hx => hSK x ((bfps15_lemma9_spectrahedron n).1 x hx),
      fun x hx => l1Neighborhood_hardSpectrahedron_subset_dilateQ (hKSρ x hx)⟩
  · intro C β hC hβ0 hβ
    obtain ⟨N₀, hN₀⟩ := bfps15_theorem6_part_ii hC hβ0 hβ
    refine ⟨N₀, fun {n r ρ} hn hρ1 hρC K hSK hKSρ => (hN₀ hn hρ1 hρC).1 ?_⟩
    exact ⟨K, fun x hx => hSK x ((bfps15_lemma9_spectrahedron n).1 x hx),
      fun x hx => l1Neighborhood_hardSpectrahedron_subset_dilateQ (hKSρ x hx)⟩

/-- **Upgrade of `LRSSDPExtendedFormulationLB` (`4 × 4` Finite to Exponential Separation):**
Combines `LRSSDP.sepMat4_psd_rank_two_vs_nn_rank_ge_four` (the finite `4 × 4` separation
`psd_rank ≤ 2 < 4 ≤ nn_rank`) with `BFPS15` `Lemma 9` + `Theorem 10` (every `n` admits an
explicit `(n + 1)`-dimensional PSD factorization of `udisjSqMat n` and `(n + 1)`-dimensional
spectrahedron `S_n` whose `O(n^β)`-`ℓ₁`-approximations require `2 ^ Ω(n ^ (1 - 2β))` LP size). -/
theorem bfps15_upgrades_lrssdp_4x4_to_exp :
    (Nonempty (PSDFactorization sepMat4 2) ∧
      ∀ k : Nat, k ≤ 3 → ¬ Nonempty (NonnegFactorization sepMat4 k)) ∧
    (∀ n : Nat, Nonempty (PSDFactorization
      (fun i j : Fin (2 ^ n) => udisjSqMat n ((boolVecEquiv n).symm i) ((boolVecEquiv n).symm j))
      (n + 1))) ∧
    type_of% @bfps15_theorem10_sdp_lp_inapprox :=
  ⟨sepMat4_psd_rank_two_vs_nn_rank_ge_four,
   fun n => ⟨bfps15_lemma9_udisjSq_psdFactor n⟩,
   @bfps15_theorem10_sdp_lp_inapprox⟩

end SpectrahedronAndTheorem10

end PNP.BFPS15CliqueAndSDPInapproxTheorem
