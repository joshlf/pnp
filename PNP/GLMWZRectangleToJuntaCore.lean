/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.GPWQueryToCommLiftingTheorem
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# GLMWZ Rectangle-to-Conical-Junta Decomposition & Nonnegative-Rank Lifting

This module formalizes the core rectangle-to-conical-junta lifting engine of Göös, Lovett, Meka,
Watson, and Zuckerman (*STOC 2015*, pp. 257–266, `doi:10.1145/2746539.2746596`; *SIAM J. Comput.*
45(5):1835–1869, 2016, `doi:10.1137/15m103145x`):

1. **Fiber Counting & Linear Fiber Averaging (`matAvg`, `rectCount`):**
   - Computes the exact preimage cardinality `xyFiberSize N m = m^N · 2^{N(m - 1)}` of each outer
     Boolean assignment `z ∈ {0, 1}^N` under the index gadget `Ind_m^N`.
   - Defines the linear averaging functional `matAvg M z` over `Ind_m^N` fibers, proving
     `matAvg (commMatrix F (liftedFn f m)) z = boolInd F f z` together with additivity, scaling,
     and monotonicity.
2. **Two-Sided Central Moment Projection (`two_sided_moment_fiber_bound`):**
   - Combines `PNP.TreeCPVsDAGCP.sum_pow_coll_le`, `PNP.TreeCPDensityCore.iSum_prodW_abs_le`,
     `PNP.PyramidPebblingAndDARTCore.dart_hMbound_of_log_budget`, and Jensen/Chebyshev's inequality
     (`pow_sum_le_card_mul_sum_pow`) to control rectangle density on both **thick** Bob fibers
     (relative error inside `(7/8, 9/8)`) and **light** Bob fibers (total leaked mass at most
     `(9/8) · 2^{-s} · (|A| / m^N)`).
3. **Single-Rectangle Conical-Junta Extraction (`glmwz_rectangle_to_conical_junta`):**
   - Uses greedy density carving (`carveRectLoop`) and subcube-width truncation (`|K| · log₂ M ≤ C`)
     to approximate any combinatorial rectangle `A × B` by a conical junta `J` with
     `J.width · log₂ M ≤ C`, `0 ≤ J.eval z ≤ (8/7) · rectAvg A B z` (zero error on zeros), and
     `(8/9) · rectAvg A B z - 2^{-C} ≤ J.eval z`.
4. **Superlevel Quantization & Nonnegative-Rank Lifting (`glmwz_nonneg_rank_lifting`):**
   - Applies `(15/16)^k` multiplicative superlevel quantization to any nonnegative rank-`r`
     factorization `commMatrix F (liftedFn f (M^5)) = ∑_{t < r} u_t v_t^T`, proving that
     `f` admits a zero-on-zeros `(1/3)`-approximate conical junta of width `d` satisfying
     `d · Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8` and `d · Nat.log 2 (M^5) ≤ 6 · (Nat.log 2 (r + 1) + 8)`.
   - Pairs this with weak Farkas duality (`dual_witness_blocks_approx_conicalDeg`) and direct
     junta compilation (`conicalJunta_lift_nonnegRank`) for two-sided nonnegative-rank lifting.

## References

- Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman (2015 / 2016),
  *Rectangles are nonnegative juntas*, *STOC 2015*, pp. 257–266, `doi:10.1145/2746539.2746596`;
  *SIAM J. Comput.* 45(5):1835–1869 (2016), `doi:10.1137/15m103145x`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, *FOCS 2015* / *SIAM J. Comput.* 47(6):2435–2459.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GLMWZRectangleToJuntaCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP
open PNP.GGKSResolutionLifting
open PNP.DeterministicQueryLiftingCore
open PNP.GPWBlockMinEntropyDensityRestore
open PNP.PyramidPebblingAndDARTCore
open PNP.ConicalJuntaAndNonnegRankCore

/-! ## Section 1: Fiber Counting, Linear Averaging (`matAvg`), & Rectangle Mass -/

private theorem natSum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : natSum l f = natSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [natSum, List.foldr_cons] at ih ⊢
      rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem listSum_div {α F : Type} [Field F] (l : List α) (f : α → F) (c : F) :
    listSum l f / c = listSum l (fun x => f x / c) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [listSum_cons, add_div, ih]

private theorem listSum_finRange_eq_fin_sum {r : Nat} {F : Type} [AddCommMonoid F]
    (g : Fin r → F) :
    listSum (List.finRange r) g = ∑ t : Fin r, g t := by
  induction r with
  | zero => simp [listSum]
  | succ r ih =>
      rw [List.finRange_succ_last, listSum_append, listSum_map]
      simp only [listSum_cons, listSum_nil, add_zero]
      rw [ih (fun t => g t.castSucc), Fin.sum_univ_castSucc]

/-- Exact number of gadget input pairs `(x, y) ∈ XDom N m × YDom N m` mapping to any fixed
outer assignment `z : Assignment N` (`m ^ N * 2 ^ (N * (m - 1))` when `1 ≤ m`). -/
def xyFiberSize (N m : Nat) : Nat :=
  m ^ N * 2 ^ (N * (m - 1))

/-- Positivity of `xyFiberSize N m` whenever `1 ≤ m`. -/
theorem xyFiberSize_pos (N m : Nat) (hm : 1 ≤ m) : 0 < xyFiberSize N m :=
  Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos (by decide))

/-- Exact cardinality of the full-coordinate Bob fiber `yFiber (List.finRange N) x z`. -/
theorem yFiber_finRange_length {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (z : Assignment N) :
    (yFiber (List.finRange N) x z).length = 2 ^ (N * (m - 1)) := by
  have h := yFiber_length_mul_pow (List.finRange N) (List.nodup_finRange N) x z
  rw [List.length_finRange] at h
  have hpow : 2 ^ (N * m) = 2 ^ N * 2 ^ (N * (m - 1)) := by
    rw [← Nat.pow_add]
    congr 1
    have hm_eq : m = 1 + (m - 1) := by omega
    conv_lhs => rw [hm_eq, Nat.mul_add, Nat.mul_one]
  rw [hpow] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h

/-- Exact formula `(yFiber I α ρ).length = 2 ^ (N - I.length) * 2 ^ (N * (m - 1))`
when `1 ≤ m` and `I.Nodup`. -/
theorem yFiber_length_eq_sub_pow {N m : Nat} (hm : 1 ≤ m) (I : List (Fin N)) (hnd : I.Nodup)
    (α : XDom N m) (ρ : Fin N → Bool) :
    (yFiber I α ρ).length = 2 ^ (N - I.length) * 2 ^ (N * (m - 1)) := by
  have hI_le : I.length ≤ N := by
    have := list_nodup_len_le_of_sub I (List.finRange N) hnd fun v _ => List.mem_finRange v
    rwa [List.length_finRange] at this
  have h := yFiber_length_mul_pow I hnd α ρ
  have hpow : 2 ^ (N * m) = 2 ^ I.length * (2 ^ (N - I.length) * 2 ^ (N * (m - 1))) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    have hm_eq : m = 1 + (m - 1) := by omega
    conv_lhs => rw [hm_eq, Nat.mul_add, Nat.mul_one]
    omega
  rw [hpow] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h

/-- Any duplicate-free Alice list `A : List (XDom N m)` has length at most `m ^ N`. -/
theorem xDom_nodup_length_le {N m : Nat} (A : List (XDom N m)) (hnd : A.Nodup) :
    A.length ≤ m ^ N := by
  rw [← allXDom_length N m]
  exact list_nodup_len_le_of_sub A (allXDom N m) hnd fun x _ => mem_allXDom x

/-- Any duplicate-free Bob list `B : List (YDom N m)` has length at most `2 ^ (N * m)`. -/
theorem yDom_nodup_length_le {N m : Nat} (B : List (YDom N m)) (hnd : B.Nodup) :
    B.length ≤ 2 ^ (N * m) := by
  rw [← allYDom_length N m]
  exact list_nodup_len_le_of_sub B (allYDom N m) hnd fun y _ => mem_allYDom y

/-- Computable Boolean check that gadget inputs `(x, y)` map to `z` under `Ind_m^N`. -/
def indAgree {N m : Nat} (x : XDom N m) (y : YDom N m) (z : Assignment N) : Bool :=
  (List.finRange N).all fun v => y v (x v) == z v

/-- `indAgree x y z = true` if and only if `indAssign x y = z`. -/
theorem indAgree_eq_true_iff {N m : Nat} (x : XDom N m) (y : YDom N m) (z : Assignment N) :
    indAgree x y z = true ↔ indAssign x y = z := by
  dsimp only [indAgree, indAssign, indexGadget]
  rw [List.all_eq_true]
  constructor
  · intro h
    funext v
    exact eq_of_beq (h v (List.mem_finRange v))
  · intro h v _
    rw [← h]
    exact beq_self_eq_true _

/-- On fiber `(I, α, ρ)` where `x` fixes `α` on `I`, `y ∈ yFiber I α ρ`, and `z` fixes `ρ`
on `I`, checking `indAgree x y z` reduces to checking the complement coordinates `J`. -/
theorem indAgree_eq_all_J {N m : Nat} (I J : List (Fin N)) (α : XDom N m) (ρ : Fin N → Bool)
    (hJcov : ∀ v : Fin N, v ∉ I → v ∈ J)
    {x : XDom N m} (hxfix : ∀ v ∈ I, x v = α v)
    {y : YDom N m} (hy : y ∈ yFiber I α ρ)
    {z : Assignment N} (hzI : ∀ v ∈ I, z v = ρ v) :
    indAgree x y z = (J.all fun v => y v (x v) == z v) := by
  have hyI := List.all_eq_true.mp (List.mem_filter.mp hy).2
  apply Bool.eq_iff_iff.mpr
  dsimp only [indAgree]
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro h v _
    exact h v (List.mem_finRange v)
  · intro h v _
    by_cases hvI : v ∈ I
    · rw [hxfix v hvI, hzI v hvI]
      exact hyI v hvI
    · exact h v (hJcov v hvI)

/-- Count of pairs `(x, y) ∈ A × B` satisfying `indAssign x y = z`. -/
def rectCount {N m : Nat} (A : List (XDom N m)) (B : List (YDom N m))
    (z : Assignment N) : Nat :=
  natSum A fun x => (B.filter fun y => indAgree x y z).length

/-- `rectCount [] B z = 0`. -/
@[simp] theorem rectCount_nil_left {N m : Nat} (B : List (YDom N m)) (z : Assignment N) :
    rectCount ([] : List (XDom N m)) B z = 0 := rfl

/-- `rectCount (a :: as) B z` splits linearly. -/
@[simp] theorem rectCount_cons_left {N m : Nat} (a : XDom N m) (as : List (XDom N m))
    (B : List (YDom N m)) (z : Assignment N) :
    rectCount (a :: as) B z = (B.filter fun y => indAgree a y z).length + rectCount as B z := rfl

/-- `rectCount` is additive under appending Alice lists. -/
theorem rectCount_append_left {N m : Nat} (A₁ A₂ : List (XDom N m))
    (B : List (YDom N m)) (z : Assignment N) :
    rectCount (A₁ ++ A₂) B z = rectCount A₁ B z + rectCount A₂ B z :=
  natSum_append A₁ A₂ _

/-- `rectCount` is invariant under permutations of the Alice list. -/
theorem rectCount_perm_left {N m : Nat} {A₁ A₂ : List (XDom N m)} (hp : A₁.Perm A₂)
    (B : List (YDom N m)) (z : Assignment N) :
    rectCount A₁ B z = rectCount A₂ B z := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => dsimp only [rectCount, natSum]; simp only [List.foldr_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Upper bound `rectCount A B z ≤ A.length * 2 ^ (N * (m - 1))` when `B.Nodup` and `1 ≤ m`. -/
theorem rectCount_le_card_x {N m : Nat} (hm : 1 ≤ m) (A : List (XDom N m))
    (B : List (YDom N m)) (hBnd : B.Nodup) (z : Assignment N) :
    rectCount A B z ≤ A.length * 2 ^ (N * (m - 1)) := by
  dsimp only [rectCount]
  calc natSum A (fun x => (B.filter fun y => indAgree x y z).length)
      ≤ natSum A (fun _ => 2 ^ (N * (m - 1))) := by
        refine natSum_le_natSum fun x _ => ?_
        have hlen := yFiber_finRange_length hm x z
        rw [← hlen]
        refine list_nodup_len_le_of_sub _ _ (hBnd.filter _) fun y hy => ?_
        obtain ⟨_, hag⟩ := List.mem_filter.mp hy
        exact List.mem_filter.mpr ⟨mem_allYDom y, hag⟩
    _ = A.length * 2 ^ (N * (m - 1)) := natSum_const A _

/-- Total `rectCount` across all `(allXDom N m) × (allYDom N m)` equals `xyFiberSize N m`. -/
theorem rectCount_univ {N m : Nat} (hm : 1 ≤ m) (z : Assignment N) :
    rectCount (allXDom N m) (allYDom N m) z = xyFiberSize N m := by
  dsimp only [rectCount, xyFiberSize]
  have hcongr : ∀ x ∈ allXDom N m,
      ((allYDom N m).filter fun y => indAgree x y z).length = 2 ^ (N * (m - 1)) := by
    intro x _
    exact yFiber_finRange_length hm x z
  rw [natSum_congr hcongr, natSum_const, allXDom_length]

/-- Unnormalized sum of matrix entries `M x y` over the fiber `indAssign x y = z`. -/
def matSum {N m : Nat} {F : Type} [AddCommMonoid F]
    (M : Matrix (XDom N m) (YDom N m) F) (z : Assignment N) : F :=
  listSum (allXDom N m) fun x =>
    listSum (allYDom N m) fun y => if indAgree x y z then M x y else 0

/-- Linear fiber-averaging operator `matAvg M z = matSum M z / xyFiberSize N m`. -/
def matAvg {N m : Nat} {F : Type} [Field F]
    (M : Matrix (XDom N m) (YDom N m) F) (z : Assignment N) : F :=
  matSum M z / (xyFiberSize N m : F)

/-- Additivity of `matSum`. -/
theorem matSum_add {N m : Nat} {F : Type} [AddCommMonoid F]
    (M₁ M₂ : Matrix (XDom N m) (YDom N m) F) (z : Assignment N) :
    matSum (M₁ + M₂) z = matSum M₁ z + matSum M₂ z := by
  dsimp only [matSum]
  have h1 : ∀ x ∈ allXDom N m,
      (listSum (allYDom N m) fun y => if indAgree x y z then (M₁ + M₂) x y else 0) =
      (listSum (allYDom N m) fun y => if indAgree x y z then M₁ x y else 0) +
      (listSum (allYDom N m) fun y => if indAgree x y z then M₂ x y else 0) := by
    intro x _
    rw [← listSum_add]
    refine listSum_congr fun y _ => ?_
    by_cases h : indAgree x y z = true <;> simp [h]
  rw [listSum_congr h1, listSum_add]

/-- Finite-sum additivity of `matSum`. -/
theorem matSum_fin_sum {N m r : Nat} {F : Type} [AddCommMonoid F]
    (Ms : Fin r → Matrix (XDom N m) (YDom N m) F) (z : Assignment N) :
    matSum (∑ t : Fin r, Ms t) z = ∑ t : Fin r, matSum (Ms t) z := by
  induction r with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      dsimp only [matSum]
      apply listSum_eq_zero; intro x _
      apply listSum_eq_zero; intro y _
      by_cases h : indAgree x y z = true <;> simp [h]
  | succ r ih =>
      rw [Fin.sum_univ_succ, matSum_add, Fin.sum_univ_succ, ih]

/-- Scalar linearity of `matSum`. -/
theorem matSum_smul {N m : Nat} {F : Type} [CommSemiring F]
    (c : F) (M : Matrix (XDom N m) (YDom N m) F) (z : Assignment N) :
    matSum (c • M) z = c * matSum M z := by
  dsimp only [matSum]
  rw [← listSum_mul_left]
  refine listSum_congr fun x _ => ?_
  rw [← listSum_mul_left]
  refine listSum_congr fun y _ => ?_
  by_cases h : indAgree x y z = true <;> simp [h]

/-- Nonnegativity of `matSum`. -/
theorem matSum_nonneg {N m : Nat} {F : Type} [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
    {M : Matrix (XDom N m) (YDom N m) F} (hnn : ∀ x y, 0 ≤ M x y) (z : Assignment N) :
    0 ≤ matSum M z := by
  apply listSum_nonneg; intro x _
  apply listSum_nonneg; intro y _
  by_cases h : indAgree x y z = true <;> simp [h, hnn x y]

/-- Entrywise monotonicity of `matSum`. -/
theorem matSum_le_matSum {N m : Nat} {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] {M₁ M₂ : Matrix (XDom N m) (YDom N m) F}
    (hle : ∀ x y, M₁ x y ≤ M₂ x y) (z : Assignment N) :
    matSum M₁ z ≤ matSum M₂ z := by
  apply listSum_le_listSum; intro x _
  apply listSum_le_listSum; intro y _
  by_cases h : indAgree x y z = true <;> simp [h, hle x y]

/-- Additivity of `matAvg`. -/
theorem matAvg_add {N m : Nat} {F : Type} [Field F]
    (M₁ M₂ : Matrix (XDom N m) (YDom N m) F) (z : Assignment N) :
    matAvg (M₁ + M₂) z = matAvg M₁ z + matAvg M₂ z := by
  dsimp only [matAvg]; rw [matSum_add, add_div]

/-- Finite-sum additivity of `matAvg`. -/
theorem matAvg_fin_sum {N m r : Nat} {F : Type} [Field F]
    (Ms : Fin r → Matrix (XDom N m) (YDom N m) F) (z : Assignment N) :
    matAvg (∑ t : Fin r, Ms t) z = ∑ t : Fin r, matAvg (Ms t) z := by
  dsimp only [matAvg]
  rw [matSum_fin_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← div_eq_mul_inv]

/-- Scalar linearity of `matAvg`. -/
theorem matAvg_smul {N m : Nat} {F : Type} [Field F]
    (c : F) (M : Matrix (XDom N m) (YDom N m) F) (z : Assignment N) :
    matAvg (c • M) z = c * matAvg M z := by
  dsimp only [matAvg]; rw [matSum_smul, mul_div_assoc]

/-- Nonnegativity of `matAvg` over a linearly ordered field. -/
theorem matAvg_nonneg {N m : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {M : Matrix (XDom N m) (YDom N m) F} (hnn : ∀ x y, 0 ≤ M x y) (z : Assignment N) :
    0 ≤ matAvg M z :=
  div_nonneg (matSum_nonneg hnn z) (Nat.cast_nonneg _)

/-- Entrywise monotonicity of `matAvg` over a linearly ordered field. -/
theorem matAvg_le_matAvg {N m : Nat} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {M₁ M₂ : Matrix (XDom N m) (YDom N m) F} (hle : ∀ x y, M₁ x y ≤ M₂ x y) (z : Assignment N) :
    matAvg M₁ z ≤ matAvg M₂ z :=
  div_le_div_of_nonneg_right (matSum_le_matSum hle z) (Nat.cast_nonneg _)

/-- Averaging the lifted communication matrix `commMatrix F (liftedFn f m)` recovers `boolInd F f`. -/
theorem matAvg_commMatrix_liftedFn {N m : Nat} {F : Type} [Field F] [CharZero F]
    (hm : 1 ≤ m) (f : Assignment N → Bool) (z : Assignment N) :
    matAvg (commMatrix F (liftedFn f m)) z = boolInd F f z := by
  dsimp only [matAvg, matSum]
  have hcongr : (listSum (allXDom N m) fun x => listSum (allYDom N m) fun y =>
      if indAgree x y z then commMatrix F (liftedFn f m) x y else 0) =
      (xyFiberSize N m : F) * boolInd F f z := by
    have hinner : ∀ x ∈ allXDom N m,
        (listSum (allYDom N m) fun y =>
          if indAgree x y z then commMatrix F (liftedFn f m) x y else 0) =
        (((allYDom N m).filter fun y => indAgree x y z).length : F) * boolInd F f z := by
      intro x _
      have h1 : ∀ y ∈ allYDom N m,
          (if indAgree x y z then commMatrix F (liftedFn f m) x y else 0) =
          (if indAgree x y z then (1 : F) else 0) * boolInd F f z := by
        intro y _
        by_cases hy : indAgree x y z = true
        · have heq : indAssign x y = z := (indAgree_eq_true_iff x y z).mp hy
          simp only [hy, ↓reduceIte, one_mul, commMatrix, Matrix.of_apply, liftedFn, boolInd]
          change (if f (indAssign x y) = true then (1 : F) else 0) = _
          rw [heq]
        · simp [hy]
      rw [listSum_congr h1, listSum_mul_right]
      congr 1
      have hi_eq : (listSum (allYDom N m) fun y => if indAgree x y z then (1 : F) else 0) =
          ((natSum (allYDom N m) fun y => if indAgree x y z then 1 else 0 : Nat) : F) := by
        clear h1
        induction allYDom N m with
        | nil => simp [natSum]
        | cons a as ih =>
            simp only [listSum_cons, natSum, List.foldr_cons, Nat.cast_add] at ih ⊢
            rw [ih]
            cases indAgree x a z <;> simp
      have hnat_eq : (natSum (allYDom N m) fun y => if indAgree x y z then 1 else 0) =
          ((allYDom N m).filter fun y => indAgree x y z).length := by
        clear h1 hi_eq
        induction allYDom N m with
        | nil => rfl
        | cons a as ih =>
            simp only [natSum, List.foldr_cons, List.filter_cons] at ih ⊢
            cases hca : indAgree x a z <;> simp [ih, hca]; try omega
      rw [hi_eq, hnat_eq]
    rw [listSum_congr hinner, listSum_mul_right]
    congr 1
    have hsum_nat : (listSum (allXDom N m) fun x =>
        (((allYDom N m).filter fun y => indAgree x y z).length : F)) =
        ((rectCount (allXDom N m) (allYDom N m) z : Nat) : F) := by
      dsimp only [rectCount]
      clear hinner
      induction allXDom N m with
      | nil => simp [natSum]
      | cons a as ih =>
          simp only [listSum_cons, natSum, List.foldr_cons, Nat.cast_add, ih]
    rw [hsum_nat, rectCount_univ hm z]
  rw [hcongr]
  have hne : (xyFiberSize N m : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (xyFiberSize_pos N m hm))
  field_simp [hne]

/-- Helper turning a Boolean predicate rectangle `A × B` into its filtered list `matSum` count. -/
theorem matSum_boolRect_eq_rectCount {N m : Nat} {F : Type} [CommSemiring F]
    (A : XDom N m → Bool) (B : YDom N m → Bool) (z : Assignment N) :
    matSum (Matrix.of fun (x : XDom N m) (y : YDom N m) =>
      (if A x then (1 : F) else 0) * (if B y then 1 else 0)) z =
      (rectCount ((allXDom N m).filter A) ((allYDom N m).filter B) z : F) := by
  dsimp only [matSum, rectCount]
  simp only [Matrix.of_apply]
  have hinner : ∀ x : XDom N m,
      (listSum (allYDom N m) fun y =>
        if indAgree x y z then (if A x then (1 : F) else 0) * (if B y then 1 else 0) else 0) =
      if A x then ((((allYDom N m).filter B).filter fun y => indAgree x y z).length : F) else 0 := by
    intro x
    by_cases hAx : A x = true
    · simp only [hAx, ↓reduceIte, one_mul]
      have hsub : ∀ (l : List (YDom N m)),
          (listSum l fun y => if indAgree x y z then (if B y then (1 : F) else 0) else 0) =
          ((((l.filter B).filter fun y => indAgree x y z).length : Nat) : F) := by
        intro l
        induction l with
        | nil => simp
        | cons y ys ih =>
            simp only [listSum_cons, List.filter_cons, ih]
            by_cases hBy : B y = true
            · simp only [hBy, ↓reduceIte, List.filter_cons]
              by_cases hag : indAgree x y z = true
              · simp [hag]; ring
              · simp [hag]
            · have hByf : B y = false := Bool.eq_false_iff.mpr hBy
              simp only [hByf, Bool.false_eq_true, ↓reduceIte, zero_add]
              by_cases hag : indAgree x y z = true <;> simp [hag]
      exact hsub (allYDom N m)
    · have hAxf : A x = false := Bool.eq_false_iff.mpr hAx
      simp only [hAxf, Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact listSum_eq_zero fun y _ => by by_cases h : indAgree x y z = true <;> simp [h]
  rw [listSum_congr (l := allXDom N m) fun x _ => hinner x]
  clear hinner
  induction allXDom N m with
  | nil => simp [natSum]
  | cons x xs ih =>
      simp only [listSum_cons, List.filter_cons, ih]
      by_cases hAx : A x = true
      · simp only [hAx, ↓reduceIte, natSum, List.foldr_cons, Nat.cast_add]
      · have hAxf : A x = false := Bool.eq_false_iff.mpr hAx
        simp [hAxf]

/-- Constant `1` matrix averages to `1` on every assignment `z`. -/
theorem matAvg_one {N m : Nat} {F : Type} [Field F] [CharZero F]
    (hm : 1 ≤ m) (z : Assignment N) :
    matAvg (Matrix.of fun (_ : XDom N m) (_ : YDom N m) => (1 : F)) z = 1 := by
  have h := matAvg_commMatrix_liftedFn (F := F) hm (fun _ => true) z
  simpa [commMatrix, liftedFn, boolInd] using h

/-! ## Section 2: Generalized Two-Sided Central Moment Projection -/

private theorem natAbs_iSum_le {α : Type} (l : List α) (f : α → Int) :
    (iSum l f).natAbs ≤ natSum l (fun x => (f x).natAbs) := by
  induction l with
  | nil => simp [iSum, natSum]
  | cons x xs ih =>
      simp only [iSum, natSum, List.foldr_cons] at ih ⊢
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private theorem natSum_eq_finset_sum {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (f : α → Nat), natSum l f = ∑ x ∈ l.toFinset, f x
  | [], _, _ => by simp [natSum]
  | x :: xs, hnd, f => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have ih := natSum_eq_finset_sum xs hxs_nd f
      have hnin : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx_not
      dsimp only [natSum] at ih ⊢
      simp only [List.foldr_cons, List.toFinset_cons, Finset.sum_insert hnin, ih]

private theorem pow_sum_le_length_mul_sum_pow_nat {α : Type} (l : List α) (hnd : l.Nodup)
    (f : α → Nat) (r : Nat) (hr : 1 ≤ r) :
    (natSum l f) ^ r ≤ l.length ^ (r - 1) * natSum l (fun x => f x ^ r) := by
  classical
  have h1 := natSum_eq_finset_sum l hnd f
  have h2 := natSum_eq_finset_sum l hnd (fun x => f x ^ r)
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  rw [h1, h2, ← hcard]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
  simpa [Nat.succ_sub_one] using
    pow_sum_le_card_mul_sum_pow (fun (_ : α) (_ : _ ∈ l.toFinset) => Nat.zero_le (f _)) r'

private theorem iSum_sub_nonneg_le_glmwz {α : Type} [DecidableEq α] (L S : List α) (f : α → Int)
    (hSnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ L) (hnn : ∀ x ∈ L, 0 ≤ f x) :
    iSum S f ≤ iSum L f := by
  induction S generalizing L with
  | nil =>
      clear hSnd hsub
      induction L with
      | nil => exact Int.le_refl 0
      | cons y ys ih =>
          have h1 := hnn y List.mem_cons_self
          have h2 := ih (fun z hz => hnn z (List.mem_cons_of_mem y hz))
          simp only [iSum, List.foldr_cons] at h2 ⊢; omega
  | cons a as ih =>
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hSnd
      have haL : a ∈ L := hsub a List.mem_cons_self
      have herase : iSum L f = f a + iSum (L.erase a) f := by
        clear ih ha_not has_nd hsub hnn hSnd
        induction L with
        | nil => cases haL
        | cons y ys ihl =>
            rw [List.erase_cons]
            by_cases hay : y == a
            · have heq : y = a := eq_of_beq hay
              subst heq
              simp only [hay, ↓reduceIte]; rfl
            · simp only [hay, Bool.false_eq_true, ↓reduceIte]
              have hne : a ≠ y := fun h => hay (by rw [h]; exact beq_self_eq_true _)
              have ha_ys : a ∈ ys := by
                rcases List.mem_cons.mp haL with rfl | h
                · exact False.elim (hne rfl)
                · exact h
              have hrec := ihl ha_ys
              simp only [iSum, List.foldr_cons] at hrec ⊢; omega
      have hsub' : ∀ x ∈ as, x ∈ L.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun h : x = a => ha_not (h ▸ hx))).mpr
          (hsub x (List.mem_cons_of_mem a hx))
      have hnn' : ∀ x ∈ L.erase a, 0 ≤ f x := fun x hx => hnn x (List.mem_of_mem_erase hx)
      have hrec := ih (L.erase a) has_nd hsub' hnn'
      rw [herase]
      change f a + iSum as f ≤ f a + iSum (L.erase a) f
      omega

private theorem allTuples_mem_spec_glmwz {α : Type} (U : List α) :
    ∀ (k : Nat) (ts : List α), ts ∈ allTuples k U → ts.length = k ∧ ∀ u ∈ ts, u ∈ U
  | 0, ts, h => by
      rcases List.mem_singleton.mp h with rfl
      exact ⟨rfl, fun _ h' => by cases h'⟩
  | k + 1, ts, h => by
      dsimp only [allTuples] at h
      obtain ⟨u, hu, hmap⟩ := List.mem_flatMap.mp h
      obtain ⟨us, hus, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨hlen, hall⟩ := allTuples_mem_spec_glmwz U k us hus
      refine ⟨by simp [hlen], fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hws
      · exact hu
      · exact hall w hws

private theorem natAbs_pow_even_eq {k : Nat} (x : Int) :
    ((x.natAbs ^ (2 * k) : Nat) : Int) = x ^ (2 * k) := by
  rw [Nat.pow_mul, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.pow_mul]

/-- Pure-integer upper bound on the even `r`-th central moment over `yFiber I α ρ` for any
`M`-dense Alice list `A` (`1 ≤ M`, `r = 2 * k ≥ 2`, `2 * r * 16 * (r * N) * 2048 ≤ M^4`). -/
theorem moment_sum_upper_bound {N M k : Nat} (I J : List (Fin N))
    (α : XDom N (M ^ 5)) (ρ : Fin N → Bool) (z : Assignment N)
    (A : List (XDom N (M ^ 5)))
    (hJdisj : ∀ v ∈ J, v ∉ I) (hM1 : 1 ≤ M) (hk : 1 ≤ k)
    (hJnd : J.Nodup) (hAnd : A.Nodup) (hMd : MDense A J M)
    (hMbound : let r := 2 * k; 2 * r * 16 * (r * N) * 2048 ≤ M ^ 4) :
    let r := 2 * k
    let S : YDom N (M ^ 5) → Int := fun y => iSum A fun x => (⟨x, J, z⟩ : TaggedX N (M ^ 5)).W y
    ((16 ^ r : Nat) : Int) * iSum (yFiber I α ρ) (fun y => (S y) ^ r) ≤
      ((2 * A.length ^ r * (yFiber I α ρ).length : Nat) : Int) := by
  intro r S
  let YI := yFiber I α ρ
  let U : List (TaggedX N (M ^ 5)) := A.map fun x => ⟨x, J, z⟩
  have hS_eq : ∀ y : YDom N (M ^ 5), S y = iSum U fun u => u.W y := fun y => by
    dsimp only [S, U]
    clear hMbound hMd hAnd hJnd hk hM1 hJdisj
    induction A with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, iSum, List.foldr_cons] at ih ⊢; omega
  have hexpand : iSum YI (fun y => (S y) ^ r) =
      iSum (allTuples r U) (fun ts => iSum YI fun y => iProd (ts.map fun u => u.W y)) := by
    rw [iSum_congr fun y _ => by rw [hS_eq y, ← allTuples_sum_prod U (fun u => u.W y) r]]
    exact iSum_swap YI (allTuples r U) _
  rw [hexpand, ← iSum_mul_left]
  have hUx_eq : U.map TaggedX.x = A := by
    dsimp only [U]; rw [List.map_map]; exact List.map_id A
  have hUx_nd : (U.map TaggedX.x).Nodup := hUx_eq ▸ hAnd
  have hUx_sub : ∀ u ∈ U, u.x ∈ A := fun u hu => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu; exact hx
  have hU_len : U.length = A.length := List.length_map _
  have hU_big : A.length ≤ 8 * U.length := by omega
  have hUK : ∀ u ∈ U, u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J := fun u hu => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact ⟨hJnd, fun _ hv => hv⟩
  have hterm : ∀ ts ∈ allTuples r U,
      ((16 ^ r : Nat) : Int) * iSum YI (fun y => iProd (ts.map fun u => u.W y)) ≤
        ((2048 ^ totColl [] ts * YI.length : Nat) : Int) := by
    intro ts hts
    obtain ⟨hts_len, hts_mem⟩ := allTuples_mem_spec_glmwz U r ts hts
    have hall_ts : ∀ u ∈ ts, u.K.Nodup ∧ ∀ v ∈ u.K, v ∉ I := fun u hu =>
      ⟨(hUK u (hts_mem u hu)).1, fun v hv => hJdisj v ((hUK u (hts_mem u hu)).2 v hv)⟩
    by_cases hiso : HasIsolated ts
    · rw [iSum_prodW_eq_zero_of_hasIsolated I α ρ ts hiso hall_ts, Int.mul_zero]
      exact Int.natCast_nonneg _
    · have h2c : r ≤ 2 * totColl [] ts := by
        rw [← hts_len]; exact two_totColl_ge_of_not_isolated ts hiso
      have habs := (iSum_prodW_abs_le I α ρ ts [] List.nodup_nil
        (fun _ h => by cases h) hall_ts).2
      simp only [List.length_nil, Nat.pow_zero, Int.natCast_one, Int.one_mul, List.map_nil] at habs
      have hrew : iSum YI (fun y => (if yAgreeTriples ([] : List (Fin N × Fin (M ^ 5) × Bool)) y
            then (1 : Int) else 0) * iProd (ts.map fun u => u.W y)) =
          iSum YI (fun y => iProd (ts.map fun u => u.W y)) :=
        iSum_congr fun y _ => by
          have : yAgreeTriples ([] : List (Fin N × Fin (M ^ 5) × Bool)) y = true := rfl
          simp [this]
      rw [hrew, hts_len] at habs
      have hmul := Int.mul_le_mul_of_nonneg_left habs (Int.natCast_nonneg (16 ^ r))
      refine Int.le_trans hmul ?_
      rw [← Int.natCast_mul]
      refine Int.ofNat_le.mpr ?_
      calc 16 ^ r * (2 ^ r * 2 ^ totColl [] ts * YI.length)
          = ((16 ^ r * 2 ^ r) * 2 ^ totColl [] ts) * YI.length := by ac_rfl
        _ = ((16 * 2) ^ r * 2 ^ totColl [] ts) * YI.length := by rw [← Nat.mul_pow]
        _ = (32 ^ r * 2 ^ totColl [] ts) * YI.length := rfl
        _ ≤ (32 ^ (2 * totColl [] ts) * 2 ^ totColl [] ts) * YI.length :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h2c))
        _ = ((32 ^ 2 * 2) ^ totColl [] ts) * YI.length := by rw [Nat.pow_mul, ← Nat.mul_pow]
        _ = 2048 ^ totColl [] ts * YI.length := rfl
  have hsum_le := iSum_le_iSum hterm
  rw [iSum_ofNat] at hsum_le
  refine Int.le_trans hsum_le (Int.ofNat_le.mpr ?_)
  have hpull : natSum (allTuples r U) (fun ts => 2048 ^ totColl [] ts * YI.length) =
      natSum (allTuples r U) (fun ts => 2048 ^ totColl [] ts) * YI.length := by
    clear hsum_le hterm
    induction allTuples r U with
    | nil => simp [natSum]
    | cons t ts ih =>
        simp only [natSum, List.foldr_cons] at ih ⊢
        rw [ih, Nat.add_mul]
  rw [hpull]
  have hcoll := sum_pow_coll_le A J M r U hM1 (by omega) hMd hUx_nd hUx_sub hU_big hUK hMbound
  rw [hU_len] at hcoll
  exact Nat.mul_le_mul_right _ hcoll

/-- **Two-Sided Central Moment Fiber Projection (`two_sided_moment_fiber_bound`):**
Given an `M`-dense Alice subset `A` on `J` (`1 ≤ N`, `256 * N ≤ M`), a budget `t ≤ N * log₂ M`,
a Bob exponent `s ≤ 2 * t + 1`, and a Bob subset `B ⊆ yFiber I α ρ`:
1. (**Thick Bob:** `|YI| ≤ |B| · 2^s`, `A ≠ []`) `7 |A||B| < 8 · 2^{|J|} · count(A, B, z) < 9 |A||B|`.
2. (**Light Bob:** `|B| · 2^s ≤ |YI|`) `8 · 2^s · 2^{|J|} · count(A, B, z) ≤ 9 |A||YI|`. -/
theorem two_sided_moment_fiber_bound {N M s t : Nat}
    (I J : List (Fin N)) (α : XDom N (M ^ 5)) (ρ : Fin N → Bool)
    (A : List (XDom N (M ^ 5))) (B : List (YDom N (M ^ 5))) (z : Assignment N)
    (hN : 1 ≤ N) (hM : 256 * N ≤ M) (ht : t ≤ N * Nat.log 2 M) (hs : s ≤ 2 * t + 1)
    (hInd : I.Nodup) (hJnd : J.Nodup)
    (hJdisj : ∀ v ∈ J, v ∉ I) (hJcov : ∀ v : Fin N, v ∉ I → v ∈ J)
    (hAnd : A.Nodup) (hAfix : ∀ x ∈ A, ∀ v ∈ I, x v = α v) (hAdense : MDense A J M)
    (hBnd : B.Nodup) (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (hzI : ∀ v ∈ I, z v = ρ v) :
    (A ≠ [] → (yFiber I α ρ).length ≤ B.length * 2 ^ s →
      7 * (A.length * B.length) < 8 * (2 ^ J.length * rectCount A B z) ∧
      8 * (2 ^ J.length * rectCount A B z) < 9 * (A.length * B.length)) ∧
    (B.length * 2 ^ s ≤ (yFiber I α ρ).length →
      8 * 2 ^ s * (2 ^ J.length * rectCount A B z) ≤ 9 * (A.length * (yFiber I α ρ).length)) := by
  let k := 2 * t + 4
  let r := 2 * k
  let YI := yFiber I α ρ
  let S : YDom N (M ^ 5) → Int := fun y => iSum A fun x => (⟨x, J, z⟩ : TaggedX N (M ^ 5)).W y
  have hS_sum_eq :
      iSum B S = ((2 ^ J.length : Nat) : Int) * (rectCount A B z : Int) -
        (A.length : Int) * (B.length : Int) := by
    have hpt : ∀ x ∈ A, ∀ y ∈ B,
        (⟨x, J, z⟩ : TaggedX N (M ^ 5)).W y =
          ((2 ^ J.length : Nat) : Int) * (if indAgree x y z then 1 else 0) - 1 := by
      intro x hx y hy
      dsimp only [TaggedX.W]
      rw [indAgree_eq_all_J I J α ρ hJcov (hAfix x hx) (hBsub y hy) hzI]
    have hB_rw : iSum B S = iSum A (fun x => iSum B fun y =>
        ((2 ^ J.length : Nat) : Int) * (if indAgree x y z then 1 else 0) - 1) := by
      dsimp only [S]
      rw [iSum_swap]
      refine iSum_congr fun x hx => iSum_congr fun y hy => hpt x hx y hy
    rw [hB_rw]
    have hinner : ∀ x ∈ A,
        iSum B (fun y => ((2 ^ J.length : Nat) : Int) * (if indAgree x y z then 1 else 0) - 1) =
        ((2 ^ J.length : Nat) : Int) * ((B.filter fun y => indAgree x y z).length : Int) -
          (B.length : Int) := by
      intro x _
      rw [iSum_sub, iSum_mul_left, iSum_filter_indicator, iSum_const, Int.mul_one]
    rw [iSum_congr hinner, iSum_sub, iSum_mul_left, iSum_ofNat, iSum_const]
    congr 2
  have hMbound : 2 * r * 16 * (r * N) * 2048 ≤ M ^ 4 := dart_hMbound_of_log_budget hN hM ht
  have hmom := moment_sum_upper_bound I J α ρ z A hJdisj (by omega) (by omega) hJnd hAnd hAdense hMbound
  have hjensen : ((iSum B S).natAbs ^ r : Nat) ≤
      B.length ^ (r - 1) * natSum B (fun y => (S y).natAbs ^ r) := by
    have h1 := Nat.pow_le_pow_left (natAbs_iSum_le B S) r
    exact Nat.le_trans h1 (pow_sum_le_length_mul_sum_pow_nat B hBnd (fun y => (S y).natAbs) r (by omega))
  have hcast_mom : (natSum B (fun y => (S y).natAbs ^ r) : Int) ≤ iSum YI (fun y => (S y) ^ r) := by
    have hB_int : (natSum B (fun y => (S y).natAbs ^ r) : Int) = iSum B (fun y => (S y) ^ r) := by
      rw [← iSum_ofNat]
      refine iSum_congr fun y _ => natAbs_pow_even_eq (S y)
    rw [hB_int]
    refine iSum_sub_nonneg_le_glmwz YI B (fun y => (S y) ^ r) hBnd hBsub fun y _ => ?_
    rw [Int.pow_mul]; positivity
  have hmain_nat : 16 ^ r * (iSum B S).natAbs ^ r ≤
      2 * B.length ^ (r - 1) * A.length ^ r * YI.length := by
    have h1 : ((16 ^ r : Nat) : Int) * (iSum B S).natAbs ^ r ≤
        ((16 ^ r : Nat) : Int) * (B.length ^ (r - 1) * natSum B (fun y => (S y).natAbs ^ r)) := by
      have := Int.ofNat_le.mpr hjensen
      push_cast at this ⊢
      exact Int.mul_le_mul_of_nonneg_left this (Int.natCast_nonneg _)
    have h2 : ((16 ^ r : Nat) : Int) * (B.length ^ (r - 1) * natSum B (fun y => (S y).natAbs ^ r)) ≤
        (B.length ^ (r - 1) : Int) * (((16 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r)) := by
      have hsc := Int.mul_le_mul_of_nonneg_left hcast_mom (Int.natCast_nonneg (16 ^ r))
      have hsc2 := Int.mul_le_mul_of_nonneg_left hsc (Int.natCast_nonneg (B.length ^ (r - 1)))
      calc ((16 ^ r : Nat) : Int) * ((B.length ^ (r - 1) : Nat) * (natSum B (fun y => (S y).natAbs ^ r) : Nat))
          = (B.length ^ (r - 1) : Nat) * (((16 ^ r : Nat) : Int) * (natSum B (fun y => (S y).natAbs ^ r) : Nat)) := by
            ring
        _ ≤ (B.length ^ (r - 1) : Int) * (((16 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r)) := hsc2
    have h3 : (B.length ^ (r - 1) : Int) * (((16 ^ r : Nat) : Int) * iSum YI (fun y => (S y) ^ r)) ≤
        ((2 * B.length ^ (r - 1) * A.length ^ r * YI.length : Nat) : Int) := by
      have hsc := Int.mul_le_mul_of_nonneg_left hmom (Int.natCast_nonneg (B.length ^ (r - 1)))
      refine Int.le_trans hsc (Int.le_of_eq ?_)
      push_cast; ring
    have htot := Int.le_trans (Int.le_trans h1 h2) h3
    exact Int.ofNat_le.mp (by simpa [Int.natCast_pow, Int.natCast_mul] using htot)
  have hr_eq : r = (r - 1) + 1 := by omega
  have hr_gt_s1 : s + 1 < r := by dsimp only [r, k]; omega
  constructor
  · intro hAne hthick
    have hYI_pos : 0 < YI.length := yFiber_length_pos I hInd α ρ
    have hB_pos : 0 < B.length := by
      by_contra h0
      have : B.length = 0 := by omega
      rw [this, Nat.zero_mul] at hthick
      dsimp only [YI] at hYI_pos
      omega
    have hA_pos : 0 < A.length := List.length_pos_of_ne_nil hAne
    have hAB_pos : 0 < A.length * B.length := Nat.mul_pos hA_pos hB_pos
    have hpow_strict : 2 * B.length ^ (r - 1) * A.length ^ r * YI.length <
        2 ^ r * (A.length * B.length) ^ r := by
      have h1 : 2 * B.length ^ (r - 1) * A.length ^ r * YI.length ≤
          2 * B.length ^ (r - 1) * A.length ^ r * (B.length * 2 ^ s) :=
        Nat.mul_le_mul_left _ hthick
      have hBr : B.length ^ r = B.length ^ (r - 1) * B.length := by
        conv_lhs => rw [hr_eq, Nat.pow_succ]
      have h2 : 2 * B.length ^ (r - 1) * A.length ^ r * (B.length * 2 ^ s) =
          2 ^ (s + 1) * (A.length * B.length) ^ r := by
        rw [Nat.pow_succ 2 s, Nat.mul_pow, hBr]
        ring
      have h3 : 2 ^ (s + 1) < 2 ^ r := Nat.pow_lt_pow_right (by decide) hr_gt_s1
      have h4 : 2 ^ (s + 1) * (A.length * B.length) ^ r < 2 ^ r * (A.length * B.length) ^ r :=
        Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos hAB_pos)
      omega
    have h16_eq : 16 ^ r * (iSum B S).natAbs ^ r = 2 ^ r * (8 * (iSum B S).natAbs) ^ r := by
      calc 16 ^ r * (iSum B S).natAbs ^ r
          = (2 * 8) ^ r * (iSum B S).natAbs ^ r := rfl
        _ = 2 ^ r * (8 ^ r * (iSum B S).natAbs ^ r) := by rw [Nat.mul_pow, Nat.mul_assoc]
        _ = 2 ^ r * (8 * (iSum B S).natAbs) ^ r := by rw [← Nat.mul_pow]
    have hlt_pow : (8 * (iSum B S).natAbs) ^ r < (A.length * B.length) ^ r := by
      rw [h16_eq] at hmain_nat
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hmain_nat hpow_strict)
    have hlt_abs : 8 * (iSum B S).natAbs < A.length * B.length := by
      by_contra hge
      have hle : A.length * B.length ≤ 8 * (iSum B S).natAbs := by omega
      have := Nat.pow_le_pow_left hle r
      omega
    have hcast_abs : 8 * |iSum B S| < (A.length : Int) * (B.length : Int) := by
      have := Int.ofNat_lt.mpr hlt_abs
      simpa [Int.natCast_mul] using this
    rw [hS_sum_eq] at hcast_abs
    have hle1 : ((2 ^ J.length : Nat) : Int) * (rectCount A B z : Int) -
        (A.length : Int) * (B.length : Int) ≤
        |((2 ^ J.length : Nat) : Int) * (rectCount A B z : Int) -
          (A.length : Int) * (B.length : Int)| := le_abs_self _
    have hle2 : -(((2 ^ J.length : Nat) : Int) * (rectCount A B z : Int) -
        (A.length : Int) * (B.length : Int)) ≤
        |((2 ^ J.length : Nat) : Int) * (rectCount A B z : Int) -
          (A.length : Int) * (B.length : Int)| := neg_le_abs _
    have h1 : (7 : Int) * ((A.length : Int) * (B.length : Int)) <
        8 * (((2 ^ J.length : Nat) : Int) * (rectCount A B z : Int)) := by linarith
    have h2 : 8 * (((2 ^ J.length : Nat) : Int) * (rectCount A B z : Int)) <
        9 * ((A.length : Int) * (B.length : Int)) := by linarith
    exact ⟨Int.ofNat_lt.mp (by push_cast; exact h1), Int.ofNat_lt.mp (by push_cast; exact h2)⟩
  · intro hlight
    by_cases hA0 : A.length = 0
    · have hAnil : A = [] := List.eq_nil_of_length_eq_zero hA0
      subst hAnil
      simp
    · by_cases hB0 : B.length = 0
      · have hBnil : B = [] := List.eq_nil_of_length_eq_zero hB0
        subst hBnil
        have hrc0 : rectCount A ([] : List (YDom N (M ^ 5))) z = 0 := by
          dsimp only [rectCount]
          induction A with
          | nil => rfl
          | cons a as ih => simp [natSum, List.foldr_cons] at ih ⊢
        rw [hrc0, Nat.mul_zero, Nat.mul_zero]
        exact Nat.zero_le _
      · have hbound_pow : (2 ^ s * 8 * (iSum B S).natAbs) ^ r ≤ (A.length * YI.length) ^ r := by
          have hL : 2 ^ r * (2 ^ s * 8 * (iSum B S).natAbs) ^ r =
              (2 ^ s) ^ r * (16 ^ r * (iSum B S).natAbs ^ r) := by
            calc 2 ^ r * (2 ^ s * 8 * (iSum B S).natAbs) ^ r
                = 2 ^ r * ((2 ^ s) ^ r * 8 ^ r * (iSum B S).natAbs ^ r) := by
                  rw [Nat.mul_pow, Nat.mul_pow]
              _ = (2 ^ s) ^ r * ((2 * 8) ^ r * (iSum B S).natAbs ^ r) := by
                  rw [Nat.mul_pow]; ring
              _ = (2 ^ s) ^ r * (16 ^ r * (iSum B S).natAbs ^ r) := rfl
          have hR_le : (2 ^ s) ^ r * (2 * B.length ^ (r - 1) * A.length ^ r * YI.length) ≤
              2 ^ (s + 1) * (A.length * YI.length) ^ r := by
            have h2s_r : (2 ^ s) ^ r = 2 ^ s * (2 ^ s) ^ (r - 1) := by
              conv_lhs => rw [hr_eq, Nat.pow_succ, Nat.mul_comm]
            have hYIr : YI.length ^ r = YI.length ^ (r - 1) * YI.length := by
              conv_lhs => rw [hr_eq, Nat.pow_succ]
            have hpow_B : (2 ^ s) ^ (r - 1) * B.length ^ (r - 1) ≤ YI.length ^ (r - 1) := by
              rw [← Nat.mul_pow, Nat.mul_comm (2 ^ s) B.length]
              exact Nat.pow_le_pow_left hlight (r - 1)
            calc (2 ^ s) ^ r * (2 * B.length ^ (r - 1) * A.length ^ r * YI.length)
                = (2 * 2 ^ s) * ((2 ^ s) ^ (r - 1) * B.length ^ (r - 1)) * A.length ^ r * YI.length := by
                  rw [h2s_r]; ring
              _ ≤ (2 * 2 ^ s) * YI.length ^ (r - 1) * A.length ^ r * YI.length :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_B))
              _ = 2 ^ (s + 1) * (A.length * YI.length) ^ r := by
                  rw [Nat.pow_succ 2 s, Nat.mul_pow, hYIr]
                  ring
          have h2_le : 2 ^ (s + 1) * (A.length * YI.length) ^ r ≤ 2 ^ r * (A.length * YI.length) ^ r :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hr_gt_s1))
          have hcomb := Nat.le_trans (Nat.mul_le_mul_left ((2 ^ s) ^ r) hmain_nat) (Nat.le_trans hR_le h2_le)
          rw [← hL] at hcomb
          exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))
        have hbound_nat : 8 * 2 ^ s * (iSum B S).natAbs ≤ A.length * YI.length := by
          by_contra hgt
          have hlt : A.length * YI.length < 2 ^ s * 8 * (iSum B S).natAbs := by
            rw [Nat.mul_comm (2 ^ s) 8]; omega
          have := Nat.pow_lt_pow_left hlt (by omega : r ≠ 0)
          omega
        have hcast_abs : (8 : Int) * ((2 ^ s : Nat) : Int) * |iSum B S| ≤
            (A.length : Int) * (YI.length : Int) := by
          have := Int.ofNat_le.mpr hbound_nat
          simpa [Int.natCast_mul] using this
        rw [hS_sum_eq] at hcast_abs
        have hmul_B : (8 : Int) * ((2 ^ s : Nat) : Int) * ((A.length : Int) * (B.length : Int)) ≤
            8 * ((A.length : Int) * (YI.length : Int)) := by
          have h1 := Int.ofNat_le.mpr hlight
          push_cast at h1 ⊢
          nlinarith
        have hdiff_le := le_abs_self (((2 ^ J.length : Nat) : Int) * (rectCount A B z : Int) -
          (A.length : Int) * (B.length : Int))
        have hpos_coef : (0 : Int) ≤ (8 : Int) * ((2 ^ s : Nat) : Int) := by positivity
        have hsc := Int.mul_le_mul_of_nonneg_left hdiff_le hpos_coef
        have hcomb_int : (8 : Int) * ((2 ^ s : Nat) : Int) *
            (((2 ^ J.length : Nat) : Int) * (rectCount A B z : Int)) ≤
            9 * ((A.length : Int) * (YI.length : Int)) := by
          nlinarith
        exact Int.ofNat_le.mp (by push_cast; exact hcomb_int)

/-! ## Section 3: Single-Rectangle Conical-Junta Extraction -/

/-- Recursive density carving loop for a single Alice set `R` at threshold `R.length * 2^C > m^N`:
returns `(R_drop, leaves)` where `R_drop.length * 2^C ≤ m^N` and every `p ∈ leaves` is `M`-dense on
`(List.finRange N) \ p.K` with `p.K.length * Nat.log 2 M ≤ C`. -/
def carveRectLoop (N M C : Nat) (hm : 0 < M) :
    Nat → List (XDom N (M ^ 5)) → List (XDom N (M ^ 5)) × List (CarvedPiece N (M ^ 5))
  | 0, R => (R, [])
  | fuel + 1, R =>
      if R.length * 2 ^ C ≤ (M ^ 5) ^ N then (R, [])
      else
        let J := List.finRange N
        let res := gpwDensityPartition R.length J M R
        let Rfin := res.1
        let pieces := res.2
        if 2 * Rfin.length ≥ R.length then
          ([], ⟨[], fun _ => ⟨0, Nat.pow_pos hm⟩, Rfin⟩ :: pieces)
        else
          let recRes := carveRectLoop N M C hm fuel Rfin
          (recRes.1, pieces ++ recRes.2)

private theorem piece_width_log_bound {N M C : Nat} (hm : 0 < M)
    {R p_elems : List (XDom N (M ^ 5))} {K : List (Fin N)}
    (hKnd : K.Nodup) (hpnd : p_elems.Nodup)
    (hfix : ∃ β : XDom N (M ^ 5), ∀ x ∈ p_elems, ∀ v ∈ K, x v = β v)
    (hR_gt : (M ^ 5) ^ N < R.length * 2 ^ C)
    (hP_ge : R.length ≤ 2 * p_elems.length * M ^ (4 * K.length)) :
    K.length * Nat.log 2 M ≤ C := by
  obtain ⟨β, hβ⟩ := hfix
  have hlen_le : p_elems.length ≤ (M ^ 5) ^ (N - K.length) :=
    card_xFixed_le p_elems K β hpnd hKnd hβ
  have hK_le : K.length ≤ N := by
    have := list_nodup_len_le_of_sub K (List.finRange N) hKnd fun v _ => List.mem_finRange v
    rwa [List.length_finRange] at this
  have hpow5_eq : (M ^ 5) ^ (N - K.length) = M ^ (5 * N - 5 * K.length) := by
    rw [← Nat.pow_mul]
    congr 1; omega
  have hpowN_eq : (M ^ 5) ^ N = M ^ (5 * N) := (Nat.pow_mul M 5 N).symm
  rw [hpow5_eq] at hlen_le
  have hcomb : M ^ (5 * N) < 2 ^ (C + 1) * M ^ (5 * N - K.length) := by
    calc M ^ (5 * N) = (M ^ 5) ^ N := hpowN_eq.symm
      _ < R.length * 2 ^ C := hR_gt
      _ ≤ (2 * p_elems.length * M ^ (4 * K.length)) * 2 ^ C := Nat.mul_le_mul_right _ hP_ge
      _ ≤ (2 * M ^ (5 * N - 5 * K.length) * M ^ (4 * K.length)) * 2 ^ C :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlen_le))
      _ = (2 ^ C * 2) * (M ^ (5 * N - 5 * K.length) * M ^ (4 * K.length)) := by ac_rfl
      _ = 2 ^ (C + 1) * M ^ (5 * N - K.length) := by
          rw [← Nat.pow_succ, ← Nat.pow_add]
          congr 2; omega
  have hsplit : M ^ (5 * N) = M ^ (5 * N - K.length) * M ^ K.length := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hsplit, Nat.mul_comm (2 ^ (C + 1)) (M ^ (5 * N - K.length))] at hcomb
  have hMK : M ^ K.length < 2 ^ (C + 1) := Nat.lt_of_mul_lt_mul_left hcomb
  have hlog_pow : 2 ^ (K.length * Nat.log 2 M) ≤ M ^ K.length := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) K.length
  have h2_lt : 2 ^ (K.length * Nat.log 2 M) < 2 ^ (C + 1) := Nat.lt_of_le_of_lt hlog_pow hMK
  have hlt : K.length * Nat.log 2 M < C + 1 := by
    by_contra hge
    have hle : C + 1 ≤ K.length * Nat.log 2 M := by omega
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
    omega
  omega

/-- Complete specification of `carveRectLoop`: lossless disjoint partition of `R` into
`(Rdrop, leaves)` with bounded remainder `Rdrop.length * 2^C ≤ (M^5)^N` and `M`-dense leaves of
width satisfying `p.K.length * Nat.log 2 M ≤ C`. -/
theorem carveRectLoop_spec {N M C : Nat} (hm : 0 < M) :
    ∀ (fuel : Nat) (R : List (XDom N (M ^ 5))),
      R.length ≤ fuel → R.Nodup →
      let (Rdrop, leaves) := carveRectLoop N M C hm fuel R
      Rdrop.Nodup ∧
      (∀ x ∈ Rdrop, x ∈ R) ∧
      Rdrop.length * 2 ^ C ≤ (M ^ 5) ^ N ∧
      (∀ p ∈ leaves,
        p.K.Nodup ∧
        p.elems.Nodup ∧ p.elems ≠ [] ∧
        (∀ x ∈ p.elems, x ∈ R) ∧
        (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) ∧
        MDense p.elems ((List.finRange N).filter fun v => decide (v ∉ p.K)) M ∧
        p.K.length * Nat.log 2 M ≤ C) ∧
      (leaves.flatMap CarvedPiece.elems).Nodup ∧
      (∀ x ∈ leaves.flatMap CarvedPiece.elems, x ∉ Rdrop) ∧
      Rdrop.length + (leaves.flatMap CarvedPiece.elems).length = R.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro R hfuel hRnd
      have hRnil : R = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hRnil
      simp [carveRectLoop]
  | succ fuel ih =>
      intro R hfuel hRnd
      dsimp only [carveRectLoop]
      by_cases hstop : R.length * 2 ^ C ≤ (M ^ 5) ^ N
      · rw [ite_eq_left_of_eq_true (h := eq_true hstop)]
        exact ⟨hRnd, fun _ h => h, hstop, fun _ h => False.elim (List.not_mem_nil h),
          List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h), rfl⟩
      · rw [ite_eq_right_of_eq_false (h := eq_false hstop)]
        have hspec := gpw_density_restoring_partition R.length (List.finRange N) M
          (List.nodup_finRange N) R hRnd
        dsimp only at hspec ⊢
        obtain ⟨hRf_nd, hRf_sub, hpall, hflat_nd, hdisj_rf, hlen_eq, hterm⟩ := hspec
        let Rfin := (gpwDensityPartition R.length (List.finRange N) M R).1
        let pieces := (gpwDensityPartition R.length (List.finRange N) M R).2
        have hp_spec : ∀ p ∈ pieces,
            p.K.Nodup ∧ p.elems.Nodup ∧ p.elems ≠ [] ∧
            (∀ x ∈ p.elems, x ∈ R) ∧
            (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) ∧
            MDense p.elems ((List.finRange N).filter fun v => decide (v ∉ p.K)) M ∧
            p.K.length * Nat.log 2 M ≤ C := by
          intro p hp
          obtain ⟨_, hKnd, _, hpnd, hpsub, hpfix, hpdense, hpge⟩ := hpall p hp
          have hpne : p.elems ≠ [] := by
            intro he
            rw [he, List.length_nil, Nat.mul_zero, Nat.zero_mul] at hpge
            have hR0 : R.length = 0 := by omega
            rw [hR0, Nat.zero_mul] at hstop
            exact hstop (Nat.zero_le _)
          have hlog : p.K.length * Nat.log 2 M ≤ C :=
            piece_width_log_bound (R := R) hm hKnd hpnd ⟨p.β, hpfix⟩ (by omega) hpge
          exact ⟨hKnd, hpnd, hpne, hpsub, hpfix, hpdense, hlog⟩
        by_cases hge : 2 * (gpwDensityPartition R.length (List.finRange N) M R).1.length ≥ R.length
        · rw [ite_eq_left_of_eq_true (h := eq_true hge)]
          have hRf_dense : MDense Rfin (List.finRange N) M := by
            rcases hterm with ⟨_, hd⟩ | hlt
            · exact hd
            · omega
          have hRf_ne : Rfin ≠ [] := by
            intro he
            have hlen0 : (gpwDensityPartition R.length (List.finRange N) M R).1.length = 0 := by
              change Rfin.length = 0
              rw [he]; rfl
            rw [hlen0, Nat.mul_zero] at hge
            have hR0 : R.length = 0 := by omega
            rw [hR0, Nat.zero_mul] at hstop
            exact hstop (Nat.zero_le _)
          have hRf_md : MDense Rfin ((List.finRange N).filter fun v =>
              decide (v ∉ ([] : List (Fin N)))) M := by
            have hfilt : (List.finRange N).filter (fun v => decide (v ∉ ([] : List (Fin N)))) =
                List.finRange N := by
              simp
            rwa [hfilt]
          refine ⟨List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h), by simp, ?_, ?_,
            fun _ _ h => List.not_mem_nil h, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · refine ⟨List.nodup_nil, hRf_nd, hRf_ne, hRf_sub, (fun _ _ _ h => by cases h),
                hRf_md, (by simp)⟩
            · exact hp_spec p hp'
          · rw [List.flatMap_cons, List.nodup_append]
            exact ⟨hRf_nd, hflat_nd, fun a ha b hb hab => by
              subst hab; exact absurd ha (hdisj_rf a hb)⟩
          · rw [List.length_nil, Nat.zero_add, List.flatMap_cons, List.length_append]
            change Rfin.length + (pieces.flatMap CarvedPiece.elems).length = R.length
            exact hlen_eq
        · rw [ite_eq_right_of_eq_false (h := eq_false hge)]
          have hRfin_lt : Rfin.length ≤ fuel := by
            have h2 : 2 * Rfin.length < R.length := by dsimp only [Rfin]; omega
            by_cases hR0 : R.length = 0
            · rw [hR0, Nat.zero_mul] at hstop; exact False.elim (hstop (Nat.zero_le _))
            · omega
          have hrec := ih Rfin hRfin_lt hRf_nd
          dsimp only at hrec ⊢
          obtain ⟨hRd_nd, hRd_sub, hRd_sm, hrest_all, hrest_flat_nd, hrest_disj, hrest_len⟩ := hrec
          let Rdrop := (carveRectLoop N M C hm fuel Rfin).1
          let rest := (carveRectLoop N M C hm fuel Rfin).2
          refine ⟨hRd_nd, fun x hx => hRf_sub x (hRd_sub x hx), hRd_sm, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact hp_spec p hp1
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hrest_all p hp2
              exact ⟨a1, a2, a3, fun x hx => hRf_sub x (a4 x hx), a5, a6, a7⟩
          · rw [List.flatMap_append, List.nodup_append]
            refine ⟨hflat_nd, hrest_flat_nd, fun a ha b hb hab => ?_⟩
            subst hab
            obtain ⟨p, hp, hap⟩ := List.mem_flatMap.mp hb
            have ha_rf : a ∈ Rfin := (hrest_all p hp).2.2.2.1 a hap
            exact hdisj_rf a ha ha_rf
          · intro x hx hxRd
            rw [List.flatMap_append, List.mem_append] at hx
            rcases hx with hx1 | hx2
            · exact hdisj_rf x hx1 (hRd_sub x hxRd)
            · exact hrest_disj x hx2 hxRd
          · rw [List.flatMap_append, List.length_append]
            change Rdrop.length + ((pieces.flatMap CarvedPiece.elems).length +
              (rest.flatMap CarvedPiece.elems).length) = R.length
            dsimp only [Rdrop, rest, pieces, Rfin] at *
            omega

private theorem allBoolOn_false_outside {N : Nat} :
    ∀ (K : List (Fin N)) {ρ : Fin N → Bool}, ρ ∈ allBoolOn K → ∀ w : Fin N, w ∉ K → ρ w = false
  | [], _, h, _, _ => by rcases List.mem_singleton.mp h with rfl; rfl
  | v :: vs, _, h, w, hw => by
      dsimp only [allBoolOn] at h
      obtain ⟨b, _, hmap⟩ := List.mem_flatMap.mp h
      obtain ⟨ρ', hρ', rfl⟩ := List.mem_map.mp hmap
      have hwv : w ≠ v := fun heq => hw (heq ▸ List.mem_cons_self)
      have hwvs : w ∉ vs := fun hmem => hw (List.mem_cons_of_mem v hmem)
      simp only [hwv, ↓reduceIte]
      exact allBoolOn_false_outside vs hρ' w hwvs

private theorem list_map_nodup_of_inj {α β : Type} (l : List α) (g : α → β)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) : (l.map g).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_,
        ih hxs_nd (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
      have heq := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hyx
      subst heq; exact hx_not hy

private theorem allBoolOn_nodup {N : Nat} :
    ∀ (K : List (Fin N)), K.Nodup → (allBoolOn K).Nodup
  | [], _ => List.nodup_singleton _
  | v :: vs, hnd => by
      obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
      have ih := allBoolOn_nodup vs hvs_nd
      dsimp only [allBoolOn]
      have hinj : ∀ b : Bool, ∀ ρ₁ ∈ allBoolOn vs, ∀ ρ₂ ∈ allBoolOn vs,
          (fun w => if w = v then b else ρ₁ w) = (fun w => if w = v then b else ρ₂ w) →
          ρ₁ = ρ₂ := by
        intro b ρ₁ h1 ρ₂ h2 hEq
        funext w
        by_cases hwv : w = v
        · subst hwv
          rw [allBoolOn_false_outside vs h1 w hv_not, allBoolOn_false_outside vs h2 w hv_not]
        · have := congrFun hEq w
          simpa [hwv] using this
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.nodup_append]
      refine ⟨list_map_nodup_of_inj (allBoolOn vs) _ ih (hinj false),
        list_map_nodup_of_inj (allBoolOn vs) _ ih (hinj true), fun f hf g hg hfg => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
      have h0 := congrFun hfg v
      simp at h0

private theorem allBoolOn_filter_unique_core {N : Nat} (z : Assignment N) :
    ∀ (K : List (Fin N)), K.Nodup →
      ((allBoolOn K).filter fun ρ => K.all fun v => z v == ρ v).length = 1
  | [], _ => by simp [allBoolOn]
  | v :: vs, hnd => by
      obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [allBoolOn]
      have hall_eq : ∀ (ρ : Fin N → Bool) (b : Bool) (l : List (Fin N)), v ∉ l →
          (l.all fun u => z u == if u = v then b else ρ u) = (l.all fun u => z u == ρ u) := by
        intro ρ b l hl
        induction l with
        | nil => rfl
        | cons w ws ihw =>
            have hwv : w ≠ v := fun h => hl (h ▸ List.mem_cons_self)
            have hws : v ∉ ws := fun h => hl (List.mem_cons_of_mem w h)
            simp only [List.all_cons, hwv, ↓reduceIte, ihw hws]
      have hflat : ∀ (bs : List Bool), bs.Nodup →
          ((bs.flatMap fun b => (allBoolOn vs).map fun ρ => fun w => if w = v then b else ρ w).filter
            fun ρx => (v :: vs).all fun u => z u == ρx u).length =
            if z v ∈ bs then 1 else 0 := by
        intro bs hbs
        induction bs with
        | nil => simp
        | cons b rest ih =>
            obtain ⟨hb_not, hrest_nd⟩ := List.nodup_cons.mp hbs
            rw [List.flatMap_cons, List.filter_append, List.length_append, ih hrest_nd]
            have hmap_f : ∀ (l : List (Fin N → Bool)) (g : (Fin N → Bool) → (Fin N → Bool))
                (p : (Fin N → Bool) → Bool),
                ((l.map g).filter p).length = (l.filter fun ρ => p (g ρ)).length := by
              intro l g p; induction l with | nil => rfl | cons q qs ihq =>
                simp only [List.map_cons, List.filter_cons]; cases p (g q) <;> simp [ihq]
            rw [hmap_f]
            by_cases hbz : b = z v
            · subst hbz
              simp only [List.mem_cons_self, hb_not, ↓reduceIte, Nat.add_zero]
              have hcongr : (allBoolOn vs).filter
                    (fun ρ => (v :: vs).all fun u => z u == if u = v then z v else ρ u) =
                  (allBoolOn vs).filter (fun ρ => vs.all fun u => z u == ρ u) := by
                congr 1; funext ρ
                simp only [List.all_cons, ↓reduceIte, beq_self_eq_true, Bool.true_and,
                  hall_eq ρ (z v) vs hv_not]
              rw [hcongr, allBoolOn_filter_unique_core z vs hvs_nd]
            · have hfalse : ((allBoolOn vs).filter fun ρ =>
                  (v :: vs).all fun u => z u == if u = v then b else ρ u).length = 0 := by
                have hz : ∀ l : List (Fin N → Bool),
                    ((l.filter fun ρ => (v :: vs).all fun u => z u == if u = v then b else ρ u)).length = 0 := by
                  intro l
                  induction l with
                  | nil => rfl
                  | cons q qs ihq =>
                      have hne : (z v == b) = false := beq_false_of_ne (Ne.symm hbz)
                      simp [List.filter_cons, List.all_cons, hne, ihq]
                exact hz _
              have hmem_iff : (z v ∈ b :: rest) ↔ (z v ∈ rest) := by
                simp [List.mem_cons, Ne.symm hbz]
              rw [hfalse, Nat.zero_add]
              by_cases hzr : z v ∈ rest
              · simp [hmem_iff.mpr hzr, hzr]
              · have hznr : z v ∉ b :: rest := fun h => hzr (hmem_iff.mp h)
                simp [hzr, hznr]
      have hfin := hflat [false, true] (by decide)
      have hzmem : z v ∈ [false, true] := by cases z v <;> decide
      simpa [hzmem] using hfin

private theorem exists_unique_mem_allBoolOn {N : Nat} (K : List (Fin N)) (hnd : K.Nodup)
    (z : Assignment N) :
    ∃ ρ₀ ∈ allBoolOn K,
      (K.all fun v => z v == ρ₀ v) = true ∧
      ∀ ρ ∈ allBoolOn K, ρ ≠ ρ₀ → (K.all fun v => z v == ρ v) = false := by
  have huniq := allBoolOn_filter_unique_core z K hnd
  have hne : (allBoolOn K).filter (fun ρ => K.all fun v => z v == ρ v) ≠ [] :=
    List.ne_nil_of_length_pos (by omega)
  obtain ⟨ρ₀, hρ₀⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hρ₀mem, hρ₀ag⟩ := List.mem_filter.mp hρ₀
  refine ⟨ρ₀, hρ₀mem, hρ₀ag, fun ρ hρmem hne_ρ => ?_⟩
  by_contra hnt
  have hρag : (K.all fun v => z v == ρ v) = true := Bool.eq_true_of_not_eq_false hnt
  obtain ⟨i₀, hi₀, hgeti₀⟩ := List.mem_iff_getElem.mp hρ₀mem
  obtain ⟨i, hi, hgeti⟩ := List.mem_iff_getElem.mp hρmem
  have hine : i ≠ i₀ := by
    intro h
    subst h
    exact hne_ρ (hgeti.symm.trans hgeti₀)
  have hcount2 : ∀ (l : List (Fin N → Bool)) (p : (Fin N → Bool) → Bool)
      (a b : Fin l.length), a ≠ b → p (l[a.val]'a.isLt) = true →
      p (l[b.val]'b.isLt) = true → 2 ≤ (l.filter p).length := by
    intro l p a b hab ha hb
    clear huniq hne hρ₀ hρ₀mem hρ₀ag hρmem hne_ρ hnt hρag i₀ hi₀ hgeti₀ i hi hgeti hine
    induction l with
    | nil => exact Fin.elim0 a
    | cons x xs ih =>
        cases a using Fin.cases with
        | zero =>
            cases b using Fin.cases with
            | zero => exact absurd rfl hab
            | succ b' =>
                change p x = true at ha
                change p (xs[b'.val]'b'.isLt) = true at hb
                simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons]
                have hm : xs[b'.val]'b'.isLt ∈ xs.filter p :=
                  List.mem_filter.mpr ⟨List.getElem_mem b'.isLt, hb⟩
                have hpos := List.length_pos_of_mem hm
                omega
        | succ a' =>
            cases b using Fin.cases with
            | zero =>
                change p (xs[a'.val]'a'.isLt) = true at ha
                change p x = true at hb
                simp only [List.filter_cons, hb, ↓reduceIte, List.length_cons]
                have hm : xs[a'.val]'a'.isLt ∈ xs.filter p :=
                  List.mem_filter.mpr ⟨List.getElem_mem a'.isLt, ha⟩
                have hpos := List.length_pos_of_mem hm
                omega
            | succ b' =>
                change p (xs[a'.val]'a'.isLt) = true at ha
                change p (xs[b'.val]'b'.isLt) = true at hb
                have ih' := ih a' b' (fun h => hab (by subst h; rfl)) ha hb
                simp only [List.filter_cons]
                cases p x <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
  have h2 := hcount2 (allBoolOn K) (fun ρ => K.all fun v => z v == ρ v)
    ⟨i, hi⟩ ⟨i₀, hi₀⟩ (fun h => hine (congrArg Fin.val h))
    (by simp [hgeti, hρag]) (by simp [hgeti₀, hρ₀ag])
  omega

private theorem filter_not_mem_finRange_length {N : Nat} (K : List (Fin N)) (hnd : K.Nodup) :
    ((List.finRange N).filter fun v => decide (v ∉ K)).length = N - K.length := by
  have hcomp : ((List.finRange N).filter fun v => decide (v ∈ K)).length = K.length := by
    have hperm : ((List.finRange N).filter fun v => decide (v ∈ K)).Perm K := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange N).filter _) hnd).mpr fun v => ?_
      simp [List.mem_filter, List.mem_finRange]
    exact hperm.length_eq
  have hsplit : ∀ l : List (Fin N),
      (l.filter fun v => decide (v ∈ K)).length + (l.filter fun v => decide (v ∉ K)).length =
        l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases hx : x ∈ K
        · have h1 : decide (x ∈ K) = true := decide_eq_true hx
          have h2 : decide (x ∉ K) = false := decide_eq_false (fun h => h hx)
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · have h1 : decide (x ∈ K) = false := decide_eq_false hx
          have h2 : decide (x ∉ K) = true := decide_eq_true hx
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
  have htot := hsplit (List.finRange N)
  rw [List.length_finRange, hcomp] at htot
  omega

private def leafConicalTerms {N M : Nat} (C : Nat) (F : Type) [Field F]
    (B : List (YDom N (M ^ 5))) (p : CarvedPiece N (M ^ 5)) (hKnd : p.K.Nodup) :
    List (ConicalTerm N F) :=
  (allBoolOn p.K).map fun ρ =>
    let Bρ := B.filter fun y => p.K.all fun v => y v (p.β v) == ρ v
    let w : F :=
      if (yFiber p.K p.β ρ).length ≤ Bρ.length * 2 ^ (C + 6) then
        ((p.elems.length * Bρ.length : Nat) : F) /
          (((M ^ 5) ^ N * (yFiber p.K p.β ρ).length : Nat) : F)
      else 0
    ⟨w, ⟨p.K, hKnd, ρ⟩⟩

private theorem leafConicalTerms_nonneg {N M : Nat} (C : Nat) {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (B : List (YDom N (M ^ 5))) (p : CarvedPiece N (M ^ 5))
    (hKnd : p.K.Nodup) :
    ∀ t ∈ leafConicalTerms C F B p hKnd, 0 ≤ t.weight := by
  intro t ht
  obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp ht
  dsimp only
  split <;> [exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _); exact le_rfl]

private theorem leafConicalTerms_width {N M : Nat} (C : Nat) {F : Type} [Field F]
    (B : List (YDom N (M ^ 5))) (p : CarvedPiece N (M ^ 5)) (hKnd : p.K.Nodup) :
    ∀ t ∈ leafConicalTerms C F B p hKnd, t.cube.width = p.K.length := by
  intro t ht
  obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp ht
  rfl

private theorem leafConicalTerms_eval_bounds {N M C : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F]
    (B : List (YDom N (M ^ 5))) (p : CarvedPiece N (M ^ 5))
    (hN : 1 ≤ N) (hM : 256 * N ≤ M) (hC : C ≤ N * Nat.log 2 M)
    (hKnd : p.K.Nodup) (hpnd : p.elems.Nodup) (hpne : p.elems ≠ [])
    (hpfix : ∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v)
    (hpdense : MDense p.elems ((List.finRange N).filter fun v => decide (v ∉ p.K)) M)
    (hBnd : B.Nodup) (z : Assignment N) :
    let evalLeaf := listSum (leafConicalTerms C F B p hKnd) fun t => t.weight * t.cube.ind F z
    let avgLeaf : F := (rectCount p.elems B z : F) / (xyFiberSize N (M ^ 5) : F)
    evalLeaf ≤ (8 / 7 : F) * avgLeaf ∧
    (8 / 9 : F) * avgLeaf -
      (9 / 8 : F) * ((p.elems.length : F) / ((M ^ 5) ^ N : F)) * ((2 : F) ^ (C + 6))⁻¹ ≤
        evalLeaf := by
  intro evalLeaf avgLeaf
  obtain ⟨ρ₀, hρ₀mem, hρ₀ag, hρ₀uniq⟩ := exists_unique_mem_allBoolOn p.K hKnd z
  let Bρ₀ := B.filter fun y => p.K.all fun v => y v (p.β v) == ρ₀ v
  have hrc_eq : rectCount p.elems B z = rectCount p.elems Bρ₀ z := by
    dsimp only [rectCount, Bρ₀]
    refine natSum_congr fun x hx => ?_
    congr 1
    rw [List.filter_filter]
    clear hρ₀uniq hpdense hpne hpnd hC hM hN hBnd
    induction B with
    | nil => rfl
    | cons y ys ih =>
        simp only [List.filter_cons]
        have hagree : indAgree x y z = true →
            (p.K.all fun v => y v (p.β v) == ρ₀ v) = true := by
          intro hag
          rw [List.all_eq_true]
          intro v hv
          have h1 : y v (x v) = z v :=
            eq_of_beq (List.all_eq_true.mp hag v (List.mem_finRange v))
          have h2 := hpfix x hx v hv
          have h3 := eq_of_beq (List.all_eq_true.mp hρ₀ag v hv)
          rw [← h2, h1, h3]
          exact beq_self_eq_true _
        by_cases h1 : indAgree x y z = true
        · simp [h1, hagree h1, ih]
        · have h1f : indAgree x y z = false := Bool.eq_false_iff.mpr h1
          simp [h1f, ih]
  have heval_single : evalLeaf =
      if (yFiber p.K p.β ρ₀).length ≤ Bρ₀.length * 2 ^ (C + 6) then
        ((p.elems.length * Bρ₀.length : Nat) : F) /
          (((M ^ 5) ^ N * (yFiber p.K p.β ρ₀).length : Nat) : F)
      else 0 := by
    dsimp only [evalLeaf, leafConicalTerms]
    rw [listSum_map]
    have hz : ∀ ρ ∈ allBoolOn p.K, ρ ≠ ρ₀ →
        (if (yFiber p.K p.β ρ).length ≤
            (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ v).length * 2 ^ (C + 6) then
          ((p.elems.length * (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ v).length : Nat) : F) /
            (((M ^ 5) ^ N * (yFiber p.K p.β ρ).length : Nat) : F)
        else 0) * (⟨p.K, hKnd, ρ⟩ : Cube N).ind F z = 0 := by
      intro ρ hρmem hne
      have hf : (⟨p.K, hKnd, ρ⟩ : Cube N).mem z = false := hρ₀uniq ρ hρmem hne
      simp [Cube.ind, hf]
    rw [listSum_single_nodup (allBoolOn_nodup p.K hKnd) hρ₀mem hz]
    have ht : (⟨p.K, hKnd, ρ₀⟩ : Cube N).mem z = true := hρ₀ag
    simp [Cube.ind, ht, Bρ₀]
  let J := (List.finRange N).filter fun v => decide (v ∉ p.K)
  have hJnd : J.Nodup := (List.nodup_finRange N).filter _
  have hJdisj : ∀ v ∈ J, v ∉ p.K := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
  have hJcov : ∀ v : Fin N, v ∉ p.K → v ∈ J := fun v hv =>
    List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
  have hm5 : 1 ≤ M ^ 5 := Nat.pow_pos (by omega)
  have hlogM_ge8 : 8 ≤ Nat.log 2 M := by
    by_contra hlt
    have hle : Nat.log 2 M + 1 ≤ 8 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    have h28 : 2 ^ 8 = 256 := by decide
    omega
  have hs_le : C + 6 ≤ 2 * (N * Nat.log 2 M) + 1 := by
    have h6 : 6 ≤ N * Nat.log 2 M := Nat.le_trans (by omega : 6 ≤ Nat.log 2 M)
      (Nat.le_mul_of_pos_left (Nat.log 2 M) hN)
    omega
  have hBρ₀nd : Bρ₀.Nodup := hBnd.filter _
  have hBρ₀sub : ∀ y ∈ Bρ₀, y ∈ yFiber p.K p.β ρ₀ := fun y hy =>
    List.mem_filter.mpr ⟨mem_allYDom y, (List.mem_filter.mp hy).2⟩
  have hproj := two_sided_moment_fiber_bound p.K J p.β ρ₀ p.elems Bρ₀ z
    hN hM (Nat.le_refl _) hs_le hKnd hJnd hJdisj hJcov hpnd hpfix hpdense hBρ₀nd hBρ₀sub
    (fun v hv => eq_of_beq (List.all_eq_true.mp hρ₀ag v hv))
  have hJlen : J.length = N - p.K.length := filter_not_mem_finRange_length p.K hKnd
  have hYI_eq : (yFiber p.K p.β ρ₀).length = 2 ^ J.length * 2 ^ (N * (M ^ 5 - 1)) := by
    rw [hJlen]
    exact yFiber_length_eq_sub_pow hm5 p.K hKnd p.β ρ₀
  have hDen_eq : (M ^ 5) ^ N * (yFiber p.K p.β ρ₀).length = 2 ^ J.length * xyFiberSize N (M ^ 5) := by
    rw [hYI_eq, xyFiberSize]
    ac_rfl
  have hDen_pos : (0 : F) < (((M ^ 5) ^ N * (yFiber p.K p.β ρ₀).length : Nat) : F) := by
    have hypos := yFiber_length_pos p.K hKnd p.β ρ₀
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos hm5) hypos)
  have hxy_pos : (0 : F) < (xyFiberSize N (M ^ 5) : F) := Nat.cast_pos.mpr (xyFiberSize_pos N (M ^ 5) hm5)
  have hm5N_pos : (0 : F) < ((M ^ 5) ^ N : F) := by
    have hMposF : (0 : F) < (M : F) := Nat.cast_pos.mpr (by omega)
    positivity
  have h2C6_pos : (0 : F) < ((2 : F) ^ (C + 6)) := pow_pos (by norm_num) _
  rw [heval_single]
  by_cases hthick : (yFiber p.K p.β ρ₀).length ≤ Bρ₀.length * 2 ^ (C + 6)
  · simp only [hthick, ↓reduceIte]
    obtain ⟨h7, h9⟩ := hproj.1 hpne hthick
    have h7F : (7 : F) * ((p.elems.length * Bρ₀.length : Nat) : F) <
        8 * ((2 ^ J.length * rectCount p.elems Bρ₀ z : Nat) : F) := by
      exact_mod_cast h7
    have h9F : (8 : F) * ((2 ^ J.length * rectCount p.elems Bρ₀ z : Nat) : F) <
        9 * ((p.elems.length * Bρ₀.length : Nat) : F) := by
      exact_mod_cast h9
    have havg_rew : avgLeaf = ((2 ^ J.length * rectCount p.elems Bρ₀ z : Nat) : F) /
        (((M ^ 5) ^ N * (yFiber p.K p.β ρ₀).length : Nat) : F) := by
      dsimp only [avgLeaf]
      rw [hrc_eq, hDen_eq]
      push_cast
      have h2Jne : (2 : F) ^ J.length ≠ 0 := pow_ne_zero _ (by norm_num)
      have hxyne : (xyFiberSize N (M ^ 5) : F) ≠ 0 := ne_of_gt hxy_pos
      field_simp [h2Jne, hxyne]
    rw [havg_rew]
    have hdiv7 : (7 : F) * (((p.elems.length * Bρ₀.length : Nat) : F) /
          (((M ^ 5) ^ N * (yFiber p.K p.β ρ₀).length : Nat) : F)) <
        8 * (((2 ^ J.length * rectCount p.elems Bρ₀ z : Nat) : F) /
          (((M ^ 5) ^ N * (yFiber p.K p.β ρ₀).length : Nat) : F)) := by
      rw [mul_div_assoc', mul_div_assoc']
      exact div_lt_div_of_pos_right h7F hDen_pos
    have hdiv9 : (8 : F) * (((2 ^ J.length * rectCount p.elems Bρ₀ z : Nat) : F) /
          (((M ^ 5) ^ N * (yFiber p.K p.β ρ₀).length : Nat) : F)) <
        9 * (((p.elems.length * Bρ₀.length : Nat) : F) /
          (((M ^ 5) ^ N * (yFiber p.K p.β ρ₀).length : Nat) : F)) := by
      rw [mul_div_assoc', mul_div_assoc']
      exact div_lt_div_of_pos_right h9F hDen_pos
    have hloss_nn : (0 : F) ≤ (9 / 8 : F) * ((p.elems.length : F) / ((M ^ 5) ^ N : F)) *
        ((2 : F) ^ (C + 6))⁻¹ := by positivity
    constructor <;> linarith
  · simp only [hthick, ↓reduceIte]
    have hlight : Bρ₀.length * 2 ^ (C + 6) ≤ (yFiber p.K p.β ρ₀).length := by omega
    have hbd := hproj.2 hlight
    have hbdF : (8 : F) * ((2 : F) ^ (C + 6)) * ((2 : F) ^ J.length * (rectCount p.elems Bρ₀ z : F)) ≤
        9 * ((p.elems.length : F) * ((yFiber p.K p.β ρ₀).length : F)) := by
      exact_mod_cast hbd
    have havg_nn : (0 : F) ≤ avgLeaf := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have havg_le : avgLeaf ≤
        (9 / 8 : F) * ((p.elems.length : F) / ((M ^ 5) ^ N : F)) * ((2 : F) ^ (C + 6))⁻¹ := by
      dsimp only [avgLeaf]
      rw [hrc_eq]
      have hYI_F : ((yFiber p.K p.β ρ₀).length : F) =
          (2 : F) ^ J.length * (2 : F) ^ (N * (M ^ 5 - 1)) := by
        exact_mod_cast hYI_eq
      have hxy_F : (xyFiberSize N (M ^ 5) : F) =
          ((M ^ 5) ^ N : F) * (2 : F) ^ (N * (M ^ 5 - 1)) := by
        dsimp only [xyFiberSize]; push_cast; rfl
      rw [hYI_F] at hbdF
      rw [hxy_F]
      have h2J_pos : (0 : F) < (2 : F) ^ J.length := pow_pos (by norm_num) _
      have h2Nm_pos : (0 : F) < (2 : F) ^ (N * (M ^ 5 - 1)) := pow_pos (by norm_num) _
      have hbdF2 : 8 * (2 : F) ^ (C + 6) * (rectCount p.elems Bρ₀ z : F) ≤
          9 * ((p.elems.length : F) * (2 : F) ^ (N * (M ^ 5 - 1))) := by
        nlinarith [h2J_pos]
      have h2Jne : (2 : F) ^ J.length ≠ 0 := ne_of_gt h2J_pos
      have hm5Nne : ((M ^ 5) ^ N : F) ≠ 0 := ne_of_gt hm5N_pos
      have h2Nmne : (2 : F) ^ (N * (M ^ 5 - 1)) ≠ 0 := ne_of_gt h2Nm_pos
      have h2C6ne : (2 : F) ^ (C + 6) ≠ 0 := ne_of_gt h2C6_pos
      rw [← sub_nonneg]
      have hdiff_id : (9 / 8 : F) * ((p.elems.length : F) / ((M ^ 5) ^ N : F)) *
            ((2 : F) ^ (C + 6))⁻¹ -
          (rectCount p.elems Bρ₀ z : F) / (((M ^ 5) ^ N : F) * (2 : F) ^ (N * (M ^ 5 - 1))) =
          (9 * ((p.elems.length : F) * (2 : F) ^ (N * (M ^ 5 - 1))) -
            8 * (2 : F) ^ (C + 6) * (rectCount p.elems Bρ₀ z : F)) /
          (8 * ((M ^ 5) ^ N : F) * (2 : F) ^ (N * (M ^ 5 - 1)) * (2 : F) ^ (C + 6)) := by
        field_simp [hm5Nne, h2Nmne, h2C6ne]
      rw [hdiff_id]
      exact div_nonneg (sub_nonneg.mpr hbdF2) (by positivity)
    constructor <;> linarith

private theorem list_nodup_perm_of_sub_len_eq {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length = l₂.length →
      l₁.Perm l₂
  | [], l₂, _, _, _, hlen => by
      have hnil : l₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst hnil; exact List.Perm.refl []
  | a :: as, l₂, h1, h2, hsub, hlen => by
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp h1
      have ha2 : a ∈ l₂ := hsub a List.mem_cons_self
      have hperm2 := List.perm_cons_erase ha2
      have hlen' : as.length = (l₂.erase a).length := by
        have := hperm2.length_eq
        simp only [List.length_cons] at hlen this
        omega
      have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun h : x = a => ha_not (h ▸ hx))).mpr
          (hsub x (List.mem_cons_of_mem a hx))
      have ih := list_nodup_perm_of_sub_len_eq as (l₂.erase a) has_nd (h2.erase a) hsub' hlen'
      exact (ih.cons a).trans hperm2.symm

/-- **GLMWZ Single-Rectangle to Conical-Junta Decomposition (`glmwz_rectangle_to_conical_junta`):**
Under `1 ≤ N`, `256 * N ≤ M`, and budget `C ≤ N * Nat.log 2 M`, every duplicate-free rectangle
`A × B` admits an explicit `ConicalJunta N F` `J` satisfying:
1. `J.width * Nat.log 2 M ≤ C`,
2. `∀ z, J.eval z ≤ (8 / 7 : F) * ((rectCount A B z : F) / (xyFiberSize N (M ^ 5) : F))` (zero on zeros),
3. `∀ z, (8 / 9 : F) * ((rectCount A B z : F) / (xyFiberSize N (M ^ 5) : F)) - ((2 : F) ^ C)⁻¹ ≤ J.eval z`. -/
theorem glmwz_rectangle_to_conical_junta {N M C : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F]
    (hN : 1 ≤ N) (hM : 256 * N ≤ M) (hC : C ≤ N * Nat.log 2 M)
    (A : List (XDom N (M ^ 5))) (B : List (YDom N (M ^ 5)))
    (hAnd : A.Nodup) (hBnd : B.Nodup) :
    ∃ J : ConicalJunta N F,
      J.width * Nat.log 2 M ≤ C ∧
      (∀ z : Assignment N, J.eval z ≤ (8 / 7 : F) * ((rectCount A B z : F) / (xyFiberSize N (M ^ 5) : F))) ∧
      (∀ z : Assignment N,
        (8 / 9 : F) * ((rectCount A B z : F) / (xyFiberSize N (M ^ 5) : F)) - ((2 : F) ^ C)⁻¹ ≤ J.eval z) := by
  classical
  have hMpos : 0 < M := by omega
  have hspec := carveRectLoop_spec (N := N) (M := M) (C := C) hMpos A.length A (Nat.le_refl _) hAnd
  generalize hres : carveRectLoop N M C hMpos A.length A = res at hspec
  obtain ⟨Rdrop, leaves⟩ := res
  obtain ⟨hRd_nd, hRd_sub, hRd_sm, hleaves, hflat_nd, hdisj, hlen⟩ := hspec
  let buildTerms : (ls : List (CarvedPiece N (M ^ 5))) →
      (∀ p ∈ ls, p.K.Nodup) → List (ConicalTerm N F) := fun ls hls =>
    ls.attach.flatMap fun p => leafConicalTerms C F B p.val (hls p.val p.property)
  have hKnd_all : ∀ p ∈ leaves, p.K.Nodup := fun p hp => (hleaves p hp).1
  let terms := buildTerms leaves hKnd_all
  let J : ConicalJunta N F :=
    { terms := terms
      nonneg := fun t ht => by
        dsimp only [terms, buildTerms] at ht
        obtain ⟨p, _, hp_t⟩ := List.mem_flatMap.mp ht
        exact leafConicalTerms_nonneg C B p.val (hKnd_all p.val p.property) t hp_t }
  refine ⟨J, ?_, fun z => ?_, fun z => ?_⟩
  · have hlogM_pos : 0 < Nat.log 2 M := by
      by_contra h0
      have heq0 : Nat.log 2 M = 0 := by omega
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
      simp only [heq0] at hlt
      omega
    have hJw_div : J.width ≤ C / Nat.log 2 M := by
      apply ConicalJunta.width_le_of_all
      intro t ht
      dsimp only [J, terms, buildTerms] at ht
      obtain ⟨p, _, hp_t⟩ := List.mem_flatMap.mp ht
      have hw := leafConicalTerms_width C B p.val (hKnd_all p.val p.property) t hp_t
      rw [hw]
      exact (Nat.le_div_iff_mul_le hlogM_pos).mpr (hleaves p.val p.property).2.2.2.2.2.2
    exact Nat.le_trans (Nat.mul_le_mul_right _ hJw_div) (Nat.div_mul_le_self C (Nat.log 2 M))
  all_goals
    have hev_split : ∀ (ls : List (CarvedPiece N (M ^ 5))) (hls : ∀ p ∈ ls, p.K.Nodup)
        (hSub : ∀ p ∈ ls, p ∈ leaves),
        listSum (buildTerms ls hls) (fun t => t.weight * t.cube.ind F z) ≤
          (8 / 7 : F) * ((rectCount (ls.flatMap CarvedPiece.elems) B z : F) / (xyFiberSize N (M ^ 5) : F)) ∧
        (8 / 9 : F) * ((rectCount (ls.flatMap CarvedPiece.elems) B z : F) / (xyFiberSize N (M ^ 5) : F)) -
          (9 / 8 : F) * (((ls.flatMap CarvedPiece.elems).length : F) / ((M ^ 5) ^ N : F)) *
            ((2 : F) ^ (C + 6))⁻¹ ≤
          listSum (buildTerms ls hls) (fun t => t.weight * t.cube.ind F z) := by
      intro ls
      induction ls with
      | nil =>
          intro _ _
          simp [buildTerms, rectCount, natSum]
      | cons p ps ih =>
          intro hls hSub
          have hp_in : p ∈ leaves := hSub p List.mem_cons_self
          obtain ⟨hKnd, hpnd, hpne, _, hpfix, hpdense, _⟩ := hleaves p hp_in
          have hleaf := leafConicalTerms_eval_bounds (F := F) B p hN hM hC hKnd hpnd hpne
            hpfix hpdense hBnd z
          dsimp only at hleaf
          have ih' := ih (fun q hq => hls q (List.mem_cons_of_mem p hq))
            (fun q hq => hSub q (List.mem_cons_of_mem p hq))
          have hbuild_cons : listSum (buildTerms (p :: ps) hls) (fun t => t.weight * t.cube.ind F z) =
              listSum (leafConicalTerms C F B p (hls p List.mem_cons_self))
                (fun t => t.weight * t.cube.ind F z) +
              listSum (buildTerms ps fun q hq => hls q (List.mem_cons_of_mem p hq))
                (fun t => t.weight * t.cube.ind F z) := by
            dsimp only [buildTerms]
            rw [List.attach_cons, List.flatMap_cons, List.flatMap_map, listSum_append]
          have hrc_cons : ((rectCount ((p :: ps).flatMap CarvedPiece.elems) B z : F) /
                (xyFiberSize N (M ^ 5) : F)) =
              ((rectCount p.elems B z : F) / (xyFiberSize N (M ^ 5) : F)) +
              ((rectCount (ps.flatMap CarvedPiece.elems) B z : F) / (xyFiberSize N (M ^ 5) : F)) := by
            rw [List.flatMap_cons, rectCount_append_left, Nat.cast_add, add_div]
          have hlen_cons : ((((p :: ps).flatMap CarvedPiece.elems).length : F) / ((M ^ 5) ^ N : F)) =
              ((p.elems.length : F) / ((M ^ 5) ^ N : F)) +
              (((ps.flatMap CarvedPiece.elems).length : F) / ((M ^ 5) ^ N : F)) := by
            rw [List.flatMap_cons, List.length_append, Nat.cast_add, add_div]
          have heval_eq_k : listSum (leafConicalTerms C F B p (hls p List.mem_cons_self))
              (fun t => t.weight * t.cube.ind F z) =
              listSum (leafConicalTerms C F B p hKnd) (fun t => t.weight * t.cube.ind F z) := rfl
          rw [hbuild_cons, heval_eq_k, hrc_cons, hlen_cons]
          constructor <;> linarith
    have hperm : (Rdrop ++ leaves.flatMap CarvedPiece.elems).Perm A := by
      refine list_nodup_perm_of_sub_len_eq _ _ ?_ hAnd ?_ ?_
      · rw [List.nodup_append]
        exact ⟨hRd_nd, hflat_nd, fun a ha b hb hab => by subst hab; exact hdisj a hb ha⟩
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hRd_sub x h1
        · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp h2
          exact (hleaves p hp).2.2.2.1 x hxp
      · rw [List.length_append]; exact hlen
    have hrc_split : (rectCount A B z : F) / (xyFiberSize N (M ^ 5) : F) =
        (rectCount Rdrop B z : F) / (xyFiberSize N (M ^ 5) : F) +
        (rectCount (leaves.flatMap CarvedPiece.elems) B z : F) / (xyFiberSize N (M ^ 5) : F) := by
      rw [← rectCount_perm_left hperm B z, rectCount_append_left, Nat.cast_add, add_div]
    have hleaves_bd := hev_split leaves hKnd_all fun _ h => h
    have hJ_eq : J.eval z = listSum (buildTerms leaves hKnd_all) (fun t => t.weight * t.cube.ind F z) := rfl
    rw [hJ_eq, hrc_split]
  · have hdrop_nn : (0 : F) ≤ (rectCount Rdrop B z : F) / (xyFiberSize N (M ^ 5) : F) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith [hleaves_bd.1]
  · have hm5 : 1 ≤ M ^ 5 := Nat.pow_pos hMpos
    have hdrop_le : (rectCount Rdrop B z : F) / (xyFiberSize N (M ^ 5) : F) ≤ ((2 : F) ^ C)⁻¹ := by
      have h1 := rectCount_le_card_x hm5 Rdrop B hBnd z
      have h1F : (rectCount Rdrop B z : F) ≤ (Rdrop.length : F) * (2 : F) ^ (N * (M ^ 5 - 1)) := by
        exact_mod_cast h1
      have h2F : (Rdrop.length : F) * (2 : F) ^ C ≤ ((M ^ 5) ^ N : F) := by
        exact_mod_cast hRd_sm
      have hxyF : (xyFiberSize N (M ^ 5) : F) = ((M ^ 5) ^ N : F) * (2 : F) ^ (N * (M ^ 5 - 1)) := by
        dsimp only [xyFiberSize]; push_cast; rfl
      rw [hxyF]
      have hMposF : (0 : F) < (M : F) := Nat.cast_pos.mpr hMpos
      have hm5N_pos : (0 : F) < ((M ^ 5) ^ N : F) := by positivity
      have h2Nm_pos : (0 : F) < (2 : F) ^ (N * (M ^ 5 - 1)) := pow_pos (by norm_num) _
      have h2C_pos : (0 : F) < (2 : F) ^ C := pow_pos (by norm_num) _
      rw [div_le_iff₀ (mul_pos hm5N_pos h2Nm_pos)]
      calc (rectCount Rdrop B z : F)
          ≤ (Rdrop.length : F) * (2 : F) ^ (N * (M ^ 5 - 1)) := h1F
        _ = ((Rdrop.length : F) * (2 : F) ^ C) * ((2 : F) ^ C)⁻¹ * (2 : F) ^ (N * (M ^ 5 - 1)) := by
            have h2Cne : (2 : F) ^ C ≠ 0 := ne_of_gt h2C_pos
            field_simp [h2Cne]
        _ ≤ ((M ^ 5) ^ N : F) * ((2 : F) ^ C)⁻¹ * (2 : F) ^ (N * (M ^ 5 - 1)) := by
            have : (0 : F) ≤ ((2 : F) ^ C)⁻¹ * (2 : F) ^ (N * (M ^ 5 - 1)) := by positivity
            calc ((Rdrop.length : F) * (2 : F) ^ C) * ((2 : F) ^ C)⁻¹ * (2 : F) ^ (N * (M ^ 5 - 1))
                = ((Rdrop.length : F) * (2 : F) ^ C) * (((2 : F) ^ C)⁻¹ * (2 : F) ^ (N * (M ^ 5 - 1))) := by
                  ring
              _ ≤ ((M ^ 5) ^ N : F) * (((2 : F) ^ C)⁻¹ * (2 : F) ^ (N * (M ^ 5 - 1))) :=
                  mul_le_mul_of_nonneg_right h2F this
              _ = ((M ^ 5) ^ N : F) * ((2 : F) ^ C)⁻¹ * (2 : F) ^ (N * (M ^ 5 - 1)) := by ring
        _ = ((2 : F) ^ C)⁻¹ * (((M ^ 5) ^ N : F) * (2 : F) ^ (N * (M ^ 5 - 1))) := by ring
    have hflat_len_le : (leaves.flatMap CarvedPiece.elems).length ≤ (M ^ 5) ^ N := by
      have hleA : (leaves.flatMap CarvedPiece.elems).length ≤ A.length := by omega
      exact Nat.le_trans hleA (xDom_nodup_length_le A hAnd)
    have hflat_ratio : ((leaves.flatMap CarvedPiece.elems).length : F) / ((M ^ 5) ^ N : F) ≤ 1 := by
      have hm_pos_F : (0 : F) < (M : F) := Nat.cast_pos.mpr (by omega)
      rw [div_le_one (by positivity)]
      exact_mod_cast hflat_len_le
    have h2C6_eq : ((2 : F) ^ (C + 6))⁻¹ = ((2 : F) ^ C)⁻¹ * (1 / 64 : F) := by
      rw [pow_add, mul_inv]
      norm_num
    have hloss_bound : (8 / 9 : F) * ((rectCount Rdrop B z : F) / (xyFiberSize N (M ^ 5) : F)) +
        (9 / 8 : F) * (((leaves.flatMap CarvedPiece.elems).length : F) / ((M ^ 5) ^ N : F)) *
          ((2 : F) ^ (C + 6))⁻¹ ≤
        ((2 : F) ^ C)⁻¹ := by
      have h2C_nn : (0 : F) ≤ ((2 : F) ^ C)⁻¹ := by positivity
      have h1 : (9 / 8 : F) * (((leaves.flatMap CarvedPiece.elems).length : F) / ((M ^ 5) ^ N : F)) *
            ((2 : F) ^ (C + 6))⁻¹ ≤ (9 / 512 : F) * ((2 : F) ^ C)⁻¹ := by
        rw [h2C6_eq]
        have hstep : (9 / 8 : F) * (((leaves.flatMap CarvedPiece.elems).length : F) / ((M ^ 5) ^ N : F)) ≤
            (9 / 8 : F) := by
          calc (9 / 8 : F) * (((leaves.flatMap CarvedPiece.elems).length : F) / ((M ^ 5) ^ N : F))
              ≤ (9 / 8 : F) * 1 := mul_le_mul_of_nonneg_left hflat_ratio (by norm_num)
            _ = 9 / 8 := mul_one _
        nlinarith
      linarith
    linarith [hleaves_bd.2]

/-! ## Section 4: Superlevel Quantization & Nonnegative-Rank Lifting -/

private noncomputable def maxListF {α F : Type} [LinearOrder F] :
    List α → (α → F) → F → F
  | [], _, init => init
  | x :: xs, f, init => maxListF xs f (max init (f x))

private theorem maxListF_ge {α F : Type} [LinearOrder F] (f : α → F) :
    ∀ (l : List α) (init : F), init ≤ maxListF l f init ∧ ∀ x ∈ l, f x ≤ maxListF l f init
  | [], init => ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | x :: xs, init => by
      have ih := maxListF_ge f xs (max init (f x))
      refine ⟨le_trans (le_max_left _ _) ih.1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hxs
      · exact le_trans (le_max_right _ _) ih.1
      · exact ih.2 y hxs

private theorem maxListF_exists_mem {α F : Type} [LinearOrder F] (f : α → F) :
    ∀ (l : List α) (init : F),
      (∃ a ∈ l, f a = maxListF l f init) ∨ (init = maxListF l f init ∧ ∀ a ∈ l, f a ≤ init)
  | [], init => Or.inr ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | x :: xs, init => by
      dsimp only [maxListF]
      rcases maxListF_exists_mem f xs (max init (f x)) with ⟨a, ha, haeq⟩ | ⟨heq, hle⟩
      · exact Or.inl ⟨a, List.mem_cons_of_mem x ha, haeq⟩
      · by_cases hlt : init ≤ f x
        · have hmx : max init (f x) = f x := max_eq_right hlt
          rw [hmx] at heq ⊢
          exact Or.inl ⟨x, List.mem_cons_self, heq⟩
        · have hmx : max init (f x) = init := max_eq_left (le_of_lt (lt_of_not_ge hlt))
          rw [hmx] at heq hle ⊢
          refine Or.inr ⟨heq, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | hxs
          · exact le_of_lt (lt_of_not_ge hlt)
          · exact hle a hxs

private def quantTau (F : Type) [Field F] (K j : Nat) : F :=
  if j = 0 then 0 else (15 / 16 : F) ^ (K + 1 - j)

private theorem quantTau_mono {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (K : Nat) : ∀ {j₁ j₂ : Nat}, j₁ ≤ j₂ → j₂ ≤ K + 1 → quantTau F K j₁ ≤ quantTau F K j₂ := by
  intro j₁ j₂ hle hhi
  dsimp only [quantTau]
  by_cases h1 : j₁ = 0
  · subst h1
    simp only [↓reduceIte]
    split_ifs <;> [exact le_rfl; positivity]
  · have h2 : j₂ ≠ 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    have hexp : K + 1 - j₂ ≤ K + 1 - j₁ := by omega
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp

private theorem quantTau_step_nonneg {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (K : Nat) {j : Nat} (hj : j ≤ K) :
    0 ≤ quantTau F K (j + 1) - quantTau F K j :=
  sub_nonneg.mpr (quantTau_mono K (Nat.le_succ j) (by omega))

private def quantStep {F : Type} [Field F] [LinearOrder F] (K : Nat) (w : F) (j : Nat) : F :=
  (quantTau F K (j + 1) - quantTau F K j) * (if quantTau F K (j + 1) ≤ w then 1 else 0)

private def quantEval {F : Type} [Field F] [LinearOrder F] (K : Nat) (w : F) : F :=
  listSum (List.finRange (K + 1)) fun j => quantStep K w j.val

private theorem listSum_finRange_telescope {F : Type} [CommRing F] (g : Nat → F) :
    ∀ n : Nat, listSum (List.finRange n) (fun j => g (j.val + 1) - g j.val) = g n - g 0
  | 0 => by simp
  | n + 1 => by
      have ih := listSum_finRange_telescope g n
      rw [List.finRange_succ_last, listSum_append, listSum_map]
      simp only [listSum_cons, listSum_nil, add_zero, Fin.val_castSucc, Fin.val_last]
      have hcongr : (listSum (List.finRange n) fun x => g (x.val + 1) - g x.val) = g n - g 0 := ih
      rw [hcongr]
      ring

private theorem quantEval_prefix {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (K : Nat) (w : F) :
    ∀ (m : Nat), m ≤ K + 1 →
      (quantTau F K m ≤ w → (∀ j : Nat, m < j → j ≤ K + 1 → ¬ (quantTau F K j ≤ w)) →
        listSum (List.finRange (K + 1)) (fun j => quantStep K w j.val) = quantTau F K m) := by
  intro m hm hlo hhi
  have hprefix : ∀ (n : Nat), n ≤ K + 1 →
      listSum ((List.finRange (K + 1)).take n) (fun j => quantStep K w j.val) =
      if n ≤ m then quantTau F K n - quantTau F K 0 else quantTau F K m - quantTau F K 0 := by
    intro n hn
    induction n with
    | zero => simp [quantTau]
    | succ n ih =>
        have ih' := ih (by omega)
        have hn_lt : n < (List.finRange (K + 1)).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hn_lt, listSum_append, ih']
        let fr := List.finRange (K + 1)
        have hget : fr[n]'hn_lt = ⟨n, hn⟩ := List.getElem_finRange hn_lt
        change (if n ≤ m then quantTau F K n - quantTau F K 0 else quantTau F K m - quantTau F K 0) +
          listSum [fr[n]'hn_lt] (fun j => quantStep K w j.val) = _
        rw [hget]
        simp only [listSum_cons, listSum_nil, add_zero]
        by_cases hnm : n + 1 ≤ m
        · have hnm0 : n ≤ m := by omega
          simp only [hnm, hnm0, ↓reduceIte]
          have hle : quantTau F K (n + 1) ≤ w :=
            le_trans (quantTau_mono K hnm hm) hlo
          dsimp only [quantStep]
          simp only [hle, ↓reduceIte, mul_one]
          ring
        · have hgt : m < n + 1 := by omega
          have hnot : ¬ (quantTau F K (n + 1) ≤ w) := hhi (n + 1) hgt (by omega)
          dsimp only [quantStep]
          simp only [hnot, ↓reduceIte, mul_zero, add_zero]
          by_cases hnm0 : n ≤ m
          · have hnm_eq : n = m := by omega
            subst hnm_eq
            simp [hnm0, hnm]
          · simp [hnm0, hnm]
  have hfull := hprefix (K + 1) (le_refl _)
  rw [List.take_of_length_le (by simp)] at hfull
  split_ifs at hfull with hkm
  · have hm_eq : m = K + 1 := by omega
    subst hm_eq
    have h0 : quantTau F K 0 = 0 := rfl
    rwa [h0, sub_zero] at hfull
  · have h0 : quantTau F K 0 = 0 := rfl
    rwa [h0, sub_zero] at hfull

private theorem quantEval_bounds {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (K : Nat) {w : F} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ quantEval K w ∧ quantEval K w ≤ w ∧ (15 / 16 : F) * w - (15 / 16 : F) ^ K ≤ quantEval K w := by
  dsimp only [quantEval]
  let idxList := ((List.finRange (K + 2)).map Fin.val).filter fun j => decide (quantTau F K j ≤ w)
  have h0_mem : 0 ∈ idxList := by
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩, ?_⟩
    simp [quantTau, hw0]
  have hmax_ex : ∃ m ≤ K + 1, quantTau F K m ≤ w ∧
      ∀ j : Nat, m < j → j ≤ K + 1 → ¬ (quantTau F K j ≤ w) := by
    have hex : ∀ m : Nat, m ≤ K + 1 → quantTau F K m ≤ w →
        ∃ m' ≤ K + 1, quantTau F K m' ≤ w ∧ ∀ j, m' < j → j ≤ K + 1 → ¬ (quantTau F K j ≤ w) := by
      intro m hm hwm
      have hdesc : ∀ gap : Nat, ∀ a ≤ K + 1, K + 1 - a = gap → quantTau F K a ≤ w →
          ∃ m' ≤ K + 1, quantTau F K m' ≤ w ∧ ∀ j, m' < j → j ≤ K + 1 → ¬ (quantTau F K j ≤ w) := by
        intro gap
        induction gap with
        | zero =>
            intro a ha hgap hwa
            exact ⟨a, ha, hwa, fun j hja hjK => by omega⟩
        | succ g ihg =>
            intro a ha hgap hwa
            by_cases hnext : quantTau F K (a + 1) ≤ w
            · exact ihg (a + 1) (by omega) (by omega) hnext
            · refine ⟨a, ha, hwa, fun j hja hjK hle => ?_⟩
              exact hnext (le_trans (quantTau_mono K (by omega : a + 1 ≤ j) hjK) hle)
      exact hdesc (K + 1 - m) m hm rfl hwm
    exact hex 0 (Nat.zero_le _) (by simp [quantTau, hw0])
  obtain ⟨m, hmK, hmlo, hmhi⟩ := hmax_ex
  have heval_eq : listSum (List.finRange (K + 1)) (fun j => quantStep K w j.val) = quantTau F K m :=
    quantEval_prefix K w m hmK hmlo hmhi
  rw [heval_eq]
  have hnn : 0 ≤ quantTau F K m := by
    dsimp only [quantTau]; split <;> [exact le_rfl; positivity]
  refine ⟨hnn, hmlo, ?_⟩
  by_cases hmK1 : m = K + 1
  · subst hmK1
    have ht1 : quantTau F K (K + 1) = 1 := by
      dsimp only [quantTau]
      simp
    rw [ht1]
    have hp_nn : (0 : F) ≤ (15 / 16 : F) ^ K := by positivity
    linarith
  · have hm_lt : m + 1 ≤ K + 1 := by omega
    have hnot_next := hmhi (m + 1) (Nat.lt_succ_self m) hm_lt
    have hw_lt : w < quantTau F K (m + 1) := lt_of_not_ge hnot_next
    by_cases hm0 : m = 0
    · subst hm0
      have ht0 : quantTau F K 0 = 0 := rfl
      have ht1 : quantTau F K 1 = (15 / 16 : F) ^ K := by
        dsimp only [quantTau]; simp
      rw [ht0]
      rw [ht1] at hw_lt
      have h15 : (15 / 16 : F) * w ≤ w := by linarith
      linarith
    · have hstep : (15 / 16 : F) * quantTau F K (m + 1) = quantTau F K m := by
        dsimp only [quantTau]
        have hm1 : m + 1 ≠ 0 := by omega
        simp only [hm0, hm1, ↓reduceIte]
        have hexp : K + 1 - m = (K + 1 - (m + 1)) + 1 := by omega
        rw [hexp, pow_succ']
      have hmul := mul_lt_mul_of_pos_left hw_lt (by norm_num : (0 : F) < 15 / 16)
      rw [hstep] at hmul
      have hp_nn : (0 : F) ≤ (15 / 16 : F) ^ K := by positivity
      linarith

private theorem quant_prod_bounds {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (K : Nat) {a b : F} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ quantEval K a * quantEval K b ∧
    quantEval K a * quantEval K b ≤ a * b ∧
    (7 / 8 : F) * (a * b) - 2 * (15 / 16 : F) ^ K ≤ quantEval K a * quantEval K b := by
  obtain ⟨ha_nn, ha_le, ha_lo⟩ := quantEval_bounds K ha0 ha1
  obtain ⟨hb_nn, hb_le, hb_lo⟩ := quantEval_bounds K hb0 hb1
  refine ⟨mul_nonneg ha_nn hb_nn, mul_le_mul ha_le hb_le hb_nn ha0, ?_⟩
  have h1 : (a - quantEval K a) * b ≤ ((1 / 16 : F) * a + (15 / 16 : F) ^ K) * b := by
    refine mul_le_mul_of_nonneg_right (by linarith) hb0
  have h2 : quantEval K a * (b - quantEval K b) ≤
      a * ((1 / 16 : F) * b + (15 / 16 : F) ^ K) := by
    have hlt1 : b - quantEval K b ≤ (1 / 16 : F) * b + (15 / 16 : F) ^ K := by linarith
    have h01 : 0 ≤ (1 / 16 : F) * b + (15 / 16 : F) ^ K := by positivity
    calc quantEval K a * (b - quantEval K b)
        ≤ quantEval K a * ((1 / 16 : F) * b + (15 / 16 : F) ^ K) :=
          mul_le_mul_of_nonneg_left hlt1 ha_nn
      _ ≤ a * ((1 / 16 : F) * b + (15 / 16 : F) ^ K) :=
          mul_le_mul_of_nonneg_right ha_le h01
  have h3 : ((15 / 16 : F) ^ K) * b ≤ (15 / 16 : F) ^ K := by
    calc (15 / 16 : F) ^ K * b ≤ (15 / 16 : F) ^ K * 1 :=
          mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = (15 / 16 : F) ^ K := mul_one _
  have h4 : a * ((15 / 16 : F) ^ K) ≤ (15 / 16 : F) ^ K := by
    calc a * (15 / 16 : F) ^ K ≤ 1 * (15 / 16 : F) ^ K :=
          mul_le_mul_of_nonneg_right ha1 (by positivity)
      _ = (15 / 16 : F) ^ K := one_mul _
  linarith

private theorem pow_15_16_sixteen_lt_half {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (15 / 16 : F) ^ 16 ≤ 1 / 2 := by
  norm_num

private theorem pow_15_16_quant_le {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (C : Nat) : (15 / 16 : F) ^ (16 * C) ≤ ((2 : F) ^ C)⁻¹ := by
  rw [pow_mul]
  calc ((15 / 16 : F) ^ 16) ^ C
      ≤ (1 / 2 : F) ^ C := pow_le_pow_left₀ (by positivity) pow_15_16_sixteen_lt_half C
    _ = ((2 : F) ^ C)⁻¹ := by rw [one_div, inv_pow]

private theorem pow5_log2_bound {M : Nat} (hM : 256 ≤ M) :
    Nat.log 2 (M ^ 5) ≤ 6 * Nat.log 2 M := by
  have hlogM : 8 ≤ Nat.log 2 M := by
    by_contra hlt
    have hle : Nat.log 2 M + 1 ≤ 8 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    have h28 : 2 ^ 8 = 256 := by decide
    omega
  have hltM : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hlt5 : M ^ 5 < (2 ^ (Nat.log 2 M + 1)) ^ 5 := Nat.pow_lt_pow_left hltM (by decide)
  rw [← Nat.pow_mul] at hlt5
  have hexp : (Nat.log 2 M + 1) * 5 ≤ 6 * Nat.log 2 M := by omega
  have hm5pos : 0 < M ^ 5 := Nat.pow_pos (by omega)
  by_contra hgt
  have hge : 6 * Nat.log 2 M + 1 ≤ Nat.log 2 (M ^ 5) := by omega
  have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
  have h2 := Nat.pow_log_le_self 2 (by omega : M ^ 5 ≠ 0)
  have h3 : (Nat.log 2 M + 1) * 5 < 6 * Nat.log 2 M + 1 := by omega
  have h4 := Nat.pow_lt_pow_right (by decide : 1 < 2) h3
  omega

/-- **GLMWZ Nonnegative-Rank Lifting Theorem (`glmwz_nonneg_rank_lifting`):**
For any `1 ≤ N`, `256 * N ≤ M` (`m = M^5`), and Boolean function `f : Assignment N → Bool`,
if `commMatrix F (liftedFn f m)` has nonnegative rank at most `r` over a linearly ordered field `F`,
then `f` admits a zero-on-zeros `(1 / 3)`-approximate conical junta `J` whose width `d := J.width`
satisfies BOTH `d * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8` and
`d * Nat.log 2 (M ^ 5) ≤ 6 * (Nat.log 2 (r + 1) + 8)`. -/
theorem glmwz_nonneg_rank_lifting {N M r : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F]
    (hn : 1 ≤ N) (hM : 256 * N ≤ M) {f : Assignment N → Bool}
    (hrk : HasNonnegRank (commMatrix F (liftedFn f (M ^ 5))) r) :
    ∃ d : Nat,
      HasZeroOnZerosApproxConicalDeg f (1 / 3 : F) d ∧
      d * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8 ∧
      d * Nat.log 2 (M ^ 5) ≤ 6 * (Nat.log 2 (r + 1) + 8) := by
  let m := M ^ 5
  have hm : 1 ≤ m := Nat.pow_pos (by omega)
  let C := Nat.log 2 (r + 1) + 8
  have hlogM_pos : 0 < Nat.log 2 M := by
    by_contra h0
    have heq0 : Nat.log 2 M = 0 := by omega
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
    simp only [heq0] at hlt
    omega
  have hlog5_le : Nat.log 2 m ≤ 6 * Nat.log 2 M := pow5_log2_bound (by omega)
  by_cases hbud : C ≤ N * Nat.log 2 M
  · obtain ⟨u, v, hu, hv, hM_fac⟩ := hrk
    let K := 16 * C
    let maxU : Fin r → F := fun t => maxListF (allXDom N m) (u t) 0
    let maxV : Fin r → F := fun t => maxListF (allYDom N m) (v t) 0
    have hu_le : ∀ t x, 0 ≤ u t x ∧ u t x ≤ maxU t := fun t x =>
      ⟨hu t x, (maxListF_ge (u t) (allXDom N m) 0).2 x (mem_allXDom x)⟩
    have hv_le : ∀ t y, 0 ≤ v t y ∧ v t y ≤ maxV t := fun t y =>
      ⟨hv t y, (maxListF_ge (v t) (allYDom N m) 0).2 y (mem_allYDom y)⟩
    have hmax_prod_le : ∀ t : Fin r, maxU t * maxV t ≤ 1 := by
      intro t
      have hx_ne : allXDom N m ≠ [] := List.ne_nil_of_length_pos (by rw [allXDom_length]; exact Nat.pow_pos hm)
      have hy_ne : allYDom N m ≠ [] :=
        List.ne_nil_of_length_pos (by rw [allYDom_length]; exact Nat.pow_pos (by decide))
      have hx0 : ∃ x₀ ∈ allXDom N m, u t x₀ = maxU t := by
        rcases maxListF_exists_mem (u t) (allXDom N m) 0 with h | ⟨heq0, _⟩
        · exact h
        · obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ hx_ne
          have h0_nn := hu t x₀
          have h0_le : u t x₀ ≤ maxU t := (hu_le t x₀).2
          have : maxU t = 0 := heq0.symm
          have heqx : u t x₀ = 0 := le_antisymm (this ▸ h0_le) h0_nn
          exact ⟨x₀, hx₀, heqx.trans this.symm⟩
      have hy0 : ∃ y₀ ∈ allYDom N m, v t y₀ = maxV t := by
        rcases maxListF_exists_mem (v t) (allYDom N m) 0 with h | ⟨heq0, _⟩
        · exact h
        · obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil _ hy_ne
          have h0_nn := hv t y₀
          have h0_le : v t y₀ ≤ maxV t := (hv_le t y₀).2
          have : maxV t = 0 := heq0.symm
          have heqy : v t y₀ = 0 := le_antisymm (this ▸ h0_le) h0_nn
          exact ⟨y₀, hy₀, heqy.trans this.symm⟩
      obtain ⟨x₀, _, hx₀eq⟩ := hx0
      obtain ⟨y₀, _, hy₀eq⟩ := hy0
      rw [← hx₀eq, ← hy₀eq]
      have hentry := congrFun (congrFun hM_fac x₀) y₀
      simp only [commMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] at hentry
      have hterm_le : u t x₀ * v t y₀ ≤ ∑ s : Fin r, u s x₀ * v s y₀ :=
        Finset.single_le_sum (fun s _ => mul_nonneg (hu s x₀) (hv s y₀)) (Finset.mem_univ t)
      rw [← hentry] at hterm_le
      have hle1 : (if liftedFn f m x₀ y₀ = true then (1 : F) else 0) ≤ 1 := by
        split <;> norm_num
      exact le_trans hterm_le hle1
    let lam : Fin r → F := fun t => if 0 < maxU t ∧ 0 < maxV t then maxU t * maxV t else 0
    let uNorm : Fin r → XDom N m → F := fun t x =>
      if h : 0 < maxU t then u t x / maxU t else 0
    let vNorm : Fin r → YDom N m → F := fun t y =>
      if h : 0 < maxV t then v t y / maxV t else 0
    have hlam_bounds : ∀ t : Fin r, 0 ≤ lam t ∧ lam t ≤ 1 := fun t => by
      dsimp only [lam]
      split_ifs with hpos
      · exact ⟨mul_nonneg (le_of_lt hpos.1) (le_of_lt hpos.2), hmax_prod_le t⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have huNorm_bounds : ∀ t x, 0 ≤ uNorm t x ∧ uNorm t x ≤ 1 := fun t x => by
      dsimp only [uNorm]
      split_ifs with hp
      · exact ⟨div_nonneg (hu t x) (le_of_lt hp), (div_le_one hp).mpr (hu_le t x).2⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hvNorm_bounds : ∀ t y, 0 ≤ vNorm t y ∧ vNorm t y ≤ 1 := fun t y => by
      dsimp only [vNorm]
      split_ifs with hp
      · exact ⟨div_nonneg (hv t y) (le_of_lt hp), (div_le_one hp).mpr (hv_le t y).2⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hprod_eq : ∀ t x y, u t x * v t y = lam t * (uNorm t x * vNorm t y) := by
      intro t x y
      dsimp only [lam, uNorm, vNorm]
      by_cases hpu : 0 < maxU t <;> by_cases hpv : 0 < maxV t
      · simp only [hpu, hpv, and_self, ↓reduceIte, ↓reduceDIte]
        have hne1 : maxU t ≠ 0 := ne_of_gt hpu
        have hne2 : maxV t ≠ 0 := ne_of_gt hpv
        field_simp [hne1, hne2]
      · have h0y : v t y = 0 := by
          have hv0 : maxV t ≤ 0 := not_lt.mp hpv
          exact le_antisymm (le_trans (hv_le t y).2 hv0) (hv t y)
        simp [hpu, hpv, h0y]
      · have h0x : u t x = 0 := by
          have hu0 : maxU t ≤ 0 := not_lt.mp hpu
          exact le_antisymm (le_trans (hu_le t x).2 hu0) (hu t x)
        simp [hpu, hpv, h0x]
      · have h0x : u t x = 0 := by
          have hu0 : maxU t ≤ 0 := not_lt.mp hpu
          exact le_antisymm (le_trans (hu_le t x).2 hu0) (hu t x)
        simp [hpu, hpv, h0x]
    let APred : Fin r → Fin (K + 1) → XDom N m → Bool := fun t j x =>
      decide (quantTau F K (j.val + 1) ≤ uNorm t x)
    let BPred : Fin r → Fin (K + 1) → YDom N m → Bool := fun t ℓ y =>
      decide (quantTau F K (ℓ.val + 1) ≤ vNorm t y)
    let AList : Fin r → Fin (K + 1) → List (XDom N m) := fun t j =>
      (allXDom N m).filter (APred t j)
    let BList : Fin r → Fin (K + 1) → List (YDom N m) := fun t ℓ =>
      (allYDom N m).filter (BPred t ℓ)
    have hJ_pair : ∀ (t : Fin r) (j ℓ : Fin (K + 1)),
        { J : ConicalJunta N F //
          J.width * Nat.log 2 M ≤ C ∧
          (∀ z : Assignment N, J.eval z ≤
            (8 / 7 : F) * ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))) ∧
          (∀ z : Assignment N,
            (8 / 9 : F) * ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F)) -
              ((2 : F) ^ C)⁻¹ ≤ J.eval z) } := by
      intro t j ℓ
      have hhex := glmwz_rectangle_to_conical_junta (F := F) hn hM hbud
        (AList t j) (BList t ℓ) ((allXDom_nodup N m).filter _) ((allYDom_nodup N m).filter _)
      exact ⟨Classical.choose hhex, Classical.choose_spec hhex⟩
    let wStep : Fin (K + 1) → F := fun j => quantTau F K (j.val + 1) - quantTau F K j.val
    have hwStep_nn : ∀ j : Fin (K + 1), 0 ≤ wStep j := fun j => quantTau_step_nonneg K (by omega)
    have hwStep_sum : listSum (List.finRange (K + 1)) wStep = 1 := by
      have htel := listSum_finRange_telescope (quantTau F K) (K + 1)
      have h1 : quantTau F K (K + 1) = 1 := by
        dsimp only [quantTau]; simp
      have h0 : quantTau F K 0 = 0 := rfl
      rw [h1, h0, sub_zero] at htel
      exact htel
    let combTerms : List (ConicalTerm N F) :=
      (List.finRange r).flatMap fun t =>
        (List.finRange (K + 1)).flatMap fun j =>
          (List.finRange (K + 1)).flatMap fun ℓ =>
            let coeff := lam t * (wStep j * wStep ℓ)
            (hJ_pair t j ℓ).val.terms.map fun ct => ⟨coeff * ct.weight, ct.cube⟩
    let Jtot : ConicalJunta N F :=
      { terms := combTerms
        nonneg := fun ct hct => by
          dsimp only [combTerms] at hct
          obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hct
          obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ht
          obtain ⟨ℓ, _, hℓ⟩ := List.mem_flatMap.mp hj
          obtain ⟨ct0, hct0, rfl⟩ := List.mem_map.mp hℓ
          exact mul_nonneg (mul_nonneg (hlam_bounds t).1 (mul_nonneg (hwStep_nn j) (hwStep_nn ℓ)))
            ((hJ_pair t j ℓ).val.nonneg ct0 hct0) }
    have hJw : Jtot.width * Nat.log 2 M ≤ C := by
      have hw_le : Jtot.width ≤ C / Nat.log 2 M := by
        apply ConicalJunta.width_le_of_all
        intro ct hct
        dsimp only [Jtot, combTerms] at hct
        obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hct
        obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ht
        obtain ⟨ℓ, _, hℓ⟩ := List.mem_flatMap.mp hj
        obtain ⟨ct0, hct0, rfl⟩ := List.mem_map.mp hℓ
        have h1 : ct0.cube.width * Nat.log 2 M ≤ C :=
          Nat.le_trans (Nat.mul_le_mul_right _ ((hJ_pair t j ℓ).val.term_width_le hct0))
            (hJ_pair t j ℓ).property.1
        exact (Nat.le_div_iff_mul_le hlogM_pos).mpr h1
      exact Nat.le_trans (Nat.mul_le_mul_right _ hw_le) (Nat.div_mul_le_self C (Nat.log 2 M))
    have hJtot_eval : ∀ z : Assignment N,
        Jtot.eval z =
        ∑ t : Fin r, lam t *
          listSum (List.finRange (K + 1)) fun j => wStep j *
            listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ * (hJ_pair t j ℓ).val.eval z := by
      intro z
      dsimp only [Jtot, ConicalJunta.eval, combTerms]
      have hflat : ∀ (l : List (Fin r)) (g : Fin r → List (ConicalTerm N F)),
          listSum (l.flatMap g) (fun ct => ct.weight * ct.cube.ind F z) =
          listSum l fun t => listSum (g t) fun ct => ct.weight * ct.cube.ind F z := by
        intro l g
        induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, listSum_append, ih]
      have hflatJ : ∀ (l : List (Fin (K + 1))) (g : Fin (K + 1) → List (ConicalTerm N F)),
          listSum (l.flatMap g) (fun ct => ct.weight * ct.cube.ind F z) =
          listSum l fun j => listSum (g j) fun ct => ct.weight * ct.cube.ind F z := by
        intro l g
        induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, listSum_append, ih]
      rw [hflat, listSum_finRange_eq_fin_sum]
      refine Finset.sum_congr rfl fun t_idx _ => ?_
      rw [hflatJ]
      have h1 : ∀ j ∈ List.finRange (K + 1),
          listSum ((List.finRange (K + 1)).flatMap fun ℓ =>
            ((hJ_pair t_idx j ℓ).val.terms.map fun ct =>
              (⟨lam t_idx * (wStep j * wStep ℓ) * ct.weight, ct.cube⟩ : ConicalTerm N F)))
            (fun ct => ct.weight * ct.cube.ind F z) =
          lam t_idx * (wStep j * listSum (List.finRange (K + 1)) fun ℓ =>
            wStep ℓ * (hJ_pair t_idx j ℓ).val.eval z) := by
        intro j _
        rw [hflatJ]
        have h2 : ∀ ℓ ∈ List.finRange (K + 1),
            listSum ((hJ_pair t_idx j ℓ).val.terms.map fun ct =>
              (⟨lam t_idx * (wStep j * wStep ℓ) * ct.weight, ct.cube⟩ : ConicalTerm N F))
              (fun ct => ct.weight * ct.cube.ind F z) =
            (lam t_idx * wStep j) * (wStep ℓ * (hJ_pair t_idx j ℓ).val.eval z) := by
          intro ℓ _
          rw [listSum_map]
          dsimp only [ConicalJunta.eval]
          have hsc : ∀ ct ∈ (hJ_pair t_idx j ℓ).val.terms,
              (lam t_idx * (wStep j * wStep ℓ) * ct.weight) * ct.cube.ind F z =
              (lam t_idx * wStep j * wStep ℓ) * (ct.weight * ct.cube.ind F z) := fun ct _ => by
            ring
          rw [listSum_congr hsc, listSum_mul_left, mul_assoc]
        rw [listSum_congr h2, listSum_mul_left, mul_assoc]
      rw [listSum_congr h1, listSum_mul_left]
      rfl
    let QMat : Matrix (XDom N m) (YDom N m) F := Matrix.of fun x y =>
      ∑ t : Fin r, lam t * (quantEval K (uNorm t x) * quantEval K (vNorm t y))
    have hQMat_avg : ∀ z : Assignment N,
        matAvg QMat z =
        ∑ t : Fin r, lam t *
          listSum (List.finRange (K + 1)) fun j => wStep j *
            listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
              ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F)) := by
      intro z
      have hQ_eq : QMat = ∑ t : Fin r, lam t • Matrix.of fun (x : XDom N m) (y : YDom N m) =>
          quantEval K (uNorm t x) * quantEval K (vNorm t y) := by
        ext x y
        simp only [QMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hQ_eq, matAvg_fin_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [matAvg_smul]
      congr 1
      dsimp only [matAvg]
      have hrect_lin : ∀ (x : XDom N m) (y : YDom N m),
          quantEval K (uNorm t x) * quantEval K (vNorm t y) =
          listSum (List.finRange (K + 1)) fun j => wStep j *
            listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
              ((if APred t j x then (1 : F) else 0) * (if BPred t ℓ y then 1 else 0)) := by
        intro x y
        dsimp only [quantEval, quantStep, wStep, APred, BPred]
        rw [← listSum_mul_right]
        refine listSum_congr fun j _ => ?_
        rw [← listSum_mul_left, ← listSum_mul_left]
        refine listSum_congr fun ℓ _ => ?_
        simp only [decide_eq_true_eq]
        ring
      have hmatSum_rect : matSum (Matrix.of fun x y =>
          quantEval K (uNorm t x) * quantEval K (vNorm t y)) z =
          listSum (List.finRange (K + 1)) fun j => wStep j *
            listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
              (rectCount (AList t j) (BList t ℓ) z : F) := by
        dsimp only [matSum]
        simp only [Matrix.of_apply]
        have hstep1 : ∀ x ∈ allXDom N m,
            (listSum (allYDom N m) fun y =>
              if indAgree x y z then quantEval K (uNorm t x) * quantEval K (vNorm t y) else 0) =
            listSum (List.finRange (K + 1)) fun j => wStep j *
              listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
                (listSum (allYDom N m) fun y => if indAgree x y z then
                  (if APred t j x then (1 : F) else 0) * (if BPred t ℓ y then 1 else 0) else 0) := by
          intro x _
          have h1 : ∀ y ∈ allYDom N m,
              (if indAgree x y z then quantEval K (uNorm t x) * quantEval K (vNorm t y) else 0) =
              listSum (List.finRange (K + 1)) fun j => wStep j *
                listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
                  (if indAgree x y z then
                    (if APred t j x then (1 : F) else 0) * (if BPred t ℓ y then 1 else 0) else 0) := by
            intro y _
            by_cases hiy : indAgree x y z = true
            · simp only [hiy, ↓reduceIte]
              exact hrect_lin x y
            · simp only [hiy, Bool.false_eq_true, ↓reduceIte]
              symm
              apply listSum_eq_zero; intro j _
              rw [listSum_eq_zero fun ℓ _ => by simp, mul_zero]
          rw [listSum_congr h1, listSum_swap]
          refine listSum_congr fun j _ => ?_
          rw [listSum_mul_left]
          congr 1
          rw [listSum_swap]
          refine listSum_congr fun ℓ _ => ?_
          rw [listSum_mul_left]
        rw [listSum_congr hstep1, listSum_swap]
        refine listSum_congr fun j _ => ?_
        rw [listSum_mul_left]
        congr 1
        rw [listSum_swap]
        refine listSum_congr fun ℓ _ => ?_
        rw [listSum_mul_left]
        change wStep ℓ * matSum (Matrix.of fun x y =>
          (if APred t j x then (1 : F) else 0) * (if BPred t ℓ y then 1 else 0)) z =
          wStep ℓ * (rectCount (AList t j) (BList t ℓ) z : F)
        rw [matSum_boolRect_eq_rectCount]
      rw [hmatSum_rect, listSum_div]
      refine listSum_congr fun j _ => ?_
      rw [mul_div_assoc, listSum_div]
      congr 1
      refine listSum_congr fun ℓ _ => ?_
      rw [mul_div_assoc]
    have hQMat_entry_bounds : ∀ x y,
        0 ≤ QMat x y ∧ QMat x y ≤ commMatrix F (liftedFn f m) x y ∧
        (7 / 8 : F) * commMatrix F (liftedFn f m) x y - 2 * (r : F) * (15 / 16 : F) ^ K ≤ QMat x y := by
      intro x y
      have hcomm_xy : commMatrix F (liftedFn f m) x y = ∑ t : Fin r, u t x * v t y := by
        have h := congrFun (congrFun hM_fac x) y
        simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using h
      dsimp only [QMat, Matrix.of_apply]
      have h1 : ∀ t : Fin r,
          0 ≤ lam t * (quantEval K (uNorm t x) * quantEval K (vNorm t y)) ∧
          lam t * (quantEval K (uNorm t x) * quantEval K (vNorm t y)) ≤ u t x * v t y ∧
          (7 / 8 : F) * (u t x * v t y) - 2 * (15 / 16 : F) ^ K ≤
            lam t * (quantEval K (uNorm t x) * quantEval K (vNorm t y)) := by
        intro t
        have hpq := quant_prod_bounds K (huNorm_bounds t x).1 (huNorm_bounds t x).2
          (hvNorm_bounds t y).1 (hvNorm_bounds t y).2
        have hlt := hlam_bounds t
        rw [hprod_eq t x y]
        refine ⟨mul_nonneg hlt.1 hpq.1, mul_le_mul_of_nonneg_left hpq.2.1 hlt.1, ?_⟩
        have hsc := mul_le_mul_of_nonneg_left hpq.2.2 hlt.1
        have h2p : lam t * (2 * (15 / 16 : F) ^ K) ≤ 2 * (15 / 16 : F) ^ K := by
          calc lam t * (2 * (15 / 16 : F) ^ K) ≤ 1 * (2 * (15 / 16 : F) ^ K) :=
                mul_le_mul_of_nonneg_right hlt.2 (by positivity)
            _ = 2 * (15 / 16 : F) ^ K := one_mul _
        linarith
      refine ⟨Finset.sum_nonneg fun t _ => (h1 t).1, ?_, ?_⟩
      · rw [hcomm_xy]
        exact Finset.sum_le_sum fun t _ => (h1 t).2.1
      · rw [hcomm_xy, Finset.mul_sum]
        have hsum_lo : ∑ t : Fin r, ((7 / 8 : F) * (u t x * v t y) - 2 * (15 / 16 : F) ^ K) ≤
            ∑ t : Fin r, lam t * (quantEval K (uNorm t x) * quantEval K (vNorm t y)) :=
          Finset.sum_le_sum fun t _ => (h1 t).2.2
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_lo
        linarith
    have hJ_le_Q : ∀ z : Assignment N, Jtot.eval z ≤ (8 / 7 : F) * matAvg QMat z := by
      intro z
      rw [hJtot_eval z, hQMat_avg z, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [mul_left_comm (8 / 7 : F) (lam t)]
      refine mul_le_mul_of_nonneg_left ?_ (hlam_bounds t).1
      rw [← listSum_mul_left]
      refine listSum_le_listSum fun j _ => ?_
      rw [mul_left_comm (8 / 7 : F) (wStep j)]
      refine mul_le_mul_of_nonneg_left ?_ (hwStep_nn j)
      rw [← listSum_mul_left]
      refine listSum_le_listSum fun ℓ _ => ?_
      rw [mul_left_comm (8 / 7 : F) (wStep ℓ)]
      exact mul_le_mul_of_nonneg_left ((hJ_pair t j ℓ).property.2.1 z) (hwStep_nn ℓ)
    have hQ_le_J : ∀ z : Assignment N,
        (8 / 9 : F) * matAvg QMat z - (r : F) * ((2 : F) ^ C)⁻¹ ≤ Jtot.eval z := by
      intro z
      rw [hJtot_eval z, hQMat_avg z]
      have hterm_lo : ∀ t : Fin r,
          lam t * ((8 / 9 : F) *
            (listSum (List.finRange (K + 1)) fun j => wStep j *
              listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
                ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))) -
              ((2 : F) ^ C)⁻¹) ≤
          lam t *
            (listSum (List.finRange (K + 1)) fun j => wStep j *
              listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ * (hJ_pair t j ℓ).val.eval z) := by
        intro t
        refine mul_le_mul_of_nonneg_left ?_ (hlam_bounds t).1
        have hinner :
            (8 / 9 : F) *
              (listSum (List.finRange (K + 1)) fun j => wStep j *
                listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
                  ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))) -
                ((2 : F) ^ C)⁻¹ =
            listSum (List.finRange (K + 1)) fun j => wStep j *
              listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
                ((8 / 9 : F) * ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F)) -
                  ((2 : F) ^ C)⁻¹) := by
          have hs_outer :
              listSum (List.finRange (K + 1)) (fun j => wStep j *
                listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
                  ((8 / 9 : F) * ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F)) -
                    ((2 : F) ^ C)⁻¹)) =
              listSum (List.finRange (K + 1)) (fun j => wStep j *
                ((8 / 9 : F) * listSum (List.finRange (K + 1)) (fun ℓ => wStep ℓ *
                  ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))) -
                ((2 : F) ^ C)⁻¹)) := by
            refine listSum_congr fun j _ => ?_
            congr 1
            have hℓ_split :
                (listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
                  ((8 / 9 : F) * ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F)) -
                    ((2 : F) ^ C)⁻¹)) =
                (listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
                  ((8 / 9 : F) * ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F)))) -
                (listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ * ((2 : F) ^ C)⁻¹) := by
              have h1 := listSum_add (List.finRange (K + 1))
                (fun ℓ => wStep ℓ *
                  ((8 / 9 : F) * ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F)) -
                    ((2 : F) ^ C)⁻¹))
                (fun ℓ => wStep ℓ * ((2 : F) ^ C)⁻¹)
              have hcongr : listSum (List.finRange (K + 1))
                  (fun ℓ => wStep ℓ *
                    ((8 / 9 : F) * ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F)) -
                      ((2 : F) ^ C)⁻¹) + wStep ℓ * ((2 : F) ^ C)⁻¹) =
                  listSum (List.finRange (K + 1))
                    (fun ℓ => wStep ℓ *
                      ((8 / 9 : F) * ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F)))) :=
                listSum_congr fun ℓ _ => by ring
              linarith
            rw [hℓ_split, listSum_mul_right, hwStep_sum, one_mul]
            congr 1
            rw [← listSum_mul_left]
            refine listSum_congr fun ℓ _ => ?_
            ring
          rw [hs_outer]
          have hj_split :
              listSum (List.finRange (K + 1)) (fun j => wStep j *
                ((8 / 9 : F) * listSum (List.finRange (K + 1)) (fun ℓ => wStep ℓ *
                  ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))) -
                ((2 : F) ^ C)⁻¹)) =
              listSum (List.finRange (K + 1)) (fun j => wStep j *
                ((8 / 9 : F) * listSum (List.finRange (K + 1)) (fun ℓ => wStep ℓ *
                  ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))))) -
              listSum (List.finRange (K + 1)) (fun j => wStep j * ((2 : F) ^ C)⁻¹) := by
            have h1 := listSum_add (List.finRange (K + 1))
              (fun j => wStep j *
                ((8 / 9 : F) * listSum (List.finRange (K + 1)) (fun ℓ => wStep ℓ *
                  ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))) -
                ((2 : F) ^ C)⁻¹))
              (fun j => wStep j * ((2 : F) ^ C)⁻¹)
            have hcongr : listSum (List.finRange (K + 1)) (fun j =>
                wStep j *
                  ((8 / 9 : F) * listSum (List.finRange (K + 1)) (fun ℓ => wStep ℓ *
                    ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))) -
                  ((2 : F) ^ C)⁻¹) + wStep j * ((2 : F) ^ C)⁻¹) =
                listSum (List.finRange (K + 1)) (fun j => wStep j *
                  ((8 / 9 : F) * listSum (List.finRange (K + 1)) (fun ℓ => wStep ℓ *
                    ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))))) :=
              listSum_congr fun j _ => by ring
            linarith
          rw [hj_split, listSum_mul_right, hwStep_sum, one_mul]
          congr 1
          rw [← listSum_mul_left]
          refine listSum_congr fun j _ => ?_
          ring
        rw [hinner]
        refine listSum_le_listSum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hwStep_nn j)
        refine listSum_le_listSum fun ℓ _ => ?_
        exact mul_le_mul_of_nonneg_left ((hJ_pair t j ℓ).property.2.2 z) (hwStep_nn ℓ)
      have hsum_lo := Finset.sum_le_sum (s := Finset.univ) fun t _ => hterm_lo t
      have hconst_le : ∑ t : Fin r, lam t * ((2 : F) ^ C)⁻¹ ≤ (r : F) * ((2 : F) ^ C)⁻¹ := by
        have hstep : ∀ t : Fin r, lam t * ((2 : F) ^ C)⁻¹ ≤ ((2 : F) ^ C)⁻¹ := fun t => by
          calc lam t * ((2 : F) ^ C)⁻¹ ≤ 1 * ((2 : F) ^ C)⁻¹ :=
                mul_le_mul_of_nonneg_right (hlam_bounds t).2 (by positivity)
            _ = ((2 : F) ^ C)⁻¹ := one_mul _
        have htot := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hstep t
        simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using htot
      have hrhs : ∑ t : Fin r, lam t * ((8 / 9 : F) *
            (listSum (List.finRange (K + 1)) fun j => wStep j *
              listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
                ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))) -
              ((2 : F) ^ C)⁻¹) =
          (8 / 9 : F) * (∑ t : Fin r, lam t *
            listSum (List.finRange (K + 1)) fun j => wStep j *
              listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
                ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))) -
            ∑ t : Fin r, lam t * ((2 : F) ^ C)⁻¹ := by
        have hs : ∀ t : Fin r, lam t * ((8 / 9 : F) *
            (listSum (List.finRange (K + 1)) fun j => wStep j *
              listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
                ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))) -
              ((2 : F) ^ C)⁻¹) =
            (8 / 9 : F) * (lam t *
              listSum (List.finRange (K + 1)) fun j => wStep j *
                listSum (List.finRange (K + 1)) fun ℓ => wStep ℓ *
                  ((rectCount (AList t j) (BList t ℓ) z : F) / (xyFiberSize N m : F))) -
            lam t * ((2 : F) ^ C)⁻¹ := fun t => by ring
        rw [Finset.sum_congr rfl fun t _ => hs t, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have hzero : ∀ z : Assignment N, f z = false → Jtot.eval z = 0 := by
      intro z hfz
      have hcomm0 : matAvg (commMatrix F (liftedFn f m)) z = 0 := by
        rw [matAvg_commMatrix_liftedFn hm f z]
        simp [boolInd, hfz]
      have hQ0 : matAvg QMat z ≤ 0 := by
        have hle := matAvg_le_matAvg (fun x y => (hQMat_entry_bounds x y).2.1) z
        rwa [hcomm0] at hle
      have hJ_le0 : Jtot.eval z ≤ 0 := by
        have h1 := hJ_le_Q z
        linarith
      exact le_antisymm hJ_le0 (Jtot.eval_nonneg z)
    have hone : ∀ z : Assignment N, f z = true → 1 - 1 / 3 ≤ Jtot.eval z ∧ Jtot.eval z ≤ 1 + 1 / 3 := by
      intro z hfz
      have hcomm1 : matAvg (commMatrix F (liftedFn f m)) z = 1 := by
        rw [matAvg_commMatrix_liftedFn hm f z]
        simp [boolInd, hfz]
      have hQ_hi : matAvg QMat z ≤ 1 := by
        have hle := matAvg_le_matAvg (fun x y => (hQMat_entry_bounds x y).2.1) z
        rwa [hcomm1] at hle
      have hQ_lo : 7 / 8 - 2 * (r : F) * (15 / 16 : F) ^ K ≤ matAvg QMat z := by
        have hconst_mat : ∀ (x : XDom N m) (y : YDom N m),
            (7 / 8 : F) * commMatrix F (liftedFn f m) x y - 2 * (r : F) * (15 / 16 : F) ^ K =
            ((7 / 8 : F) • commMatrix F (liftedFn f m) +
              (-(2 * (r : F) * (15 / 16 : F) ^ K)) •
                Matrix.of fun (_ : XDom N m) (_ : YDom N m) => (1 : F)) x y := fun x y => by
          simp; ring
        have hle : matAvg ((7 / 8 : F) • commMatrix F (liftedFn f m) +
              (-(2 * (r : F) * (15 / 16 : F) ^ K)) •
                Matrix.of fun (_ : XDom N m) (_ : YDom N m) => (1 : F)) z ≤ matAvg QMat z :=
          matAvg_le_matAvg (fun x y => by
            rw [← hconst_mat x y]; exact (hQMat_entry_bounds x y).2.2) z
        rw [matAvg_add, matAvg_smul, matAvg_smul, hcomm1, matAvg_one hm z] at hle
        linarith
      have h2C_gt : (128 : F) * (r : F) ≤ (2 : F) ^ C := by
        have hnat : 128 * r ≤ 2 ^ C := by
          have h1 : r + 1 < 2 ^ (Nat.log 2 (r + 1) + 1) :=
            Nat.lt_pow_succ_log_self (by decide) (r + 1)
          have hCeq : C = (Nat.log 2 (r + 1) + 1) + 7 := by dsimp only [C]; try omega
          rw [hCeq, Nat.pow_add]
          have h27 : 2 ^ 7 = 128 := by decide
          omega
        exact_mod_cast hnat
      have h2C_pos : (0 : F) < (2 : F) ^ C := pow_pos (by norm_num) _
      have hr_inv_le : (r : F) * ((2 : F) ^ C)⁻¹ ≤ 1 / 128 := by
        rw [← div_eq_mul_inv, div_le_iff₀ h2C_pos]
        linarith
      have h15_inv : (15 / 16 : F) ^ K ≤ ((2 : F) ^ C)⁻¹ := pow_15_16_quant_le C
      have hr_15_le : (r : F) * (15 / 16 : F) ^ K ≤ 1 / 128 := by
        calc (r : F) * (15 / 16 : F) ^ K ≤ (r : F) * ((2 : F) ^ C)⁻¹ :=
              mul_le_mul_of_nonneg_left h15_inv (Nat.cast_nonneg r)
          _ ≤ 1 / 128 := hr_inv_le
      have hJ_lo := hQ_lo
      have hQ_to_J := hQ_le_J z
      have hJ_up := hJ_le_Q z
      constructor <;> linarith
    refine ⟨Jtot.width, ⟨Jtot, le_rfl, hzero, hone⟩, hJw, ?_⟩
    calc Jtot.width * Nat.log 2 m ≤ Jtot.width * (6 * Nat.log 2 M) :=
          Nat.mul_le_mul_left _ hlog5_le
      _ = 6 * (Jtot.width * Nat.log 2 M) := by ac_rfl
      _ ≤ 6 * C := Nat.mul_le_mul_left 6 hJw
  · obtain ⟨J, hJw, hcomp⟩ := hasConicalDeg_n (boolInd F f) fun z => by
      dsimp only [boolInd]; split <;> norm_num
    have hzero : ∀ z : Assignment N, f z = false → J.eval z = 0 := fun z hfz => by
      rw [hcomp z]; simp [boolInd, hfz]
    have hone : ∀ z : Assignment N, f z = true → 1 - 1 / 3 ≤ J.eval z ∧ J.eval z ≤ 1 + 1 / 3 :=
      fun z hfz => by rw [hcomp z]; simp [boolInd, hfz]; try norm_num
    have hJw_le : J.width * Nat.log 2 M ≤ C := by
      have h1 : J.width * Nat.log 2 M ≤ N * Nat.log 2 M := Nat.mul_le_mul_right _ hJw
      omega
    refine ⟨J.width, ⟨J, le_rfl, hzero, hone⟩, hJw_le, ?_⟩
    calc J.width * Nat.log 2 m ≤ J.width * (6 * Nat.log 2 M) :=
          Nat.mul_le_mul_left _ hlog5_le
      _ = 6 * (J.width * Nat.log 2 M) := by ac_rfl
      _ ≤ 6 * C := Nat.mul_le_mul_left 6 hJw_le

/-- **GLMWZ Dual-Witness Rank Lower Bound (`glmwz_nonneg_rank_lb_of_dual`):**
Any dual witness `ψ` supported on `f⁻¹(true)` with `1 / 3 * ‖ψ‖₁ < ⟨ψ, f⟩` blocking
width-`d` zero-on-zeros `(1 / 3)`-approximate conical juntas forces
`((d + 1) * Nat.log 2 M) ≤ Nat.log 2 (r + 1) + 8` (and hence exponential nonnegative rank
`r ≥ 2 ^ ((d + 1) * Nat.log 2 M - 8)`) for `liftedFn f (M ^ 5)`. -/
theorem glmwz_nonneg_rank_lb_of_dual {N M d r : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F]
    (hn : 1 ≤ N) (hM : 256 * N ≤ M) {f : Assignment N → Bool}
    (ψ : Assignment N → F)
    (hsupp : ∀ z : Assignment N, f z = false → ψ z = 0)
    (hcubes : ∀ c : Cube N, c.width ≤ d → (∀ z, c.mem z = true → f z = true) →
      dotAssign ψ (c.ind F) ≤ 0)
    (hcorr : (1 / 3 : F) * l1NormAssign ψ < dotAssign ψ (boolInd F f))
    (hrk : HasNonnegRank (commMatrix F (liftedFn f (M ^ 5))) r) :
    (d + 1) * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8 := by
  have hno : ¬ HasZeroOnZerosApproxConicalDeg f (1 / 3 : F) d :=
    dual_witness_blocks_approx_conicalDeg (by norm_num) ψ hsupp hcubes hcorr
  obtain ⟨d', hd', hd'M, _⟩ := glmwz_nonneg_rank_lifting hn hM hrk
  have hgt : d < d' := by
    by_contra hle
    have hle' : d' ≤ d := by omega
    obtain ⟨J, hw, hzero, hone⟩ := hd'
    exact hno ⟨J, Nat.le_trans hw hle', hzero, hone⟩
  calc (d + 1) * Nat.log 2 M ≤ d' * Nat.log 2 M := Nat.mul_le_mul_right _ hgt
    _ ≤ Nat.log 2 (r + 1) + 8 := hd'M

/-- **GLMWZ Upper-Bound Lifting (`glmwz_nonneg_rank_upper_of_conicalDeg`):**
Restates the exact nonnegative-rank upper bound `nonnegRank(M_{f ∘ Ind_m^n}) ≤ (2 * n + 1)^d * m^d`
from `conicalJunta_lift_nonnegRank` for side-by-side lifting comparison. -/
theorem glmwz_nonneg_rank_upper_of_conicalDeg {N m d : Nat} (F : Type) [CommSemiring F]
    [PartialOrder F] [IsOrderedRing F] (hm : 0 < m)
    {f : Assignment N → Bool} (hdeg : HasConicalDeg (boolInd F f) d) :
    HasNonnegRank (commMatrix F (liftedFn f m)) ((2 * N + 1) ^ d * m ^ d) :=
  conicalJunta_lift_nonnegRank F hm hdeg

end PNP.GLMWZRectangleToJuntaCore
