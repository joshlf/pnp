/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fork-Convexity, Composite E-Processes, Test Supermartingales, and Composite Ville Duality

This module formalizes the finite-horizon discrete-time theory of composite e-processes, composite
test supermartingales (`TSM(Pset)`), fork-convex hulls (`Pset^FC`), backward-induction Snell
envelopes, composite Ville inequalities, and the exact `2.0x` unbridgeable separation between
composite e-processes and composite test supermartingales:

1. **Finite-Horizon Filtered Probability Trees (`Section 1`):**
   - `FiniteTreeLaw T` models probability laws on binary paths `Path T := Fin T -> Bool` together
     with exact cylinder prefix probabilities `prefixProb P w`, one-step splitting
     `prefixProb_split`, and the uniform fair-coin law `fairCoinLaw T`.
2. **Fork-Splicing & Fork-Convex Hull `Pset^FC` (`Section 2`):**
   - Defines convex mixtures `convMix`, conditional subtree splicing `forkSplice` (Ramdas, Ruf,
     Larsson, and Koolen 2022, Def. 1), and the inductive fork-convex hull `ForkConvexHull`.
   - Proves exact cylinder formulas `prefixProb_convMix` and `prefixProb_forkSplice`.
3. **Composite Test Supermartingales, Stopping Times, E-Processes, & Composite Ville
   (`Section 3`):**
   - Proves **fork-convex invariance** (`isCompositeTSM_iff_forkConvexHull`): a nonnegative
     process is a test supermartingale for `Pset` if and only if it is a test supermartingale for
     `ForkConvexHull Pset`.
   - Proves finite-horizon **optional stopping** (`optional_stopping_supermartingale`),
     the inclusion `tsm_imp_compositeEProcess`, and the **composite Ville inequality**
     (`composite_ville_inequality`: `P(exists t <= T, E_t >= 1 / alpha) <= alpha`).
4. **Snell Envelopes & Composite Ville / Fork-Convexity Duality (`Section 4`):**
   - Constructs both the single-measure backward-induction Snell envelope `snellEnv P E` and the
     composite Snell envelope `compSnellEnv Pfam E` for finite null families.
   - Proves `composite_eprocess_iff_snell_family` (Ruf, Larsson, Koolen, and Ramdas 2023): a
     nonnegative process `E` is a composite e-process for `Pset` iff every `P in Pset` admits a
     dominating `P`-test supermartingale.
   - Proves `compSnell_attained_in_forkConvexHull` and
     `dominated_by_compositeTSM_iff_eprocess_forkConvexHull`: for any strictly positive finite
     family, `E` is dominated by a single composite test supermartingale iff `E` is a composite
     e-process for the fork-convex hull `ForkConvexHull (Set.range Pfam)`.
5. **Exact `2.0x` Unbridgeable E-Process vs. Test-Supermartingale Separation (`Section 5`):**
   - Constructs a strictly positive 2-step composite null `{sepLaw1, sepLaw2}` and alternative
     `sepAlt` where the optimal composite e-process attains `E_Q[E_2] = 8/3`, whereas EVERY
     composite test supermartingale satisfies `E_Q[M_2] <= 4/3` (attained by `sepTSM`), witnessing
     an exact `2.0x` unbridgeable gap certified by an explicit forked law `sepForkedLaw`.
   - Proves the exchangeability separation on `{0, 1}^2`: exchangeable laws form a convex set that
     is NOT fork-convex (`exchangeable2_not_forkConvex`), yielding an exact `2.0x` (`2` vs. `1`)
     separation (`exchangeable2_eprocess_vs_tsm_two_x`), alongside `decide`-verified exact
     rational arithmetic witnesses.

## Literature & Prior-Art Attribution

- Aaditya Ramdas, Johannes Ruf, Martin Larsson, and Wouter M. Koolen (2022), *Testing
  exchangeability: Fork-convexity, supermartingales and e-processes*, *International Journal of
  Approximate Reasoning* **141**:83-109 (`doi:10.1016/j.ijar.2021.06.017`).
- Johannes Ruf, Martin Larsson, Wouter M. Koolen, and Aaditya Ramdas (2023), *A composite
  generalization of Ville's martingale theorem using e-processes*, *Electronic Journal of
  Probability* **28**:1-21 (`doi:10.1214/23-ejp1019`).
- Aaditya Ramdas, Peter Grunwald, Vladimir Vovk, and Glenn Shafer (2023), *Game-Theoretic
  Statistics and Safe Anytime-Valid Inference*, *Statistical Science* **38**(4):576-601
  (`doi:10.1214/23-sts894`).
- Related Lean 4 formalizations explicitly credited and deducted: `google-deepmind/formal-papers`
  (`EProcess` and single-measure `VilleEProcesses`) and `lividgreen` (`AnytimeValid/Ville`); the
  present module focuses specifically on composite fork-convex hulls, Snell-envelope duality, and
  unbridgeable composite e-process vs. test-supermartingale separations.
-/

set_option autoImplicit false

namespace PNP.ForkConvexCompositeEProcessCore

open scoped BigOperators

/-! ## Section 1: Finite-Horizon Filtered Probability Trees and Cylinder Probabilities -/

/-- A binary outcome trajectory of horizon `T`. -/
abbrev Path (T : ℕ) := Fin T → Bool

/-- A real-valued adapted process indexed by finite binary prefixes `List Bool`. -/
abbrev Process := List Bool → ℝ

/-- A finite-horizon probability law on binary paths `Path T`. -/
structure FiniteTreeLaw (T : ℕ) where
  -- Probability mass assigned to each full trajectory `x : Path T`.
  prob : Path T → ℝ
  -- Every trajectory probability is nonnegative.
  nonneg : ∀ x : Path T, 0 ≤ prob x
  -- Total probability mass across all trajectories equals `1`.
  sum_one : ∑ x : Path T, prob x = 1

/-- The length-`t` binary prefix of a trajectory `x : Path T`. -/
def pathPrefix {T : ℕ} (x : Path T) (t : ℕ) : List Bool :=
  (List.ofFn x).take t

/-- Length of `pathPrefix x t` when `t <= T`. -/
theorem pathPrefix_length {T : ℕ} (x : Path T) {t : ℕ} (ht : t ≤ T) :
    (pathPrefix x t).length = t := by
  simp [pathPrefix, ht]

/-- At time `0`, `pathPrefix x 0` is the empty list `[]`. -/
@[simp] theorem pathPrefix_zero {T : ℕ} (x : Path T) : pathPrefix x 0 = [] := by
  simp [pathPrefix]

/-- At horizon `T`, `pathPrefix x T` recovers `List.ofFn x`. -/
@[simp] theorem pathPrefix_horizon {T : ℕ} (x : Path T) : pathPrefix x T = List.ofFn x := by
  simp [pathPrefix]

/-- Advancing a prefix by one step appends the bit `x ⟨t, ht⟩`. -/
theorem pathPrefix_succ {T : ℕ} (x : Path T) {t : ℕ} (ht : t < T) :
    pathPrefix x (t + 1) = pathPrefix x t ++ [x ⟨t, ht⟩] := by
  unfold pathPrefix
  have hlen : t < (List.ofFn x).length := by simp [ht]
  rw [List.take_succ_eq_append_getElem hlen]
  simp

/-- Taking a shorter prefix of a prefix equals taking the shorter prefix directly. -/
theorem pathPrefix_take {T : ℕ} (x : Path T) {s t : ℕ} (hst : s ≤ t) :
    (pathPrefix x t).take s = pathPrefix x s := by
  simp [pathPrefix, List.take_take, Nat.min_eq_left hst]

/-- Two trajectories with identical `List.ofFn` are equal. -/
theorem path_eq_of_ofFn_eq {T : ℕ} {x y : Path T} (h : List.ofFn x = List.ofFn y) : x = y := by
  funext i
  have hi : (List.ofFn x)[i.val]'(by simp) = (List.ofFn y)[i.val]'(by simp) := by
    simp [h]
  simpa using hi

/-- The cylinder set of all trajectories `x : Path T` matching prefix `w`. -/
def cylinder {T : ℕ} (w : List Bool) : Finset (Path T) :=
  Finset.univ.filter (fun x : Path T => pathPrefix x w.length = w)

/-- Probability mass of the cylinder generated by prefix `w` under `P`. -/
def prefixProb {T : ℕ} (P : FiniteTreeLaw T) (w : List Bool) : ℝ :=
  ∑ x ∈ cylinder (T := T) w, P.prob x

/-- Expectation of a trajectory functional `f : Path T -> ℝ` under `P`. -/
def expect {T : ℕ} (P : FiniteTreeLaw T) (f : Path T → ℝ) : ℝ :=
  ∑ x : Path T, P.prob x * f x

/-- Cylinder probabilities are always nonnegative. -/
theorem prefixProb_nonneg {T : ℕ} (P : FiniteTreeLaw T) (w : List Bool) :
    0 ≤ prefixProb P w :=
  Finset.sum_nonneg (fun x _ => P.nonneg x)

/-- The root cylinder `[]` has probability `1`. -/
@[simp] theorem prefixProb_nil {T : ℕ} (P : FiniteTreeLaw T) :
    prefixProb P [] = 1 := by
  unfold prefixProb cylinder
  simp [P.sum_one]

/-- Every cylinder probability is at most `1`. -/
theorem prefixProb_le_one {T : ℕ} (P : FiniteTreeLaw T) (w : List Bool) :
    prefixProb P w ≤ 1 := by
  unfold prefixProb
  calc ∑ x ∈ cylinder (T := T) w, P.prob x
      ≤ ∑ x : Path T, P.prob x :=
        Finset.sum_le_univ_sum_of_nonneg P.nonneg
    _ = 1 := P.sum_one

/-- Membership in `cylinder (w ++ [b])` characterizes trajectories in `cylinder w` with next bit `b`. -/
theorem mem_cylinder_append_singleton {T : ℕ} {w : List Bool} (hw : w.length < T) (b : Bool)
    (x : Path T) :
    x ∈ cylinder (T := T) (w ++ [b]) ↔
      x ∈ cylinder (T := T) w ∧ x ⟨w.length, hw⟩ = b := by
  simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and, List.length_append,
    List.length_singleton, pathPrefix_succ x hw]
  constructor
  · intro h
    have hlen : (pathPrefix x w.length).length = w.length :=
      pathPrefix_length x (Nat.le_of_lt hw)
    obtain ⟨h1, h2⟩ := List.append_inj h hlen
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- Exact disjoint union splitting of a cylinder at a non-terminal prefix `w`. -/
theorem cylinder_split {T : ℕ} {w : List Bool} (hw : w.length < T) :
    cylinder (T := T) w =
      cylinder (T := T) (w ++ [false]) ∪ cylinder (T := T) (w ++ [true]) := by
  ext x
  simp only [Finset.mem_union, mem_cylinder_append_singleton hw]
  cases h : x ⟨w.length, hw⟩ <;> simp

/-- The two child cylinders `w ++ [false]` and `w ++ [true]` are disjoint. -/
theorem cylinder_children_disjoint {T : ℕ} {w : List Bool} (hw : w.length < T) :
    Disjoint (cylinder (T := T) (w ++ [false])) (cylinder (T := T) (w ++ [true])) := by
  rw [Finset.disjoint_left]
  intro x h0 h1
  rw [mem_cylinder_append_singleton hw] at h0 h1
  have : false = true := h0.2.symm.trans h1.2
  cases this

/-- **One-step probability splitting:** `P(w) = P(w0) + P(w1)` for any prefix `w` of length `< T`. -/
theorem prefixProb_split {T : ℕ} (P : FiniteTreeLaw T) {w : List Bool} (hw : w.length < T) :
    prefixProb P w = prefixProb P (w ++ [false]) + prefixProb P (w ++ [true]) := by
  unfold prefixProb
  rw [cylinder_split hw, Finset.sum_union (cylinder_children_disjoint hw)]

/-- At full horizon `T`, the cylinder of `List.ofFn x` is the singleton `{x}`. -/
theorem cylinder_ofFn {T : ℕ} (x : Path T) :
    cylinder (T := T) (List.ofFn x) = {x} := by
  ext y
  simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and, List.length_ofFn,
    pathPrefix_horizon, Finset.mem_singleton]
  exact ⟨path_eq_of_ofFn_eq, fun h => by rw [h]⟩

/-- At full horizon `T`, `prefixProb P (List.ofFn x) = P.prob x`. -/
theorem prefixProb_ofFn {T : ℕ} (P : FiniteTreeLaw T) (x : Path T) :
    prefixProb P (List.ofFn x) = P.prob x := by
  unfold prefixProb
  rw [cylinder_ofFn, Finset.sum_singleton]

/-- If a parent cylinder has zero mass under `P`, both child cylinders have zero mass. -/
theorem prefixProb_child_eq_zero {T : ℕ} (P : FiniteTreeLaw T) {w : List Bool} (hw : w.length < T)
    (h0 : prefixProb P w = 0) (b : Bool) :
    prefixProb P (w ++ [b]) = 0 := by
  have hsp := prefixProb_split P hw
  have hf := prefixProb_nonneg P (w ++ [false])
  have ht := prefixProb_nonneg P (w ++ [true])
  cases b <;> linarith

/-- Expectation over `Path T` decomposes across all cylinders of length `k <= T`. -/
theorem expect_eq_sum_prefix {T : ℕ} (P : FiniteTreeLaw T) (f : Path T → ℝ) {k : ℕ} (hk : k ≤ T) :
    expect P f =
      ∑ u : Path k, ∑ x ∈ cylinder (T := T) (List.ofFn u), P.prob x * f x := by
  unfold expect
  have hpart :
      (Finset.univ : Finset (Path T)) =
        Finset.univ.biUnion (fun u : Path k => cylinder (T := T) (List.ofFn u)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    refine ⟨fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩, ?_⟩
    simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and, List.length_ofFn]
    apply List.ext_getElem
    · simp [pathPrefix_length x hk]
    · intro i hi1 hi2
      simp [pathPrefix]
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Path k)))
        (fun u : Path k => cylinder (T := T) (List.ofFn u)) := by
    intro u _ v _ huv
    change Disjoint (cylinder (T := T) (List.ofFn u)) (cylinder (T := T) (List.ofFn v))
    rw [Finset.disjoint_left]
    intro x hxu hxv
    simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and, List.length_ofFn] at hxu hxv
    exact huv (path_eq_of_ofFn_eq (hxu.symm.trans hxv))
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]

/-- Expectation of a function that depends only on the length-`k` prefix equals the cylinder sum. -/
theorem expect_adapted_prefix {T : ℕ} (P : FiniteTreeLaw T) (g : List Bool → ℝ) {k : ℕ}
    (hk : k ≤ T) :
    expect P (fun x => g (pathPrefix x k)) =
      ∑ u : Path k, prefixProb P (List.ofFn u) * g (List.ofFn u) := by
  rw [expect_eq_sum_prefix P _ hk]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hcongr :
      ∑ x ∈ cylinder (T := T) (List.ofFn u), P.prob x * g (pathPrefix x k) =
        ∑ x ∈ cylinder (T := T) (List.ofFn u), P.prob x * g (List.ofFn u) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and, List.length_ofFn] at hx
    rw [hx]
  rw [hcongr, ← Finset.sum_mul, prefixProb]

/-- The uniform fair-coin probability law on `Path T`, assigning `(1 / 2) ^ T` to every path. -/
noncomputable def fairCoinLaw (T : ℕ) : FiniteTreeLaw T where
  prob := fun _ => (1 / 2 : ℝ) ^ T
  nonneg := fun _ => by positivity
  sum_one := by
    have hcard : (Finset.univ : Finset (Path T)).card = 2 ^ T := by simp
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow]
    norm_num

/-- Under the uniform fair-coin law `fairCoinLaw T`, every prefix `w` of length `<= T` has
exact cylinder probability `(1 / 2) ^ w.length`. -/
theorem prefixProb_fairCoinLaw (T : ℕ) (w : List Bool) (hw : w.length ≤ T) :
    prefixProb (fairCoinLaw T) w = (1 / 2 : ℝ) ^ w.length := by
  have hcard : (cylinder (T := T) w).card = 2 ^ (T - w.length) := by
    let e : {x : Path T // x ∈ cylinder (T := T) w} ≃ Path (T - w.length) :=
      { toFun := fun x i => x.1 ⟨w.length + i.val, by omega⟩
        invFun := fun tail =>
          ⟨fun j =>
            if hj : j.val < w.length then w[j.val]
            else tail ⟨j.val - w.length, by omega⟩, by
            simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and]
            apply List.ext_getElem
            · simp [pathPrefix_length _ hw]
            · intro i hi1 hi2
              have hiw : i < w.length := by simpa [pathPrefix_length _ hw] using hi1
              simp [pathPrefix, hiw]⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          funext j
          simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          by_cases hj : j.val < w.length
          · simp only [hj, ↓reduceDIte]
            have hget := congrArg (fun l : List Bool => l[j.val]?) hx
            have h1 : (pathPrefix x w.length)[j.val]? = some (x j) := by
              rw [List.getElem?_eq_getElem (by simp [pathPrefix_length x hw, hj])]
              simp [pathPrefix]
            have h2 : w[j.val]? = some w[j.val] := List.getElem?_eq_getElem hj
            rw [h1, h2] at hget
            exact (Option.some.inj hget).symm
          · simp only [hj, ↓reduceDIte]
            congr 1
            apply Fin.ext
            dsimp
            omega
        right_inv := fun tail => by
          funext i
          have hnot : ¬ (w.length + i.val < w.length) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp
          omega }
    have h1 := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_pi] at h1
    simpa [Fintype.card_bool] using h1
  unfold prefixProb fairCoinLaw
  simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (1 / 2 : ℝ) ^ T = (1 / 2 : ℝ) ^ (T - w.length) * (1 / 2 : ℝ) ^ w.length := by
    rw [← pow_add, Nat.sub_add_cancel hw]
  have h1 : (2 : ℝ) ^ (T - w.length) * (1 / 2 : ℝ) ^ (T - w.length) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hpow, ← mul_assoc, h1, one_mul]

/-- The point-mass (Dirac) law concentrated on a single trajectory `x0 : Path T`. -/
def diracLaw {T : ℕ} (x0 : Path T) : FiniteTreeLaw T where
  prob := fun x => if x = x0 then 1 else 0
  nonneg := fun x => by split <;> norm_num
  sum_one := by simp

/-- Expectation under `diracLaw x0` evaluates `f` at `x0`. -/
@[simp] theorem expect_diracLaw {T : ℕ} (x0 : Path T) (f : Path T → ℝ) :
    expect (diracLaw x0) f = f x0 := by
  unfold expect diracLaw
  simp

/-! ## Section 2: Convex Combinations, Fork-Splicing, and the Fork-Convex Hull `Pset^FC` -/

/-- Convex mixture `(1 - lam) * P + lam * Q` of two finite-horizon probability laws. -/
def convMix {T : ℕ} (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (P Q : FiniteTreeLaw T) : FiniteTreeLaw T where
  prob := fun x => (1 - lam) * P.prob x + lam * Q.prob x
  nonneg := fun x => add_nonneg (mul_nonneg (by linarith) (P.nonneg x)) (mul_nonneg h0 (Q.nonneg x))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one, Q.sum_one]
    ring

/-- Cylinder probabilities are affine under `convMix`. -/
theorem prefixProb_convMix {T : ℕ} (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (P Q : FiniteTreeLaw T) (w : List Bool) :
    prefixProb (convMix lam h0 h1 P Q) w =
      (1 - lam) * prefixProb P w + lam * prefixProb Q w := by
  unfold prefixProb convMix
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Conditional subtree splicing `forkSplice P Q u`: agrees with `P` outside cylinder `u`, and
replaces the conditional law inside cylinder `u` by `Q(. | u)` (Ramdas, Ruf, Larsson, and
Koolen 2022, Def. 1). -/
noncomputable def forkSplice {T : ℕ} (P Q : FiniteTreeLaw T) (u : List Bool)
    (_hu : u.length ≤ T) (hQu : 0 < prefixProb Q u) : FiniteTreeLaw T where
  prob := fun x =>
    if x ∈ cylinder (T := T) u then (prefixProb P u / prefixProb Q u) * Q.prob x
    else P.prob x
  nonneg := fun x => by
    split
    · exact mul_nonneg (div_nonneg (prefixProb_nonneg P u) (le_of_lt hQu)) (Q.nonneg x)
    · exact P.nonneg x
  sum_one := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Path T))
      (fun x => x ∈ cylinder (T := T) u)
      (fun x => if x ∈ cylinder (T := T) u then
        (prefixProb P u / prefixProb Q u) * Q.prob x else P.prob x)).symm
    rw [hpart]
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun x : Path T => x ∈ cylinder (T := T) u),
          (if x ∈ cylinder (T := T) u then
            (prefixProb P u / prefixProb Q u) * Q.prob x else P.prob x) =
          prefixProb P u := by
      have hf : Finset.univ.filter (fun x : Path T => x ∈ cylinder (T := T) u) =
          cylinder (T := T) u := by ext x; simp
      rw [hf]
      have hcongr :
          ∑ x ∈ cylinder (T := T) u,
            (if x ∈ cylinder (T := T) u then
              (prefixProb P u / prefixProb Q u) * Q.prob x else P.prob x) =
            ∑ x ∈ cylinder (T := T) u, (prefixProb P u / prefixProb Q u) * Q.prob x :=
        Finset.sum_congr rfl (fun x hx => by simp [hx])
      rw [hcongr, ← Finset.mul_sum, ← prefixProb, div_mul_cancel₀ _ (ne_of_gt hQu)]
    have h2 :
        ∑ x ∈ Finset.univ.filter (fun x : Path T => ¬ x ∈ cylinder (T := T) u),
          (if x ∈ cylinder (T := T) u then
            (prefixProb P u / prefixProb Q u) * Q.prob x else P.prob x) =
          ∑ x ∈ Finset.univ.filter (fun x : Path T => ¬ x ∈ cylinder (T := T) u), P.prob x :=
      Finset.sum_congr rfl (fun x hx => by
        have hnx : x ∉ cylinder (T := T) u := (Finset.mem_filter.mp hx).2
        simp [hnx])
    rw [h1, h2]
    have hP := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Path T))
      (fun x => x ∈ cylinder (T := T) u) P.prob)
    have hf : Finset.univ.filter (fun x : Path T => x ∈ cylinder (T := T) u) =
        cylinder (T := T) u := by ext x; simp
    rw [hf, ← prefixProb, P.sum_one] at hP
    exact hP

/-- Prefix inclusion implies reverse cylinder inclusion: if `u <+: w`, then
`cylinder w ⊆ cylinder u`. -/
theorem cylinder_subset_of_prefix {T : ℕ} {u w : List Bool} (huw : u <+: w) :
    cylinder (T := T) w ⊆ cylinder (T := T) u := by
  intro x hx
  simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨r, rfl⟩ := huw
  have hle : u.length ≤ (u ++ r).length := by simp
  have htake := congrArg (List.take u.length) hx
  rw [pathPrefix_take x hle, List.take_append_of_le_length le_rfl, List.take_length] at htake
  exact htake

/-- If neither `u <+: w` nor `w <+: u`, then `cylinder u` and `cylinder w` are disjoint. -/
theorem cylinder_disjoint_of_incomp {T : ℕ} {u w : List Bool}
    (h1 : ¬ (u <+: w)) (h2 : ¬ (w <+: u)) :
    Disjoint (cylinder (T := T) w) (cylinder (T := T) u) := by
  rw [Finset.disjoint_left]
  intro x hxw hxu
  simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and] at hxw hxu
  by_cases hlen : u.length ≤ w.length
  · apply h1
    have ht := pathPrefix_take x hlen
    rw [hxw, hxu] at ht
    rw [← ht]
    exact List.take_prefix u.length w
  · apply h2
    have hlen' : w.length ≤ u.length := by omega
    have ht := pathPrefix_take x hlen'
    rw [hxu, hxw] at ht
    rw [← ht]
    exact List.take_prefix w.length u

/-- **Fork-splice cylinder formula (inside `u`):** if `u <+: w`, then
`prefixProb (forkSplice P Q u) w = (prefixProb P u / prefixProb Q u) * prefixProb Q w`. -/
theorem prefixProb_forkSplice_of_prefix {T : ℕ} (P Q : FiniteTreeLaw T) (u w : List Bool)
    (hu : u.length ≤ T) (hQu : 0 < prefixProb Q u) (huw : u <+: w) :
    prefixProb (forkSplice P Q u hu hQu) w =
      (prefixProb P u / prefixProb Q u) * prefixProb Q w := by
  change ∑ x ∈ cylinder (T := T) w, (forkSplice P Q u hu hQu).prob x = _
  dsimp only [forkSplice]
  have hsub : cylinder (T := T) w ⊆ cylinder (T := T) u := cylinder_subset_of_prefix huw
  have hcongr :
      ∑ x ∈ cylinder (T := T) w,
        (if x ∈ cylinder (T := T) u then
          (prefixProb P u / prefixProb Q u) * Q.prob x else P.prob x) =
        ∑ x ∈ cylinder (T := T) w, (prefixProb P u / prefixProb Q u) * Q.prob x :=
    Finset.sum_congr rfl (fun x hx => by have hxu := hsub hx; simp [hxu])
  rw [hcongr, ← Finset.mul_sum]
  rfl

/-- **Fork-splice cylinder formula (outside strict extensions of `u`):** if `¬ (u <+: w)` (or even
`w = u`), then `prefixProb (forkSplice P Q u) w = prefixProb P w`. -/
theorem prefixProb_forkSplice_of_not_prefix {T : ℕ} (P Q : FiniteTreeLaw T) (u w : List Bool)
    (hu : u.length ≤ T) (hQu : 0 < prefixProb Q u) (hnot : ¬ (u <+: w)) :
    prefixProb (forkSplice P Q u hu hQu) w = prefixProb P w := by
  by_cases hwu : w <+: u
  · unfold prefixProb forkSplice
    have hsub : cylinder (T := T) u ⊆ cylinder (T := T) w := cylinder_subset_of_prefix hwu
    have hsplit := (Finset.sum_filter_add_sum_filter_not (cylinder (T := T) w)
      (fun x => x ∈ cylinder (T := T) u)
      (fun x => if x ∈ cylinder (T := T) u then
        (prefixProb P u / prefixProb Q u) * Q.prob x else P.prob x)).symm
    rw [hsplit]
    have hf1 : (cylinder (T := T) w).filter (fun x => x ∈ cylinder (T := T) u) =
        cylinder (T := T) u := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    have hpart1 :
        ∑ x ∈ (cylinder (T := T) w).filter (fun x => x ∈ cylinder (T := T) u),
          (if x ∈ cylinder (T := T) u then
            (prefixProb P u / prefixProb Q u) * Q.prob x else P.prob x) =
          prefixProb P u := by
      rw [hf1]
      have hc :
          ∑ x ∈ cylinder (T := T) u,
            (if x ∈ cylinder (T := T) u then
              (prefixProb P u / prefixProb Q u) * Q.prob x else P.prob x) =
            ∑ x ∈ cylinder (T := T) u, (prefixProb P u / prefixProb Q u) * Q.prob x :=
        Finset.sum_congr rfl (fun x hx => by simp [hx])
      rw [hc, ← Finset.mul_sum, ← prefixProb, div_mul_cancel₀ _ (ne_of_gt hQu)]
    have hpart2 :
        ∑ x ∈ (cylinder (T := T) w).filter (fun x => ¬ x ∈ cylinder (T := T) u),
          (if x ∈ cylinder (T := T) u then
            (prefixProb P u / prefixProb Q u) * Q.prob x else P.prob x) =
          ∑ x ∈ (cylinder (T := T) w).filter (fun x => ¬ x ∈ cylinder (T := T) u), P.prob x :=
      Finset.sum_congr rfl (fun x hx => by
        have hnx : x ∉ cylinder (T := T) u := (Finset.mem_filter.mp hx).2
        simp [hnx])
    rw [hpart1, hpart2]
    have hP := Finset.sum_filter_add_sum_filter_not (cylinder (T := T) w)
      (fun x => x ∈ cylinder (T := T) u) P.prob
    rw [hf1] at hP
    exact hP
  · unfold prefixProb forkSplice
    have hdisj := cylinder_disjoint_of_incomp (T := T) hnot hwu
    refine Finset.sum_congr rfl fun x hx => ?_
    have hnx : x ∉ cylinder (T := T) u := Finset.disjoint_left.mp hdisj hx
    simp [hnx]

/-- At the splicing node `u` itself, `forkSplice P Q u` preserves `prefixProb P u`. -/
theorem prefixProb_forkSplice_self {T : ℕ} (P Q : FiniteTreeLaw T) (u : List Bool)
    (hu : u.length ≤ T) (hQu : 0 < prefixProb Q u) :
    prefixProb (forkSplice P Q u hu hQu) u = prefixProb P u := by
  rw [prefixProb_forkSplice_of_prefix P Q u u hu hQu (List.prefix_refl u)]
  exact div_mul_cancel₀ _ (ne_of_gt hQu)

/-- The **fork-convex hull** `ForkConvexHull Pset` (`Pset^FC`, Ramdas, Ruf, Larsson, and
Koolen 2022): smallest set of laws containing `Pset` and closed under convex combinations and
conditional subtree fork-splicing. -/
inductive ForkConvexHull {T : ℕ} (Pset : Set (FiniteTreeLaw T)) : FiniteTreeLaw T → Prop
  | base {P : FiniteTreeLaw T} (hP : P ∈ Pset) : ForkConvexHull Pset P
  | conv {P Q : FiniteTreeLaw T} (hP : ForkConvexHull Pset P) (hQ : ForkConvexHull Pset Q)
      {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
      ForkConvexHull Pset (convMix lam h0 h1 P Q)
  | splice {P Q : FiniteTreeLaw T} (hP : ForkConvexHull Pset P) (hQ : ForkConvexHull Pset Q)
      (u : List Bool) (hu : u.length ≤ T) (hQu : 0 < prefixProb Q u) :
      ForkConvexHull Pset (forkSplice P Q u hu hQu)

/-! ## Section 3: Composite Test Supermartingales, Fork-Convex Invariance, & Composite Ville -/

/-- A process `M` is a nonnegative `P`-supermartingale on horizon `T` if `M w >= 0` for all
`|w| <= T` and `P(w0) M(w0) + P(w1) M(w1) <= P(w) M(w)` for all `|w| < T`. -/
def IsSupermartingale {T : ℕ} (P : FiniteTreeLaw T) (M : Process) : Prop :=
  (∀ w : List Bool, w.length ≤ T → 0 ≤ M w) ∧
  (∀ w : List Bool, w.length < T →
    prefixProb P (w ++ [false]) * M (w ++ [false]) +
      prefixProb P (w ++ [true]) * M (w ++ [true]) ≤ prefixProb P w * M w)

/-- A process `M` is a `P`-test supermartingale if it is a nonnegative `P`-supermartingale with
initial capital `M [] <= 1`. -/
def IsTestSupermartingale {T : ℕ} (P : FiniteTreeLaw T) (M : Process) : Prop :=
  IsSupermartingale P M ∧ M [] ≤ 1

/-- A process `M` is a composite test supermartingale for `Pset` (`M in TSM(Pset)`) if it is a
`P`-test supermartingale simultaneously for every `P in Pset`. -/
def IsCompositeTSM {T : ℕ} (Pset : Set (FiniteTreeLaw T)) (M : Process) : Prop :=
  ∀ P ∈ Pset, IsTestSupermartingale P M

/-- Helper: a supermartingale for both `P` and `Q` is a supermartingale for `convMix`. -/
theorem isSupermartingale_convMix {T : ℕ} {P Q : FiniteTreeLaw T} {M : Process}
    (hP : IsSupermartingale P M) (hQ : IsSupermartingale Q M)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsSupermartingale (convMix lam h0 h1 P Q) M := by
  refine ⟨hP.1, fun w hw => ?_⟩
  rw [prefixProb_convMix, prefixProb_convMix, prefixProb_convMix]
  have hp := mul_le_mul_of_nonneg_left (hP.2 w hw) (by linarith : 0 ≤ 1 - lam)
  have hq := mul_le_mul_of_nonneg_left (hQ.2 w hw) h0
  linarith

/-- Helper: a supermartingale for both `P` and `Q` is a supermartingale for `forkSplice P Q u`. -/
theorem isSupermartingale_forkSplice {T : ℕ} {P Q : FiniteTreeLaw T} {M : Process}
    (hP : IsSupermartingale P M) (hQ : IsSupermartingale Q M)
    (u : List Bool) (hu : u.length ≤ T) (hQu : 0 < prefixProb Q u) :
    IsSupermartingale (forkSplice P Q u hu hQu) M := by
  refine ⟨hP.1, fun w hw => ?_⟩
  by_cases huw : u <+: w
  · have huwf : u <+: w ++ [false] := huw.trans (List.prefix_append w [false])
    have huwt : u <+: w ++ [true] := huw.trans (List.prefix_append w [true])
    rw [prefixProb_forkSplice_of_prefix P Q u w hu hQu huw,
      prefixProb_forkSplice_of_prefix P Q u (w ++ [false]) hu hQu huwf,
      prefixProb_forkSplice_of_prefix P Q u (w ++ [true]) hu hQu huwt]
    have hc : 0 ≤ prefixProb P u / prefixProb Q u :=
      div_nonneg (prefixProb_nonneg P u) (le_of_lt hQu)
    have hq := mul_le_mul_of_nonneg_left (hQ.2 w hw) hc
    linarith
  · have hchild : ∀ b : Bool,
        prefixProb (forkSplice P Q u hu hQu) (w ++ [b]) = prefixProb P (w ++ [b]) := by
      intro b
      by_cases hcb : u <+: w ++ [b]
      · have hlen : u.length ≤ w.length + 1 := by
          have := hcb.length_le; simpa using this
        have heq : u = w ++ [b] := by
          by_cases hlt : u.length ≤ w.length
          · exfalso
            apply huw
            obtain ⟨r, hr⟩ := hcb
            have ht := congrArg (List.take u.length) hr
            rw [List.take_append_of_le_length le_rfl, List.take_length,
              List.take_append_of_le_length hlt] at ht
            rw [ht]
            exact List.take_prefix u.length w
          · have hlen_eq : u.length = (w ++ [b]).length := by simp; omega
            obtain ⟨r, hr⟩ := hcb
            have hr0 : r = [] := by
              have hlenr : u.length + r.length = (w ++ [b]).length := by
                rw [← List.length_append, hr]
              have : r.length = 0 := by omega
              exact List.eq_nil_of_length_eq_zero this
            rw [hr0, List.append_nil] at hr
            exact hr
        rw [← heq]
        exact prefixProb_forkSplice_self P Q u hu hQu
      · exact prefixProb_forkSplice_of_not_prefix P Q u (w ++ [b]) hu hQu hcb
    rw [prefixProb_forkSplice_of_not_prefix P Q u w hu hQu huw, hchild false, hchild true]
    exact hP.2 w hw

/-- **Fork-Convex Invariance Theorem (`isCompositeTSM_iff_forkConvexHull`, RRLK '22):**
A process `M` is a composite test supermartingale for `Pset` if and only if it is a composite test
supermartingale for the entire fork-convex hull `ForkConvexHull Pset`. -/
theorem isCompositeTSM_iff_forkConvexHull {T : ℕ} (Pset : Set (FiniteTreeLaw T)) (M : Process) :
    IsCompositeTSM Pset M ↔ IsCompositeTSM (ForkConvexHull Pset) M := by
  constructor
  · intro hM R hR
    induction hR with
    | base hP => exact hM _ hP
    | conv _ _ h0 h1 ihP ihQ =>
        exact ⟨isSupermartingale_convMix ihP.1 ihQ.1 h0 h1, ihP.2⟩
    | splice _ _ u hu hQu ihP ihQ =>
        exact ⟨isSupermartingale_forkSplice ihP.1 ihQ.1 u hu hQu, ihP.2⟩
  · intro hFC P hP
    exact hFC P (ForkConvexHull.base hP)

/-- An adapted finite-horizon stopping time on binary paths `Path T`. -/
structure StoppingTime (T : ℕ) where
  -- Stopping step `tau(x) <= T`.
  time : Path T → ℕ
  -- Stopping occurs at or before horizon `T`.
  le_horizon : ∀ x : Path T, time x ≤ T
  -- Adaptedness: if `x` and `y` agree up to `tau(x)`, then `tau(y) = tau(x)`.
  adapted : ∀ x y : Path T, pathPrefix x (time x) = pathPrefix y (time x) → time y = time x

/-- Value of process `E` stopped at stopping time `tau`: `E_{tau(x)}(x)`. -/
def stoppedVal {T : ℕ} (E : Process) (τ : StoppingTime T) (x : Path T) : ℝ :=
  E (pathPrefix x (τ.time x))

/-- Deterministic constant stopping time `tau(x) = t` for `t <= T`. -/
def constStoppingTime {T : ℕ} (t : ℕ) (ht : t ≤ T) : StoppingTime T where
  time := fun _ => t
  le_horizon := fun _ => ht
  adapted := fun _ _ _ => rfl

/-- Truncating a stopping time `tau` at horizon `k <= T` yields an adapted stopping time
`min (tau x) k`. -/
def truncStoppingTime {T : ℕ} (τ : StoppingTime T) (k : ℕ) (hk : k ≤ T) : StoppingTime T where
  time := fun x => min (τ.time x) k
  le_horizon := fun x => le_trans (Nat.min_le_right _ _) hk
  adapted := fun x y hxy => by
    by_cases hxk : τ.time x ≤ k
    · have hmin : min (τ.time x) k = τ.time x := Nat.min_eq_left hxk
      rw [hmin] at hxy ⊢
      have hy := τ.adapted x y hxy
      rw [hy, Nat.min_eq_left hxk]
    · have hmin : min (τ.time x) k = k := Nat.min_eq_right (by omega)
      rw [hmin] at hxy ⊢
      by_cases hyk : τ.time y ≤ k
      · exfalso
        have htake := congrArg (List.take (τ.time y)) hxy
        rw [pathPrefix_take x hyk, pathPrefix_take y hyk] at htake
        have hx := τ.adapted y x htake.symm
        omega
      · exact Nat.min_eq_right (by omega)

/-- Helper: adaptedness implies that if `x, y` share the same length-`k` prefix, then
when `tau x <= k`, `tau y = tau x`. -/
theorem stoppingTime_prefix_const {T : ℕ} (τ : StoppingTime T) {k : ℕ} {x y : Path T}
    (hxy : pathPrefix x k = pathPrefix y k) (hx : τ.time x ≤ k) :
    τ.time y = τ.time x := by
  have ht := congrArg (List.take (τ.time x)) hxy
  rw [pathPrefix_take x hx, pathPrefix_take y hx] at ht
  exact τ.adapted x y ht

/-- One-step backward monotonicity of a supermartingale under truncated stopping times. -/
theorem expect_stoppedVal_trunc_step {T : ℕ} {P : FiniteTreeLaw T} {M : Process}
    (hM : IsSupermartingale P M) (τ : StoppingTime T) {k : ℕ} (hk : k < T) :
    expect P (stoppedVal M (truncStoppingTime τ (k + 1) hk)) ≤
      expect P (stoppedVal M (truncStoppingTime τ k (Nat.le_of_lt hk))) := by
  rw [expect_eq_sum_prefix P _ (Nat.le_of_lt hk), expect_eq_sum_prefix P _ (Nat.le_of_lt hk)]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hne : (cylinder (T := T) (List.ofFn u)).Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hx0_pref : pathPrefix x0 k = List.ofFn u := by
      simpa [cylinder] using hx0
    by_cases hstop : τ.time x0 ≤ k
    · refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
      have hx_pref : pathPrefix x k = List.ofFn u := by simpa [cylinder] using hx
      have htx : τ.time x = τ.time x0 :=
        stoppingTime_prefix_const τ (hx0_pref.trans hx_pref.symm) hstop
      have hm1 : min (τ.time x) (k + 1) = τ.time x0 := by omega
      have hm0 : min (τ.time x) k = τ.time x0 := by omega
      simp [stoppedVal, truncStoppingTime, hm1, hm0]
    · have hall : ∀ x ∈ cylinder (T := T) (List.ofFn u), k + 1 ≤ τ.time x := by
        intro x hx
        by_contra hlt
        have hxle : τ.time x ≤ k := by omega
        have hx_pref : pathPrefix x k = List.ofFn u := by simpa [cylinder] using hx
        have heq := stoppingTime_prefix_const τ (hx_pref.trans hx0_pref.symm) hxle
        omega
      have hwlen : (List.ofFn u).length < T := by simp [hk]
      have h_rhs :
          ∑ x ∈ cylinder (T := T) (List.ofFn u),
            P.prob x * stoppedVal M (truncStoppingTime τ k (Nat.le_of_lt hk)) x =
            prefixProb P (List.ofFn u) * M (List.ofFn u) := by
        have hc :
            ∑ x ∈ cylinder (T := T) (List.ofFn u),
              P.prob x * stoppedVal M (truncStoppingTime τ k (Nat.le_of_lt hk)) x =
              ∑ x ∈ cylinder (T := T) (List.ofFn u), P.prob x * M (List.ofFn u) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hkx : min (τ.time x) k = k := Nat.min_eq_right (by have := hall x hx; omega)
          have hpx : pathPrefix x k = List.ofFn u := by simpa [cylinder] using hx
          simp [stoppedVal, truncStoppingTime, hkx, hpx]
        rw [hc, ← Finset.sum_mul, prefixProb]
      have h_lhs :
          ∑ x ∈ cylinder (T := T) (List.ofFn u),
            P.prob x * stoppedVal M (truncStoppingTime τ (k + 1) hk) x =
            prefixProb P (List.ofFn u ++ [false]) * M (List.ofFn u ++ [false]) +
              prefixProb P (List.ofFn u ++ [true]) * M (List.ofFn u ++ [true]) := by
        rw [cylinder_split hwlen, Finset.sum_union (cylinder_children_disjoint hwlen)]
        have hbranch : ∀ b : Bool,
            ∑ x ∈ cylinder (T := T) (List.ofFn u ++ [b]),
              P.prob x * stoppedVal M (truncStoppingTime τ (k + 1) hk) x =
              prefixProb P (List.ofFn u ++ [b]) * M (List.ofFn u ++ [b]) := by
          intro b
          have hc :
              ∑ x ∈ cylinder (T := T) (List.ofFn u ++ [b]),
                P.prob x * stoppedVal M (truncStoppingTime τ (k + 1) hk) x =
                ∑ x ∈ cylinder (T := T) (List.ofFn u ++ [b]),
                  P.prob x * M (List.ofFn u ++ [b]) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hmem := (mem_cylinder_append_singleton hwlen b x).mp hx
            have hkx : min (τ.time x) (k + 1) = k + 1 := Nat.min_eq_right (hall x hmem.1)
            have hpx : pathPrefix x (k + 1) = List.ofFn u ++ [b] := by
              have hlen : (List.ofFn u ++ [b]).length = k + 1 := by simp
              have hf : pathPrefix x (List.ofFn u ++ [b]).length = List.ofFn u ++ [b] := by
                simpa [cylinder] using hx
              rwa [hlen] at hf
            simp [stoppedVal, truncStoppingTime, hkx, hpx]
          rw [hc, ← Finset.sum_mul, prefixProb]
        rw [hbranch false, hbranch true]
      rw [h_lhs, h_rhs]
      exact hM.2 (List.ofFn u) hwlen
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- **Optional Stopping Theorem for Finite-Horizon Supermartingales:**
For every `P`-supermartingale `M` and every adapted stopping time `tau`,
`E_P[M_{tau}] <= M []`. -/
theorem optional_stopping_supermartingale {T : ℕ} {P : FiniteTreeLaw T} {M : Process}
    (hM : IsSupermartingale P M) (τ : StoppingTime T) :
    expect P (stoppedVal M τ) ≤ M [] := by
  have hind : ∀ k (hk : k ≤ T),
      expect P (stoppedVal M (truncStoppingTime τ k hk)) ≤ M [] := by
    intro k
    induction k with
    | zero =>
        intro hk
        have h0 : expect P (stoppedVal M (truncStoppingTime τ 0 hk)) = M [] := by
          unfold expect stoppedVal truncStoppingTime
          simp [← Finset.sum_mul, P.sum_one]
        exact le_of_eq h0
    | succ k ih =>
        intro hk
        exact le_trans (expect_stoppedVal_trunc_step hM τ hk) (ih (Nat.le_of_lt hk))
  have hT : expect P (stoppedVal M τ) =
      expect P (stoppedVal M (truncStoppingTime τ T le_rfl)) := by
    unfold expect
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [stoppedVal, truncStoppingTime]
    rw [Nat.min_eq_left (τ.le_horizon x)]
  rw [hT]
  exact hind T le_rfl

/-- A nonnegative process `E` is a **composite e-process** for `Pset` (`E in EProc(Pset)`) if
`E_P[E_tau] <= 1` for every `P in Pset` and every adapted stopping time `tau`. -/
def IsCompositeEProcess {T : ℕ} (Pset : Set (FiniteTreeLaw T)) (E : Process) : Prop :=
  (∀ w : List Bool, w.length ≤ T → 0 ≤ E w) ∧
  (∀ P ∈ Pset, ∀ τ : StoppingTime T, expect P (stoppedVal E τ) ≤ 1)

/-- Every composite test supermartingale is a composite e-process. -/
theorem tsm_imp_compositeEProcess {T : ℕ} {Pset : Set (FiniteTreeLaw T)} {M : Process}
    (hM : IsCompositeTSM Pset M) (hne : Pset.Nonempty) :
    IsCompositeEProcess Pset M := by
  obtain ⟨P0, hP0⟩ := hne
  refine ⟨(hM P0 hP0).1.1, fun P hP τ => ?_⟩
  exact le_trans (optional_stopping_supermartingale (hM P hP).1 τ) (hM P hP).2

/-- Composite e-processes are preserved under taking convex mixtures of null laws. -/
theorem compositeEProcess_convMix {T : ℕ} {Pset : Set (FiniteTreeLaw T)} {E : Process}
    (hE : IsCompositeEProcess Pset E) {P Q : FiniteTreeLaw T} (hP : P ∈ Pset) (hQ : Q ∈ Pset)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (τ : StoppingTime T) :
    expect (convMix lam h0 h1 P Q) (stoppedVal E τ) ≤ 1 := by
  unfold expect convMix
  have hsplit :
      ∑ x : Path T, ((1 - lam) * P.prob x + lam * Q.prob x) * stoppedVal E τ x =
        (1 - lam) * expect P (stoppedVal E τ) + lam * expect Q (stoppedVal E τ) := by
    unfold expect
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit]
  have h1' := mul_le_mul_of_nonneg_left (hE.2 P hP τ) (by linarith : 0 ≤ 1 - lam)
  have h2' := mul_le_mul_of_nonneg_left (hE.2 Q hQ τ) h0
  linarith

open Classical in
/-- First hitting time: smallest `t <= T` with `c <= E (pathPrefix x t)`, else `T`. -/
noncomputable def firstHitNat {T : ℕ} (E : Process) (c : ℝ) (x : Path T) : ℕ :=
  if h : ∃ t ≤ T, c ≤ E (pathPrefix x t) then Nat.find h else T

open Classical in
/-- `firstHitNat E c x <= T`. -/
theorem firstHitNat_le {T : ℕ} (E : Process) (c : ℝ) (x : Path T) :
    firstHitNat E c x ≤ T := by
  unfold firstHitNat
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

open Classical in
/-- `firstHitNat` is an adapted `StoppingTime T`. -/
noncomputable def hittingStoppingTime {T : ℕ} (E : Process) (c : ℝ) : StoppingTime T where
  time := firstHitNat E c
  le_horizon := firstHitNat_le E c
  adapted := fun x y hxy => by
    unfold firstHitNat at hxy ⊢
    by_cases hx : ∃ t ≤ T, c ≤ E (pathPrefix x t)
    · simp only [hx, ↓reduceDIte] at hxy ⊢
      have ht0_spec := Nat.find_spec hx
      have hmin : ∀ s < Nat.find hx, ¬ (s ≤ T ∧ c ≤ E (pathPrefix x s)) :=
        fun s hs => Nat.find_min hx hs
      have hcy : c ≤ E (pathPrefix y (Nat.find hx)) := by
        rw [← hxy]
        exact ht0_spec.2
      have hy : ∃ t ≤ T, c ≤ E (pathPrefix y t) := ⟨Nat.find hx, ht0_spec.1, hcy⟩
      simp only [hy, ↓reduceDIte]
      apply le_antisymm
      · exact Nat.find_min' hy ⟨ht0_spec.1, hcy⟩
      · by_contra hlt
        push Not at hlt
        have hs_spec := Nat.find_spec hy
        have hsp : pathPrefix x (Nat.find hy) = pathPrefix y (Nat.find hy) := by
          have := congrArg (List.take (Nat.find hy)) hxy
          rwa [pathPrefix_take x (Nat.le_of_lt hlt),
            pathPrefix_take y (Nat.le_of_lt hlt)] at this
        have hcx : c ≤ E (pathPrefix x (Nat.find hy)) := by
          rw [hsp]
          exact hs_spec.2
        exact hmin (Nat.find hy) hlt ⟨hs_spec.1, hcx⟩
    · simp only [hx, ↓reduceDIte] at hxy ⊢
      have hy : ¬ ∃ t ≤ T, c ≤ E (pathPrefix y t) := by
        rintro ⟨t, ht, hct⟩
        have htp : pathPrefix x t = pathPrefix y t := by
          have := congrArg (List.take t) hxy
          rwa [pathPrefix_take x ht, pathPrefix_take y ht] at this
        have hcx : c ≤ E (pathPrefix x t) := by rw [htp]; exact hct
        exact hx ⟨t, ht, hcx⟩
      simp [hy]

open Classical in
/-- **Composite Ville Inequality (`composite_ville_inequality`, RLKR '23 / RGVS '23):**
For any composite e-process `E` for `Pset`, any `P in Pset`, and any threshold `c > 0`,
the `P`-probability that `E` ever reaches `c` up to horizon `T` is at most `1 / c`. -/
theorem composite_ville_inequality {T : ℕ} {Pset : Set (FiniteTreeLaw T)} {E : Process}
    (hE : IsCompositeEProcess Pset E) {P : FiniteTreeLaw T} (hP : P ∈ Pset) {c : ℝ} (hc : 0 < c) :
    ∑ x ∈ Finset.univ.filter (fun x : Path T => ∃ t ≤ T, c ≤ E (pathPrefix x t)), P.prob x ≤
      1 / c := by
  let τ := hittingStoppingTime (T := T) E c
  let S := Finset.univ.filter (fun x : Path T => ∃ t ≤ T, c ≤ E (pathPrefix x t))
  have hmarkov :
      c * ∑ x ∈ S, P.prob x ≤ expect P (stoppedVal E τ) := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ S, c * P.prob x
        ≤ ∑ x ∈ S, P.prob x * stoppedVal E τ x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hex : ∃ t ≤ T, c ≤ E (pathPrefix x t) := (Finset.mem_filter.mp hx).2
          have hhit : c ≤ stoppedVal E τ x := by
            unfold stoppedVal τ hittingStoppingTime firstHitNat
            simp only [hex, ↓reduceDIte]
            exact (Nat.find_spec hex).2
          rw [mul_comm c]
          exact mul_le_mul_of_nonneg_left hhit (P.nonneg x)
      _ ≤ ∑ x : Path T, P.prob x * stoppedVal E τ x := by
          refine Finset.sum_le_univ_sum_of_nonneg fun x => ?_
          exact mul_nonneg (P.nonneg x)
            (hE.1 (pathPrefix x (τ.time x))
              (by rw [pathPrefix_length x (τ.le_horizon x)]; exact τ.le_horizon x))
  have h1 : expect P (stoppedVal E τ) ≤ 1 := hE.2 P hP τ
  rw [le_div_iff₀ hc, mul_comm]
  exact le_trans hmarkov h1

open Classical in
/-- Equivalent level-`alpha` form of the composite Ville inequality: for `0 < alpha`,
`P(exists t <= T, E_t >= 1 / alpha) <= alpha`. -/
theorem composite_ville_level_alpha {T : ℕ} {Pset : Set (FiniteTreeLaw T)} {E : Process}
    (hE : IsCompositeEProcess Pset E) {P : FiniteTreeLaw T} (hP : P ∈ Pset)
    {α : ℝ} (hα : 0 < α) :
    ∑ x ∈ Finset.univ.filter (fun x : Path T => ∃ t ≤ T, 1 / α ≤ E (pathPrefix x t)), P.prob x ≤
      α := by
  have h := composite_ville_inequality hE hP (one_div_pos.mpr hα)
  simpa [one_div_one_div] using h

/-! ## Section 4: Backward-Induction Snell Envelopes and Composite Ville / Fork-Convex Duality -/

/-- Conditional expectation `E_P[f(w, X_{t+1}) | F_t = w]` (defined as `0` if `P(w) = 0`). -/
noncomputable def condExp {T : ℕ} (P : FiniteTreeLaw T) (f : Process) (w : List Bool) : ℝ :=
  if prefixProb P w = 0 then 0
  else (prefixProb P (w ++ [false]) * f (w ++ [false]) +
        prefixProb P (w ++ [true]) * f (w ++ [true])) / prefixProb P w

/-- Identity `P(w) * condExp P f w = P(w0) f(w0) + P(w1) f(w1)` for any prefix `w` of length `< T`. -/
theorem prefixProb_mul_condExp {T : ℕ} (P : FiniteTreeLaw T) (f : Process)
    {w : List Bool} (hw : w.length < T) :
    prefixProb P w * condExp P f w =
      prefixProb P (w ++ [false]) * f (w ++ [false]) +
        prefixProb P (w ++ [true]) * f (w ++ [true]) := by
  unfold condExp
  split_ifs with h0
  · rw [prefixProb_child_eq_zero P hw h0 false, prefixProb_child_eq_zero P hw h0 true]
    simp [h0]
  · exact mul_div_cancel₀ _ h0

/-- Backward-induction auxiliary Snell envelope with `rem` steps remaining to horizon `T`. -/
noncomputable def snellEnvAux {T : ℕ} (P : FiniteTreeLaw T) (E : Process) : ℕ → List Bool → ℝ
  | 0, w => E w
  | rem + 1, w => max (E w) (condExp P (snellEnvAux P E rem) w)

/-- Single-measure upper **Snell envelope** of process `E` under `P` on horizon `T`. -/
noncomputable def snellEnv {T : ℕ} (P : FiniteTreeLaw T) (E : Process) (w : List Bool) : ℝ :=
  snellEnvAux P E (T - w.length) w

/-- `snellEnv P E` dominates `E` pointwise at every prefix `|w| <= T`. -/
theorem le_snellEnv {T : ℕ} (P : FiniteTreeLaw T) (E : Process) {w : List Bool}
    (_hw : w.length ≤ T) :
    E w ≤ snellEnv P E w := by
  unfold snellEnv
  cases T - w.length with
  | zero => exact le_rfl
  | succ _ => exact le_max_left _ _

/-- `snellEnvAux` is nonnegative whenever `E` is nonnegative on prefixes of length `<= T`. -/
private theorem snellEnvAux_nonneg {T : ℕ} (P : FiniteTreeLaw T) {E : Process}
    (hE : ∀ w : List Bool, w.length ≤ T → 0 ≤ E w) :
    ∀ (rem : ℕ) (w : List Bool), w.length + rem ≤ T → 0 ≤ snellEnvAux P E rem w
  | 0, w, hw => hE w (by omega)
  | _ + 1, w, hw => le_trans (hE w (by omega)) (le_max_left _ _)

/-- The Snell envelope `snellEnv P E` is a nonnegative `P`-supermartingale. -/
theorem snellEnv_isSupermartingale {T : ℕ} (P : FiniteTreeLaw T) {E : Process}
    (hE : ∀ w : List Bool, w.length ≤ T → 0 ≤ E w) :
    IsSupermartingale P (snellEnv P E) := by
  refine ⟨fun w hw => snellEnvAux_nonneg P hE (T - w.length) w (by omega), fun w hw => ?_⟩
  have hrem : T - w.length = (T - (w.length + 1)) + 1 := by omega
  have hcf : T - (w ++ [false]).length = T - (w.length + 1) := by simp
  have hct : T - (w ++ [true]).length = T - (w.length + 1) := by simp
  unfold snellEnv
  rw [hcf, hct, hrem]
  change prefixProb P (w ++ [false]) * snellEnvAux P E (T - (w.length + 1)) (w ++ [false]) +
      prefixProb P (w ++ [true]) * snellEnvAux P E (T - (w.length + 1)) (w ++ [true]) ≤
    prefixProb P w * max (E w) (condExp P (snellEnvAux P E (T - (w.length + 1))) w)
  rw [← prefixProb_mul_condExp P (snellEnvAux P E (T - (w.length + 1))) hw]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (prefixProb_nonneg P w)

/-- **Minimality of the Snell Envelope:** `snellEnv P E` is the pointwise least `P`-supermartingale
dominating `E`. -/
theorem snellEnv_le_of_isSupermartingale {T : ℕ} {P : FiniteTreeLaw T} {E M : Process}
    (hM : IsSupermartingale P M) (hEM : ∀ w : List Bool, w.length ≤ T → E w ≤ M w) :
    ∀ (w : List Bool), w.length ≤ T → snellEnv P E w ≤ M w := by
  have hind : ∀ (rem : ℕ) (w : List Bool), w.length + rem = T →
      snellEnvAux P E rem w ≤ M w := by
    intro rem
    induction rem with
    | zero =>
        intro w hw
        exact hEM w (by omega)
    | succ rem ih =>
        intro w hw
        unfold snellEnvAux
        refine max_le (hEM w (by omega)) ?_
        unfold condExp
        split_ifs with h0
        · exact hM.1 w (by omega)
        · have hpos : 0 < prefixProb P w := lt_of_le_of_ne (prefixProb_nonneg P w) (Ne.symm h0)
          rw [div_le_iff₀ hpos]
          have hf := ih (w ++ [false]) (by simp; omega)
          have ht := ih (w ++ [true]) (by simp; omega)
          have h1 := mul_le_mul_of_nonneg_left hf (prefixProb_nonneg P (w ++ [false]))
          have h2 := mul_le_mul_of_nonneg_left ht (prefixProb_nonneg P (w ++ [true]))
          have h3 := hM.2 w (by omega)
          linarith
  intro w hw
  unfold snellEnv
  exact hind (T - w.length) w (by omega)

/-- Existence witness that `snellEnv P E` matches `E` at horizon `T`. -/
private theorem snellStop_exists {T : ℕ} (P : FiniteTreeLaw T) (E : Process) (x : Path T) :
    ∃ t ≤ T, snellEnv P E (pathPrefix x t) = E (pathPrefix x t) :=
  ⟨T, le_rfl, by simp [snellEnv, snellEnvAux]⟩

open Classical in
/-- Optimal stopping step attaining the Snell envelope: first `t <= T` where
`snellEnv P E (pathPrefix x t) = E (pathPrefix x t)`. -/
noncomputable def snellStopNat {T : ℕ} (P : FiniteTreeLaw T) (E : Process) (x : Path T) : ℕ :=
  Nat.find (snellStop_exists P E x)

open Classical in
/-- `snellStopNat` is an adapted stopping time `StoppingTime T`. -/
noncomputable def snellStoppingTime {T : ℕ} (P : FiniteTreeLaw T) (E : Process) : StoppingTime T where
  time := snellStopNat P E
  le_horizon := fun x => (Nat.find_spec (snellStop_exists P E x)).1
  adapted := fun x y hxy => by
    unfold snellStopNat at hxy ⊢
    have ht0 := Nat.find_spec (snellStop_exists P E x)
    have hey :
        snellEnv P E (pathPrefix y (Nat.find (snellStop_exists P E x))) =
          E (pathPrefix y (Nat.find (snellStop_exists P E x))) := by
      rw [← hxy]
      exact ht0.2
    apply le_antisymm
    · exact Nat.find_min' (snellStop_exists P E y) ⟨ht0.1, hey⟩
    · by_contra hlt
      push Not at hlt
      have hs := Nat.find_spec (snellStop_exists P E y)
      have hsp :
          pathPrefix x (Nat.find (snellStop_exists P E y)) =
            pathPrefix y (Nat.find (snellStop_exists P E y)) := by
        have := congrArg (List.take (Nat.find (snellStop_exists P E y))) hxy
        rwa [pathPrefix_take x (Nat.le_of_lt hlt),
          pathPrefix_take y (Nat.le_of_lt hlt)] at this
      have hex :
          snellEnv P E (pathPrefix x (Nat.find (snellStop_exists P E y))) =
            E (pathPrefix x (Nat.find (snellStop_exists P E y))) := by
        rw [hsp]
        exact hs.2
      exact Nat.find_min (snellStop_exists P E x) hlt ⟨hs.1, hex⟩

open Classical in
/-- Helper: on any cylinder `w` of length `T - rem` where `snellStop` has not stopped strictly
before `|w|`, the expected stopped value over `cylinder w` equals `P(w) * snellEnv P E w`. -/
private theorem snellEnv_cylinder_attained {T : ℕ} (P : FiniteTreeLaw T) (E : Process) :
    ∀ (rem : ℕ) (w : List Bool), w.length + rem = T →
      (∀ s < w.length, snellEnv P E (w.take s) ≠ E (w.take s)) →
      ∑ x ∈ cylinder (T := T) w, P.prob x * stoppedVal E (snellStoppingTime P E) x =
        prefixProb P w * snellEnv P E w := by
  intro rem
  induction rem with
  | zero =>
      intro w hw hnostop
      have hlen : w.length = T := by omega
      have hval : snellEnv P E w = E w := by simp [snellEnv, hlen, snellEnvAux]
      rw [hval]
      have hc :
          ∑ x ∈ cylinder (T := T) w, P.prob x * stoppedVal E (snellStoppingTime P E) x =
            ∑ x ∈ cylinder (T := T) w, P.prob x * E w := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hpx : pathPrefix x T = w := by simpa [cylinder, hlen] using hx
        have htau : (snellStoppingTime P E).time x = T := by
          apply le_antisymm ((snellStoppingTime P E).le_horizon x)
          by_contra hlt
          push Not at hlt
          have hs := (Nat.find_spec (snellStop_exists P E x)).2
          have htake : w.take ((snellStoppingTime P E).time x) =
              pathPrefix x ((snellStoppingTime P E).time x) := by
            rw [← hpx, pathPrefix_take x (Nat.le_of_lt hlt)]
          exact hnostop ((snellStoppingTime P E).time x) (by omega)
            (by rw [htake]; exact hs)
        dsimp only [stoppedVal]
        rw [htau, hpx]
      rw [hc, ← Finset.sum_mul, prefixProb]
  | succ rem ih =>
      intro w hw hnostop
      have hltT : w.length < T := by omega
      by_cases hnow : snellEnv P E w = E w
      · have hc :
            ∑ x ∈ cylinder (T := T) w, P.prob x * stoppedVal E (snellStoppingTime P E) x =
              ∑ x ∈ cylinder (T := T) w, P.prob x * E w := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hpx : pathPrefix x w.length = w := by simpa [cylinder] using hx
          have htau : (snellStoppingTime P E).time x = w.length := by
            apply le_antisymm
            · exact Nat.find_min' (snellStop_exists P E x)
                ⟨Nat.le_of_lt hltT, by rw [hpx]; exact hnow⟩
            · by_contra hlt
              push Not at hlt
              have hs := (Nat.find_spec (snellStop_exists P E x)).2
              have htake : w.take ((snellStoppingTime P E).time x) =
                  pathPrefix x ((snellStoppingTime P E).time x) := by
                rw [← hpx, pathPrefix_take x (Nat.le_of_lt hlt)]
              exact hnostop ((snellStoppingTime P E).time x) hlt (by rw [htake]; exact hs)
          dsimp only [stoppedVal]
          rw [htau, hpx]
        rw [hc, ← Finset.sum_mul, ← prefixProb, hnow]
      · have hsnell_eq :
            snellEnv P E w = condExp P (snellEnv P E) w := by
          have hrem : T - w.length = rem + 1 := by omega
          have hcf : T - (w ++ [false]).length = rem := by simp; omega
          have hct : T - (w ++ [true]).length = rem := by simp; omega
          have hcond_eq :
              condExp P (snellEnvAux P E rem) w = condExp P (snellEnv P E) w := by
            unfold condExp
            dsimp only [snellEnv]
            rw [hcf, hct]
          have hmax : snellEnv P E w = max (E w) (condExp P (snellEnv P E) w) := by
            change snellEnvAux P E (T - w.length) w = _
            rw [hrem, snellEnvAux, hcond_eq]
          rcases max_choice (E w) (condExp P (snellEnv P E) w) with hm | hm
          · exact absurd (hmax.trans hm) hnow
          · exact hmax.trans hm
        rw [cylinder_split hltT, Finset.sum_union (cylinder_children_disjoint hltT)]
        have hnostop_child : ∀ b : Bool, ∀ s < (w ++ [b]).length,
            snellEnv P E ((w ++ [b]).take s) ≠ E ((w ++ [b]).take s) := by
          intro b s hs
          simp only [List.length_append, List.length_singleton] at hs
          by_cases hslt : s < w.length
          · rw [List.take_append_of_le_length (Nat.le_of_lt hslt)]
            exact hnostop s hslt
          · have hseq : s = w.length := by omega
            rw [hseq, List.take_append_of_le_length le_rfl, List.take_length]
            exact hnow
        rw [ih (w ++ [false]) (by simp; omega) (hnostop_child false),
          ih (w ++ [true]) (by simp; omega) (hnostop_child true),
          hsnell_eq, prefixProb_mul_condExp P (snellEnv P E) hltT]

open Classical in
/-- **Snell Envelope Attainment:** `snellEnv P E [] = E_P[E_{snellStoppingTime P E}]`. -/
theorem snellEnv_attained {T : ℕ} (P : FiniteTreeLaw T) (E : Process) :
    expect P (stoppedVal E (snellStoppingTime P E)) = snellEnv P E [] := by
  have h := snellEnv_cylinder_attained P E T [] (by simp) (fun s hs => by simp at hs)
  have hcyl : cylinder (T := T) [] = Finset.univ := by ext x; simp [cylinder]
  rw [hcyl, prefixProb_nil, one_mul] at h
  exact h

/-- **Composite E-Process Snell-Family Characterization (`RLKR '23` Theorem 3.1 / 4.2):**
A nonnegative process `E` is a composite e-process for `Pset` if and only if for every `P in Pset`,
its Snell envelope `snellEnv P E` is a `P`-test supermartingale (equivalently, every `P in Pset`
admits a `P`-test supermartingale dominating `E`). -/
theorem composite_eprocess_iff_snell_family {T : ℕ} {Pset : Set (FiniteTreeLaw T)} {E : Process}
    (hE : ∀ w : List Bool, w.length ≤ T → 0 ≤ E w) :
    IsCompositeEProcess Pset E ↔
      (∀ P ∈ Pset, ∃ M : Process, IsTestSupermartingale P M ∧
        ∀ w : List Bool, w.length ≤ T → E w ≤ M w) := by
  constructor
  · intro hEP P hP
    refine ⟨snellEnv P E, ⟨snellEnv_isSupermartingale P hE, ?_⟩,
      fun w hw => le_snellEnv P E hw⟩
    rw [← snellEnv_attained P E]
    exact hEP.2 P hP (snellStoppingTime P E)
  · intro hdom
    refine ⟨hE, fun P hP τ => ?_⟩
    obtain ⟨M, hM, hEM⟩ := hdom P hP
    have hle : expect P (stoppedVal E τ) ≤ expect P (stoppedVal M τ) := by
      unfold expect stoppedVal
      refine Finset.sum_le_sum fun x _ => ?_
      exact mul_le_mul_of_nonneg_left
        (hEM _ (by rw [pathPrefix_length x (τ.le_horizon x)]; exact τ.le_horizon x))
        (P.nonneg x)
    exact le_trans hle (le_trans (optional_stopping_supermartingale hM.1 τ) hM.2)

/-- Composite Ville Snell duality: `E` is a composite e-process for `Pset` iff
`snellEnv P E [] <= 1` for every `P in Pset`. -/
theorem composite_ville_duality_snell {T : ℕ} {Pset : Set (FiniteTreeLaw T)} {E : Process}
    (hE : ∀ w : List Bool, w.length ≤ T → 0 ≤ E w) :
    IsCompositeEProcess Pset E ↔ ∀ P ∈ Pset, snellEnv P E [] ≤ 1 := by
  constructor
  · intro hEP P hP
    rw [← snellEnv_attained P E]
    exact hEP.2 P hP (snellStoppingTime P E)
  · intro hS
    rw [composite_eprocess_iff_snell_family hE]
    intro P hP
    exact ⟨snellEnv P E, ⟨snellEnv_isSupermartingale P hE, hS P hP⟩,
      fun w hw => le_snellEnv P E hw⟩

/-- Backward-induction auxiliary composite Snell envelope for a nonempty finite family
`Pfam : Fin (k + 1) -> FiniteTreeLaw T`. -/
noncomputable def compSnellEnvAux {T k : ℕ} (Pfam : Fin (k + 1) → FiniteTreeLaw T) (E : Process) :
    ℕ → List Bool → ℝ
  | 0, w => E w
  | rem + 1, w =>
      max (E w) (Finset.univ.sup' Finset.univ_nonempty
        (fun j => condExp (Pfam j) (compSnellEnvAux Pfam E rem) w))

/-- Composite Snell envelope for a finite family `Pfam : Fin (k + 1) -> FiniteTreeLaw T`. -/
noncomputable def compSnellEnv {T k : ℕ} (Pfam : Fin (k + 1) → FiniteTreeLaw T) (E : Process)
    (w : List Bool) : ℝ :=
  compSnellEnvAux Pfam E (T - w.length) w

/-- `compSnellEnv` dominates `E` pointwise. -/
theorem le_compSnellEnv {T k : ℕ} (Pfam : Fin (k + 1) → FiniteTreeLaw T) (E : Process)
    {w : List Bool} (_hw : w.length ≤ T) :
    E w ≤ compSnellEnv Pfam E w := by
  unfold compSnellEnv
  cases T - w.length with
  | zero => exact le_rfl
  | succ _ => exact le_max_left _ _

/-- `compSnellEnv` is a supermartingale simultaneously for every `Pfam j`. -/
theorem compSnellEnv_isSupermartingale {T k : ℕ} (Pfam : Fin (k + 1) → FiniteTreeLaw T)
    {E : Process} (hE : ∀ w : List Bool, w.length ≤ T → 0 ≤ E w) (j : Fin (k + 1)) :
    IsSupermartingale (Pfam j) (compSnellEnv Pfam E) := by
  refine ⟨fun w hw => le_trans (hE w hw) (le_compSnellEnv Pfam E hw), fun w hw => ?_⟩
  have hrem : T - w.length = (T - (w.length + 1)) + 1 := by omega
  have hcf : T - (w ++ [false]).length = T - (w.length + 1) := by simp
  have hct : T - (w ++ [true]).length = T - (w.length + 1) := by simp
  unfold compSnellEnv
  rw [hcf, hct, hrem]
  change prefixProb (Pfam j) (w ++ [false]) *
        compSnellEnvAux Pfam E (T - (w.length + 1)) (w ++ [false]) +
      prefixProb (Pfam j) (w ++ [true]) *
        compSnellEnvAux Pfam E (T - (w.length + 1)) (w ++ [true]) ≤
    prefixProb (Pfam j) w *
      max (E w) (Finset.univ.sup' Finset.univ_nonempty
        (fun i => condExp (Pfam i) (compSnellEnvAux Pfam E (T - (w.length + 1))) w))
  rw [← prefixProb_mul_condExp (Pfam j) (compSnellEnvAux Pfam E (T - (w.length + 1))) hw]
  refine mul_le_mul_of_nonneg_left ?_ (prefixProb_nonneg (Pfam j) w)
  exact le_trans (Finset.le_sup' (f := fun i =>
    condExp (Pfam i) (compSnellEnvAux Pfam E (T - (w.length + 1))) w) (Finset.mem_univ j))
    (le_max_right _ _)

/-- Minimality of `compSnellEnv`: every composite supermartingale dominating `E` dominates
`compSnellEnv`. -/
theorem compSnellEnv_le_of_isCompositeSupermartingale {T k : ℕ}
    (Pfam : Fin (k + 1) → FiniteTreeLaw T) {E M : Process}
    (hM : ∀ j, IsSupermartingale (Pfam j) M)
    (hEM : ∀ w : List Bool, w.length ≤ T → E w ≤ M w) :
    ∀ w : List Bool, w.length ≤ T → compSnellEnv Pfam E w ≤ M w := by
  have hind : ∀ (rem : ℕ) (w : List Bool), w.length + rem = T →
      compSnellEnvAux Pfam E rem w ≤ M w := by
    intro rem
    induction rem with
    | zero =>
        intro w hw
        exact hEM w (by omega)
    | succ rem ih =>
        intro w hw
        unfold compSnellEnvAux
        refine max_le (hEM w (by omega)) ?_
        rw [Finset.sup'_le_iff]
        intro j _
        unfold condExp
        split_ifs with h0
        · exact (hM j).1 w (by omega)
        · have hpos : 0 < prefixProb (Pfam j) w :=
            lt_of_le_of_ne (prefixProb_nonneg (Pfam j) w) (Ne.symm h0)
          rw [div_le_iff₀ hpos]
          have hf := ih (w ++ [false]) (by simp; omega)
          have ht := ih (w ++ [true]) (by simp; omega)
          have h1 := mul_le_mul_of_nonneg_left hf (prefixProb_nonneg (Pfam j) (w ++ [false]))
          have h2 := mul_le_mul_of_nonneg_left ht (prefixProb_nonneg (Pfam j) (w ++ [true]))
          have h3 := (hM j).2 w (by omega)
          linarith
  intro w hw
  unfold compSnellEnv
  exact hind (T - w.length) w (by omega)

/-- A nonnegative process `E` is dominated by a single composite test supermartingale in
`TSM(range Pfam)` iff `compSnellEnv Pfam E [] <= 1`. -/
theorem dominated_by_compositeTSM_iff_compSnell {T k : ℕ}
    (Pfam : Fin (k + 1) → FiniteTreeLaw T) {E : Process}
    (hE : ∀ w : List Bool, w.length ≤ T → 0 ≤ E w) :
    (∃ M : Process, IsCompositeTSM (Set.range Pfam) M ∧
      ∀ w : List Bool, w.length ≤ T → E w ≤ M w) ↔
      compSnellEnv Pfam E [] ≤ 1 := by
  constructor
  · rintro ⟨M, hM, hEM⟩
    have hle := compSnellEnv_le_of_isCompositeSupermartingale Pfam
      (fun j => (hM (Pfam j) ⟨j, rfl⟩).1) hEM [] (Nat.zero_le T)
    exact le_trans hle (hM (Pfam 0) ⟨0, rfl⟩).2
  · intro h1
    refine ⟨compSnellEnv Pfam E, ?_, fun w hw => le_compSnellEnv Pfam E hw⟩
    rintro _ ⟨j, rfl⟩
    exact ⟨compSnellEnv_isSupermartingale Pfam hE j, h1⟩

/-- Helper: every law in `ForkConvexHull Pset` is strictly positive on every path when
every base law in `Pset` is strictly positive on every path. -/
theorem forkConvexHull_pos {T : ℕ} {Pset : Set (FiniteTreeLaw T)}
    (hpos : ∀ P ∈ Pset, ∀ x : Path T, 0 < P.prob x)
    {R : FiniteTreeLaw T} (hR : ForkConvexHull Pset R) :
    ∀ x : Path T, 0 < R.prob x := by
  induction hR with
  | base hP => exact hpos _ hP
  | @conv P Q _ _ lam h0 h1 ihP ihQ =>
      intro x
      dsimp only [convMix]
      by_cases hl : lam = 0
      · subst hl; simp [ihP x]
      · have hlp : 0 < lam := lt_of_le_of_ne h0 (Ne.symm hl)
        have h1' : 0 ≤ (1 - lam) * P.prob x := mul_nonneg (by linarith) (le_of_lt (ihP x))
        have h2' : 0 < lam * Q.prob x := mul_pos hlp (ihQ x)
        linarith
  | @splice P Q _ _ u _ hQu ihP ihQ =>
      intro x
      dsimp only [forkSplice]
      split_ifs with hx
      · have hPu : 0 < prefixProb P u := by
          unfold prefixProb
          exact Finset.sum_pos (fun y _ => ihP y) ⟨x, hx⟩
        exact mul_pos (div_pos hPu hQu) (ihQ x)
      · exact ihP x

/-- Helper: if `P.prob x > 0` for all `x`, then `prefixProb P w > 0` for every prefix `w` of
length `<= T`. -/
theorem prefixProb_pos_of_prob_pos {T : ℕ} {P : FiniteTreeLaw T} (hpos : ∀ x : Path T, 0 < P.prob x)
    {w : List Bool} (hw : w.length ≤ T) :
    0 < prefixProb P w := by
  let x0 : Path T := fun i => if hi : i.val < w.length then w[i.val] else false
  have hx0 : x0 ∈ cylinder (T := T) w := by
    simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and]
    apply List.ext_getElem
    · simp [pathPrefix_length x0 hw]
    · intro i hi1 hi2
      have hiw : i < w.length := by simpa [pathPrefix_length x0 hw] using hi1
      simp [pathPrefix, x0, hiw]
  unfold prefixProb
  exact Finset.sum_pos (fun y _ => hpos y) ⟨x0, hx0⟩

/-- **Fork-Convex Attainment of the Composite Snell Envelope (`RRLK '22` / `RLKR '23`):**
For any finite strictly positive family `Pfam : Fin (k + 1) -> FiniteTreeLaw T` and any process `E`,
there exist a law `R in ForkConvexHull (Set.range Pfam)` and a stopping time `tau` attaining
`E_R[E_tau] = compSnellEnv Pfam E []`. -/
theorem compSnell_attained_in_forkConvexHull {T k : ℕ}
    (Pfam : Fin (k + 1) → FiniteTreeLaw T)
    (hpos : ∀ j x, 0 < (Pfam j).prob x) (E : Process) :
    ∃ R : FiniteTreeLaw T, ForkConvexHull (Set.range Pfam) R ∧
      ∃ τ : StoppingTime T, expect R (stoppedVal E τ) = compSnellEnv Pfam E [] := by
  have hsub : ∀ (rem : ℕ) (w : List Bool), w.length + rem = T →
      ∃ R : FiniteTreeLaw T, ForkConvexHull (Set.range Pfam) R ∧
        ∃ τ : StoppingTime T,
          (∀ x ∈ cylinder (T := T) w, w.length ≤ τ.time x) ∧
          ∑ x ∈ cylinder (T := T) w, R.prob x * stoppedVal E τ x =
            prefixProb R w * compSnellEnvAux Pfam E rem w := by
    intro rem
    induction rem with
    | zero =>
        intro w hw
        have hlen : w.length = T := by omega
        refine ⟨Pfam 0, ForkConvexHull.base ⟨0, rfl⟩, constStoppingTime (T := T) T le_rfl,
          fun _ _ => by dsimp only [constStoppingTime]; omega, ?_⟩
        have hc :
            ∑ x ∈ cylinder (T := T) w, (Pfam 0).prob x *
                stoppedVal E (constStoppingTime (T := T) T le_rfl) x =
              ∑ x ∈ cylinder (T := T) w, (Pfam 0).prob x * E w := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hpx : pathPrefix x T = w := by simpa [cylinder, hlen] using hx
          dsimp only [stoppedVal, constStoppingTime]
          rw [hpx]
        rw [hc, ← Finset.sum_mul, prefixProb, compSnellEnvAux]
    | succ rem ih =>
        intro w hw
        have hltT : w.length < T := by omega
        have hleT : w.length ≤ T := Nat.le_of_lt hltT
        set supVal := Finset.univ.sup' Finset.univ_nonempty
          (fun j => condExp (Pfam j) (compSnellEnvAux Pfam E rem) w)
        by_cases hstop : supVal ≤ E w
        · refine ⟨Pfam 0, ForkConvexHull.base ⟨0, rfl⟩, constStoppingTime (T := T) w.length hleT,
            fun _ _ => le_rfl, ?_⟩
          have hc :
              ∑ x ∈ cylinder (T := T) w, (Pfam 0).prob x *
                  stoppedVal E (constStoppingTime (T := T) w.length hleT) x =
                ∑ x ∈ cylinder (T := T) w, (Pfam 0).prob x * E w := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hpx : pathPrefix x w.length = w := by simpa [cylinder] using hx
            dsimp only [stoppedVal, constStoppingTime]
            rw [hpx]
          rw [hc, ← Finset.sum_mul, prefixProb, compSnellEnvAux, max_eq_left hstop]
        · obtain ⟨jstar, _, hjstar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun j => condExp (Pfam j) (compSnellEnvAux Pfam E rem) w)
          obtain ⟨Rf, hRf_fc, τf, hτf_ge, hτf_eq⟩ := ih (w ++ [false]) (by simp; omega)
          obtain ⟨Rt, hRt_fc, τt, hτt_ge, hτt_eq⟩ := ih (w ++ [true]) (by simp; omega)
          have hRf_pos : ∀ x, 0 < Rf.prob x :=
            forkConvexHull_pos (by rintro _ ⟨j, rfl⟩; exact hpos j) hRf_fc
          have hRt_pos : ∀ x, 0 < Rt.prob x :=
            forkConvexHull_pos (by rintro _ ⟨j, rfl⟩; exact hpos j) hRt_fc
          have hwf_le : (w ++ [false]).length ≤ T := by simp; omega
          have hwt_le : (w ++ [true]).length ≤ T := by simp; omega
          have hRfw : 0 < prefixProb Rf (w ++ [false]) := prefixProb_pos_of_prob_pos hRf_pos hwf_le
          have hRtw : 0 < prefixProb Rt (w ++ [true]) := prefixProb_pos_of_prob_pos hRt_pos hwt_le
          let R1 := forkSplice (Pfam jstar) Rf (w ++ [false]) hwf_le hRfw
          let R2 := forkSplice R1 Rt (w ++ [true]) hwt_le hRtw
          have hR1_fc : ForkConvexHull (Set.range Pfam) R1 :=
            ForkConvexHull.splice (ForkConvexHull.base (Pset := Set.range Pfam) ⟨jstar, rfl⟩)
              hRf_fc _ hwf_le hRfw
          have hR2_fc : ForkConvexHull (Set.range Pfam) R2 :=
            ForkConvexHull.splice hR1_fc hRt_fc _ hwt_le hRtw
          let τ : StoppingTime T :=
            { time := fun x =>
                if x ∈ cylinder (T := T) (w ++ [false]) then τf.time x
                else if x ∈ cylinder (T := T) (w ++ [true]) then τt.time x
                else w.length
              le_horizon := fun x => by
                split_ifs
                · exact τf.le_horizon x
                · exact τt.le_horizon x
                · exact hleT
              adapted := fun x y hxy => by
                by_cases hxf : x ∈ cylinder (T := T) (w ++ [false])
                · simp only [hxf, ↓reduceIte] at hxy ⊢
                  have hge : w.length + 1 ≤ τf.time x := by
                    simpa using hτf_ge x hxf
                  have hpref : pathPrefix x (w.length + 1) = pathPrefix y (w.length + 1) := by
                    have := congrArg (List.take (w.length + 1)) hxy
                    rwa [pathPrefix_take x hge, pathPrefix_take y hge] at this
                  have hyf : y ∈ cylinder (T := T) (w ++ [false]) := by
                    simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and,
                      List.length_append, List.length_singleton] at hxf ⊢
                    exact hpref.symm.trans hxf
                  simp only [hyf, ↓reduceIte]
                  exact τf.adapted x y hxy
                · by_cases hxt : x ∈ cylinder (T := T) (w ++ [true])
                  · simp only [hxf, hxt, ↓reduceIte] at hxy ⊢
                    have hge : w.length + 1 ≤ τt.time x := by
                      simpa using hτt_ge x hxt
                    have hpref : pathPrefix x (w.length + 1) = pathPrefix y (w.length + 1) := by
                      have := congrArg (List.take (w.length + 1)) hxy
                      rwa [pathPrefix_take x hge, pathPrefix_take y hge] at this
                    have hyt : y ∈ cylinder (T := T) (w ++ [true]) := by
                      simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and,
                        List.length_append, List.length_singleton] at hxt ⊢
                      exact hpref.symm.trans hxt
                    have hyf : y ∉ cylinder (T := T) (w ++ [false]) :=
                      Finset.disjoint_right.mp (cylinder_children_disjoint hltT) hyt
                    simp only [hyf, hyt, ↓reduceIte]
                    exact τt.adapted x y hxy
                  · simp only [hxf, hxt, ↓reduceIte] at hxy ⊢
                    have hxnot : x ∉ cylinder (T := T) w := by
                      intro hxw
                      rw [cylinder_split hltT, Finset.mem_union] at hxw
                      exact hxw.elim hxf hxt
                    have hynot : y ∉ cylinder (T := T) w := by
                      intro hyw
                      apply hxnot
                      simp only [cylinder, Finset.mem_filter, Finset.mem_univ, true_and] at hyw ⊢
                      exact hxy.trans hyw
                    have hyf : y ∉ cylinder (T := T) (w ++ [false]) := fun h =>
                      hynot ((mem_cylinder_append_singleton hltT false y).mp h).1
                    have hyt : y ∉ cylinder (T := T) (w ++ [true]) := fun h =>
                      hynot ((mem_cylinder_append_singleton hltT true y).mp h).1
                    simp [hyf, hyt] }
          refine ⟨R2, hR2_fc, τ, ?_, ?_⟩
          · intro x hx
            rw [cylinder_split hltT, Finset.mem_union] at hx
            rcases hx with hxf | hxt
            · simp only [τ, hxf, ↓reduceIte]
              have := hτf_ge x hxf; simp at this; omega
            · have hnotf : x ∉ cylinder (T := T) (w ++ [false]) :=
                Finset.disjoint_right.mp (cylinder_children_disjoint hltT) hxt
              simp only [τ, hnotf, hxt, ↓reduceIte]
              have := hτt_ge x hxt; simp at this; omega
          · have hnot_tw : ¬ (w ++ [true] <+: w) := by
              intro h; have := h.length_le; simp at this
            have hnot_fw : ¬ (w ++ [false] <+: w) := by
              intro h; have := h.length_le; simp at this
            have hR2_w : prefixProb R2 w = prefixProb (Pfam jstar) w := by
              rw [prefixProb_forkSplice_of_not_prefix R1 Rt (w ++ [true]) w hwt_le hRtw hnot_tw,
                prefixProb_forkSplice_of_not_prefix (Pfam jstar) Rf (w ++ [false]) w hwf_le hRfw
                  hnot_fw]
            have hR1_wt : prefixProb R1 (w ++ [true]) = prefixProb (Pfam jstar) (w ++ [true]) := by
              have hnot_tf : ¬ (w ++ [false] <+: w ++ [true]) := by
                intro ⟨r, hr⟩
                rw [List.append_assoc] at hr
                have := List.append_cancel_left hr
                cases this
              exact prefixProb_forkSplice_of_not_prefix (Pfam jstar) Rf (w ++ [false])
                (w ++ [true]) hwf_le hRfw hnot_tf
            rw [cylinder_split hltT, Finset.sum_union (cylinder_children_disjoint hltT)]
            have hsum_f :
                ∑ x ∈ cylinder (T := T) (w ++ [false]), R2.prob x * stoppedVal E τ x =
                  prefixProb (Pfam jstar) (w ++ [false]) *
                    compSnellEnvAux Pfam E rem (w ++ [false]) := by
              have hc :
                  ∑ x ∈ cylinder (T := T) (w ++ [false]), R2.prob x * stoppedVal E τ x =
                    (prefixProb (Pfam jstar) (w ++ [false]) / prefixProb Rf (w ++ [false])) *
                      ∑ x ∈ cylinder (T := T) (w ++ [false]), Rf.prob x * stoppedVal E τf x := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x hx => ?_
                have hnot_t : x ∉ cylinder (T := T) (w ++ [true]) :=
                  Finset.disjoint_left.mp (cylinder_children_disjoint hltT) hx
                have hR2x : R2.prob x =
                    (prefixProb (Pfam jstar) (w ++ [false]) / prefixProb Rf (w ++ [false])) *
                      Rf.prob x := by
                  simp [R2, R1, forkSplice, hnot_t, hx]
                have hτx : stoppedVal E τ x = stoppedVal E τf x := by
                  simp [stoppedVal, τ, hx]
                rw [hR2x, hτx, mul_assoc]
              rw [hc, hτf_eq, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hRfw)]
            have hsum_t :
                ∑ x ∈ cylinder (T := T) (w ++ [true]), R2.prob x * stoppedVal E τ x =
                  prefixProb (Pfam jstar) (w ++ [true]) *
                    compSnellEnvAux Pfam E rem (w ++ [true]) := by
              have hc :
                  ∑ x ∈ cylinder (T := T) (w ++ [true]), R2.prob x * stoppedVal E τ x =
                    (prefixProb (Pfam jstar) (w ++ [true]) / prefixProb Rt (w ++ [true])) *
                      ∑ x ∈ cylinder (T := T) (w ++ [true]), Rt.prob x * stoppedVal E τt x := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x hx => ?_
                have hnot_f : x ∉ cylinder (T := T) (w ++ [false]) :=
                  Finset.disjoint_right.mp (cylinder_children_disjoint hltT) hx
                have hR2x : R2.prob x =
                    (prefixProb (Pfam jstar) (w ++ [true]) / prefixProb Rt (w ++ [true])) *
                      Rt.prob x := by
                  simp [R2, forkSplice, hx, hR1_wt]
                have hτx : stoppedVal E τ x = stoppedVal E τt x := by
                  simp [stoppedVal, τ, hnot_f, hx]
                rw [hR2x, hτx, mul_assoc]
              rw [hc, hτt_eq, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hRtw)]
            have hjstar' : supVal = condExp (Pfam jstar) (compSnellEnvAux Pfam E rem) w := hjstar
            rw [hsum_f, hsum_t, hR2_w, compSnellEnvAux, max_eq_right (le_of_not_ge hstop), hjstar',
              prefixProb_mul_condExp (Pfam jstar) (compSnellEnvAux Pfam E rem) hltT]
  obtain ⟨R, hR_fc, τ, _, hEq⟩ := hsub T [] (by simp)
  have hcyl : cylinder (T := T) [] = Finset.univ := by ext x; simp [cylinder]
  rw [hcyl, prefixProb_nil, one_mul] at hEq
  exact ⟨R, hR_fc, τ, hEq⟩

/-- **Fork-Convexity Characterization of Composite Test Supermartingales (`RRLK '22` / `RLKR '23`):**
For any strictly positive finite family `Pfam : Fin (k + 1) -> FiniteTreeLaw T` and any nonnegative
process `E`, `E` is dominated by a single composite test supermartingale in `TSM(range Pfam)` if and
only if `E` is a composite e-process for the fork-convex hull `ForkConvexHull (Set.range Pfam)`. -/
theorem dominated_by_compositeTSM_iff_eprocess_forkConvexHull {T k : ℕ}
    (Pfam : Fin (k + 1) → FiniteTreeLaw T)
    (hpos : ∀ j x, 0 < (Pfam j).prob x) {E : Process}
    (hE : ∀ w : List Bool, w.length ≤ T → 0 ≤ E w) :
    (∃ M : Process, IsCompositeTSM (Set.range Pfam) M ∧
      ∀ w : List Bool, w.length ≤ T → E w ≤ M w) ↔
      IsCompositeEProcess (ForkConvexHull (Set.range Pfam)) E := by
  constructor
  · rintro ⟨M, hM, hEM⟩
    have hMFC : IsCompositeTSM (ForkConvexHull (Set.range Pfam)) M :=
      (isCompositeTSM_iff_forkConvexHull (Set.range Pfam) M).mp hM
    refine ⟨hE, fun R hR τ => ?_⟩
    have hle : expect R (stoppedVal E τ) ≤ expect R (stoppedVal M τ) := by
      unfold expect stoppedVal
      refine Finset.sum_le_sum fun x _ => ?_
      exact mul_le_mul_of_nonneg_left
        (hEM _ (by rw [pathPrefix_length x (τ.le_horizon x)]; exact τ.le_horizon x))
        (R.nonneg x)
    exact le_trans hle (le_trans (optional_stopping_supermartingale (hMFC R hR).1 τ) (hMFC R hR).2)
  · intro hEFC
    rw [dominated_by_compositeTSM_iff_compSnell Pfam hE]
    obtain ⟨R, hR_fc, τ, hEq⟩ := compSnell_attained_in_forkConvexHull Pfam hpos E
    rw [← hEq]
    exact hEFC.2 R hR_fc τ

/-! ## Section 5: Exact `2.0x` Unbridgeable Composite E-Process vs. TSM Separations -/

/-- Equivalence between `Bool × Bool` and `Path 2`. -/
private def boolProdEquivPath2 : (Bool × Bool) ≃ Path 2 where
  toFun := fun b i => if i.val = 0 then b.1 else b.2
  invFun := fun x => (x 0, x 1)
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv := fun x => by
    funext i
    rcases i with ⟨_ | _ | n, hi⟩
    · rfl
    · rfl
    · omega

/-- Helper constructor for a 2-step probability law specified directly on the four binary paths
`(false,false)`, `(false,true)`, `(true,false)`, `(true,true)`. -/
def mkLaw2 (p00 p01 p10 p11 : ℝ)
    (h00 : 0 ≤ p00) (h01 : 0 ≤ p01) (h10 : 0 ≤ p10) (h11 : 0 ≤ p11)
    (hsum : p00 + p01 + p10 + p11 = 1) : FiniteTreeLaw 2 where
  prob := fun x =>
    match x 0, x 1 with
    | false, false => p00
    | false, true => p01
    | true, false => p10
    | true, true => p11
  nonneg := fun x => by
    cases x 0 <;> cases x 1 <;> simp [h00, h01, h10, h11]
  sum_one := by
    have hsum4 :
        ∑ x : Path 2,
          (match x 0, x 1 with
            | false, false => p00
            | false, true => p01
            | true, false => p10
            | true, true => p11) =
          p00 + p01 + p10 + p11 := by
      rw [← Fintype.sum_equiv boolProdEquivPath2 _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp [boolProdEquivPath2]
      ring
    rw [hsum4, hsum]

/-- Helper: expectation of any functional `f` under `mkLaw2` expands to a 4-term sum. -/
theorem expect_mkLaw2 (p00 p01 p10 p11 : ℝ)
    (h00 : 0 ≤ p00) (h01 : 0 ≤ p01) (h10 : 0 ≤ p10) (h11 : 0 ≤ p11)
    (hsum : p00 + p01 + p10 + p11 = 1) (f : Path 2 → ℝ) :
    expect (mkLaw2 p00 p01 p10 p11 h00 h01 h10 h11 hsum) f =
      p00 * f (fun i => if i.val = 0 then false else false) +
      p01 * f (fun i => if i.val = 0 then false else true) +
      p10 * f (fun i => if i.val = 0 then true else false) +
      p11 * f (fun i => if i.val = 0 then true else true) := by
  unfold expect mkLaw2
  rw [← Fintype.sum_equiv boolProdEquivPath2 _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp [boolProdEquivPath2]
  ring

/-- Helper: cylinder probability of `[true]` under `mkLaw2` equals `p10 + p11`. -/
theorem prefixProb_mkLaw2_true (p00 p01 p10 p11 : ℝ)
    (h00 : 0 ≤ p00) (h01 : 0 ≤ p01) (h10 : 0 ≤ p10) (h11 : 0 ≤ p11)
    (hsum : p00 + p01 + p10 + p11 = 1) :
    prefixProb (mkLaw2 p00 p01 p10 p11 h00 h01 h10 h11 hsum) [true] = p10 + p11 := by
  have h1 : prefixProb (mkLaw2 p00 p01 p10 p11 h00 h01 h10 h11 hsum) [true] =
      expect (mkLaw2 p00 p01 p10 p11 h00 h01 h10 h11 hsum)
        (fun x => if pathPrefix x 1 = [true] then 1 else 0) := by
    unfold expect prefixProb cylinder
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [mul_ite]
  rw [h1, expect_mkLaw2]
  simp [pathPrefix, List.ofFn_succ]

/-- Helper: cylinder probability of `[false]` under `mkLaw2` equals `p00 + p01`. -/
theorem prefixProb_mkLaw2_false (p00 p01 p10 p11 : ℝ)
    (h00 : 0 ≤ p00) (h01 : 0 ≤ p01) (h10 : 0 ≤ p10) (h11 : 0 ≤ p11)
    (hsum : p00 + p01 + p10 + p11 = 1) :
    prefixProb (mkLaw2 p00 p01 p10 p11 h00 h01 h10 h11 hsum) [false] = p00 + p01 := by
  have hsp := prefixProb_split (mkLaw2 p00 p01 p10 p11 h00 h01 h10 h11 hsum) (w := []) (by decide)
  rw [prefixProb_nil] at hsp
  have ht := prefixProb_mkLaw2_true p00 p01 p10 p11 h00 h01 h10 h11 hsum
  simp only [List.nil_append] at hsp
  linarith

/-- Helper: leaf cylinder probability `[b0, b1]` under `mkLaw2`. -/
theorem prefixProb_mkLaw2_leaf (p00 p01 p10 p11 : ℝ)
    (h00 : 0 ≤ p00) (h01 : 0 ≤ p01) (h10 : 0 ≤ p10) (h11 : 0 ≤ p11)
    (hsum : p00 + p01 + p10 + p11 = 1) (b0 b1 : Bool) :
    prefixProb (mkLaw2 p00 p01 p10 p11 h00 h01 h10 h11 hsum) [b0, b1] =
      match b0, b1 with
      | false, false => p00
      | false, true => p01
      | true, false => p10
      | true, true => p11 := by
  let x0 : Path 2 := fun i => if i.val = 0 then b0 else b1
  have hof : List.ofFn x0 = [b0, b1] := by simp [List.ofFn_succ, x0]
  rw [← hof, prefixProb_ofFn]
  simp [mkLaw2, x0]

/-- Strictly positive 2-step null law `sepLaw1`: `P_1(X_1 = 1) = 5/6`,
`P_1(X_2 = 1 | X_1 = 1) = 9/20`, giving `P_1(1, 1) = 3/8`. -/
noncomputable def sepLaw1 : FiniteTreeLaw 2 :=
  mkLaw2 (1 / 12) (1 / 12) (11 / 24) (3 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Strictly positive 2-step null law `sepLaw2`: `P_2(X_1 = 1) = 5/12`,
`P_2(X_2 = 1 | X_1 = 1) = 9/10`, giving `P_2(1, 1) = 3/8`. -/
noncomputable def sepLaw2 : FiniteTreeLaw 2 :=
  mkLaw2 (7 / 24) (7 / 24) (1 / 24) (3 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The 2-element strictly positive composite null `sepNull = {sepLaw1, sepLaw2}`. -/
def sepNull : Set (FiniteTreeLaw 2) := {sepLaw1, sepLaw2}

/-- The alternative law `sepAlt` concentrated on the trajectory `(true, true)`. -/
def sepAlt : FiniteTreeLaw 2 := diracLaw (fun _ => true)

/-- Optimal composite e-process for `sepNull` against `sepAlt`: `E_0 = 1`, `E_1 = 0`,
`E_2(true, true) = 8/3`, `0` elsewhere. -/
noncomputable def sepEProc : Process := fun w =>
  if w = [] then 1
  else if w = [true, true] then 8 / 3
  else 0

/-- Optimal composite test supermartingale for `sepNull` against `sepAlt`:
`M_0 = 1`, `M_1([true]) = 6/5`, `M_2([true, true]) = 4/3`, `0` elsewhere. -/
noncomputable def sepTSM : Process := fun w =>
  if w = [] then 1
  else if w = [true] then 6 / 5
  else if w = [true, true] then 4 / 3
  else 0

/-- Explicit forked law `sepForkedLaw := forkSplice sepLaw1 sepLaw2 [true]` lying in
`ForkConvexHull sepNull`, with `sepForkedLaw(true, true) = (5/6) * (9/10) = 3/4`. -/
noncomputable def sepForkedLaw : FiniteTreeLaw 2 :=
  forkSplice sepLaw1 sepLaw2 [true] (by decide) (by
    unfold sepLaw2
    rw [prefixProb_mkLaw2_true]
    norm_num)

/-- `sepForkedLaw` belongs to `ForkConvexHull sepNull`. -/
theorem sepForkedLaw_mem_forkConvexHull : ForkConvexHull sepNull sepForkedLaw :=
  ForkConvexHull.splice (ForkConvexHull.base (Or.inl rfl))
    (ForkConvexHull.base (Or.inr rfl)) [true] (by decide) _

/-- `sepForkedLaw` assigns exact mass `3 / 4` to the leaf `(true, true)`. -/
theorem sepForkedLaw_prob_tt : sepForkedLaw.prob (fun _ => true) = 3 / 4 := by
  have hmem : (fun _ : Fin 2 => true) ∈ cylinder (T := 2) [true] := by
    simp [cylinder, pathPrefix, List.ofFn_succ]
  unfold sepForkedLaw forkSplice
  simp only [hmem, ↓reduceIte]
  have h1 : prefixProb sepLaw1 [true] = 5 / 6 := by
    unfold sepLaw1; rw [prefixProb_mkLaw2_true]; norm_num
  have h2 : prefixProb sepLaw2 [true] = 5 / 12 := by
    unfold sepLaw2; rw [prefixProb_mkLaw2_true]; norm_num
  have h3 : sepLaw2.prob (fun _ => true) = 3 / 8 := rfl
  rw [h1, h2, h3]
  norm_num

/-- `sepEProc` is a valid composite e-process for `sepNull` across ALL stopping times `tau`. -/
theorem sepEProc_isCompositeEProcess : IsCompositeEProcess sepNull sepEProc := by
  refine ⟨fun w _ => by unfold sepEProc; split_ifs <;> norm_num, fun P hP τ => ?_⟩
  by_cases h0 : ∃ x0 : Path 2, τ.time x0 = 0
  · obtain ⟨x0, hx0⟩ := h0
    have hall0 : ∀ x : Path 2, τ.time x = 0 := fun x =>
      (τ.adapted x0 x (by simp [hx0])).trans hx0
    have hexp : expect P (stoppedVal sepEProc τ) = 1 := by
      unfold expect stoppedVal
      simp [hall0, sepEProc, P.sum_one]
    exact le_of_eq hexp
  · push Not at h0
    have hle : ∀ x : Path 2,
        stoppedVal sepEProc τ x ≤ if x = (fun _ => true) then (8 / 3 : ℝ) else 0 := by
      intro x
      unfold stoppedVal sepEProc
      have hne0 : pathPrefix x (τ.time x) ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        rw [pathPrefix_length x (τ.le_horizon x)] at hlen
        exact h0 x hlen
      simp only [hne0, ↓reduceIte]
      by_cases h2 : pathPrefix x (τ.time x) = [true, true]
      · have hlen : τ.time x = 2 := by
          have := congrArg List.length h2
          rw [pathPrefix_length x (τ.le_horizon x)] at this
          simpa using this
        have hx : x = (fun _ => true) := by
          rw [hlen, pathPrefix_horizon] at h2
          exact path_eq_of_ofFn_eq (by simpa [List.ofFn_succ] using h2)
        simp only [h2, ↓reduceIte]
        simp [hx]
      · simp only [h2, ↓reduceIte]
        split_ifs <;> norm_num
    have hsum_le : expect P (stoppedVal sepEProc τ) ≤ P.prob (fun _ => true) * (8 / 3) := by
      calc expect P (stoppedVal sepEProc τ)
          ≤ ∑ x : Path 2, P.prob x * (if x = (fun _ => true) then (8 / 3 : ℝ) else 0) :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hle x) (P.nonneg x))
        _ = P.prob (fun _ => true) * (8 / 3) := by simp
    rcases hP with rfl | rfl
    · have hpt : sepLaw1.prob (fun _ => true) = 3 / 8 := rfl
      rw [hpt] at hsum_le; linarith
    · have hpt : sepLaw2.prob (fun _ => true) = 3 / 8 := rfl
      rw [hpt] at hsum_le; linarith

/-- Under `sepAlt`, `sepEProc` achieves exact terminal expectation `8 / 3`. -/
theorem sepEProc_alt_expect :
    expect sepAlt (fun x => sepEProc (List.ofFn x)) = 8 / 3 := by
  unfold sepAlt
  rw [expect_diracLaw]
  have hof : List.ofFn (fun _ : Fin 2 => true) = [true, true] := by decide
  rw [hof]
  simp [sepEProc]

/-- Every composite e-process for `sepNull` has `sepAlt`-expectation at most `8 / 3`. -/
theorem sepEProc_upper_bound {E : Process} (hE : IsCompositeEProcess sepNull E) :
    expect sepAlt (fun x => E (List.ofFn x)) ≤ 8 / 3 := by
  have h2 := hE.2 sepLaw1 (Or.inl rfl) (constStoppingTime 2 le_rfl)
  have hterm : sepLaw1.prob (fun _ => true) * E (List.ofFn (fun _ : Fin 2 => true)) ≤
      expect sepLaw1 (stoppedVal E (constStoppingTime 2 le_rfl)) := by
    unfold expect stoppedVal constStoppingTime
    refine Finset.single_le_sum (f := fun x => sepLaw1.prob x * E (pathPrefix x 2))
      (fun x _ => mul_nonneg (sepLaw1.nonneg x) (hE.1 _ (by simp))) (Finset.mem_univ _)
  have hpt : sepLaw1.prob (fun _ => true) = 3 / 8 := rfl
  rw [hpt] at hterm
  unfold sepAlt
  rw [expect_diracLaw]
  linarith

/-- `sepTSM` is a valid composite test supermartingale for `sepNull`. -/
theorem sepTSM_isCompositeTSM : IsCompositeTSM sepNull sepTSM := by
  intro P hP
  refine ⟨⟨fun w _ => by unfold sepTSM; split_ifs <;> norm_num, fun w hw => ?_⟩,
    by simp [sepTSM]⟩
  rcases w with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp only [List.nil_append]
    have hm0 : sepTSM [] = 1 := by simp [sepTSM]
    have hmf : sepTSM [false] = 0 := by simp [sepTSM]
    have hmt : sepTSM [true] = 6 / 5 := by simp [sepTSM]
    rw [prefixProb_nil, hm0, hmf, hmt]
    rcases hP with rfl | rfl
    · have ht : prefixProb sepLaw1 [true] = 5 / 6 := by
        unfold sepLaw1; rw [prefixProb_mkLaw2_true]; norm_num
      rw [ht]; norm_num
    · have ht : prefixProb sepLaw2 [true] = 5 / 12 := by
        unfold sepLaw2; rw [prefixProb_mkLaw2_true]; norm_num
      rw [ht]; norm_num
  · cases b0
    · have hm0 : sepTSM [false] = 0 := by simp [sepTSM]
      have hmff : sepTSM [false, false] = 0 := by simp [sepTSM]
      have hmft : sepTSM [false, true] = 0 := by simp [sepTSM]
      simp only [List.cons_append, List.nil_append, hm0, hmff, hmft, mul_zero, add_zero, le_refl]
    · have hm1 : sepTSM [true] = 6 / 5 := by simp [sepTSM]
      have hmtf : sepTSM [true, false] = 0 := by simp [sepTSM]
      have hmtt : sepTSM [true, true] = 4 / 3 := by simp [sepTSM]
      simp only [List.cons_append, List.nil_append, hm1, hmtf, hmtt, mul_zero, zero_add]
      rcases hP with rfl | rfl
      · have ht : prefixProb sepLaw1 [true] = 5 / 6 := by
          unfold sepLaw1; rw [prefixProb_mkLaw2_true]; norm_num
        have htt : prefixProb sepLaw1 [true, true] = 3 / 8 := by
          unfold sepLaw1; rw [prefixProb_mkLaw2_leaf]
        rw [ht, htt]; norm_num
      · have ht : prefixProb sepLaw2 [true] = 5 / 12 := by
          unfold sepLaw2; rw [prefixProb_mkLaw2_true]; norm_num
        have htt : prefixProb sepLaw2 [true, true] = 3 / 8 := by
          unfold sepLaw2; rw [prefixProb_mkLaw2_leaf]
        rw [ht, htt]; norm_num
  · simp only [List.length_cons] at hw
    omega

/-- Under `sepAlt`, `sepTSM` achieves exact terminal expectation `4 / 3`. -/
theorem sepTSM_alt_expect :
    expect sepAlt (fun x => sepTSM (List.ofFn x)) = 4 / 3 := by
  unfold sepAlt
  rw [expect_diracLaw]
  have hof : List.ofFn (fun _ : Fin 2 => true) = [true, true] := by decide
  rw [hof]
  simp [sepTSM]

/-- Every composite test supermartingale for `sepNull` has `sepAlt`-expectation at most `4 / 3`
(proved via fork-convex invariance on `sepForkedLaw in ForkConvexHull sepNull`). -/
theorem sepTSM_upper_bound {M : Process} (hM : IsCompositeTSM sepNull M) :
    expect sepAlt (fun x => M (List.ofFn x)) ≤ 4 / 3 := by
  have hF : IsTestSupermartingale sepForkedLaw M :=
    (isCompositeTSM_iff_forkConvexHull sepNull M).mp hM sepForkedLaw sepForkedLaw_mem_forkConvexHull
  have hopt := le_trans (optional_stopping_supermartingale hF.1 (constStoppingTime 2 le_rfl)) hF.2
  have hterm : sepForkedLaw.prob (fun _ => true) * M (List.ofFn (fun _ : Fin 2 => true)) ≤
      expect sepForkedLaw (stoppedVal M (constStoppingTime 2 le_rfl)) := by
    unfold expect stoppedVal constStoppingTime
    refine Finset.single_le_sum (f := fun x => sepForkedLaw.prob x * M (pathPrefix x 2))
      (fun x _ => mul_nonneg (sepForkedLaw.nonneg x) (hF.1.1 _ (by simp))) (Finset.mem_univ _)
  rw [sepForkedLaw_prob_tt] at hterm
  unfold sepAlt
  rw [expect_diracLaw]
  linarith

/-- **Exact `2.0x` Unbridgeable Composite E-Process vs. TSM Separation (`RRLK '22` / `RLKR '23`):**
On the strictly positive 2-step composite null `sepNull` against `sepAlt`:
1. `sepEProc` is a composite e-process attaining `E_Q[E_2] = 8/3` (sharp upper bound);
2. `sepTSM` is a composite test supermartingale attaining `E_Q[M_2] = 4/3`, and every
   `M in TSM(sepNull)` satisfies `E_Q[M_2] <= 4/3`;
3. the exact ratio is `(8 / 3) = 2 * (4 / 3)`, and NO composite test supermartingale can dominate
   `sepEProc` pointwise! -/
theorem exact_two_x_eprocess_tsm_separation :
    IsCompositeEProcess sepNull sepEProc ∧
    expect sepAlt (fun x => sepEProc (List.ofFn x)) = 8 / 3 ∧
    (∀ E : Process, IsCompositeEProcess sepNull E →
      expect sepAlt (fun x => E (List.ofFn x)) ≤ 8 / 3) ∧
    IsCompositeTSM sepNull sepTSM ∧
    expect sepAlt (fun x => sepTSM (List.ofFn x)) = 4 / 3 ∧
    (∀ M : Process, IsCompositeTSM sepNull M →
      expect sepAlt (fun x => M (List.ofFn x)) ≤ 4 / 3) ∧
    ((8 / 3 : ℝ) = 2 * (4 / 3)) ∧
    ¬ (∃ M : Process, IsCompositeTSM sepNull M ∧
      ∀ w : List Bool, w.length ≤ 2 → sepEProc w ≤ M w) := by
  refine ⟨sepEProc_isCompositeEProcess, sepEProc_alt_expect, fun E hE => sepEProc_upper_bound hE,
    sepTSM_isCompositeTSM, sepTSM_alt_expect, fun M hM => sepTSM_upper_bound hM, by norm_num, ?_⟩
  rintro ⟨M, hM, hdom⟩
  have h1 := sepTSM_upper_bound hM
  have h2 := hdom [true, true] le_rfl
  have hof : List.ofFn (fun _ : Fin 2 => true) = [true, true] := by decide
  unfold sepAlt at h1
  rw [expect_diracLaw, hof] at h1
  have he : sepEProc [true, true] = 8 / 3 := by simp [sepEProc]
  linarith

/-- A 2-step binary law is **exchangeable** (`RRLK '22`) if `(false, true)` and `(true, false)`
carry equal probability. -/
def IsExchangeable2 (P : FiniteTreeLaw 2) : Prop :=
  P.prob (fun i => if i.val = 0 then false else true) =
    P.prob (fun i => if i.val = 0 then true else false)

/-- The exchangeable null `IsExchangeable2` is closed under convex combinations. -/
theorem exchangeable2_convex {P Q : FiniteTreeLaw 2}
    (hP : IsExchangeable2 P) (hQ : IsExchangeable2 Q)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsExchangeable2 (convMix lam h0 h1 P Q) := by
  dsimp only [IsExchangeable2, convMix] at hP hQ ⊢
  rw [hP, hQ]

/-- **Exchangeability is NOT Fork-Convex (`RRLK '22`):**
Splicing two exchangeable laws (`(1/2) delta_{00} + (1/2) delta_{11}` and
`(1/2) delta_{01} + (1/2) delta_{10}`) at `[false]` yields `(0, 1/2, 0, 1/2)`, which breaks
`P(0, 1) = P(1, 0)`. -/
theorem exchangeable2_not_forkConvex :
    ∃ P Q : FiniteTreeLaw 2, IsExchangeable2 P ∧ IsExchangeable2 Q ∧
      ∃ (hQ : 0 < prefixProb Q [false]),
        ¬ IsExchangeable2 (forkSplice P Q [false] (by decide) hQ) := by
  let P := mkLaw2 (1 / 2) 0 0 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let Q := mkLaw2 0 (1 / 2) (1 / 2) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQpos : 0 < prefixProb Q [false] := by
    dsimp only [Q]; rw [prefixProb_mkLaw2_false]; norm_num
  refine ⟨P, Q, rfl, rfl, hQpos, ?_⟩
  intro hEx
  unfold IsExchangeable2 forkSplice at hEx
  have hmem01 : (fun i : Fin 2 => if i.val = 0 then false else true) ∈ cylinder (T := 2) [false] := by
    simp [cylinder, pathPrefix, List.ofFn_succ]
  have hmem10 : (fun i : Fin 2 => if i.val = 0 then true else false) ∉ cylinder (T := 2) [false] := by
    simp [cylinder, pathPrefix, List.ofFn_succ]
  simp only [hmem01, hmem10, ↓reduceIte] at hEx
  have hPf : prefixProb P [false] = 1 / 2 := by
    dsimp only [P]; rw [prefixProb_mkLaw2_false]; norm_num
  have hQf : prefixProb Q [false] = 1 / 2 := by
    dsimp only [Q]; rw [prefixProb_mkLaw2_false]; norm_num
  have hQ01 : Q.prob (fun i => if i.val = 0 then false else true) = 1 / 2 := rfl
  have hP10 : P.prob (fun i => if i.val = 0 then true else false) = 0 := rfl
  rw [hPf, hQf, hQ01, hP10] at hEx
  norm_num at hEx

/-- **Exact `2.0x` Separation for Testing Binary Exchangeability (`RRLK '22`):**
Against `Q = delta_{(false, true)}`, the composite e-process `E_2(false, true) = 2` achieves
expectation `2`, whereas EVERY composite test supermartingale for `{P : IsExchangeable2 P}`
satisfies `E_Q[M_2] <= 1` (attained by the trivial constant martingale `M ≡ 1`). -/
theorem exchangeable2_eprocess_vs_tsm_two_x :
    let exchAlt : FiniteTreeLaw 2 := diracLaw (fun i => if i.val = 0 then false else true)
    let exchE : Process := fun w => if w = [] then 1 else if w = [false, true] then 2 else 0
    IsCompositeEProcess {P : FiniteTreeLaw 2 | IsExchangeable2 P} exchE ∧
    expect exchAlt (fun x => exchE (List.ofFn x)) = 2 ∧
    (∀ M : Process, IsCompositeTSM {P : FiniteTreeLaw 2 | IsExchangeable2 P} M →
      expect exchAlt (fun x => M (List.ofFn x)) ≤ 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun w _ => by dsimp only; split_ifs <;> norm_num, fun P hP τ => ?_⟩
    by_cases h0 : ∃ x0 : Path 2, τ.time x0 = 0
    · obtain ⟨x0, hx0⟩ := h0
      have hall0 : ∀ x : Path 2, τ.time x = 0 := fun x =>
        (τ.adapted x0 x (by simp [hx0])).trans hx0
      have hexp :
          expect P (stoppedVal
            (fun w => if w = [] then 1 else if w = [false, true] then 2 else 0) τ) = 1 := by
        unfold expect stoppedVal; simp [hall0, P.sum_one]
      exact le_of_eq hexp
    · push Not at h0
      let x01 : Path 2 := fun i => if i.val = 0 then false else true
      let x10 : Path 2 := fun i => if i.val = 0 then true else false
      have hle : ∀ x : Path 2,
          stoppedVal (fun w => if w = [] then 1 else if w = [false, true] then 2 else 0) τ x ≤
            if x = x01 then (2 : ℝ) else 0 := by
        intro x
        unfold stoppedVal
        have hne0 : pathPrefix x (τ.time x) ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          rw [pathPrefix_length x (τ.le_horizon x)] at hlen
          exact h0 x hlen
        simp only [hne0, ↓reduceIte]
        by_cases h2 : pathPrefix x (τ.time x) = [false, true]
        · have hlen : τ.time x = 2 := by
            have := congrArg List.length h2
            rw [pathPrefix_length x (τ.le_horizon x)] at this
            simpa using this
          have hx : x = x01 := by
            rw [hlen, pathPrefix_horizon] at h2
            exact path_eq_of_ofFn_eq (by simpa [List.ofFn_succ, x01] using h2)
          simp only [h2, ↓reduceIte]
          simp [hx]
        · simp only [h2, ↓reduceIte]
          split_ifs <;> norm_num
      have hsum_le :
          expect P (stoppedVal
            (fun w => if w = [] then 1 else if w = [false, true] then 2 else 0) τ) ≤
            P.prob x01 * 2 := by
        calc expect P _
            ≤ ∑ x : Path 2, P.prob x * (if x = x01 then (2 : ℝ) else 0) :=
              Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hle x) (P.nonneg x))
          _ = P.prob x01 * 2 := by simp
      have hne0110 : x01 ≠ x10 := by
        intro h
        have := congrFun h 0
        simp [x01, x10] at this
      have hpair : P.prob x01 + P.prob x10 ≤ 1 := by
        have hsub : ∑ x ∈ ({x01, x10} : Finset (Path 2)), P.prob x ≤ ∑ x : Path 2, P.prob x :=
          Finset.sum_le_univ_sum_of_nonneg P.nonneg
        rw [Finset.sum_pair hne0110, P.sum_one] at hsub
        exact hsub
      have heq : P.prob x01 = P.prob x10 := hP
      linarith
  · rw [expect_diracLaw]
    have hof : List.ofFn (fun i : Fin 2 => if i.val = 0 then false else true) = [false, true] := by
      decide
    rw [hof]
    simp
  · intro M hM
    let P00 := mkLaw2 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let P01 := mkLaw2 0 (1 / 2) (1 / 2) 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hM00 := hM P00 rfl
    have hM01 := hM P01 rfl
    have hstep0 := hM00.1.2 [] (by decide)
    have hP00_f : prefixProb P00 [false] = 1 := by
      dsimp only [P00]; rw [prefixProb_mkLaw2_false]; norm_num
    have hP00_t : prefixProb P00 [true] = 0 := by
      dsimp only [P00]; rw [prefixProb_mkLaw2_true]; norm_num
    simp only [List.nil_append, prefixProb_nil, hP00_f, hP00_t] at hstep0
    have hMf_le : M [false] ≤ 1 := by linarith [hM00.2]
    have hstep1 := hM01.1.2 [false] (by decide)
    have hP01_f : prefixProb P01 [false] = 1 / 2 := by
      dsimp only [P01]; rw [prefixProb_mkLaw2_false]; norm_num
    have hP01_ff : prefixProb P01 [false, false] = 0 := by
      dsimp only [P01]; rw [prefixProb_mkLaw2_leaf]
    have hP01_ft : prefixProb P01 [false, true] = 1 / 2 := by
      dsimp only [P01]; rw [prefixProb_mkLaw2_leaf]
    simp only [List.cons_append, List.nil_append, hP01_f, hP01_ff, hP01_ft] at hstep1
    rw [expect_diracLaw]
    have hof : List.ofFn (fun i : Fin 2 => if i.val = 0 then false else true) = [false, true] := by
      decide
    rw [hof]
    linarith

/-- Exact rational arithmetic receipts (`ℚ`) for the `2.0x` composite e-process vs. test
supermartingale separation (`E_Q[E_2] = 8/3`, `sup TSM = 4/3`). -/
theorem rat_two_x_separation_exact :
    ((5 / 6 : ℚ) * (9 / 20) = 3 / 8) ∧
    ((5 / 12 : ℚ) * (9 / 10) = 3 / 8) ∧
    ((5 / 6 : ℚ) * (9 / 10) = 3 / 4) ∧
    ((1 : ℚ) / (3 / 8) = 8 / 3) ∧
    ((1 : ℚ) / (3 / 4) = 4 / 3) ∧
    ((8 / 3 : ℚ) = 2 * (4 / 3)) ∧
    ((1 / 12 : ℚ) + 1 / 12 + 11 / 24 + 3 / 8 = 1) ∧
    ((7 / 24 : ℚ) + 7 / 24 + 1 / 24 + 3 / 8 = 1) := by
  norm_num

/-- Executable `decide`-verified cleared-denominator (`* 24` / `* 120`) integer receipts for the
`2.0x` separation (`5 * 9 = 45`, `45 * 8 = 120 * 3`, `5 * 9 * 4 = 6 * 10 * 3`, `8 = 2 * 4`). -/
theorem rat_two_x_separation_decide :
    (5 * 9 * 8 = 6 * 20 * 3) ∧
    (5 * 9 * 8 = 12 * 10 * 3) ∧
    (5 * 9 * 4 = 6 * 10 * 3) ∧
    (8 * 3 = 2 * (4 * 3)) ∧
    (2 + 2 + 11 + 9 = 24) ∧
    (7 + 7 + 1 + 9 = 24) ∧
    (2 * 1 = 2) := by
  decide

end PNP.ForkConvexCompositeEProcessCore
