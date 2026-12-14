/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.AGG21ExactHyperplaneSmallMissCore

/-!
# Intersection Patterns, Total Domination, and the Asymptotics of `ec(n)` (AGG21, Section 3)

This module formalizes the second half of Section 3 of James Aaronson, Carla Groenland, Andrzej
Grzesik, Tom Johnston, and Bartłomiej Kielak, *"Exact hyperplane covers for subsets of the
hypercube"*, *Discrete Mathematics* 344(9):112490, 2021
(`https://doi.org/10.1016/j.disc.2021.112490`), `arXiv:2010.00315v4`
(`https://doi.org/10.48550/arXiv.2010.00315`).

## Main Components

1. **Lemma 9 (`[AGG21-E6]`):** an *intersection pattern* (`IsPattern`) is a nonempty set
   `H ∩ {0, 1}^n` for a hyperplane `H`; `card_patterns_le` proves that there are at most
   `2 ^ (n ^ 2)` of them, by decoding every pattern from an `n`-tuple of cube points
   (`decodePattern`, `exists_code_of_isPattern`).  The nonemptiness requirement is needed
   (`agg21_lemma9_nonempty_guard`).
2. **Lemma 10 without an external citation (`[AGG21-E1]`):** `agg21_lemma10` constructs a total
   dominating set of the hypercube graph of size at most `2 ^ (n + 1) / n` for every `n ≥ 1` as the
   kernel of the `𝔽₂`-syndrome map whose columns are all vectors of `𝔽₂^k` (including zero),
   `k = ⌊log₂ n⌋`; `card_mul_ge_of_totalDominating` is the matching lower bound `2 ^ n / n`.
3. **Theorem 2, upper bound (`[AGG21-E4]`):** every subset of a Hamming sphere is cut out by a
   hyperplane with coefficients in `{±1, ±2}` (`sphereHyp`, no generic irrational directions),
   empty sphere pieces are skipped, and `agg21_theorem2_upper` gives `ec(n) ≤ 2 ^ (n + 1) / n`.
4. **Theorem 2, lower bound (`[AGG21-E3]`):** Alon's counting argument `agg21_alon_lower`
   (`ec(n) ≥ 2 ^ n / n ^ 2` for all `n ≥ 1`), which implies the bound `2 ^ (n - 2) / n ^ 2` of
   Theorem 2 (`agg21_theorem2`), and the derandomized form `agg21_random_construction` of the
   paper's probabilistic proof.
-/

set_option autoImplicit false

namespace PNP.AGG21HammingDominationAndAsympCore

open scoped BigOperators
open Finset
open PNP.DY22ExactHyperplaneCoverCore PNP.AGG21ExactHyperplaneSmallMissCore

/-! ## Section 1: Intersection Patterns and Lemma 9 -/

/-- The real `{0, 1}`-vector of a cube point. -/
def realVec {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ := fun i => bit (x i)

/-- Coordinatewise addition modulo `2` of cube points (the operation `⊕` of Lemma 9). -/
def xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)

/-- An **intersection pattern** of `{0, 1}^n`: a nonempty set of the form `H ∩ {0, 1}^n` for a
hyperplane `H` (with nonzero normal vector). -/
def IsPattern {n : ℕ} (P : Finset (Fin n → Bool)) : Prop :=
  P.Nonempty ∧ ∃ H : AffineHyperplane ℝ n, H.normal ≠ 0 ∧ ∀ x, x ∈ P ↔ H.containsBool x

open Classical in
/-- The finite set of all intersection patterns of `{0, 1}^n`. -/
noncomputable def patterns (n : ℕ) : Finset (Finset (Fin n → Bool)) :=
  Finset.univ.filter IsPattern

/-- Membership in `patterns n`. -/
theorem mem_patterns {n : ℕ} {P : Finset (Fin n → Bool)} : P ∈ patterns n ↔ IsPattern P := by
  classical
  simp [patterns]

open Classical in
/-- **Decoding of Lemma 9.** The tuple `(x, v₁, …, vₙ)` of cube points is decoded to the set of
cube points `y` such that `y ⊕ x` lies in the real linear span of `v₁, …, vₙ`. -/
noncomputable def decodePattern {n : ℕ} (t : Fin (n + 1) → (Fin (n + 1) → Bool)) :
    Finset (Fin (n + 1) → Bool) :=
  Finset.univ.filter fun y =>
    realVec (xorVec y (t 0)) ∈ Submodule.span ℝ (Set.range fun j : Fin n => realVec (t j.succ))

/-- The linear functional `z ↦ ∑ c_i z_i`. -/
def dotMap {n : ℕ} (c : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ i, c i * z i
  map_add' z w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.mul_sum, mul_left_comm]

/-- `dotMap c` on a standard basis vector. -/
theorem dotMap_single {n : ℕ} (c : Fin n → ℝ) (i : Fin n) : dotMap c (Pi.single i 1) = c i := by
  change ∑ j, c j * (Pi.single i (1 : ℝ) : Fin n → ℝ) j = c i
  simp [Pi.single_apply]

/-- **Reflection identity of Lemma 9.** Reflecting the cube at `x` turns the hyperplane `H`
through `x` into a linear hyperplane: the reflected normal applied to `y ⊕ x` is
`⟨v, y⟩ - ⟨v, x⟩`. -/
theorem dotMap_reflect {n : ℕ} (H : AffineHyperplane ℝ n) (x y : Fin n → Bool) :
    dotMap (fun i => if x i = true then -H.normal i else H.normal i) (realVec (xorVec y x)) =
      H.evalBool y - H.evalBool x := by
  rw [evalBool_eq_sum_bit, evalBool_eq_sum_bit, ← Finset.sum_sub_distrib]
  change ∑ i, (if x i = true then -H.normal i else H.normal i) * realVec (xorVec y x) i = _
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold realVec xorVec
  cases x i <;> cases y i <;> simp

/-- A set of vectors containing `0` whose span has dimension at most `n` is spanned by an
`n`-tuple of its elements. -/
theorem exists_fin_span_eq {m n : ℕ} (s : Set (Fin m → ℝ)) (h0 : (0 : Fin m → ℝ) ∈ s)
    (hfin : Module.finrank ℝ (Submodule.span ℝ s) ≤ n) :
    ∃ v : Fin n → (Fin m → ℝ), (∀ j, v j ∈ s) ∧
      Submodule.span ℝ (Set.range v) = Submodule.span ℝ s := by
  obtain ⟨g, hg_mem, hg_span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  refine ⟨fun j => if h : j.val < Module.finrank ℝ (Submodule.span ℝ s) then g ⟨j.val, h⟩ else 0,
    fun j => ?_, ?_⟩
  · beta_reduce
    split_ifs with h
    · exact hg_mem _
    · exact h0
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe]
      split_ifs with h
      · exact Submodule.subset_span (hg_mem _)
      · exact Submodule.zero_mem _
    · refine le_of_eq_of_le hg_span.symm (Submodule.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span ⟨⟨j.val, lt_of_lt_of_le j.isLt hfin⟩, ?_⟩
      simp [j.isLt]

/-- **Lemma 9, encoding step.** Every intersection pattern of `{0, 1}^(n + 1)` is decoded from
some `(n + 1)`-tuple of cube points: a point `x` of the pattern followed by at most `n` points of
`x ⊕ P` spanning the linear hull of `x ⊕ P`. -/
theorem exists_code_of_isPattern {n : ℕ} {P : Finset (Fin (n + 1) → Bool)} (hP : IsPattern P) :
    ∃ t, decodePattern t = P := by
  classical
  obtain ⟨⟨x, hx⟩, H, hH0, hH⟩ := hP
  have hxo : H.evalBool x = H.offset := (hH x).mp hx
  have hker : ∀ y, dotMap (fun i => if x i = true then -H.normal i else H.normal i)
      (realVec (xorVec y x)) = H.evalBool y - H.evalBool x := fun y => dotMap_reflect H x y
  have hsker : Submodule.span ℝ ((fun y => realVec (xorVec y x)) '' (P : Set (Fin (n + 1) → Bool))) ≤
      LinearMap.ker (dotMap fun i => if x i = true then -H.normal i else H.normal i) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    have hyo : H.evalBool y = H.offset := (hH y).mp hy
    rw [SetLike.mem_coe, LinearMap.mem_ker, hker, hyo, hxo, sub_self]
  have hne_top : Submodule.span ℝ
      ((fun y => realVec (xorVec y x)) '' (P : Set (Fin (n + 1) → Bool))) ≠ ⊤ := by
    intro htop
    apply hH0
    funext i
    have hmem : (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) ∈
        LinearMap.ker (dotMap fun i => if x i = true then -H.normal i else H.normal i) :=
      hsker (htop ▸ Submodule.mem_top)
    rw [LinearMap.mem_ker, dotMap_single] at hmem
    revert hmem
    cases x i <;> simp
  have hfin : Module.finrank ℝ (Submodule.span ℝ
      ((fun y => realVec (xorVec y x)) '' (P : Set (Fin (n + 1) → Bool)))) ≤ n := by
    have h := Submodule.finrank_lt hne_top
    rw [Module.finrank_fin_fun] at h
    omega
  have h0 : (0 : Fin (n + 1) → ℝ) ∈
      (fun y => realVec (xorVec y x)) '' (P : Set (Fin (n + 1) → Bool)) := by
    refine ⟨x, hx, ?_⟩
    funext i
    simp [realVec, xorVec]
  obtain ⟨v, hv_mem, hv_span⟩ := exists_fin_span_eq _ h0 hfin
  choose yj hyj_mem hyj_eq using hv_mem
  refine ⟨Fin.cons x fun j : Fin n => xorVec (yj j) x, ?_⟩
  have hfun : (fun j : Fin n => realVec
      ((Fin.cons x fun j : Fin n => xorVec (yj j) x : Fin (n + 1) → Fin (n + 1) → Bool) j.succ)) =
      v := funext fun j => by
    rw [Fin.cons_succ]
    exact hyj_eq j
  ext y
  simp only [decodePattern, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero, hfun,
    hv_span]
  constructor
  · intro hy
    have h := hsker hy
    rw [LinearMap.mem_ker, hker, sub_eq_zero] at h
    exact (hH y).mpr (h.trans hxo)
  · intro hy
    exact Submodule.subset_span ⟨y, hy, rfl⟩

/-- **Lemma 9.** `{0, 1}^n` has at most `2 ^ (n ^ 2)` intersection patterns. -/
theorem card_patterns_le (n : ℕ) : (patterns n).card ≤ 2 ^ (n ^ 2) := by
  classical
  cases n with
  | zero =>
    have h0 : patterns 0 = ∅ := by
      ext P
      simp only [mem_patterns, Finset.notMem_empty, iff_false]
      rintro ⟨_, H, hH0, _⟩
      exact hH0 (Subsingleton.elim _ _)
    rw [h0]
    simp
  | succ n =>
    have hsub : patterns (n + 1) ⊆ Finset.univ.image decodePattern := by
      intro P hP
      obtain ⟨t, ht⟩ := exists_code_of_isPattern (mem_patterns.mp hP)
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
    calc (patterns (n + 1)).card ≤ (Finset.univ.image decodePattern).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (n + 1) → (Fin (n + 1) → Bool))).card := Finset.card_image_le
      _ = 2 ^ ((n + 1) ^ 2) := by
          rw [Finset.card_univ, Fintype.card_fun, card_cube, Fintype.card_fin, ← pow_mul, sq]

/-- Every single cube point is an intersection pattern (for `n ≥ 1`). -/
theorem isPattern_singleton {n : ℕ} (hn : 0 < n) (p : Fin n → Bool) :
    IsPattern ({p} : Finset (Fin n → Bool)) :=
  ⟨Finset.singleton_nonempty p, pointHyp p,
    mismatchHyp_normal_ne_zero p _ 0 (i := ⟨0, hn⟩) one_ne_zero,
    fun x => by rw [Finset.mem_singleton, pointHyp_containsBool]⟩

/-- **The nonemptiness requirement in Lemma 9 is needed (`[AGG21-E6]`).** For `n = 1` there are
exactly `2 = 2 ^ (1 ^ 2)` intersection patterns, while the empty set is also a hyperplane section
(`x_1 = 2`); counting it would break the bound. -/
theorem agg21_lemma9_nonempty_guard :
    (patterns 1).card = 2 ∧
      ∃ H : AffineHyperplane ℝ 1, H.normal ≠ 0 ∧ ∀ x, ¬ H.containsBool x := by
  classical
  refine ⟨le_antisymm (by simpa using card_patterns_le 1) ?_, ⟨fun _ => 1, 2⟩, ?_, fun x => ?_⟩
  · have hinj : Set.InjOn (fun p : Fin 1 → Bool => ({p} : Finset (Fin 1 → Bool)))
        ((Finset.univ : Finset (Fin 1 → Bool)) : Set (Fin 1 → Bool)) :=
      fun p _ q _ h => Finset.singleton_injective h
    have h := Finset.card_le_card_of_injOn (fun p : Fin 1 → Bool => ({p} : Finset (Fin 1 → Bool)))
      (fun p _ => mem_patterns.mpr (isPattern_singleton Nat.one_pos p)) hinj
    rwa [Finset.card_univ, card_cube] at h
  · intro h
    have h1 := congrFun h 0
    simp at h1
  · unfold AffineHyperplane.containsBool
    rw [evalBool_eq_sum_bit]
    simp only [Fin.sum_univ_one, one_mul]
    cases x 0 <;> norm_num

/-! ## Section 2: Hamming Spheres and Total Domination of the Hypercube (Lemma 10) -/

/-- Flipping coordinate `j` of a cube point. -/
def flipCoord {n : ℕ} (x : Fin n → Bool) (j : Fin n) : Fin n → Bool := Function.update x j (!x j)

/-- The flipped coordinate. -/
theorem flipCoord_same {n : ℕ} (x : Fin n → Bool) (j : Fin n) : flipCoord x j j = !x j := by
  simp [flipCoord]

/-- The other coordinates are unchanged. -/
theorem flipCoord_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : i ≠ j) :
    flipCoord x j i = x i := by
  simp [flipCoord, h]

/-- Flipping twice is the identity. -/
theorem flipCoord_flipCoord {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    flipCoord (flipCoord x j) j = x := by
  funext i
  by_cases h : i = j
  · subst h
    rw [flipCoord_same, flipCoord_same]
    simp
  · rw [flipCoord_ne _ h, flipCoord_ne _ h]

/-- The Hamming distance `d(x, y) = |{i : x_i ≠ y_i}|`. -/
def hdist {n : ℕ} (x y : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i ≠ y i).card

/-- The Hamming distance is symmetric. -/
theorem hdist_comm {n : ℕ} (x y : Fin n → Bool) : hdist x y = hdist y x := by
  unfold hdist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ne_comm

/-- A coordinate flip is at Hamming distance `1`. -/
theorem hdist_flipCoord {n : ℕ} (x : Fin n → Bool) (j : Fin n) : hdist x (flipCoord x j) = 1 := by
  unfold hdist
  rw [Finset.card_eq_one]
  refine ⟨j, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hij
    exact h (flipCoord_ne x hij).symm
  · rintro rfl
    rw [flipCoord_same]
    cases x i <;> simp

/-- Hamming distance `1` means a single coordinate flip. -/
theorem hdist_eq_one_iff {n : ℕ} (x y : Fin n → Bool) : hdist x y = 1 ↔ ∃ j, y = flipCoord x j := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
    refine ⟨j, ?_⟩
    funext i
    have hi : x i ≠ y i ↔ i = j := by
      have h1 : i ∈ (Finset.univ.filter fun i => x i ≠ y i) ↔ i ∈ ({j} : Finset (Fin n)) := by
        rw [hj]
      simpa using h1
    by_cases hij : i = j
    · have h2 := hi.mpr hij
      rw [hij, flipCoord_same]
      rw [hij] at h2
      revert h2
      cases x j <;> cases y j <;> simp
    · rw [flipCoord_ne x hij]
      by_contra hne
      exact hij (hi.mp fun h => hne h.symm)
  · rintro ⟨j, rfl⟩
    exact hdist_flipCoord x j

/-- The Hamming sphere `S(c) = {y : d(c, y) = 1}` of radius `1`. -/
def sphere {n : ℕ} (c : Fin n → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun y => hdist c y = 1

/-- Membership in a Hamming sphere. -/
theorem mem_sphere {n : ℕ} {c y : Fin n → Bool} : y ∈ sphere c ↔ hdist c y = 1 := by
  simp [sphere]

/-- A Hamming sphere has at most `n` points. -/
theorem card_sphere_le {n : ℕ} (c : Fin n → Bool) : (sphere c).card ≤ n := by
  have hsub : sphere c ⊆ Finset.univ.image (flipCoord c) := by
    intro y hy
    obtain ⟨j, rfl⟩ := (hdist_eq_one_iff c y).mp (mem_sphere.mp hy)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  calc (sphere c).card ≤ (Finset.univ.image (flipCoord c)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

/-- `D` is a **total dominating set** of the hypercube graph: every vertex has a neighbour in
`D`, i.e. the Hamming spheres centred at the points of `D` cover the cube. -/
def IsTotalDominating {n : ℕ} (D : Finset (Fin n → Bool)) : Prop :=
  ∀ x, ∃ d ∈ D, hdist d x = 1

/-- The `𝔽₂`-syndrome `∑_{i : x_i = 1} col_i` of a cube point with respect to columns `col`. -/
def syndrome {n k : ℕ} (col : Fin n → (Fin k → ZMod 2)) (x : Fin n → Bool) : Fin k → ZMod 2 :=
  ∑ i, if x i = true then col i else 0

/-- In `𝔽₂^k` every vector is its own negative. -/
theorem add_self_zmod_two {k : ℕ} (g : Fin k → ZMod 2) : g + g = 0 := by
  funext b
  exact CharTwo.add_self_eq_zero (g b)

/-- Flipping coordinate `j` changes the syndrome by the column `col j`. -/
theorem syndrome_flipCoord {n k : ℕ} (col : Fin n → (Fin k → ZMod 2)) (x : Fin n → Bool)
    (j : Fin n) : syndrome col (flipCoord x j) = syndrome col x + col j := by
  unfold syndrome
  rw [← Finset.add_sum_erase Finset.univ (fun i => if flipCoord x j i = true then col i else 0)
      (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i => if x i = true then col i else 0)
      (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, (if flipCoord x j i = true then col i else 0) =
      ∑ i ∈ Finset.univ.erase j, (if x i = true then col i else 0) :=
    Finset.sum_congr rfl fun i hi => by rw [flipCoord_ne x (Finset.ne_of_mem_erase hi)]
  rw [hrest, flipCoord_same]
  cases x j
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, zero_add]
    abel
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, zero_add, ite_true]
    rw [add_comm (col j), add_assoc, add_self_zmod_two, add_zero]

/-- **The `𝔽₂` total dominating code (`[AGG21-E1]`).** If `2 ^ k ≤ n`, then the hypercube graph on
`{0, 1}^n` has a total dominating set `D` with `2 ^ k * |D| ≤ 2 ^ n`: choose columns `col` hitting
every vector of `𝔽₂^k` (including zero) and let `D` be the kernel of the syndrome.  Every `x` is
adjacent to `x ⊕ e_j ∈ D`, where column `j` equals the syndrome of `x`. -/
theorem exists_totalDominating_of_pow_le {n k : ℕ} (hk : 2 ^ k ≤ n) :
    ∃ D : Finset (Fin n → Bool), IsTotalDominating D ∧ 2 ^ k * D.card ≤ 2 ^ n := by
  classical
  have hcard : Fintype.card (Fin k → ZMod 2) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    exact hk
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hcol : ∀ g, Function.invFun emb (emb g) = g := Function.leftInverse_invFun emb.injective
  refine ⟨Finset.univ.filter fun x => syndrome (Function.invFun emb) x = 0, fun x => ?_, ?_⟩
  · refine ⟨flipCoord x (emb (syndrome (Function.invFun emb) x)), ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [syndrome_flipCoord, hcol, add_self_zmod_two]⟩
    · rw [hdist_comm]
      exact hdist_flipCoord x _
  · have hinj : Function.Injective
        (fun gd : (Fin k → ZMod 2) ×
            {d // d ∈ Finset.univ.filter fun x => syndrome (Function.invFun emb) x = 0} =>
          flipCoord gd.2.1 (emb gd.1)) := by
      rintro ⟨g, d, hd⟩ ⟨g', d', hd'⟩ h
      have hd0 : syndrome (Function.invFun emb) d = 0 := (Finset.mem_filter.mp hd).2
      have hd0' : syndrome (Function.invFun emb) d' = 0 := (Finset.mem_filter.mp hd').2
      have hs := congrArg (syndrome (Function.invFun emb)) h
      simp only [syndrome_flipCoord, hcol, hd0, hd0', zero_add] at hs
      subst hs
      have h2 := congrArg (fun z => flipCoord z (emb g)) h
      simp only [flipCoord_flipCoord] at h2
      subst h2
      rfl
    have h := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe,
      card_cube] at h
    exact h

/-- **Lemma 10 (`[AGG21-E1]`).** For every `n ≥ 1` the hypercube graph on `{0, 1}^n` has a total
dominating set with at most `2 ^ (n + 1) / n` vertices. -/
theorem agg21_lemma10 {n : ℕ} (hn : 1 ≤ n) :
    ∃ D : Finset (Fin n → Bool), IsTotalDominating D ∧ D.card * n ≤ 2 ^ (n + 1) := by
  obtain ⟨D, hD, hcard⟩ :=
    exists_totalDominating_of_pow_le (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  refine ⟨D, hD, ?_⟩
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  calc D.card * n ≤ D.card * 2 ^ (Nat.log 2 n + 1) := Nat.mul_le_mul_left _ hlt.le
    _ = 2 * (2 ^ Nat.log 2 n * D.card) := by ring
    _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ hcard
    _ = 2 ^ (n + 1) := by ring

/-- The **total domination number** of the hypercube graph on `{0, 1}^n`. -/
noncomputable def totalDomNumber (n : ℕ) : ℕ :=
  sInf {m | ∃ D : Finset (Fin n → Bool), IsTotalDominating D ∧ D.card = m}

/-- **Lemma 10, as a bound on the total domination number:** it is at most `2 ^ (n + 1) / n`. -/
theorem totalDomNumber_mul_le {n : ℕ} (hn : 1 ≤ n) : totalDomNumber n * n ≤ 2 ^ (n + 1) := by
  obtain ⟨D, hD, hcard⟩ := agg21_lemma10 hn
  have h : totalDomNumber n ≤ D.card := Nat.sInf_le ⟨D, hD, rfl⟩
  exact (Nat.mul_le_mul_right n h).trans hcard

/-- **Remark after Lemma 10.** Since the hypercube graph is `n`-regular, every total dominating
set has at least `2 ^ n / n` vertices. -/
theorem card_mul_ge_of_totalDominating {n : ℕ} {D : Finset (Fin n → Bool)}
    (hD : IsTotalDominating D) : 2 ^ n ≤ D.card * n := by
  have hsub : (Finset.univ : Finset (Fin n → Bool)) ⊆ D.biUnion sphere := by
    intro x _
    obtain ⟨d, hd, hdx⟩ := hD x
    exact Finset.mem_biUnion.mpr ⟨d, hd, mem_sphere.mpr hdx⟩
  calc 2 ^ n = (Finset.univ : Finset (Fin n → Bool)).card := by rw [Finset.card_univ, card_cube]
    _ ≤ (D.biUnion sphere).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ D, (sphere d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ D, n := Finset.sum_le_sum fun d _ => card_sphere_le d
    _ = D.card * n := by simp

/-! ## Section 3: Subsets of Hamming Spheres and the Upper Bound of Theorem 2 (`[AGG21-E4]`) -/

/-- **The sphere-subset hyperplane (`[AGG21-E4]`).** For `A ⊆ S(c)`, the reflection at `c` of the
integer hyperplane `∑_{i ∈ I} x_i + 2 ∑_{i ∉ I} x_i = 1`, where `I` is the set of flip directions
of `A`.  It replaces the generic irrational perturbation used in the paper. -/
def sphereHyp {n : ℕ} (c : Fin n → Bool) (A : Finset (Fin n → Bool)) : AffineHyperplane ℝ n :=
  mismatchHyp c (fun i => if flipCoord c i ∈ A then 1 else 2) 1

/-- The sphere-subset hyperplane has a nonzero normal vector (for `n ≥ 1`). -/
theorem sphereHyp_normal_ne_zero {n : ℕ} (c : Fin n → Bool) (A : Finset (Fin n → Bool))
    (i : Fin n) : (sphereHyp c A).normal ≠ 0 :=
  mismatchHyp_normal_ne_zero c _ 1 (i := i) (by split_ifs <;> norm_num)

/-- **Every subset of a Hamming sphere is a hyperplane section.** For `A ⊆ S(c)` (possibly empty),
the cube points of `sphereHyp c A` are exactly the points of `A`. -/
theorem sphereHyp_containsBool {n : ℕ} (c : Fin n → Bool) {A : Finset (Fin n → Bool)}
    (hA : A ⊆ sphere c) (x : Fin n → Bool) : (sphereHyp c A).containsBool x ↔ x ∈ A := by
  unfold sphereHyp
  rw [mismatchHyp_containsBool]
  have hcast : (∑ i, if x i ≠ c i then (if flipCoord c i ∈ A then (1 : ℝ) else 2) else 0) =
      ((∑ i, if x i ≠ c i then (if flipCoord c i ∈ A then 1 else 2) else 0 : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hcast]
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  rw [h1, Nat.cast_inj]
  constructor
  · intro hsum
    have hex : ∃ j, x j ≠ c j := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero fun i _ => by simp [hcon i]] at hsum
      omega
    obtain ⟨j, hj⟩ := hex
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hsum
    simp only [hj, ne_eq, not_false_eq_true, ite_true] at hsum
    have hjA : flipCoord c j ∈ A := by
      by_contra h
      simp only [h, ite_false] at hsum
      omega
    simp only [hjA, ite_true] at hsum
    have hrest : ∑ i ∈ Finset.univ.erase j,
        (if ¬ x i = c i then (if flipCoord c i ∈ A then 1 else 2) else 0) = 0 := by omega
    have hx : x = flipCoord c j := by
      funext i
      by_cases hij : i = j
      · rw [hij, flipCoord_same]
        revert hj
        cases x j <;> cases c j <;> simp
      · rw [flipCoord_ne c hij]
        by_contra hne
        have h0 := (Finset.sum_eq_zero_iff.mp hrest) i
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        simp only [hne, not_false_eq_true, ite_true] at h0
        split_ifs at h0
    rw [hx]
    exact hjA
  · intro hxA
    obtain ⟨j, rfl⟩ := (hdist_eq_one_iff c x).mp (mem_sphere.mp (hA hxA))
    rw [Finset.sum_eq_single j]
    · rw [flipCoord_same]
      simp only [hxA, ite_true]
      cases c j <;> simp
    · intro i _ hij
      simp [flipCoord_ne c hij]
    · intro h
      exact absurd (Finset.mem_univ j) h

/-- **Covering by Hamming spheres (upper bound of Theorem 2).** If `D` is a total dominating set
of the hypercube graph, then every `B ⊆ {0, 1}^n` has a proper exact cover by at most `|D|`
hyperplanes: one hyperplane for each nonempty piece `B ∩ S(d)`, `d ∈ D` (empty pieces are
skipped, since the empty set is not an intersection pattern). -/
theorem exactCoverable_of_totalDominating {n : ℕ} (hn : 0 < n) {D : Finset (Fin n → Bool)}
    (hD : IsTotalDominating D) (B : Finset (Fin n → Bool)) : ExactCoverable B D.card := by
  classical
  refine ⟨(D.toList.filter fun d => decide (B ∩ sphere d).Nonempty).map
    fun d => sphereHyp d (B ∩ sphere d), ?_, ?_, fun x => ?_⟩
  · rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · intro H hH
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hH
    exact sphereHyp_normal_ne_zero d _ ⟨0, hn⟩
  · simp only [List.mem_map, List.mem_filter, Finset.mem_toList, decide_eq_true_eq,
      exists_exists_and_eq_and]
    constructor
    · intro hx
      obtain ⟨d, hd, hdx⟩ := hD x
      have hmem : x ∈ B ∩ sphere d := Finset.mem_inter.mpr ⟨hx, mem_sphere.mpr hdx⟩
      exact ⟨d, ⟨hd, ⟨x, hmem⟩⟩,
        (sphereHyp_containsBool d Finset.inter_subset_right x).mpr hmem⟩
    · rintro ⟨d, _, hxd⟩
      exact (Finset.mem_inter.mp ((sphereHyp_containsBool d Finset.inter_subset_right x).mp hxd)).1

/-- **Theorem 2, upper bound.** For every positive integer `n`, `ec(n) ≤ 2 ^ (n + 1) / n`. -/
theorem agg21_theorem2_upper {n : ℕ} (hn : 1 ≤ n) : ecN n * n ≤ 2 ^ (n + 1) := by
  obtain ⟨D, hD, hcard⟩ := agg21_lemma10 hn
  have h : ecN n ≤ D.card :=
    Finset.sup_le fun B _ => ec_le (exactCoverable_of_totalDominating hn hD B)
  exact (Nat.mul_le_mul_right n h).trans hcard

/-! ## Section 4: Alon's Lower Bound and Theorem 2 (`[AGG21-E3]`) -/

/-- Every nonempty `B ⊆ {0, 1}^n` (`n ≥ 1`) is a union of `ec(n)` intersection patterns
(repetitions allowed). -/
theorem exists_pattern_family {n : ℕ} (hn : 0 < n) {B : Finset (Fin n → Bool)} (hB : B.Nonempty) :
    ∃ g : Fin (ecN n) → Finset (Fin n → Bool),
      (∀ j, g j ∈ patterns n) ∧ Finset.univ.biUnion g = B := by
  classical
  obtain ⟨C, hlen, hnd, hcov⟩ := exactCoverable_ec_of_pos hn B
  have hlen' : C.length ≤ ecN n := hlen.trans (ec_le_ecN B)
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨H₀, hH₀, hb₀H⟩ := (hcov b₀).mp hb₀
  have hsec_sub : ∀ H ∈ C, (Finset.univ.filter fun x => H.containsBool x) ⊆ B := fun H hH x hx =>
    (hcov x).mpr ⟨H, hH, (Finset.mem_filter.mp hx).2⟩
  have hsec_pat : ∀ H ∈ C, (Finset.univ.filter fun x => H.containsBool x).Nonempty →
      (Finset.univ.filter fun x => H.containsBool x) ∈ patterns n := fun H hH hne =>
    mem_patterns.mpr ⟨hne, H, hnd H hH, fun x => by simp⟩
  have hpick : ∀ j : ℕ, ∃ H ∈ C, (Finset.univ.filter fun x => H.containsBool x).Nonempty ∧
      ∀ h : j < C.length, (Finset.univ.filter fun x => C[j].containsBool x).Nonempty → H = C[j] := by
    intro j
    by_cases h : j < C.length
    · by_cases hne : (Finset.univ.filter fun x => C[j].containsBool x).Nonempty
      · exact ⟨C[j], List.getElem_mem h, hne, fun _ _ => rfl⟩
      · exact ⟨H₀, hH₀, ⟨b₀, by simp [hb₀H]⟩, fun _ hne' => absurd hne' hne⟩
    · exact ⟨H₀, hH₀, ⟨b₀, by simp [hb₀H]⟩, fun h' => absurd h' h⟩
  choose pick hpick_mem hpick_ne hpick_eq using hpick
  refine ⟨fun j => Finset.univ.filter fun x => (pick j.val).containsBool x,
    fun j => hsec_pat _ (hpick_mem _) (hpick_ne _), ?_⟩
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    exact hsec_sub _ (hpick_mem _) hxj
  · intro x hx
    obtain ⟨H, hH, hxH⟩ := (hcov x).mp hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hH
    refine Finset.mem_biUnion.mpr ⟨⟨j, lt_of_lt_of_le hj hlen'⟩, Finset.mem_univ _, ?_⟩
    have hne : (Finset.univ.filter fun x => C[j].containsBool x).Nonempty := ⟨x, by simp [hxH]⟩
    rw [Finset.mem_filter, hpick_eq j hj hne]
    exact ⟨Finset.mem_univ _, hxH⟩

/-- **Alon's improvement of the lower bound of Theorem 2 (`[AGG21-E3]`).** For every `n ≥ 1`,
`ec(n) ≥ 2 ^ n / n ^ 2`: each of the `2 ^ (2 ^ n) - 1` nonempty subsets of the cube is a union of
`ec(n)` of the at most `2 ^ (n ^ 2)` intersection patterns, so
`2 ^ (n ^ 2 · ec(n)) ≥ 2 ^ (2 ^ n) - 1`, and the parity of both sides gives
`n ^ 2 · ec(n) ≥ 2 ^ n`. -/
theorem agg21_alon_lower {n : ℕ} (hn : 1 ≤ n) : 2 ^ n ≤ n ^ 2 * ecN n := by
  classical
  have hsub : (Finset.univ.filter fun B : Finset (Fin n → Bool) => B.Nonempty) ⊆
      (Fintype.piFinset fun _ : Fin (ecN n) => patterns n).image
        fun g => Finset.univ.biUnion g := by
    intro B hB
    obtain ⟨g, hg, hgB⟩ := exists_pattern_family hn (Finset.mem_filter.mp hB).2
    exact Finset.mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr hg, hgB⟩
  have hcard1 : (Finset.univ.filter fun B : Finset (Fin n → Bool) => B.Nonempty).card =
      2 ^ (2 ^ n) - 1 := by
    have h1 : (Finset.univ.filter fun B : Finset (Fin n → Bool) => B.Nonempty) =
        Finset.univ.erase ∅ := by
      ext B
      simp [Finset.nonempty_iff_ne_empty]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      card_cube]
  have hcard2 : ((Fintype.piFinset fun _ : Fin (ecN n) => patterns n).image
      fun g => Finset.univ.biUnion g).card ≤ 2 ^ (n ^ 2 * ecN n) := by
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset_const, pow_mul]
    exact Nat.pow_le_pow_left (card_patterns_le n) _
  have hmain : 2 ^ (2 ^ n) - 1 ≤ 2 ^ (n ^ 2 * ecN n) := by
    rw [← hcard1]
    exact (Finset.card_le_card hsub).trans hcard2
  by_contra hcon
  push Not at hcon
  have h1 : 2 ^ (n ^ 2 * ecN n + 1) ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) hcon
  have h2 : 2 ^ (n ^ 2 * ecN n + 1) = 2 * 2 ^ (n ^ 2 * ecN n) := by ring
  have h3 : 0 < 2 ^ (n ^ 2 * ecN n) := by positivity
  have h4 : 2 ^ (2 ^ n) ≤ 2 ^ 1 := by omega
  have h5 : 2 ^ n ≤ 1 := (Nat.pow_le_pow_iff_right (by norm_num)).mp h4
  have h6 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

/-- **Theorem 2.** For any positive integer `n`, `2 ^ (n - 2) / n ^ 2 ≤ ec(n) ≤ 2 ^ (n + 1) / n`. -/
theorem agg21_theorem2 {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 2) ≤ n ^ 2 * ecN n ∧ ecN n * n ≤ 2 ^ (n + 1) :=
  ⟨(Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 2)).trans (agg21_alon_lower hn),
    agg21_theorem2_upper hn⟩

/-! ## Section 5: The Random Construction of Theorem 2, Derandomized by Counting -/

/-- At most half of all subsets of the cube have more than `2 ^ (n - 1)` points (complementation
is an injection into the sets with fewer points). -/
theorem two_mul_card_filter_gt_half {n : ℕ} (hn : 1 ≤ n) :
    2 * (Finset.univ.filter fun S : Finset (Fin n → Bool) => 2 ^ (n - 1) < S.card).card ≤
      2 ^ (2 ^ n) := by
  classical
  have hN : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hdisj : Disjoint (Finset.univ.filter fun S : Finset (Fin n → Bool) => 2 ^ (n - 1) < S.card)
      ((Finset.univ.filter fun S : Finset (Fin n → Bool) => 2 ^ (n - 1) < S.card).image compl) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS'
    rw [Finset.mem_filter] at hS hT
    have h1 := Finset.card_compl T
    rw [card_cube] at h1
    have h2 := Finset.card_le_univ T
    rw [card_cube] at h2
    omega
  have hcard : ((Finset.univ.filter fun S : Finset (Fin n → Bool) => 2 ^ (n - 1) < S.card).image
      compl).card = (Finset.univ.filter fun S : Finset (Fin n → Bool) => 2 ^ (n - 1) < S.card).card :=
    Finset.card_image_of_injective _ compl_injective
  have hle := Finset.card_le_card (Finset.subset_univ
    ((Finset.univ.filter fun S : Finset (Fin n → Bool) => 2 ^ (n - 1) < S.card) ∪
      (Finset.univ.filter fun S : Finset (Fin n → Bool) => 2 ^ (n - 1) < S.card).image compl))
  rw [Finset.card_union_of_disjoint hdisj, hcard, Finset.card_univ, Fintype.card_finset,
    card_cube] at hle
  omega

/-- The sets `S` missed by some intersection pattern with at least `2 n ^ 2` points form at most
a `2 ^ (-n ^ 2)` fraction of all subsets of the cube (union bound over the patterns, Lemma 9). -/
theorem card_filter_disjoint_large_mul_le (n : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n → Bool) =>
      ∃ P ∈ patterns n, 2 * n ^ 2 ≤ P.card ∧ Disjoint P S).card * 2 ^ (n ^ 2) ≤ 2 ^ (2 ^ n) := by
  classical
  have hsub : (Finset.univ.filter fun S : Finset (Fin n → Bool) =>
      ∃ P ∈ patterns n, 2 * n ^ 2 ≤ P.card ∧ Disjoint P S) ⊆
      ((patterns n).filter fun P => 2 * n ^ 2 ≤ P.card).biUnion fun P => Pᶜ.powerset := by
    intro S hS
    obtain ⟨P, hP, hlarge, hd⟩ := (Finset.mem_filter.mp hS).2
    refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hP, hlarge⟩,
      Finset.mem_powerset.mpr fun x hx => ?_⟩
    exact Finset.mem_compl.mpr fun hxP => Finset.disjoint_left.mp hd hxP hx
  have hterm : ∀ P ∈ (patterns n).filter fun P => 2 * n ^ 2 ≤ P.card,
      (Pᶜ.powerset).card * 2 ^ (2 * n ^ 2) ≤ 2 ^ (2 ^ n) := by
    intro P hP
    rw [Finset.card_powerset, Finset.card_compl, card_cube, ← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 := (Finset.mem_filter.mp hP).2
    have h2 := Finset.card_le_univ P
    rw [card_cube] at h2
    omega
  have h1 : (((patterns n).filter fun P => 2 * n ^ 2 ≤ P.card).biUnion fun P => Pᶜ.powerset).card *
      2 ^ (2 * n ^ 2) ≤ ((patterns n).filter fun P => 2 * n ^ 2 ≤ P.card).card * 2 ^ (2 ^ n) := by
    calc _ ≤ (∑ P ∈ (patterns n).filter fun P => 2 * n ^ 2 ≤ P.card, (Pᶜ.powerset).card) *
          2 ^ (2 * n ^ 2) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ P ∈ (patterns n).filter fun P => 2 * n ^ 2 ≤ P.card,
          (Pᶜ.powerset).card * 2 ^ (2 * n ^ 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ _P ∈ (patterns n).filter fun P => 2 * n ^ 2 ≤ P.card, 2 ^ (2 ^ n) :=
          Finset.sum_le_sum hterm
      _ = ((patterns n).filter fun P => 2 * n ^ 2 ≤ P.card).card * 2 ^ (2 ^ n) := by simp
  have hLcard : ((patterns n).filter fun P => 2 * n ^ 2 ≤ P.card).card ≤ 2 ^ (n ^ 2) :=
    (Finset.card_filter_le _ _).trans (card_patterns_le n)
  have h2 := ((Nat.mul_le_mul_right (2 ^ (2 * n ^ 2)) (Finset.card_le_card hsub)).trans h1).trans
    (Nat.mul_le_mul_right (2 ^ (2 ^ n)) hLcard)
  have h3 : 2 ^ (2 * n ^ 2) = 2 ^ (n ^ 2) * 2 ^ (n ^ 2) := by
    rw [← pow_add]
    congr 1
    ring
  rw [h3] at h2
  refine Nat.le_of_mul_le_mul_left (c := 2 ^ (n ^ 2)) ?_ (Nat.two_pow_pos _)
  calc 2 ^ (n ^ 2) * ((Finset.univ.filter fun S : Finset (Fin n → Bool) =>
        ∃ P ∈ patterns n, 2 * n ^ 2 ≤ P.card ∧ Disjoint P S).card * 2 ^ (n ^ 2)) =
        (Finset.univ.filter fun S : Finset (Fin n → Bool) =>
          ∃ P ∈ patterns n, 2 * n ^ 2 ≤ P.card ∧ Disjoint P S).card *
          (2 ^ (n ^ 2) * 2 ^ (n ^ 2)) := by ring
    _ ≤ 2 ^ (n ^ 2) * 2 ^ (2 ^ n) := h2

/-- **The random construction in the proof of Theorem 2, derandomized.** For `n ≥ 2` there is a
set `S` with at most `2 ^ (n - 1)` points meeting every intersection pattern with at least
`2 n ^ 2` points; consequently every exact cover of `{0, 1}^n \ S` uses only patterns with fewer
than `2 n ^ 2` points and needs at least `2 ^ (n - 2) / n ^ 2` hyperplanes.  The probabilistic
union bound of the paper is replaced by counting the bad sets. -/
theorem agg21_random_construction {n : ℕ} (hn : 2 ≤ n) :
    ∃ S : Finset (Fin n → Bool), S.card ≤ 2 ^ (n - 1) ∧
      (∀ P ∈ patterns n, 2 * n ^ 2 ≤ P.card → ¬ Disjoint P S) ∧
      2 ^ (n - 2) ≤ n ^ 2 * ec Sᶜ := by
  classical
  have hb1 := two_mul_card_filter_gt_half (n := n) (by omega)
  have hb2 := card_filter_disjoint_large_mul_le n
  have hn2 : 4 ≤ 2 ^ (n ^ 2) :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hlt : ((Finset.univ.filter fun S : Finset (Fin n → Bool) => 2 ^ (n - 1) < S.card) ∪
      (Finset.univ.filter fun S : Finset (Fin n → Bool) =>
        ∃ P ∈ patterns n, 2 * n ^ 2 ≤ P.card ∧ Disjoint P S)).card <
      (Finset.univ : Finset (Finset (Fin n → Bool))).card := by
    rw [Finset.card_univ, Fintype.card_finset, card_cube]
    have h1 := Finset.card_union_le
      (Finset.univ.filter fun S : Finset (Fin n → Bool) => 2 ^ (n - 1) < S.card)
      (Finset.univ.filter fun S : Finset (Fin n → Bool) =>
        ∃ P ∈ patterns n, 2 * n ^ 2 ≤ P.card ∧ Disjoint P S)
    have h3 := (Nat.mul_le_mul_left (Finset.univ.filter fun S : Finset (Fin n → Bool) =>
      ∃ P ∈ patterns n, 2 * n ^ 2 ≤ P.card ∧ Disjoint P S).card hn2).trans hb2
    have hpos : 0 < 2 ^ (2 ^ n) := by positivity
    omega
  obtain ⟨S, hS⟩ : ∃ S, S ∉ (Finset.univ.filter fun S : Finset (Fin n → Bool) =>
      2 ^ (n - 1) < S.card) ∪ (Finset.univ.filter fun S : Finset (Fin n → Bool) =>
        ∃ P ∈ patterns n, 2 * n ^ 2 ≤ P.card ∧ Disjoint P S) := by
    by_contra hcon
    push Not at hcon
    rw [Finset.eq_univ_iff_forall.mpr hcon] at hlt
    exact lt_irrefl _ hlt
  rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hS
  obtain ⟨hS1, hS2⟩ := hS
  have hcardS : S.card ≤ 2 ^ (n - 1) := by
    by_contra h
    exact hS1 ⟨Finset.mem_univ _, by omega⟩
  have hhit : ∀ P ∈ patterns n, 2 * n ^ 2 ≤ P.card → ¬ Disjoint P S := fun P hP hlarge hd =>
    hS2 ⟨Finset.mem_univ _, P, hP, hlarge, hd⟩
  refine ⟨S, hcardS, hhit, ?_⟩
  obtain ⟨C, hlen, hnd, hcov⟩ := exactCoverable_ec_of_pos (by omega : 0 < n) Sᶜ
  have hsecs : ∀ H ∈ C, (Finset.univ.filter fun x => H.containsBool x).card ≤ 2 * n ^ 2 := by
    intro H hH
    by_contra hbig
    push Not at hbig
    have hne : (Finset.univ.filter fun x => H.containsBool x).Nonempty :=
      Finset.card_pos.mp (by omega)
    refine hhit _ (mem_patterns.mpr ⟨hne, H, hnd H hH, fun x => by simp⟩) hbig.le ?_
    rw [Finset.disjoint_left]
    intro x hx hxS
    exact (Finset.mem_compl.mp ((hcov x).mpr ⟨H, hH, (Finset.mem_filter.mp hx).2⟩)) hxS
  have hsub : Sᶜ ⊆ C.toFinset.biUnion fun H => Finset.univ.filter fun x => H.containsBool x := by
    intro x hx
    obtain ⟨H, hH, hxH⟩ := (hcov x).mp hx
    exact Finset.mem_biUnion.mpr ⟨H, List.mem_toFinset.mpr hH, by simp [hxH]⟩
  have hcount : Sᶜ.card ≤ C.length * (2 * n ^ 2) :=
    calc Sᶜ.card ≤ (C.toFinset.biUnion fun H => Finset.univ.filter fun x => H.containsBool x).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ H ∈ C.toFinset, (Finset.univ.filter fun x => H.containsBool x).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _H ∈ C.toFinset, 2 * n ^ 2 :=
          Finset.sum_le_sum fun H hH => hsecs H (List.mem_toFinset.mp hH)
      _ = C.toFinset.card * (2 * n ^ 2) := by simp
      _ ≤ C.length * (2 * n ^ 2) := Nat.mul_le_mul_right _ (List.toFinset_card_le C)
  have hcompl : Sᶜ.card = 2 ^ n - S.card := by rw [Finset.card_compl, card_cube]
  have hN : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have h : n = (n - 2) + 2 := by omega
    conv_lhs => rw [h, pow_add]
    ring
  have hN1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have h : n - 1 = (n - 2) + 1 := by omega
    rw [h, pow_succ]
    ring
  have h5 : C.length * (2 * n ^ 2) ≤ ec Sᶜ * (2 * n ^ 2) := Nat.mul_le_mul_right _ hlen
  have h6 : 2 * 2 ^ (n - 2) ≤ 2 * (n ^ 2 * ec Sᶜ) :=
    calc 2 * 2 ^ (n - 2) ≤ Sᶜ.card := by omega
      _ ≤ ec Sᶜ * (2 * n ^ 2) := hcount.trans h5
      _ = 2 * (n ^ 2 * ec Sᶜ) := by ring
  omega

end PNP.AGG21HammingDominationAndAsympCore
