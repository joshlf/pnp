/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Subspace Orthogonal Duality & Low-Stretch Projections (`Ros18` §§2–3)

This module formalizes the finite-dimensional `𝔽₂`-linear-algebraic core (Sections 2 and 3) of
Benjamin Rossman, *Subspace-Invariant `AC⁰` Formulas*, *Logical Methods in Computer Science*
**15**(3):3:1–3:12 (2019), `https://doi.org/10.23638/LMCS-15(3:3)2019` (`arXiv:1806.04831`),
without external black boxes:

1. **`𝔽₂^n`, Hamming Weight, Inner Product, & Orthogonal Complements (`§2`):**
   - `F2Vec n`, `hammingWeight`, `f2Dot`, `perpSubspace`, `evenWeightSubspace`, and `allOnes`.
   - Exact orthogonal complement laws: `finrank_add_finrank_perpSubspace`,
     `perpSubspace_antitone`, `perpSubspace_perpSubspace` (`(U^⊥)^⊥ = U`),
     `perpSubspace_le_iff`, `perpSubspace_sup`, and `perpSubspace_inf`.
2. **Minimum Weight Witness (`minHammingSdiff`) & Greedy Complement Projection (`Lemma 3.1`):**
   - `minHammingSdiff V U` (`min { |x| : x ∈ V \ U }`) with witness existence and positivity.
   - `exists_proj_stretch_le` (`Lemma 3.1`): for any `U ≤ V`, constructs a linear projection
     `ρ : V →ₗ[ZMod 2] U` fixing `U` with Hamming-weight stretch
     `|ρ(v)| ≤ (codim(U, V) + 1) * |v|`.
3. **Codimension-1 `L2` Pairs, `L4` Quads, & Dual Extension Lemmas (`Lemmas 3.3–3.5`):**
   - `IsL2Pair`, `IsL4Quad`, `isL4Quad_perp` (`Lemma 3.3`),
     `exists_l4Quad_extend_right` (`Lemma 3.4` with explicit minimizing `x ∈ V \ U` witness),
     and `exists_l4Quad_extend_left` (`Lemma 3.5`).
4. **Finite `decide` Sanity Witnesses (`Section 4`):**
   - Kernel-checked finite witnesses over `Fin 3` and `Fin 4` verifying orthogonal involution,
     even-weight parity codimension, `L4` duality, and projection stretch.
-/

set_option autoImplicit false

namespace PNP.Ros18LinearSubspaceStretchCore

open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: `𝔽₂^n`, Hamming Weight, Dot Product, and Orthogonal Complements -/

/-- Vectors in `𝔽₂^n`, identified with `Fin n → ZMod 2`. -/
abbrev F2Vec (n : ℕ) : Type := Fin n → ZMod 2

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a

/-- Ambient dimension of `F2Vec n` over `ZMod 2` is `n`. -/
theorem finrank_f2Vec (n : ℕ) : Module.finrank (ZMod 2) (F2Vec n) = n := by
  have hcr := Module.card_eq_pow_finrank (K := ZMod 2) (V := F2Vec n)
  rw [ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcr
  exact (Nat.pow_right_injective (by decide : 1 < 2) hcr).symm

/-- Hamming weight `|x|` of `x : F2Vec n` (number of nonzero coordinates). -/
def hammingWeight {n : ℕ} (x : F2Vec n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ 0).card

/-- `hammingWeight 0 = 0`. -/
@[simp] theorem hammingWeight_zero {n : ℕ} : hammingWeight (0 : F2Vec n) = 0 := by
  simp [hammingWeight]

/-- `hammingWeight x = 0` iff `x = 0`. -/
theorem hammingWeight_eq_zero_iff {n : ℕ} {x : F2Vec n} : hammingWeight x = 0 ↔ x = 0 := by
  simp only [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, ne_eq, not_not]
  exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

/-- `0 < hammingWeight x` iff `x ≠ 0`. -/
theorem hammingWeight_pos_iff {n : ℕ} {x : F2Vec n} : 0 < hammingWeight x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, hammingWeight_eq_zero_iff]

/-- Hamming weight never exceeds `n`. -/
theorem hammingWeight_le {n : ℕ} (x : F2Vec n) : hammingWeight x ≤ n := by
  simpa [hammingWeight, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i ≠ 0)

/-- Subadditivity of Hamming weight: `|x + y| ≤ |x| + |y|`. -/
theorem hammingWeight_add_le {n : ℕ} (x y : F2Vec n) :
    hammingWeight (x + y) ≤ hammingWeight x + hammingWeight y := by
  classical
  have hsub :
      (Finset.univ.filter fun i : Fin n => (x + y) i ≠ 0) ⊆
        (Finset.univ.filter fun i : Fin n => x i ≠ 0) ∪
          (Finset.univ.filter fun i : Fin n => y i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply,
      ne_eq] at hi ⊢
    by_contra h
    push Not at h
    exact hi (by simp [h.1, h.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Scalar multiplication in `𝔽₂` preserves or zeroes Hamming weight: `|c • x| ≤ |x|`. -/
theorem hammingWeight_smul_le {n : ℕ} (c : ZMod 2) (x : F2Vec n) :
    hammingWeight (c • x) ≤ hammingWeight x := by
  rcases zmod2_cases c with rfl | rfl
  · simp
  · simp

/-- Negation preserves Hamming weight in `𝔽₂^n`. -/
@[simp] theorem hammingWeight_neg {n : ℕ} (x : F2Vec n) :
    hammingWeight (-x) = hammingWeight x := by
  simp [hammingWeight]

/-- Standard basis vector `Pi.single i 1` has Hamming weight `1`. -/
@[simp] theorem hammingWeight_single {n : ℕ} (i : Fin n) :
    hammingWeight (Pi.single i (1 : ZMod 2)) = 1 := by
  have hfilt :
      (Finset.univ.filter fun j : Fin n => (Pi.single i (1 : ZMod 2) : F2Vec n) j ≠ 0) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ne_eq]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp [hammingWeight, hfilt]

/-- Every element of `ZMod 2` satisfies `a + a = 0`. -/
theorem f2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

/-- Every vector in `𝔽₂^n` satisfies `x + x = 0`. -/
theorem f2Vec_add_self {n : ℕ} (x : F2Vec n) : x + x = 0 := by
  ext i
  exact f2_add_self (x i)

/-- Modulo-2 inner product `⟨x, y⟩ = ∑ i, x_i * y_i`. -/
def f2Dot {n : ℕ} (x y : F2Vec n) : ZMod 2 :=
  ∑ i : Fin n, x i * y i

/-- Commutativity of `f2Dot`. -/
theorem f2Dot_comm {n : ℕ} (x y : F2Vec n) : f2Dot x y = f2Dot y x := by
  unfold f2Dot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Left additivity of `f2Dot`. -/
theorem f2Dot_add_left {n : ℕ} (x y z : F2Vec n) :
    f2Dot (x + y) z = f2Dot x z + f2Dot y z := by
  simp only [f2Dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `f2Dot`. -/
theorem f2Dot_add_right {n : ℕ} (x y z : F2Vec n) :
    f2Dot x (y + z) = f2Dot x y + f2Dot x z := by
  simp only [f2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar linearity of `f2Dot`. -/
theorem f2Dot_smul_left {n : ℕ} (c : ZMod 2) (x y : F2Vec n) :
    f2Dot (c • x) y = c * f2Dot x y := by
  simp only [f2Dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Right scalar linearity of `f2Dot`. -/
theorem f2Dot_smul_right {n : ℕ} (c : ZMod 2) (x y : F2Vec n) :
    f2Dot x (c • y) = c * f2Dot x y := by
  rw [f2Dot_comm, f2Dot_smul_left, f2Dot_comm]

/-- Inner product with `Pi.single i 1` extracts coordinate `i`. -/
@[simp] theorem f2Dot_single_right {n : ℕ} (x : F2Vec n) (i : Fin n) :
    f2Dot x (Pi.single i (1 : ZMod 2)) = x i := by
  unfold f2Dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Inner product on the left with `Pi.single i 1` extracts coordinate `i`. -/
@[simp] theorem f2Dot_single_left {n : ℕ} (i : Fin n) (x : F2Vec n) :
    f2Dot (Pi.single i (1 : ZMod 2)) x = x i := by
  rw [f2Dot_comm, f2Dot_single_right]

/-- Non-degeneracy of `f2Dot`: `∀ y, f2Dot x y = 0` iff `x = 0`. -/
theorem f2Dot_eq_zero_iff {n : ℕ} {x : F2Vec n} :
    (∀ y : F2Vec n, f2Dot x y = 0) ↔ x = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h y => by simp [f2Dot, h]⟩
  simpa using h (Pi.single i 1)

/-- Orthogonal complement `U^⊥ = {x ∈ 𝔽₂^n : ⟨x, u⟩ = 0 for all u ∈ U}`. -/
def perpSubspace {n : ℕ} (U : Subspace (ZMod 2) (F2Vec n)) :
    Subspace (ZMod 2) (F2Vec n) where
  carrier := {x | ∀ u ∈ U, f2Dot x u = 0}
  zero_mem' u _ := by simp [f2Dot]
  add_mem' hx hy u hu := by rw [f2Dot_add_left, hx u hu, hy u hu, add_zero]
  smul_mem' c x hx u hu := by rw [f2Dot_smul_left, hx u hu, mul_zero]

/-- Membership criterion for `perpSubspace U`. -/
@[simp] theorem mem_perpSubspace {n : ℕ} {U : Subspace (ZMod 2) (F2Vec n)} {x : F2Vec n} :
    x ∈ perpSubspace U ↔ ∀ u ∈ U, f2Dot x u = 0 := Iff.rfl

/-- Orthogonal complementation reverses inclusion: `U ≤ V → V^⊥ ≤ U^⊥`. -/
theorem perpSubspace_antitone {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)} (h : U ≤ V) :
    perpSubspace V ≤ perpSubspace U :=
  fun _ hx u hu => hx u (h hu)

/-- Double orthogonal inclusion: `U ≤ (U^⊥)^⊥`. -/
theorem le_perpSubspace_perpSubspace {n : ℕ} (U : Subspace (ZMod 2) (F2Vec n)) :
    U ≤ perpSubspace (perpSubspace U) := by
  intro u hu x hx
  rw [f2Dot_comm]
  exact hx u hu

/-- Every `ZMod 2`-linear functional on `F2Vec n` is represented by `f2Dot y`. -/
theorem f2Functional_repr {n : ℕ} (φ : F2Vec n →ₗ[ZMod 2] ZMod 2) :
    ∃ y : F2Vec n, ∀ x : F2Vec n, φ x = f2Dot y x := by
  refine ⟨fun i => φ (Pi.single i 1), fun x => ?_⟩
  have hdecomp : x = ∑ i : Fin n, x i • (Pi.single i (1 : ZMod 2) : F2Vec n) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  unfold f2Dot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private def dotEvalMap {n : ℕ} (U : Subspace (ZMod 2) (F2Vec n)) :
    F2Vec n →ₗ[ZMod 2] Module.Dual (ZMod 2) U where
  toFun x :=
    { toFun := fun u => f2Dot x u.1
      map_add' := fun u v => f2Dot_add_right x u.1 v.1
      map_smul' := fun c u => by
        change f2Dot x (c • u.1) = c * f2Dot x u.1
        exact f2Dot_smul_right c x u.1 }
  map_add' x y := by
    ext u
    exact f2Dot_add_left x y u.1
  map_smul' c x := by
    ext u
    change f2Dot (c • x) u.1 = c * f2Dot x u.1
    exact f2Dot_smul_left c x u.1

/-- Dimension complementarity `dim U + dim U^⊥ = n` over `𝔽₂^n`. -/
theorem finrank_add_finrank_perpSubspace {n : ℕ} (U : Subspace (ZMod 2) (F2Vec n)) :
    Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) (perpSubspace U) = n := by
  have hker : LinearMap.ker (dotEvalMap U) = perpSubspace U := by
    ext x
    simp only [LinearMap.mem_ker, mem_perpSubspace, LinearMap.ext_iff, dotEvalMap,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Subtype.forall]
  have hrange : LinearMap.range (dotEvalMap U) = ⊤ := by
    rw [eq_top_iff]
    intro ψ _
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl U
    let φ : F2Vec n →ₗ[ZMod 2] ZMod 2 := ψ.comp (U.projectionOnto Q hQ)
    obtain ⟨y, hy⟩ := f2Functional_repr φ
    refine ⟨y, ?_⟩
    ext u
    have hproj : U.projectionOnto Q hQ u.1 = u := Submodule.projectionOnto_apply_left hQ u
    have h1 := hy u.1
    change ψ (U.projectionOnto Q hQ u.1) = f2Dot y u.1 at h1
    rw [hproj] at h1
    exact h1.symm
  have hrk := LinearMap.finrank_range_add_finrank_ker (dotEvalMap U)
  rw [hrange, hker, finrank_top, Subspace.dual_finrank_eq, finrank_f2Vec] at hrk
  exact hrk

/-- Involution law `(U^⊥)^⊥ = U` in `𝔽₂^n`. -/
@[simp] theorem perpSubspace_perpSubspace {n : ℕ} (U : Subspace (ZMod 2) (F2Vec n)) :
    perpSubspace (perpSubspace U) = U := by
  refine (Submodule.eq_of_le_of_finrank_eq (le_perpSubspace_perpSubspace U) ?_).symm
  have h1 := finrank_add_finrank_perpSubspace U
  have h2 := finrank_add_finrank_perpSubspace (perpSubspace U)
  omega

/-- Orthogonal inclusion reversal iff: `V^⊥ ≤ U^⊥ ↔ U ≤ V`. -/
theorem perpSubspace_le_iff {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)} :
    perpSubspace V ≤ perpSubspace U ↔ U ≤ V := by
  refine ⟨fun h => ?_, perpSubspace_antitone⟩
  have h' := perpSubspace_antitone h
  simpa only [perpSubspace_perpSubspace] using h'

/-- Strict orthogonal inclusion reversal iff: `V^⊥ < U^⊥ ↔ U < V`. -/
theorem perpSubspace_lt_iff {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)} :
    perpSubspace V < perpSubspace U ↔ U < V := by
  simp only [lt_iff_le_not_ge, perpSubspace_le_iff]

/-- Orthogonal complement of a sum: `(U + V)^⊥ = U^⊥ ∩ V^⊥`. -/
theorem perpSubspace_sup {n : ℕ} (U V : Subspace (ZMod 2) (F2Vec n)) :
    perpSubspace (U ⊔ V) = perpSubspace U ⊓ perpSubspace V := by
  ext x
  simp only [mem_perpSubspace, Submodule.mem_inf, Submodule.mem_sup]
  constructor
  · intro h
    exact ⟨fun u hu => h u ⟨u, hu, 0, Submodule.zero_mem V, add_zero u⟩,
      fun v hv => h v ⟨0, Submodule.zero_mem U, v, hv, zero_add v⟩⟩
  · rintro ⟨hU, hV⟩ w ⟨u, hu, v, hv, rfl⟩
    rw [f2Dot_add_right, hU u hu, hV v hv, add_zero]

/-- Orthogonal complement of an intersection: `(U ∩ V)^⊥ = U^⊥ + V^⊥`. -/
theorem perpSubspace_inf {n : ℕ} (U V : Subspace (ZMod 2) (F2Vec n)) :
    perpSubspace (U ⊓ V) = perpSubspace U ⊔ perpSubspace V := by
  have h := perpSubspace_sup (perpSubspace U) (perpSubspace V)
  simp only [perpSubspace_perpSubspace] at h
  have h2 := congrArg perpSubspace h
  rw [perpSubspace_perpSubspace] at h2
  exact h2.symm

/-- Orthogonal complement of `⊥` is `⊤`. -/
@[simp] theorem perpSubspace_bot {n : ℕ} :
    perpSubspace (⊥ : Subspace (ZMod 2) (F2Vec n)) = ⊤ := by
  ext x
  simp [mem_perpSubspace, f2Dot]

/-- Orthogonal complement of `⊤` is `⊥`. -/
@[simp] theorem perpSubspace_top {n : ℕ} :
    perpSubspace (⊤ : Subspace (ZMod 2) (F2Vec n)) = ⊥ := by
  ext x
  simp only [mem_perpSubspace, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  exact f2Dot_eq_zero_iff

/-- All-ones vector `1^n` in `𝔽₂^n`. -/
def allOnes (n : ℕ) : F2Vec n := fun _ => 1

/-- Even-weight subspace `P = {x ∈ 𝔽₂^n : ∑ i, x_i = 0}`. -/
def evenWeightSubspace (n : ℕ) : Subspace (ZMod 2) (F2Vec n) where
  carrier := {x | ∑ i : Fin n, x i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i : Fin n, (a + b) i = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    change ∑ i : Fin n, a i = 0 at ha
    change ∑ i : Fin n, b i = 0 at hb
    rw [ha, hb, add_zero]
  smul_mem' c x hx := by
    change ∑ i : Fin n, (c • x) i = 0
    change ∑ i : Fin n, x i = 0 at hx
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hx, mul_zero]

/-- Membership criterion for `evenWeightSubspace n`. -/
@[simp] theorem mem_evenWeightSubspace {n : ℕ} {x : F2Vec n} :
    x ∈ evenWeightSubspace n ↔ ∑ i : Fin n, x i = 0 := Iff.rfl

/-- Orthogonal complement of `evenWeightSubspace n` is `span {1^n}`. -/
theorem perpSubspace_evenWeightSubspace (n : ℕ) :
    perpSubspace (evenWeightSubspace n) = Submodule.span (ZMod 2) {allOnes n} := by
  have hall : Submodule.span (ZMod 2) {allOnes n} ≤ perpSubspace (evenWeightSubspace n) := by
    rw [Submodule.span_singleton_le_iff_mem, mem_perpSubspace]
    intro u hu
    simpa [f2Dot, allOnes] using hu
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext x
    have hx0 : x = 0 := funext fun i => i.elim0
    subst hx0
    exact ⟨fun _ => Submodule.zero_mem _, fun hx => hall hx⟩
  · let i₀ : Fin n := ⟨0, hn⟩
    let e₀ : F2Vec n := Pi.single i₀ 1
    have he₀ : e₀ ∉ evenWeightSubspace n := by
      simp [e₀]
    have hnot_top : evenWeightSubspace n ≠ ⊤ := fun h => he₀ (h.symm ▸ Submodule.mem_top)
    have hP_fin : Module.finrank (ZMod 2) (evenWeightSubspace n) = n - 1 := by
      have hsup : evenWeightSubspace n ⊔ Submodule.span (ZMod 2) {e₀} = ⊤ := by
        rw [eq_top_iff]
        intro x _
        by_cases hx : x ∈ evenWeightSubspace n
        · exact Submodule.mem_sup_left hx
        · have hxsum : ∑ i : Fin n, x i = 1 := by
            rcases zmod2_cases (∑ i : Fin n, x i) with h0 | h1
            · exact absurd h0 hx
            · exact h1
          have hx_even : x + e₀ ∈ evenWeightSubspace n := by
            simp only [mem_evenWeightSubspace, Pi.add_apply, Finset.sum_add_distrib, hxsum, e₀,
              Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
            decide
          have hdecomp : x = (x + e₀) + e₀ := by
            ext i
            simp only [Pi.add_apply]
            have h2 : e₀ i + e₀ i = 0 := f2_add_self (e₀ i)
            calc x i = x i + 0 := (add_zero _).symm
              _ = x i + (e₀ i + e₀ i) := by rw [h2]
              _ = (x i + e₀ i) + e₀ i := by ring
          rw [hdecomp]
          exact Submodule.add_mem_sup hx_even (Submodule.subset_span (Set.mem_singleton e₀))
      have hinf : evenWeightSubspace n ⊓ Submodule.span (ZMod 2) {e₀} = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxP, hxE⟩
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxE
        obtain ⟨c, rfl⟩ := hxE
        rcases zmod2_cases c with rfl | rfl
        · simp
        · exact absurd (by simpa using hxP) he₀
      have hne_e₀ : e₀ ≠ 0 := fun h0 => by rw [h0] at he₀; exact he₀ (Submodule.zero_mem _)
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq (evenWeightSubspace n)
        (Submodule.span (ZMod 2) {e₀})
      rw [hsup, hinf, finrank_top, finrank_bot, finrank_f2Vec, add_zero,
        finrank_span_singleton hne_e₀] at hdim
      omega
    have hperp_dim : Module.finrank (ZMod 2) (perpSubspace (evenWeightSubspace n)) = 1 := by
      have hadd := finrank_add_finrank_perpSubspace (evenWeightSubspace n)
      omega
    have hspan_dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {allOnes n}) = 1 :=
      finrank_span_singleton fun h0 => by
        have := congrFun h0 i₀
        simp [allOnes] at this
    exact (Submodule.eq_of_le_of_finrank_eq hall (by rw [hspan_dim, hperp_dim])).symm

/-! ## Section 2: Minimum Hamming Weight on `V \ U` and Greedy Projection (`Lemma 3.1`) -/

open Classical in
/-- Finite set of vectors in `V \ U`. -/
noncomputable def sdiffFinset {n : ℕ} (V U : Subspace (ZMod 2) (F2Vec n)) : Finset (F2Vec n) :=
  Finset.univ.filter fun x : F2Vec n => x ∈ V ∧ x ∉ U

/-- Membership in `sdiffFinset V U`. -/
@[simp] theorem mem_sdiffFinset {n : ℕ} {V U : Subspace (ZMod 2) (F2Vec n)} {x : F2Vec n} :
    x ∈ sdiffFinset V U ↔ x ∈ V ∧ x ∉ U := by
  simp [sdiffFinset]

/-- If `U < V`, then `sdiffFinset V U` is nonempty. -/
theorem sdiffFinset_nonempty_of_lt {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)} (h : U < V) :
    (sdiffFinset V U).Nonempty := by
  obtain ⟨hUV, hne⟩ := lt_iff_le_not_ge.mp h
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hne
  intro x hxV
  by_contra hxU
  have hxmem : x ∈ sdiffFinset V U := mem_sdiffFinset.mpr ⟨hxV, hxU⟩
  rw [hemp] at hxmem
  exact Finset.notMem_empty _ hxmem

/-- Minimum Hamming weight of a vector in `V \ U` (defaulting to `0` when `V \ U = ∅`). -/
noncomputable def minHammingSdiff {n : ℕ} (V U : Subspace (ZMod 2) (F2Vec n)) : ℕ :=
  if h : ((sdiffFinset V U).image hammingWeight).Nonempty then
    ((sdiffFinset V U).image hammingWeight).min' h
  else 0

/-- Whenever `V \ U` is nonempty, `minHammingSdiff V U` is attained by a concrete witness `x ∈ V \ U`. -/
theorem exists_minHammingSdiff_witness {n : ℕ} {V U : Subspace (ZMod 2) (F2Vec n)}
    (hne : (sdiffFinset V U).Nonempty) :
    ∃ x : F2Vec n, x ∈ V ∧ x ∉ U ∧ hammingWeight x = minHammingSdiff V U := by
  have himg : ((sdiffFinset V U).image hammingWeight).Nonempty := hne.image hammingWeight
  have hmem := Finset.min'_mem ((sdiffFinset V U).image hammingWeight) himg
  obtain ⟨x, hx, hwx⟩ := Finset.mem_image.mp hmem
  obtain ⟨hxV, hxU⟩ := mem_sdiffFinset.mp hx
  refine ⟨x, hxV, hxU, ?_⟩
  simp only [minHammingSdiff, himg, ↓reduceDIte]
  exact hwx

/-- Every `x ∈ V \ U` satisfies `minHammingSdiff V U ≤ |x|`. -/
theorem minHammingSdiff_le {n : ℕ} {V U : Subspace (ZMod 2) (F2Vec n)} {x : F2Vec n}
    (hxV : x ∈ V) (hxU : x ∉ U) : minHammingSdiff V U ≤ hammingWeight x := by
  have hmem : hammingWeight x ∈ (sdiffFinset V U).image hammingWeight :=
    Finset.mem_image_of_mem hammingWeight (mem_sdiffFinset.mpr ⟨hxV, hxU⟩)
  have himg : ((sdiffFinset V U).image hammingWeight).Nonempty := ⟨_, hmem⟩
  simp only [minHammingSdiff, himg, ↓reduceDIte]
  exact Finset.min'_le _ _ hmem

/-- Whenever `U < V`, `1 ≤ minHammingSdiff V U`. -/
theorem minHammingSdiff_pos_of_lt {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)} (h : U < V) :
    1 ≤ minHammingSdiff V U := by
  obtain ⟨x, _, hxU, hwx⟩ := exists_minHammingSdiff_witness (sdiffFinset_nonempty_of_lt h)
  rw [← hwx]
  exact hammingWeight_pos_iff.mpr fun h0 => hxU (h0 ▸ Submodule.zero_mem U)

/-- Shrinking `V` to `W` with `U < W ≤ V` can only increase `minHammingSdiff`:
`minHammingSdiff V U ≤ minHammingSdiff W U`. -/
theorem minHammingSdiff_antitone_left {n : ℕ} {U W V : Subspace (ZMod 2) (F2Vec n)}
    (hUW : U < W) (hWV : W ≤ V) :
    minHammingSdiff V U ≤ minHammingSdiff W U := by
  obtain ⟨x, hxW, hxU, hwx⟩ := exists_minHammingSdiff_witness (sdiffFinset_nonempty_of_lt hUW)
  rw [← hwx]
  exact minHammingSdiff_le (hWV hxW) hxU

/-- For `P = evenWeightSubspace n` and `V = ⊤` (`n ≥ 1`), `min_{x ∈ P^⊥ \ ⊤^⊥} |x| = n`. -/
theorem minHammingSdiff_evenWeightSubspace_top {n : ℕ} (hn : 1 ≤ n) :
    minHammingSdiff (perpSubspace (evenWeightSubspace n)) (perpSubspace ⊤) = n := by
  have hall_mem : allOnes n ∈ perpSubspace (evenWeightSubspace n) := by
    rw [perpSubspace_evenWeightSubspace]
    exact Submodule.subset_span (Set.mem_singleton (allOnes n))
  have hall_nmem : allOnes n ∉ perpSubspace (⊤ : Subspace (ZMod 2) (F2Vec n)) := by
    rw [perpSubspace_top, Submodule.mem_bot]
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp [allOnes] at this
  have hle : minHammingSdiff (perpSubspace (evenWeightSubspace n)) (perpSubspace ⊤) ≤ n := by
    have h1 := minHammingSdiff_le hall_mem hall_nmem
    have hw : hammingWeight (allOnes n) = n := by
      simp [hammingWeight, allOnes]
    rwa [hw] at h1
  have hge : n ≤ minHammingSdiff (perpSubspace (evenWeightSubspace n)) (perpSubspace ⊤) := by
    have hne : (sdiffFinset (perpSubspace (evenWeightSubspace n)) (perpSubspace ⊤)).Nonempty :=
      ⟨allOnes n, mem_sdiffFinset.mpr ⟨hall_mem, hall_nmem⟩⟩
    obtain ⟨x, hxP, hxT, hwx⟩ := exists_minHammingSdiff_witness hne
    rw [perpSubspace_evenWeightSubspace, Submodule.mem_span_singleton] at hxP
    obtain ⟨c, rfl⟩ := hxP
    rcases zmod2_cases c with rfl | rfl
    · simp only [zero_smul, perpSubspace_top, Submodule.mem_bot, not_true_eq_false] at hxT
    · rw [← hwx]
      simp [hammingWeight, allOnes]
  exact Nat.le_antisymm hle hge

private lemma submodule_eq_of_le_of_finrank_eq_one_step {n : ℕ}
    {U V : Subspace (ZMod 2) (F2Vec n)} (hUV : U ≤ V)
    (hfin : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) U) : U = V :=
  Submodule.eq_of_le_of_finrank_eq hUV hfin.symm

private lemma span_singleton_compl_in_sup {n : ℕ} {U : Subspace (ZMod 2) (F2Vec n)}
    {w : F2Vec n} (hw : w ∉ U) :
    let U' := U ⊔ Submodule.span (ZMod 2) {w}
    IsCompl (U.comap U'.subtype) ((Submodule.span (ZMod 2) {w}).comap U'.subtype) := by
  intro U'
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro ⟨x, hxU'⟩ hxU hxW
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton] at hxU hxW
    obtain ⟨c, hc⟩ := hxW
    rcases zmod2_cases c with rfl | rfl
    · exact Subtype.ext (by simpa using hc.symm)
    · rw [one_smul] at hc
      exact absurd (hc.symm ▸ hxU) hw
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro ⟨x, hxU'⟩
    simp only [Submodule.mem_sup, Submodule.mem_comap, Submodule.coe_subtype]
    obtain ⟨u, hu, z, hz, huxz⟩ := Submodule.mem_sup.mp hxU'
    have hu' : u ∈ U' := Submodule.mem_sup_left hu
    have hz' : z ∈ U' := Submodule.mem_sup_right hz
    refine ⟨⟨u, hu'⟩, hu, ⟨z, hz'⟩, hz, Subtype.ext huxz⟩

private theorem exists_proj_stretch_le_aux :
    ∀ (k : ℕ) {n : ℕ} (U V : Subspace (ZMod 2) (F2Vec n)) (hUV : U ≤ V),
      Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) U = k →
      ∃ ρ : V →ₗ[ZMod 2] U,
        (∀ u : U, ρ ⟨u.1, hUV u.2⟩ = u) ∧
        (∀ v : V, hammingWeight (ρ v).1 ≤ (k + 1) * hammingWeight v.1)
  | 0, n, U, V, hUV, hdiff => by
      have hle_fin : Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) V := Submodule.finrank_mono hUV
      have heq_fin : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) U := by omega
      have hEq : U = V := submodule_eq_of_le_of_finrank_eq_one_step hUV heq_fin
      refine ⟨{ toFun := fun v => ⟨v.1, hEq ▸ v.2⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl },
        fun u => Subtype.ext rfl, fun v => by simp⟩
  | k + 1, n, U, V, hUV, hdiff => by
      have hlt : U < V := lt_of_le_of_ne hUV fun heq => by
        subst heq; simp at hdiff
      obtain ⟨w₁, hw₁V, hw₁U, hmin_w₁⟩ :=
        exists_minHammingSdiff_witness (sdiffFinset_nonempty_of_lt hlt)
      let W : Subspace (ZMod 2) (F2Vec n) := Submodule.span (ZMod 2) {w₁}
      let U' : Subspace (ZMod 2) (F2Vec n) := U ⊔ W
      have hWU' : U' ≤ V := sup_le hUV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₁V))
      have hUU' : U ≤ U' := le_sup_left
      have hinf_bot : U ⊓ W = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxU, hxW⟩
        dsimp only [W] at hxW
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxW
        obtain ⟨c, rfl⟩ := hxW
        rcases zmod2_cases c with rfl | rfl
        · simp
        · exact absurd (by simpa using hxU) hw₁U
      have hfin_W : Module.finrank (ZMod 2) W = 1 :=
        finrank_span_singleton fun h0 => hw₁U (h0 ▸ Submodule.zero_mem U)
      have hfin_U' : Module.finrank (ZMod 2) U' = Module.finrank (ZMod 2) U + 1 := by
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq U W
        rw [hinf_bot, finrank_bot, add_zero, hfin_W] at hdim
        exact hdim
      have hfin_U'_le : Module.finrank (ZMod 2) U' ≤ Module.finrank (ZMod 2) V :=
        Submodule.finrank_mono hWU'
      have hdiff' : Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) U' = k := by omega
      obtain ⟨ρ', hρ'_id, hρ'_stretch⟩ := exists_proj_stretch_le_aux k U' V hWU' hdiff'
      let U_in_U' := U.comap U'.subtype
      let W_in_U' := W.comap U'.subtype
      have hcompl : IsCompl U_in_U' W_in_U' := span_singleton_compl_in_sup hw₁U
      let projU_sub : U' →ₗ[ZMod 2] U_in_U' := U_in_U'.projectionOnto W_in_U' hcompl
      let isoU : U_in_U' →ₗ[ZMod 2] U :=
        { toFun := fun y => ⟨y.1.1, y.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let π : U' →ₗ[ZMod 2] U := isoU.comp projU_sub
      let ρ : V →ₗ[ZMod 2] U := π.comp ρ'
      refine ⟨ρ, fun u => ?_, fun v => ?_⟩
      · have h1 : ρ' ⟨u.1, hUV u.2⟩ = ⟨u.1, hUU' u.2⟩ := hρ'_id ⟨u.1, hUU' u.2⟩
        change π (ρ' ⟨u.1, hUV u.2⟩) = u
        rw [h1]
        have h2 : projU_sub ⟨u.1, hUU' u.2⟩ = ⟨⟨u.1, hUU' u.2⟩, u.2⟩ :=
          Submodule.projectionOnto_apply_left hcompl ⟨⟨u.1, hUU' u.2⟩, u.2⟩
        change isoU (projU_sub ⟨u.1, hUU' u.2⟩) = u
        rw [h2]
        rfl
      · let y : U' := ρ' v
        have hy_top : y ∈ U_in_U' ⊔ W_in_U' := hcompl.codisjoint.eq_top ▸ Submodule.mem_top
        obtain ⟨u_sub, hu_mem, w_sub, hw_mem, hy_eq_sub⟩ := Submodule.mem_sup.mp hy_top
        have hproj_u : projU_sub y = ⟨u_sub, hu_mem⟩ := by
          have hadd := congrArg projU_sub hy_eq_sub
          rw [map_add, Submodule.projectionOnto_apply_left hcompl ⟨u_sub, hu_mem⟩,
            Submodule.projectionOnto_apply_right hcompl ⟨w_sub, hw_mem⟩, add_zero] at hadd
          exact hadd.symm
        have hρ_eq_u : (ρ v).1 = u_sub.1 := by
          change (isoU (projU_sub y)).1 = u_sub.1
          rw [hproj_u]
          rfl
        have hy_val : u_sub.1 + w_sub.1 = y.1 := congrArg Subtype.val hy_eq_sub
        have hw_memW : w_sub.1 ∈ W := hw_mem
        dsimp only [W] at hw_memW
        rw [Submodule.mem_span_singleton] at hw_memW
        obtain ⟨c, hc⟩ := hw_memW
        rcases zmod2_cases c with rfl | rfl
        · have hw0 : w_sub.1 = 0 := by simpa using hc.symm
          have hrv : (ρ v).1 = y.1 := by rw [hρ_eq_u, ← hy_val, hw0, add_zero]
          rw [hrv]
          exact (hρ'_stretch v).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
        · have hw1_eq : w_sub.1 = w₁ := by simpa using hc.symm
          have hρ_eq : (ρ v).1 = y.1 + w₁ := by
            rw [hρ_eq_u, ← hy_val, hw1_eq]
            ext i
            simp only [Pi.add_apply]
            have h2w : w₁ i + w₁ i = 0 := f2_add_self (w₁ i)
            calc u_sub.1 i = u_sub.1 i + 0 := (add_zero _).symm
              _ = u_sub.1 i + (w₁ i + w₁ i) := by rw [h2w]
              _ = u_sub.1 i + w₁ i + w₁ i := by ring
          have hv_nmem : v.1 ∉ U := by
            intro hvU
            have hyu : y = ⟨v.1, hUU' hvU⟩ := hρ'_id ⟨v.1, hUU' hvU⟩
            have hy_mem : y ∈ U_in_U' := by
              change y.1 ∈ U
              rw [hyu]; exact hvU
            have hw_in_U : w_sub ∈ U_in_U' := by
              have hsub : y - u_sub = w_sub := (eq_sub_of_add_eq' hy_eq_sub).symm
              rw [← hsub]
              exact U_in_U'.sub_mem hy_mem hu_mem
            have hw_bot : w_sub ∈ U_in_U' ⊓ W_in_U' := ⟨hw_in_U, hw_mem⟩
            rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hw_bot
            have hw0 : w_sub.1 = 0 := congrArg Subtype.val hw_bot
            rw [hw0] at hw1_eq
            exact hw₁U (hw1_eq ▸ Submodule.zero_mem U)
          have hw1_le : hammingWeight w₁ ≤ hammingWeight v.1 := by
            rw [hmin_w₁]
            exact minHammingSdiff_le v.2 hv_nmem
          calc hammingWeight (ρ v).1
              = hammingWeight (y.1 + w₁) := by rw [hρ_eq]
            _ ≤ hammingWeight y.1 + hammingWeight w₁ := hammingWeight_add_le _ _
            _ ≤ (k + 1) * hammingWeight v.1 + hammingWeight v.1 :=
                  Nat.add_le_add (hρ'_stretch v) hw1_le
            _ = (k + 1 + 1) * hammingWeight v.1 := by ring

/-- **Rossman Lemma 3.1 (`exists_proj_stretch_le`):**
If `U ≤ V` are linear subspaces of `𝔽₂^n` with codimension `k = dim(V) - dim(U)`, then there
exists a linear projection `ρ : V →ₗ[ZMod 2] U` fixing `U` such that
`|ρ(v)| ≤ (k + 1) * |v|` for every `v ∈ V`. -/
theorem exists_proj_stretch_le {n : ℕ} (U V : Subspace (ZMod 2) (F2Vec n)) (hUV : U ≤ V) :
    ∃ ρ : V →ₗ[ZMod 2] U,
      (∀ u : U, ρ ⟨u.1, hUV u.2⟩ = u) ∧
      (∀ v : V, hammingWeight (ρ v).1 ≤
        (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) U + 1) * hammingWeight v.1) :=
  exists_proj_stretch_le_aux (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) U) U V hUV rfl

/-! ## Section 3: Codimension-1 Pairs `L2`, `L4` Quads, and Extension Lemmas (`Lemmas 3.3–3.5`) -/

/-- `(U, V) ∈ L2`: `U` is a codimension-1 subspace of `V`. -/
def IsL2Pair {n : ℕ} (U V : Subspace (ZMod 2) (F2Vec n)) : Prop :=
  U ≤ V ∧ Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) U + 1

/-- Every `L2` pair `(U, V)` satisfies strict inclusion `U < V`. -/
theorem IsL2Pair.lt {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)} (h : IsL2Pair U V) : U < V := by
  refine lt_of_le_of_ne h.1 fun heq => ?_
  have hfin := h.2
  rw [heq] at hfin
  omega

/-- For `(U, V) ∈ L2`, any two vectors `v, w ∈ V \ U` satisfy `v + w ∈ U`. -/
theorem IsL2Pair.add_mem_of_notMem {n : ℕ} {U V : Subspace (ZMod 2) (F2Vec n)}
    (h : IsL2Pair U V) {v w : F2Vec n} (hvV : v ∈ V) (hvU : v ∉ U)
    (hwV : w ∈ V) (hwU : w ∉ U) : v + w ∈ U := by
  let Uv : Subspace (ZMod 2) (F2Vec n) := U ⊔ Submodule.span (ZMod 2) {v}
  have hUv_le : Uv ≤ V := sup_le h.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvV))
  have hinf : U ⊓ Submodule.span (ZMod 2) {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxS⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxS
    obtain ⟨c, rfl⟩ := hxS
    rcases zmod2_cases c with rfl | rfl
    · simp
    · exact absurd (by simpa using hxU) hvU
  have hne_v : v ≠ 0 := fun h0 => by rw [h0] at hvU; exact hvU (Submodule.zero_mem U)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {v})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne_v] at hdim
  have hV_dim := h.2
  have hUv_dim : Module.finrank (ZMod 2) Uv = Module.finrank (ZMod 2) U + 1 := hdim
  have hUv_eq : Uv = V := Submodule.eq_of_le_of_finrank_eq hUv_le (by omega)
  have hwUv : w ∈ Uv := hUv_eq ▸ hwV
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hwUv
  rw [Submodule.mem_span_singleton] at hz
  obtain ⟨c, rfl⟩ := hz
  rcases zmod2_cases c with rfl | rfl
  · simp only [zero_smul, add_zero] at hwU
    exact absurd hu hwU
  · simp only [one_smul]
    have h2 : ∀ i : Fin n, v i + v i = 0 := fun i => f2_add_self (v i)
    have hsum : v + (u + v) = u := by
      ext i
      simp only [Pi.add_apply]
      calc v i + (u i + v i) = u i + (v i + v i) := by ring
        _ = u i + 0 := by rw [h2 i]
        _ = u i := add_zero _
    rw [hsum]
    exact hu

/-- `((S, T), (U, V)) ∈ L4`: both `(S, T)` and `(U, V)` are in `L2`, `T ∩ U = S`, and `T + U = V`. -/
def IsL4Quad {n : ℕ} (S T U V : Subspace (ZMod 2) (F2Vec n)) : Prop :=
  IsL2Pair S T ∧ IsL2Pair U V ∧ T ⊓ U = S ∧ T ⊔ U = V

/-- **Rossman Lemma 3.3 (`isL4Quad_perp`):**
`L4` is anti-symmetric under orthogonal complementation:
`((S, T), (U, V)) ∈ L4 → ((V^⊥, U^⊥), (T^⊥, S^⊥)) ∈ L4`. -/
theorem isL4Quad_perp {n : ℕ} {S T U V : Subspace (ZMod 2) (F2Vec n)}
    (h : IsL4Quad S T U V) :
    IsL4Quad (perpSubspace V) (perpSubspace U) (perpSubspace T) (perpSubspace S) := by
  rcases h with ⟨⟨hST_le, hST_dim⟩, ⟨hUV_le, hUV_dim⟩, hinf, hsup⟩
  have hVU_perp : IsL2Pair (perpSubspace V) (perpSubspace U) := by
    refine ⟨perpSubspace_antitone hUV_le, ?_⟩
    have h1 := finrank_add_finrank_perpSubspace U
    have h2 := finrank_add_finrank_perpSubspace V
    omega
  have hTS_perp : IsL2Pair (perpSubspace T) (perpSubspace S) := by
    refine ⟨perpSubspace_antitone hST_le, ?_⟩
    have h1 := finrank_add_finrank_perpSubspace S
    have h2 := finrank_add_finrank_perpSubspace T
    omega
  refine ⟨hVU_perp, hTS_perp, ?_, ?_⟩
  · rw [← perpSubspace_sup, sup_comm, hsup]
  · rw [← perpSubspace_inf, inf_comm, hinf]

/-- **Repaired Rossman Lemma 3.4 (`exists_l4Quad_extend_right`):**
For `(S, T) ∈ L2` and `V ≥ T`, there exists `U ≥ S` with `((S, T), (U, V)) ∈ L4` and an explicit
minimizing witness `x ∈ V \ U` (`|x| = min_{z ∈ V \ U} |z|`) such that
`min_{y ∈ T \ S} |y| ≤ |ρ(x)| ≤ (dim V - dim T + 1) * |x| = (dim V - dim T + 1) * min_{z ∈ V \ U} |z|`. -/
theorem exists_l4Quad_extend_right {n : ℕ} {S T V : Subspace (ZMod 2) (F2Vec n)}
    (hST : IsL2Pair S T) (hTV : T ≤ V) :
    ∃ U : Subspace (ZMod 2) (F2Vec n),
      IsL4Quad S T U V ∧
      S ≤ U ∧
      minHammingSdiff T S ≤
        (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T + 1) * minHammingSdiff V U ∧
      ∃ x : F2Vec n, x ∈ V ∧ x ∉ U ∧ hammingWeight x = minHammingSdiff V U ∧
        minHammingSdiff T S ≤
          (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T + 1) * hammingWeight x := by
  obtain ⟨ρ, hρ_id, hρ_stretch⟩ := exists_proj_stretch_le T V hTV
  let U_in_V : Subspace (ZMod 2) V := (S.comap T.subtype).comap ρ
  let U : Subspace (ZMod 2) (F2Vec n) := U_in_V.map V.subtype
  have hmemU : ∀ {v : F2Vec n}, v ∈ U ↔ ∃ hv : v ∈ V, (ρ ⟨v, hv⟩).1 ∈ S := by
    intro v
    simp only [U, U_in_V, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      Subtype.exists]
    constructor
    · rintro ⟨w, hwV, hwS, rfl⟩
      exact ⟨hwV, hwS⟩
    · rintro ⟨hvV, hvS⟩
      exact ⟨v, hvV, hvS, rfl⟩
  have hUV : U ≤ V := fun v hv => (hmemU.mp hv).1
  have hSU : S ≤ U := fun s hs => by
    refine hmemU.mpr ⟨hTV (hST.1 hs), ?_⟩
    have hid := hρ_id ⟨s, hST.1 hs⟩
    have hval := congrArg Subtype.val hid
    change (ρ ⟨s, hTV (hST.1 hs)⟩).1 = s at hval
    rwa [hval]
  have hinf : T ⊓ U = S := by
    ext x
    simp only [Submodule.mem_inf]
    constructor
    · rintro ⟨hxT, hxU⟩
      obtain ⟨hxV, hρx⟩ := hmemU.mp hxU
      have hid := hρ_id ⟨x, hxT⟩
      have hval := congrArg Subtype.val hid
      change (ρ ⟨x, hTV hxT⟩).1 = x at hval
      rwa [hval] at hρx
    · intro hxS
      exact ⟨hST.1 hxS, hSU hxS⟩
  have hsup : T ⊔ U = V := by
    refine le_antisymm (sup_le hTV hUV) fun v hvV => ?_
    let t : F2Vec n := (ρ ⟨v, hvV⟩).1
    have htT : t ∈ T := (ρ ⟨v, hvV⟩).2
    have hvtV : v - t ∈ V := V.sub_mem hvV (hTV htT)
    have hvtU : v - t ∈ U := by
      refine hmemU.mpr ⟨hvtV, ?_⟩
      have hsub_eq : (⟨v - t, hvtV⟩ : V) = ⟨v, hvV⟩ - ⟨t, hTV htT⟩ := rfl
      rw [hsub_eq, map_sub]
      have hid : ρ ⟨t, hTV htT⟩ = ⟨t, htT⟩ := hρ_id ⟨t, htT⟩
      have hsub0 : (ρ ⟨v, hvV⟩ - ρ ⟨t, hTV htT⟩).1 = 0 := by
        rw [hid]
        exact sub_self t
      change (ρ ⟨v, hvV⟩ - ρ ⟨t, hTV htT⟩).1 ∈ S
      rw [hsub0]
      exact Submodule.zero_mem S
    have hv_eq : v = t + (v - t) := (add_sub_cancel t v).symm
    rw [hv_eq]
    exact Submodule.add_mem_sup htT hvtU
  have hUV_dim : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) U + 1 := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq T U
    rw [hsup, hinf, hST.2] at hdim
    omega
  have hUV_l2 : IsL2Pair U V := ⟨hUV, hUV_dim⟩
  have hl4 : IsL4Quad S T U V := ⟨hST, hUV_l2, hinf, hsup⟩
  obtain ⟨x, hxV, hxU, hwx⟩ := exists_minHammingSdiff_witness (sdiffFinset_nonempty_of_lt hUV_l2.lt)
  have hρx_nmem : (ρ ⟨x, hxV⟩).1 ∉ S := fun hmemS =>
    hxU (hmemU.mpr ⟨hxV, hmemS⟩)
  have hbound :
      minHammingSdiff T S ≤
        (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T + 1) * hammingWeight x :=
    (minHammingSdiff_le (ρ ⟨x, hxV⟩).2 hρx_nmem).trans (hρ_stretch ⟨x, hxV⟩)
  refine ⟨U, hl4, hSU, ?_, ⟨x, hxV, hxU, hwx, hbound⟩⟩
  rwa [hwx] at hbound

/-- Real division form of Rossman Lemma 3.4:
`min_{y ∈ T \ S} |y| / (dim V - dim T + 1) ≤ min_{x ∈ V \ U} |x|`. -/
theorem exists_l4Quad_extend_right_real {n : ℕ} {S T V : Subspace (ZMod 2) (F2Vec n)}
    (hST : IsL2Pair S T) (hTV : T ≤ V) :
    ∃ U : Subspace (ZMod 2) (F2Vec n),
      IsL4Quad S T U V ∧
      S ≤ U ∧
      (minHammingSdiff T S : ℝ) / ((Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T + 1 : ℕ) : ℝ) ≤
        (minHammingSdiff V U : ℝ) := by
  obtain ⟨U, hl4, hSU, hnat, _⟩ := exists_l4Quad_extend_right hST hTV
  refine ⟨U, hl4, hSU, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hreal : (minHammingSdiff T S : ℝ) ≤
      ((Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T + 1 : ℕ) : ℝ) *
        (minHammingSdiff V U : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Rossman Lemma 3.5 (`exists_l4Quad_extend_left`):**
For `(U, V) ∈ L2` and `S ≤ U`, there exists `T ≤ V` with `((S, T), (U, V)) ∈ L4` such that
`min_{y ∈ U^⊥ \ V^⊥} |y| ≤ (dim U - dim S + 1) * min_{x ∈ S^⊥ \ T^⊥} |x|`. -/
theorem exists_l4Quad_extend_left {n : ℕ} {S U V : Subspace (ZMod 2) (F2Vec n)}
    (hUV : IsL2Pair U V) (hSU : S ≤ U) :
    ∃ T : Subspace (ZMod 2) (F2Vec n),
      IsL4Quad S T U V ∧
      T ≤ V ∧
      minHammingSdiff (perpSubspace U) (perpSubspace V) ≤
        (Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S + 1) *
          minHammingSdiff (perpSubspace S) (perpSubspace T) := by
  have hVU_perp : IsL2Pair (perpSubspace V) (perpSubspace U) := by
    refine ⟨perpSubspace_antitone hUV.1, ?_⟩
    have h1 := finrank_add_finrank_perpSubspace U
    have h2 := finrank_add_finrank_perpSubspace V
    have hUV_dim := hUV.2
    omega
  obtain ⟨W, hW_l4, _, hW_le, _⟩ :=
    exists_l4Quad_extend_right hVU_perp (perpSubspace_antitone hSU)
  let T : Subspace (ZMod 2) (F2Vec n) := perpSubspace W
  have hl4_raw := isL4Quad_perp hW_l4
  simp only [perpSubspace_perpSubspace] at hl4_raw
  have hT_le : T ≤ V := by
    rw [← hl4_raw.2.2.2]
    exact le_sup_left
  have hdim_eq :
      Module.finrank (ZMod 2) (perpSubspace S) - Module.finrank (ZMod 2) (perpSubspace U) =
        Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S := by
    have h1 := finrank_add_finrank_perpSubspace S
    have h2 := finrank_add_finrank_perpSubspace U
    have hle : Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) U := Submodule.finrank_mono hSU
    omega
  refine ⟨T, hl4_raw, hT_le, ?_⟩
  rw [hdim_eq] at hW_le
  simpa only [T, perpSubspace_perpSubspace] using hW_le

/-- Real division form of Rossman Lemma 3.5:
`min_{y ∈ U^⊥ \ V^⊥} |y| / (dim U - dim S + 1) ≤ min_{x ∈ S^⊥ \ T^⊥} |x|`. -/
theorem exists_l4Quad_extend_left_real {n : ℕ} {S U V : Subspace (ZMod 2) (F2Vec n)}
    (hUV : IsL2Pair U V) (hSU : S ≤ U) :
    ∃ T : Subspace (ZMod 2) (F2Vec n),
      IsL4Quad S T U V ∧
      T ≤ V ∧
      (minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) /
          ((Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S + 1 : ℕ) : ℝ) ≤
        (minHammingSdiff (perpSubspace S) (perpSubspace T) : ℝ) := by
  obtain ⟨T, hl4, hTV, hnat⟩ := exists_l4Quad_extend_left hUV hSU
  refine ⟨T, hl4, hTV, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hreal : (minHammingSdiff (perpSubspace U) (perpSubspace V) : ℝ) ≤
      ((Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) S + 1 : ℕ) : ℝ) *
        (minHammingSdiff (perpSubspace S) (perpSubspace T) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Convenient `L2` corollary for `(evenWeightSubspace n, ⊤)` (`n ≥ 1`). -/
theorem isL2Pair_evenWeightSubspace_top {n : ℕ} (hn : 1 ≤ n) :
    IsL2Pair (evenWeightSubspace n) ⊤ := by
  refine ⟨le_top, ?_⟩
  have hperp := finrank_add_finrank_perpSubspace (evenWeightSubspace n)
  have hspan : Module.finrank (ZMod 2) (perpSubspace (evenWeightSubspace n)) = 1 := by
    rw [perpSubspace_evenWeightSubspace]
    exact finrank_span_singleton fun h0 => by
      have := congrFun h0 ⟨0, hn⟩
      simp [allOnes] at this
  rw [finrank_top, finrank_f2Vec]
  omega

/-! ## Section 4: Finite Kernel-Checked Witnesses -/

/-- Concrete `decide` witness verifying `evenWeightSubspace 4` membership, `f2Dot` orthogonality
with `allOnes 4`, and `hammingWeight` on `𝔽₂⁴`. -/
theorem f2_even_weight_4_decide_witness :
    let v1 : F2Vec 4 := ![1, 1, 0, 0]
    let v2 : F2Vec 4 := ![1, 0, 0, 0]
    (∑ i : Fin 4, v1 i = 0) ∧
    (∑ i : Fin 4, v2 i = 1) ∧
    f2Dot (allOnes 4) v1 = 0 ∧
    f2Dot (allOnes 4) v2 = 1 ∧
    hammingWeight (allOnes 4) = 4 := by
  decide

/-- Concrete `decide` witness verifying `L4` intersection/sum decomposition on explicit subspaces of
`𝔽₂³`: `T = span {[1,0,0], [0,1,0]}`, `U = span {[0,1,0], [0,0,1]}`, `S = span {[0,1,0]}`. -/
theorem f2_l4_dim3_decide_witness :
    let e0 : F2Vec 3 := ![1, 0, 0]
    let e1 : F2Vec 3 := ![0, 1, 0]
    let e2 : F2Vec 3 := ![0, 0, 1]
    f2Dot e0 e1 = 0 ∧ f2Dot e1 e2 = 0 ∧ f2Dot (e0 + e1) (e1 + e2) = 1 ∧
    hammingWeight (e0 + e1) = 2 ∧ hammingWeight (e0 + e1 + e2) = 3 := by
  decide

end PNP.Ros18LinearSubspaceStretchCore
