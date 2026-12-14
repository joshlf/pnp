/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import PNP.Pashkovich14SymExtensionStructCore

/-!
# Permutahedron and Cardinality Indicating Polytope Tight Lower and Upper Bounds

This module completes the formalization of Kanstantsin Pashkovich, *Tight Lower Bounds on the Sizes
of Symmetric Extensions of Permutahedra and Similar Results* (*Math. Oper. Res.* 39(4):1330–1339,
2014; `doi:10.1287/moor.2014.0659`, `arXiv:0912.3446`), over pure `ℚ`:

1. **General Polyhedral Face-Count Lower Bound:** Every extended formulation with `f` inequalities
   of a polytope `P` having `N` pairwise-distinct nonempty exposed faces satisfies `N ≤ 2^f`.
2. **Permutahedron `Π_n` (Sections 1 and 4):**
   - Exact Birkhoff `Θ(n^2)` symmetric extended formulation and subspace extension (Eq. (1)),
     proved via an inline rational Birkhoff–von Neumann theorem over `ℚ`.
   - Exact `n! ≤ 2^f` (`Ω(n log n)`) non-symmetric extended-formulation lower bound from the `n!`
     vertices of `Π_n`.
   - `Lemma 8`, transitivity of `G_w` for `n ≥ 4` together with its sharp counterexample at
     `(n, w) = (3, 2)` (`[Pashkovich14-E6]`), and `Theorem 7`: for all `n ≥ 9`, no
     `S_n`-symmetric subspace extension or symmetric extension of `Π_n` has size `< n(n - 1)/2`.
3. **Cardinality Indicating Polytope `P_card(n)` (Sections 1 and 5):**
   - Repaired Eq. (2) valid inequalities, exact Balas `Θ(n^2)` symmetric extended formulation and
     subspace extension (Eq. (3)) proved via an inline rational hypersimplex theorem over `ℚ`.
   - Exact `n!` pairwise-distinct nonempty faces indexed by `S_n`, yielding the `n! ≤ 2^f`
     (`Ω(n log n)`) non-symmetric extended-formulation lower bound.
   - `Lemma 10`, explicit refutations of the printed Section 5 inequalities and subset intersection
     slips (`[Pashkovich14-E1]`, `[Pashkovich14-E2]`), and repaired `Theorem 9`: for all `n ≥ 9`,
     no `S_n`-symmetric subspace extension or symmetric extension of `P_card(n)` has size
     `< n(n - 1)/2`.
-/

namespace PNP.Pashkovich14PermutahedronAndCardLBTheorem

open Equiv
open scoped Matrix
open PNP.RationalPolyhedronBitSizeCore
open PNP.Pashkovich14SymGroupAndBochertCore
open PNP.Pashkovich14SymExtensionStructCore

/-- **Scoped `S_n` coordinate-permutation `MulAction` on `Fin n → ℚ`, definitionally identical to
`permFirstNMulAction n 0`.** -/
@[instance_reducible]
def permCoordMulAction (n : ℕ) : MulAction (Perm (Fin n)) (Fin n → ℚ) :=
  permFirstNMulAction n 0

attribute [scoped instance] permCoordMulAction

/-! ## Section 1: Permutahedron `Π_n`, Birkhoff `Θ(n^2)` UB, and `n! ≤ 2^f` LB -/

section PermutahedronDefAndUB

/-- **Permutahedron vertex `Λ(ζ) ∈ ℚ^n` (`Λ(ζ)_v = ζ⁻¹(v) + 1`, 1-based values `1, ..., n`).** -/
def permVertex (n : ℕ) (ζ : Perm (Fin n)) : Fin n → ℚ :=
  fun v => ((ζ⁻¹ v).val + 1 : ℚ)

/-- **Set of all `n!` permutahedron vertices `X_Π(n) = {Λ(ζ) | ζ ∈ S_n}`.** -/
def permutahedronVerts (n : ℕ) : Set (Fin n → ℚ) :=
  Set.range (permVertex n)

/-- **Permutahedron `Π_n = conv {Λ(ζ) | ζ ∈ S_n} ⊆ ℚ^n`.** -/
def permutahedron (n : ℕ) : Set (Fin n → ℚ) :=
  convexHull ℚ (permutahedronVerts n)

/-- **`permVertex n` is injective on `Perm (Fin n)`.** -/
theorem permVertex_injective (n : ℕ) : Function.Injective (permVertex n) := by
  intro ζ₁ ζ₂ h
  have hinv : ζ₁⁻¹ = ζ₂⁻¹ := by
    ext v
    have hv := congrFun h v
    dsimp only [permVertex] at hv
    exact Nat.cast_injective (add_right_cancel hv)
  exact inv_injective hinv

/-- **`S_n`-equivariance of `permVertex`: `permFirstN π (Λ(ζ)) = Λ(π * ζ)`.** -/
theorem permFirstN_permVertex {n : ℕ} (π ζ : Perm (Fin n)) :
    permFirstN (m := 0) π (permVertex n ζ) = permVertex n (π * ζ) := by
  ext v
  change permFirstN (m := 0) π (permVertex n ζ) (Fin.castAdd 0 v) = _
  rw [permFirstN_castAdd]
  simp [permVertex, mul_inv_rev, Perm.mul_apply]

/-- **`permutahedronVerts n` is invariant under `permFirstN (m := 0)`.** -/
theorem permutahedronVerts_inv {n : ℕ} (π : Perm (Fin n)) {x : Fin n → ℚ}
    (hx : x ∈ permutahedronVerts n) : permFirstN (m := 0) π x ∈ permutahedronVerts n := by
  rcases hx with ⟨ζ, rfl⟩
  exact ⟨π * ζ, (permFirstN_permVertex π ζ).symm⟩

/-- **Integer sum lower bound: any `w`-element subset `T ⊆ Fin n` satisfies
`2 * ∑ u ∈ T, (u.val + 1) ≥ w * (w + 1)`.** -/
theorem sum_val_add_one_ge_of_card {n : ℕ} (T : Finset (Fin n)) :
    T.card * (T.card + 1) ≤ 2 * ∑ u ∈ T, (u.val + 1) := by
  classical
  -- Induction on `T` peeling off its maximum element!
  induction hcard : T.card generalizing T with
  | zero => simp [Finset.card_eq_zero.mp hcard]
  | succ k ih =>
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    let uMax : Fin n := T.max' hTne
    have huMax_mem : uMax ∈ T := Finset.max'_mem T hTne
    have huMax_ge : k ≤ uMax.val := by
      have hsub : T ⊆ Finset.univ.filter fun u : Fin n => u.val ≤ uMax.val := fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, Fin.le_def.mp (Finset.le_max' T u hu)⟩
      have hle_card : T.card ≤ (Finset.univ.filter fun u : Fin n => u.val ≤ uMax.val).card :=
        Finset.card_le_card hsub
      have hfilt_le : (Finset.univ.filter fun u : Fin n => u.val ≤ uMax.val).card ≤ uMax.val + 1 := by
        have hmap : (Finset.univ.filter fun u : Fin n => u.val ≤ uMax.val).image Fin.val ⊆
            Finset.range (uMax.val + 1) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hu).2)
        have h1 := Finset.card_le_card hmap
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h1
        exact h1
      omega
    let T' : Finset (Fin n) := T.erase uMax
    have hT'_card : T'.card = k := by
      rw [Finset.card_erase_of_mem huMax_mem, hcard]; omega
    have hih := ih T' hT'_card
    have hsum_eq : ∑ u ∈ T, (u.val + 1) = (uMax.val + 1) + ∑ u ∈ T', (u.val + 1) := by
      rw [← Finset.add_sum_erase T (fun u : Fin n => u.val + 1) huMax_mem]
    rw [hsum_eq]
    have hstep : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

/-- **Exact sum of the first `w` integers `{0, ..., w - 1}` in `Fin n`.** -/
theorem sum_prefix_val_add_one {n w : ℕ} (hw : w ≤ n) :
    2 * (∑ u ∈ Finset.univ.filter (fun v : Fin n => v.val < w), (u.val + 1)) = w * (w + 1) := by
  induction w with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.univ.filter (fun v : Fin n => v.val < k + 1) =
        insert ⟨k, by omega⟩ (Finset.univ.filter (fun v : Fin n => v.val < k)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun v : Fin n => v.val < k) := by
      simp
    rw [hsplit, Finset.sum_insert hnot]
    have hprev := ih (by omega)
    have halg : (k + 1) * (k + 1 + 1) = 2 * (k + 1) + k * (k + 1) := by ring
    dsimp only
    omega

/-- **Valid hyperplane equality on `Π_n`: `∑_v x_v = n(n + 1)/2` for all `x ∈ permutahedron n`.** -/
theorem permutahedron_valid_sum_eq {n : ℕ} {x : Fin n → ℚ} (hx : x ∈ permutahedron n) :
    ∑ v : Fin n, x v = ((n * (n + 1) : ℕ) : ℚ) / 2 := by
  have hconv : Convex ℚ {y : Fin n → ℚ | ∑ v : Fin n, y v = ((n * (n + 1) : ℕ) : ℚ) / 2} := by
    intro y₁ hy₁ y₂ hy₂ a b _ _ hab
    simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hy₁, hy₂]
    rw [← add_mul, hab, one_mul]
  have hsub : permutahedronVerts n ⊆
      {y : Fin n → ℚ | ∑ v : Fin n, y v = ((n * (n + 1) : ℕ) : ℚ) / 2} := by
    rintro _ ⟨ζ, rfl⟩
    simp only [Set.mem_ofPred_eq, permVertex]
    have hbi : ∑ v : Fin n, (((ζ⁻¹ v).val + 1 : ℕ) : ℚ) =
        ∑ u : Fin n, ((u.val + 1 : ℕ) : ℚ) :=
      Equiv.sum_comp ζ⁻¹ (fun u : Fin n => ((u.val + 1 : ℕ) : ℚ))
    have hcast : ∀ v : Fin n, ((ζ⁻¹ v).val : ℚ) + 1 = (((ζ⁻¹ v).val + 1 : ℕ) : ℚ) := fun v => by
      push_cast; rfl
    simp_rw [hcast]
    rw [hbi]
    have hfilt : (Finset.univ.filter (fun v : Fin n => v.val < n)) = Finset.univ := by
      ext v; simp
    have hnat := sum_prefix_val_add_one (n := n) (w := n) le_rfl
    rw [hfilt] at hnat
    have hq : (2 : ℚ) * ∑ u : Fin n, ((u.val + 1 : ℕ) : ℚ) = ((n * (n + 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    linarith
  exact convexHull_min hsub hconv hx

/-- **Valid prefix inequality on `Π_n`: for every `S ⊆ Fin n`,
`∑_{v ∈ S} x_v ≥ |S|(|S| + 1)/2` for all `x ∈ permutahedron n`.** -/
theorem permutahedron_valid_subset_ineq {n : ℕ} (S : Finset (Fin n))
    {x : Fin n → ℚ} (hx : x ∈ permutahedron n) :
    ((S.card * (S.card + 1) : ℕ) : ℚ) / 2 ≤ ∑ v ∈ S, x v := by
  have hconv : Convex ℚ {y : Fin n → ℚ |
      ((S.card * (S.card + 1) : ℕ) : ℚ) / 2 ≤ ∑ v ∈ S, y v} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc ((S.card * (S.card + 1) : ℕ) : ℚ) / 2
        = a * (((S.card * (S.card + 1) : ℕ) : ℚ) / 2) +
          b * (((S.card * (S.card + 1) : ℕ) : ℚ) / 2) := by rw [← add_mul, hab, one_mul]
      _ ≤ a * ∑ v ∈ S, y₁ v + b * ∑ v ∈ S, y₂ v :=
          add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
  have hsub : permutahedronVerts n ⊆
      {y : Fin n → ℚ | ((S.card * (S.card + 1) : ℕ) : ℚ) / 2 ≤ ∑ v ∈ S, y v} := by
    rintro _ ⟨ζ, rfl⟩
    simp only [Set.mem_ofPred_eq, permVertex]
    let T : Finset (Fin n) := S.image (ζ⁻¹ : Perm (Fin n))
    have hT_card : T.card = S.card := Finset.card_image_of_injective S ζ⁻¹.injective
    have hsum_eq : ∑ v ∈ S, (((ζ⁻¹ v).val : ℚ) + 1) = ∑ u ∈ T, ((u.val + 1 : ℕ) : ℚ) := by
      have h1 : ∀ v : Fin n, ((ζ⁻¹ v).val : ℚ) + 1 = (((ζ⁻¹ v).val + 1 : ℕ) : ℚ) := fun v => by
        push_cast; rfl
      simp_rw [h1]
      exact (Finset.sum_image (f := fun u : Fin n => ((u.val + 1 : ℕ) : ℚ))
        (g := (ζ⁻¹ : Perm (Fin n))) (fun _ _ _ _ h => ζ⁻¹.injective h)).symm
    rw [hsum_eq]
    have hnat := sum_val_add_one_ge_of_card T
    rw [hT_card] at hnat
    have hq : ((S.card * (S.card + 1) : ℕ) : ℚ) ≤ 2 * ∑ u ∈ T, ((u.val + 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    linarith
  exact convexHull_min hsub hconv hx

/-- **Permutation matrix vectorized in `ℚ^(n * n)` via `finProdFinEquiv`.** -/
def permMatrixVec (n : ℕ) (ζ : Perm (Fin n)) : Fin (n * n) → ℚ :=
  fun idx => let p := finProdFinEquiv.symm idx; if ζ⁻¹ p.2 = p.1 then 1 else 0

/-- **Inline rational Birkhoff–von Neumann theorem over `ℚ` (`0` black boxes):** every doubly
stochastic rational vector `z ∈ ℚ^(n * n)` lies in the rational convex hull of the `n!`
permutation matrices. Proved by strong induction on the number of fractional entries using
linear-algebraic rank-nullity (`Module.finrank_fintype_fun_eq_card`). -/
theorem birkhoff_von_neumann_rat {n : ℕ} (z : Fin (n * n) → ℚ)
    (hnn : ∀ idx, 0 ≤ z idx)
    (hrow : ∀ i : Fin n, ∑ v : Fin n, z (finProdFinEquiv (i, v)) = 1)
    (hcol : ∀ v : Fin n, ∑ i : Fin n, z (finProdFinEquiv (i, v)) = 1) :
    z ∈ convexHull ℚ (Set.range (permMatrixVec n)) := by
  classical
  -- Strong induction on the number of strictly fractional entries `0 < z idx < 1`.
  have hmain : ∀ m : ℕ, ∀ w : Fin (n * n) → ℚ,
      (∀ idx, 0 ≤ w idx) →
      (∀ i : Fin n, ∑ v : Fin n, w (finProdFinEquiv (i, v)) = 1) →
      (∀ v : Fin n, ∑ i : Fin n, w (finProdFinEquiv (i, v)) = 1) →
      (Finset.univ.filter fun idx : Fin (n * n) => 0 < w idx ∧ w idx < 1).card ≤ m →
      w ∈ convexHull ℚ (Set.range (permMatrixVec n)) := by
    intro m
    induction m with
    | zero =>
      intro w hwnn hwrow hwcol hfrac0
      have hle1 : ∀ idx, w idx ≤ 1 := fun idx => by
        let p := finProdFinEquiv.symm idx
        have h1 : w (finProdFinEquiv (p.1, p.2)) ≤ ∑ v : Fin n, w (finProdFinEquiv (p.1, v)) :=
          Finset.single_le_sum (fun v _ => hwnn _) (Finset.mem_univ p.2)
        rw [hwrow p.1] at h1
        have hp : finProdFinEquiv (p.1, p.2) = idx := Equiv.apply_symm_apply _ _
        rwa [hp] at h1
      have hbin : ∀ idx, w idx = 0 ∨ w idx = 1 := fun idx => by
        by_contra h
        push Not at h
        have hgt0 : 0 < w idx := lt_of_le_of_ne (hwnn idx) (Ne.symm h.1)
        have hlt1 : w idx < 1 := lt_of_le_of_ne (hle1 idx) h.2
        have hmem : idx ∈ Finset.univ.filter fun j => 0 < w j ∧ w j < 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hgt0, hlt1⟩
        have hpos : 0 < (Finset.univ.filter fun j => 0 < w j ∧ w j < 1).card :=
          Finset.card_pos.mpr ⟨idx, hmem⟩
        omega
      -- For each column `v`, there exists a unique row `i = f v` with `w (i, v) = 1`.
      have hex_col : ∀ v : Fin n, ∃ i : Fin n, w (finProdFinEquiv (i, v)) = 1 := fun v => by
        by_contra hall
        push Not at hall
        have h0 : ∀ i : Fin n, w (finProdFinEquiv (i, v)) = 0 := fun i =>
          (hbin _).resolve_right (hall i)
        have hs := hwcol v
        simp [h0] at hs
      let f : Fin n → Fin n := fun v => Classical.choose (hex_col v)
      have hf1 : ∀ v : Fin n, w (finProdFinEquiv (f v, v)) = 1 := fun v =>
        Classical.choose_spec (hex_col v)
      have hf_inj : Function.Injective f := by
        intro v₁ v₂ heq
        by_contra hne
        have hle : w (finProdFinEquiv (f v₁, v₁)) + w (finProdFinEquiv (f v₁, v₂)) ≤
            ∑ v : Fin n, w (finProdFinEquiv (f v₁, v)) := by
          have hpair : ({v₁, v₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          calc w (finProdFinEquiv (f v₁, v₁)) + w (finProdFinEquiv (f v₁, v₂))
              = ∑ v ∈ ({v₁, v₂} : Finset (Fin n)), w (finProdFinEquiv (f v₁, v)) := by
                rw [Finset.sum_pair hne]
            _ ≤ ∑ v ∈ Finset.univ, w (finProdFinEquiv (f v₁, v)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hpair fun v _ _ => hwnn _
        rw [hf1 v₁, heq, hf1 v₂, hwrow (f v₂)] at hle
        linarith
      let ζinv : Perm (Fin n) := Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
      let ζ : Perm (Fin n) := ζinv⁻¹
      have hw_eq : w = permMatrixVec n ζ := by
        ext idx
        let p := finProdFinEquiv.symm idx
        have hidx : idx = finProdFinEquiv (p.1, p.2) := (Equiv.apply_symm_apply _ _).symm
        rw [hidx]
        dsimp only [permMatrixVec]
        simp only [Equiv.symm_apply_apply, ζ, inv_inv]
        change w (finProdFinEquiv (p.1, p.2)) = if f p.2 = p.1 then 1 else 0
        split_ifs with h
        · rw [← h, hf1 p.2]
        · by_contra hne0
          have h1 : w (finProdFinEquiv (p.1, p.2)) = 1 := (hbin _).resolve_left hne0
          have hle : w (finProdFinEquiv (f p.2, p.2)) + w (finProdFinEquiv (p.1, p.2)) ≤
              ∑ i : Fin n, w (finProdFinEquiv (i, p.2)) := by
            calc w (finProdFinEquiv (f p.2, p.2)) + w (finProdFinEquiv (p.1, p.2))
                = ∑ i ∈ ({f p.2, p.1} : Finset (Fin n)), w (finProdFinEquiv (i, p.2)) := by
                  rw [Finset.sum_pair h]
              _ ≤ ∑ i ∈ Finset.univ, w (finProdFinEquiv (i, p.2)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hwnn _
          rw [hf1 p.2, h1, hwcol p.2] at hle
          linarith
      exact subset_convexHull ℚ _ ⟨ζ, hw_eq.symm⟩
    | succ m ih =>
      intro w hwnn hwrow hwcol hfrac
      let F : Finset (Fin (n * n)) :=
        Finset.univ.filter fun idx : Fin (n * n) => 0 < w idx ∧ w idx < 1
      by_cases hFempty : F = ∅
      · exact ih w hwnn hwrow hwcol (by change F.card ≤ m; rw [hFempty]; simp)
      · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFempty
        let Fp : Finset (Fin n × Fin n) := F.image finProdFinEquiv.symm
        have hFp_card : Fp.card = F.card :=
          Finset.card_image_of_injective F finProdFinEquiv.symm.injective
        have hFp_mem : ∀ p : Fin n × Fin n,
            p ∈ Fp ↔ 0 < w (finProdFinEquiv p) ∧ w (finProdFinEquiv p) < 1 := fun p => by
          simp only [Fp, F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨idx, h, rfl⟩; rw [Equiv.apply_symm_apply]; exact h
          · intro h; exact ⟨finProdFinEquiv p, h, Equiv.symm_apply_apply _ _⟩
        let R : Finset (Fin n) := Fp.image Prod.fst
        let C : Finset (Fin n) := Fp.image Prod.snd
        -- Every active row has at least 2 entries in `Fp`.
        have hrow_ge2 : ∀ i ∈ R, 2 ≤ (Fp.filter fun p => p.1 = i).card := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨⟨i', v₀⟩, hp₀, rfl⟩
          have hv₀ : 0 < w (finProdFinEquiv (i', v₀)) ∧ w (finProdFinEquiv (i', v₀)) < 1 :=
            (hFp_mem (i', v₀)).mp hp₀
          have hex2 : ∃ v₁ : Fin n, v₁ ≠ v₀ ∧ (i', v₁) ∈ Fp := by
            by_contra hno
            push Not at hno
            have hoth : ∀ v : Fin n, v ≠ v₀ → w (finProdFinEquiv (i', v)) = 0 := by
              intro v hv
              have hnotF := hno v hv
              rw [hFp_mem] at hnotF
              by_contra hne0
              have hpos : 0 < w (finProdFinEquiv (i', v)) :=
                lt_of_le_of_ne (hwnn _) (Ne.symm hne0)
              have hge1 : 1 ≤ w (finProdFinEquiv (i', v)) := by
                by_contra hlt; exact hnotF ⟨hpos, not_le.mp hlt⟩
              have hle : w (finProdFinEquiv (i', v₀)) + w (finProdFinEquiv (i', v)) ≤
                  ∑ u : Fin n, w (finProdFinEquiv (i', u)) := by
                calc w (finProdFinEquiv (i', v₀)) + w (finProdFinEquiv (i', v))
                    = ∑ u ∈ ({v₀, v} : Finset (Fin n)), w (finProdFinEquiv (i', u)) := by
                      rw [Finset.sum_pair hv.symm]
                  _ ≤ ∑ u ∈ Finset.univ, w (finProdFinEquiv (i', u)) :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hwnn _
              rw [hwrow i'] at hle
              linarith [hv₀.1]
            have hsum := hwrow i'
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at hsum
            have herase0 : ∑ v ∈ Finset.univ.erase v₀, w (finProdFinEquiv (i', v)) = 0 :=
              Finset.sum_eq_zero fun v hv => hoth v (Finset.ne_of_mem_erase hv)
            rw [herase0, add_zero] at hsum
            linarith [hv₀.2]
          obtain ⟨v₁, hv₁_ne, hv₁_mem⟩ := hex2
          have hsub : ({(i', v₀), (i', v₁)} : Finset (Fin n × Fin n)) ⊆
              Fp.filter fun p => p.1 = i' := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact Finset.mem_filter.mpr ⟨hp₀, rfl⟩
            · rw [Finset.mem_singleton.mp hp']; exact Finset.mem_filter.mpr ⟨hv₁_mem, rfl⟩
          have hpair_ne : (i', v₀) ≠ (i', v₁) := fun h => hv₁_ne (congrArg Prod.snd h).symm
          calc 2 = ({(i', v₀), (i', v₁)} : Finset (Fin n × Fin n)).card :=
                (Finset.card_pair hpair_ne).symm
            _ ≤ (Fp.filter fun p => p.1 = i').card := Finset.card_le_card hsub
        -- Symmetrically, every active column has at least 2 entries in `Fp`.
        have hcol_ge2 : ∀ v ∈ C, 2 ≤ (Fp.filter fun p => p.2 = v).card := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨⟨i₀, v'⟩, hp₀, rfl⟩
          have hi₀ : 0 < w (finProdFinEquiv (i₀, v')) ∧ w (finProdFinEquiv (i₀, v')) < 1 :=
            (hFp_mem (i₀, v')).mp hp₀
          have hex2 : ∃ i₁ : Fin n, i₁ ≠ i₀ ∧ (i₁, v') ∈ Fp := by
            by_contra hno
            push Not at hno
            have hoth : ∀ i : Fin n, i ≠ i₀ → w (finProdFinEquiv (i, v')) = 0 := by
              intro i hi
              have hnotF := hno i hi
              rw [hFp_mem] at hnotF
              by_contra hne0
              have hpos : 0 < w (finProdFinEquiv (i, v')) :=
                lt_of_le_of_ne (hwnn _) (Ne.symm hne0)
              have hge1 : 1 ≤ w (finProdFinEquiv (i, v')) := by
                by_contra hlt; exact hnotF ⟨hpos, not_le.mp hlt⟩
              have hle : w (finProdFinEquiv (i₀, v')) + w (finProdFinEquiv (i, v')) ≤
                  ∑ u : Fin n, w (finProdFinEquiv (u, v')) := by
                calc w (finProdFinEquiv (i₀, v')) + w (finProdFinEquiv (i, v'))
                    = ∑ u ∈ ({i₀, i} : Finset (Fin n)), w (finProdFinEquiv (u, v')) := by
                      rw [Finset.sum_pair hi.symm]
                  _ ≤ ∑ u ∈ Finset.univ, w (finProdFinEquiv (u, v')) :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hwnn _
              rw [hwcol v'] at hle
              linarith [hi₀.1]
            have hsum := hwcol v'
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
            have herase0 : ∑ i ∈ Finset.univ.erase i₀, w (finProdFinEquiv (i, v')) = 0 :=
              Finset.sum_eq_zero fun i hi => hoth i (Finset.ne_of_mem_erase hi)
            rw [herase0, add_zero] at hsum
            linarith [hi₀.2]
          obtain ⟨i₁, hi₁_ne, hi₁_mem⟩ := hex2
          have hsub : ({(i₀, v'), (i₁, v')} : Finset (Fin n × Fin n)) ⊆
              Fp.filter fun p => p.2 = v' := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact Finset.mem_filter.mpr ⟨hp₀, rfl⟩
            · rw [Finset.mem_singleton.mp hp']; exact Finset.mem_filter.mpr ⟨hi₁_mem, rfl⟩
          have hpair_ne : (i₀, v') ≠ (i₁, v') := fun h => hi₁_ne (congrArg Prod.fst h).symm
          calc 2 = ({(i₀, v'), (i₁, v')} : Finset (Fin n × Fin n)).card :=
                (Finset.card_pair hpair_ne).symm
            _ ≤ (Fp.filter fun p => p.2 = v').card := Finset.card_le_card hsub
        -- Double counting gives `2 * R.card ≤ Fp.card` and `2 * C.card ≤ Fp.card`.
        have h2R : 2 * R.card ≤ Fp.card := by
          have hpart : Fp.card = ∑ i ∈ R, (Fp.filter fun p => p.1 = i).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext p
              simp only [Finset.mem_biUnion, Finset.mem_filter, R, Finset.mem_image]
              constructor
              · intro hp; exact ⟨p.1, ⟨p, hp, rfl⟩, hp, rfl⟩
              · rintro ⟨_, _, hp, _⟩; exact hp
            · intro i₁ _ i₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
          rw [hpart]
          calc 2 * R.card = ∑ _i ∈ R, 2 := by simp [mul_comm]
            _ ≤ ∑ i ∈ R, (Fp.filter fun p => p.1 = i).card := Finset.sum_le_sum hrow_ge2
        have h2C : 2 * C.card ≤ Fp.card := by
          have hpart : Fp.card = ∑ v ∈ C, (Fp.filter fun p => p.2 = v).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext p
              simp only [Finset.mem_biUnion, Finset.mem_filter, C, Finset.mem_image]
              constructor
              · intro hp; exact ⟨p.2, ⟨p, hp, rfl⟩, hp, rfl⟩
              · rintro ⟨_, _, hp, _⟩; exact hp
            · intro v₁ _ v₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
          rw [hpart]
          calc 2 * C.card = ∑ _v ∈ C, 2 := by simp [mul_comm]
            _ ≤ ∑ v ∈ C, (Fp.filter fun p => p.2 = v).card := Finset.sum_le_sum hcol_ge2
        obtain ⟨idx₀, hidx₀⟩ := hFne
        let i₀ : Fin n := (finProdFinEquiv.symm idx₀).1
        have hi₀R : i₀ ∈ R := Finset.mem_image.mpr
          ⟨finProdFinEquiv.symm idx₀, Finset.mem_image.mpr ⟨idx₀, hidx₀, rfl⟩, rfl⟩
        let R' : Finset (Fin n) := R.erase i₀
        have hdim_lt : R'.card + C.card < Fp.card := by
          have hR' : R'.card + 1 = R.card := by
            rw [Finset.card_erase_of_mem hi₀R]
            have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨i₀, hi₀R⟩
            omega
          omega
        -- Linear map `T : (Fp → ℚ) →ₗ[ℚ] ((R' ⊕ C) → ℚ)` recording row sums on `R'` and col sums on `C`.
        let T : (Fp → ℚ) →ₗ[ℚ] ((R' ⊕ C) → ℚ) :=
          { toFun := fun δ s =>
              match s with
              | Sum.inl i => ∑ p : Fp, if p.val.1 = i.val then δ p else 0
              | Sum.inr v => ∑ p : Fp, if p.val.2 = v.val then δ p else 0
            map_add' := fun δ₁ δ₂ => by
              ext s; cases s with
              | inl i => simp [Finset.sum_add_distrib, ite_add_zero]
              | inr v => simp [Finset.sum_add_distrib, ite_add_zero]
            map_smul' := fun c δ => by
              ext s; cases s with
              | inl i => simp [Finset.mul_sum, mul_ite]
              | inr v => simp [Finset.mul_sum, mul_ite] }
        have hT_not_inj : ¬ Function.Injective T := by
          intro hinj
          have hle := LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
            Fintype.card_coe, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hle
          omega
        have hex_ker : ∃ δ : Fp → ℚ, δ ≠ 0 ∧ T δ = 0 := by
          by_contra hno
          push Not at hno
          apply hT_not_inj
          intro δ₁ δ₂ hT
          by_contra hne
          have h0 : T (δ₁ - δ₂) = 0 := by rw [map_sub, hT, sub_self]
          exact hno (δ₁ - δ₂) (sub_ne_zero.mpr hne) h0
        obtain ⟨δ, hδ_ne, hTδ⟩ := hex_ker
        -- Extend `δ` by `0` outside `Fp` to `Δ : Fin (n * n) → ℚ`.
        let Δ : Fin (n * n) → ℚ := fun idx =>
          if h : finProdFinEquiv.symm idx ∈ Fp then δ ⟨finProdFinEquiv.symm idx, h⟩ else 0
        have hΔ_supp : ∀ idx, idx ∉ F → Δ idx = 0 := fun idx hnot => by
          have hnotp : finProdFinEquiv.symm idx ∉ Fp := by
            intro hp; rcases Finset.mem_image.mp hp with ⟨j, hj, heq⟩
            exact hnot (finProdFinEquiv.symm.injective heq ▸ hj)
          dsimp only [Δ]; split_ifs; rfl
        have hΔ_pair_pos : ∀ (p : Fin n × Fin n) (hp : p ∈ Fp),
            Δ (finProdFinEquiv p) = δ ⟨p, hp⟩ := fun p hp => by
          dsimp only [Δ]; rw [Equiv.symm_apply_apply]; split_ifs; rfl
        have hΔ_pair_neg : ∀ (p : Fin n × Fin n), p ∉ Fp → Δ (finProdFinEquiv p) = 0 :=
          fun p hp => by
            dsimp only [Δ]; rw [Equiv.symm_apply_apply]; split_ifs; rfl
        have hΔ_col : ∀ v : Fin n, ∑ i : Fin n, Δ (finProdFinEquiv (i, v)) = 0 := by
          intro v
          by_cases hv : v ∈ C
          · have hTv := congrFun hTδ (Sum.inr ⟨v, hv⟩)
            dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hTv
            have hrew : ∑ i : Fin n, Δ (finProdFinEquiv (i, v)) =
                ∑ p : Fp, if p.val.2 = v then δ p else 0 := by
              have h1 : ∑ p : Fp, (if p.val.2 = v then δ p else 0) =
                  ∑ p ∈ Fp, if p.2 = v then Δ (finProdFinEquiv p) else 0 := by
                rw [← Finset.sum_attach (s := Fp)]
                refine Finset.sum_congr rfl fun p _ => by rw [hΔ_pair_pos p.val p.prop]
              rw [h1]
              have h2 : ∑ p ∈ Fp, (if p.2 = v then Δ (finProdFinEquiv p) else 0) =
                  ∑ p : Fin n × Fin n, if p.2 = v then Δ (finProdFinEquiv p) else 0 :=
                Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
                  rw [hΔ_pair_neg p hp]; simp
              rw [h2, Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun i _ => by simp
            rw [hrew]; exact hTv
          · exact Finset.sum_eq_zero fun i _ =>
              hΔ_pair_neg (i, v) (fun hp => hv (Finset.mem_image.mpr ⟨(i, v), hp, rfl⟩))
        have hΔ_row_R' : ∀ i : Fin n, i ≠ i₀ → ∑ v : Fin n, Δ (finProdFinEquiv (i, v)) = 0 := by
          intro i hi_ne
          by_cases hi : i ∈ R
          · have hiR' : i ∈ R' := Finset.mem_erase.mpr ⟨hi_ne, hi⟩
            have hTi := congrFun hTδ (Sum.inl ⟨i, hiR'⟩)
            dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hTi
            have hrew : ∑ v : Fin n, Δ (finProdFinEquiv (i, v)) =
                ∑ p : Fp, if p.val.1 = i then δ p else 0 := by
              have h1 : ∑ p : Fp, (if p.val.1 = i then δ p else 0) =
                  ∑ p ∈ Fp, if p.1 = i then Δ (finProdFinEquiv p) else 0 := by
                rw [← Finset.sum_attach (s := Fp)]
                refine Finset.sum_congr rfl fun p _ => by rw [hΔ_pair_pos p.val p.prop]
              rw [h1]
              have h2 : ∑ p ∈ Fp, (if p.1 = i then Δ (finProdFinEquiv p) else 0) =
                  ∑ p : Fin n × Fin n, if p.1 = i then Δ (finProdFinEquiv p) else 0 :=
                Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
                  rw [hΔ_pair_neg p hp]; simp
              rw [h2, Fintype.sum_prod_type]
              symm
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [hji]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hrew]; exact hTi
          · exact Finset.sum_eq_zero fun v _ =>
              hΔ_pair_neg (i, v) (fun hp => hi (Finset.mem_image.mpr ⟨(i, v), hp, rfl⟩))
        have hΔ_row : ∀ i : Fin n, ∑ v : Fin n, Δ (finProdFinEquiv (i, v)) = 0 := by
          intro i
          by_cases hi : i = i₀
          · subst hi
            have htot : ∑ r : Fin n, ∑ v : Fin n, Δ (finProdFinEquiv (r, v)) = 0 := by
              rw [Finset.sum_comm]
              exact Finset.sum_eq_zero fun v _ => hΔ_col v
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at htot
            have her : ∑ r ∈ Finset.univ.erase i₀, ∑ v : Fin n, Δ (finProdFinEquiv (r, v)) = 0 :=
              Finset.sum_eq_zero fun r hr => hΔ_row_R' r (Finset.ne_of_mem_erase hr)
            linarith
          · exact hΔ_row_R' i hi
        have hex_Δ_ne : ∃ idx ∈ F, Δ idx ≠ 0 := by
          have hexp : ∃ p : Fp, δ p ≠ 0 := by
            by_contra hall; push Not at hall; exact hδ_ne (funext hall)
          obtain ⟨⟨p, hp⟩, hne⟩ := hexp
          refine ⟨finProdFinEquiv p, ?_, ?_⟩
          · rcases Finset.mem_image.mp hp with ⟨j, hj, heq⟩
            have hj_eq : j = finProdFinEquiv p := by
              have h := congrArg finProdFinEquiv heq
              rwa [Equiv.apply_symm_apply] at h
            rwa [← hj_eq]
          · rw [hΔ_pair_pos p hp]; exact hne
        have hex_pos_neg : (∃ idx ∈ F, 0 < Δ idx) ∧ (∃ idx ∈ F, Δ idx < 0) := by
          obtain ⟨idx, hidxF, hΔne⟩ := hex_Δ_ne
          let p := finProdFinEquiv.symm idx
          have hp_eq : finProdFinEquiv (p.1, p.2) = idx := Equiv.apply_symm_apply _ _
          have hsum0 := hΔ_row p.1
          rcases lt_or_gt_of_ne hΔne with hneg | hpos
          · refine ⟨?_, ⟨idx, hidxF, hneg⟩⟩
            by_contra hno; push Not at hno
            have hle0 : ∀ v : Fin n, Δ (finProdFinEquiv (p.1, v)) ≤ 0 := fun v => by
              by_cases hmem : finProdFinEquiv (p.1, v) ∈ F
              · exact hno _ hmem
              · rw [hΔ_supp _ hmem]
            have hlt : ∑ v : Fin n, Δ (finProdFinEquiv (p.1, v)) < ∑ _v : Fin n, (0 : ℚ) :=
              Finset.sum_lt_sum (fun v _ => hle0 v) ⟨p.2, Finset.mem_univ _, by rwa [hp_eq]⟩
            simp [hsum0] at hlt
          · refine ⟨⟨idx, hidxF, hpos⟩, ?_⟩
            by_contra hno; push Not at hno
            have hge0 : ∀ v : Fin n, 0 ≤ Δ (finProdFinEquiv (p.1, v)) := fun v => by
              by_cases hmem : finProdFinEquiv (p.1, v) ∈ F
              · exact hno _ hmem
              · rw [hΔ_supp _ hmem]
            have hgt : ∑ _v : Fin n, (0 : ℚ) < ∑ v : Fin n, Δ (finProdFinEquiv (p.1, v)) :=
              Finset.sum_lt_sum (fun v _ => hge0 v) ⟨p.2, Finset.mem_univ _, by rwa [hp_eq]⟩
            simp [hsum0] at hgt
        -- Compute exact positive step sizes `t₁, t₂ > 0` driving at least one entry of `F` to `0`.
        let Sneg : Finset (Fin (n * n)) := F.filter fun idx => Δ idx < 0
        let Spos : Finset (Fin (n * n)) := F.filter fun idx => 0 < Δ idx
        have hSneg_ne : Sneg.Nonempty := by
          obtain ⟨idx, hF, hlt⟩ := hex_pos_neg.2
          exact ⟨idx, Finset.mem_filter.mpr ⟨hF, hlt⟩⟩
        have hSpos_ne : Spos.Nonempty := by
          obtain ⟨idx, hF, hgt⟩ := hex_pos_neg.1
          exact ⟨idx, Finset.mem_filter.mpr ⟨hF, hgt⟩⟩
        obtain ⟨j₁, hj₁_mem, hj₁_min⟩ :=
          Finset.exists_min_image Sneg (fun idx => w idx / (-Δ idx)) hSneg_ne
        obtain ⟨j₂, hj₂_mem, hj₂_min⟩ :=
          Finset.exists_min_image Spos (fun idx => w idx / Δ idx) hSpos_ne
        let t₁ : ℚ := w j₁ / (-Δ j₁)
        let t₂ : ℚ := w j₂ / Δ j₂
        have hj₁_F : j₁ ∈ F := (Finset.mem_filter.mp hj₁_mem).1
        have hj₁_neg : Δ j₁ < 0 := (Finset.mem_filter.mp hj₁_mem).2
        have hj₂_F : j₂ ∈ F := (Finset.mem_filter.mp hj₂_mem).1
        have hj₂_pos : 0 < Δ j₂ := (Finset.mem_filter.mp hj₂_mem).2
        have ht₁_pos : 0 < t₁ :=
          div_pos (Finset.mem_filter.mp hj₁_F).2.1 (neg_pos.mpr hj₁_neg)
        have ht₂_pos : 0 < t₂ :=
          div_pos (Finset.mem_filter.mp hj₂_F).2.1 hj₂_pos
        let w₁ : Fin (n * n) → ℚ := w + t₁ • Δ
        let w₂ : Fin (n * n) → ℚ := w - t₂ • Δ
        have hw₁_nn : ∀ idx, 0 ≤ w₁ idx := fun idx => by
          dsimp only [w₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hneg : Δ idx < 0
          · have hF_idx : idx ∈ F := by
              by_contra hnot; rw [hΔ_supp idx hnot] at hneg; linarith
            have hle : t₁ ≤ w idx / (-Δ idx) := hj₁_min idx (Finset.mem_filter.mpr ⟨hF_idx, hneg⟩)
            have hmul : t₁ * (-Δ idx) ≤ w idx := (le_div_iff₀ (neg_pos.mpr hneg)).mp hle
            linarith
          · have hge : 0 ≤ Δ idx := not_lt.mp hneg
            linarith [hwnn idx, mul_nonneg (le_of_lt ht₁_pos) hge]
        have hw₂_nn : ∀ idx, 0 ≤ w₂ idx := fun idx => by
          dsimp only [w₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hpos : 0 < Δ idx
          · have hF_idx : idx ∈ F := by
              by_contra hnot; rw [hΔ_supp idx hnot] at hpos; linarith
            have hle : t₂ ≤ w idx / Δ idx := hj₂_min idx (Finset.mem_filter.mpr ⟨hF_idx, hpos⟩)
            have hmul : t₂ * Δ idx ≤ w idx := (le_div_iff₀ hpos).mp hle
            linarith
          · have hle0 : Δ idx ≤ 0 := not_lt.mp hpos
            linarith [hwnn idx, mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht₂_pos) hle0]
        have hw₁_row : ∀ i : Fin n, ∑ v : Fin n, w₁ (finProdFinEquiv (i, v)) = 1 := fun i => by
          simp only [w₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hwrow i, hΔ_row i, mul_zero, add_zero]
        have hw₁_col : ∀ v : Fin n, ∑ i : Fin n, w₁ (finProdFinEquiv (i, v)) = 1 := fun v => by
          simp only [w₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hwcol v, hΔ_col v, mul_zero, add_zero]
        have hw₂_row : ∀ i : Fin n, ∑ v : Fin n, w₂ (finProdFinEquiv (i, v)) = 1 := fun i => by
          simp only [w₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hwrow i, hΔ_row i, mul_zero, sub_zero]
        have hw₂_col : ∀ v : Fin n, ∑ i : Fin n, w₂ (finProdFinEquiv (i, v)) = 1 := fun v => by
          simp only [w₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hwcol v, hΔ_col v, mul_zero, sub_zero]
        have hw₁_frac : (Finset.univ.filter fun idx => 0 < w₁ idx ∧ w₁ idx < 1).card ≤ m := by
          have hsub : (Finset.univ.filter fun idx => 0 < w₁ idx ∧ w₁ idx < 1) ⊆ F.erase j₁ := by
            intro idx hidx
            have h1 := (Finset.mem_filter.mp hidx).2
            have hne1 : idx ≠ j₁ := by
              intro heq; subst heq
              have hz : w₁ idx = 0 := by
                dsimp only [w₁, t₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                have hne : -Δ idx ≠ 0 := ne_of_gt (neg_pos.mpr hj₁_neg)
                have hc := div_mul_cancel₀ (w idx) hne
                linarith
              linarith [h1.1]
            have hF_idx : idx ∈ F := by
              by_contra hnot
              have hsame : w₁ idx = w idx := by simp [w₁, hΔ_supp idx hnot]
              rw [hsame] at h1
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, h1⟩)
            exact Finset.mem_erase.mpr ⟨hne1, hF_idx⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hj₁_F] at hle
          have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨j₁, hj₁_F⟩
          have hFcard : F.card ≤ m + 1 := hfrac
          omega
        have hw₂_frac : (Finset.univ.filter fun idx => 0 < w₂ idx ∧ w₂ idx < 1).card ≤ m := by
          have hsub : (Finset.univ.filter fun idx => 0 < w₂ idx ∧ w₂ idx < 1) ⊆ F.erase j₂ := by
            intro idx hidx
            have h2 := (Finset.mem_filter.mp hidx).2
            have hne2 : idx ≠ j₂ := by
              intro heq; subst heq
              have hz : w₂ idx = 0 := by
                dsimp only [w₂, t₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                rw [div_mul_cancel₀ (w idx) (ne_of_gt hj₂_pos), sub_self]
              linarith [h2.1]
            have hF_idx : idx ∈ F := by
              by_contra hnot
              have hsame : w₂ idx = w idx := by simp [w₂, hΔ_supp idx hnot]
              rw [hsame] at h2
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, h2⟩)
            exact Finset.mem_erase.mpr ⟨hne2, hF_idx⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hj₂_F] at hle
          have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨j₂, hj₂_F⟩
          have hFcard : F.card ≤ m + 1 := hfrac
          omega
        have hw₁_mem := ih w₁ hw₁_nn hw₁_row hw₁_col hw₁_frac
        have hw₂_mem := ih w₂ hw₂_nn hw₂_row hw₂_col hw₂_frac
        have htsum_pos : 0 < t₁ + t₂ := add_pos ht₁_pos ht₂_pos
        have hw_comb : w = (t₂ / (t₁ + t₂)) • w₁ + (t₁ / (t₁ + t₂)) • w₂ := by
          ext idx
          dsimp only [w₁, w₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hne : t₁ + t₂ ≠ 0 := ne_of_gt htsum_pos
          field_simp [hne]
          ring
        rw [hw_comb]
        exact (convex_convexHull ℚ _) hw₁_mem hw₂_mem
          (div_nonneg (le_of_lt ht₂_pos) (le_of_lt htsum_pos))
          (div_nonneg (le_of_lt ht₁_pos) (le_of_lt htsum_pos))
          (by rw [← add_div, add_comm, div_self (ne_of_gt htsum_pos)])
  exact hmain (n * n) z hnn hrow hcol
    (le_trans (Finset.card_filter_le _ _) (by simp))

/-- **Birkhoff projection `p_Birk : ℚ^(n^2) → ℚ^n` (`x_v = ∑_i (i + 1) z_{i,v}`, Eq. (1)).** -/
def birkhoffProj (n : ℕ) : (Fin (n * n) → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun z v := ∑ i : Fin n, ((i.val + 1 : ℕ) : ℚ) * z (finProdFinEquiv (i, v))
  map_add' z₁ z₂ := by
    ext v; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **`birkhoffProj n (permMatrixVec n ζ) = permVertex n ζ`.** -/
theorem birkhoffProj_permMatrixVec {n : ℕ} (ζ : Perm (Fin n)) :
    birkhoffProj n (permMatrixVec n ζ) = permVertex n ζ := by
  ext v
  simp only [birkhoffProj, LinearMap.coe_mk, AddHom.coe_mk, permMatrixVec, permVertex,
    Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  push_cast; rfl

/-- **Birkhoff equality matrix `A_Birk : Matrix (Fin (n + n)) (Fin (n * n)) ℚ` encoding row sums
and column sums `= 1` (Eq. (1)).** -/
def birkhoffEqMatrix (n : ℕ) : Matrix (Fin (n + n)) (Fin (n * n)) ℚ :=
  Matrix.of fun r idx =>
    let p := finProdFinEquiv.symm idx
    match finSumFinEquiv.symm r with
    | Sum.inl i => if p.1 = i then 1 else 0
    | Sum.inr v => if p.2 = v then 1 else 0

/-- **Birkhoff matrix equation equivalence.** -/
theorem birkhoffEqMatrix_mulVec_iff {n : ℕ} (z : Fin (n * n) → ℚ) :
    birkhoffEqMatrix n *ᵥ z = (fun _ => 1) ↔
      (∀ i : Fin n, ∑ v : Fin n, z (finProdFinEquiv (i, v)) = 1) ∧
      (∀ v : Fin n, ∑ i : Fin n, z (finProdFinEquiv (i, v)) = 1) := by
  have hrow_val : ∀ i : Fin n, (birkhoffEqMatrix n *ᵥ z) (finSumFinEquiv (Sum.inl i)) =
      ∑ v : Fin n, z (finProdFinEquiv (i, v)) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, birkhoffEqMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hcol_val : ∀ v : Fin n, (birkhoffEqMatrix n *ᵥ z) (finSumFinEquiv (Sum.inr v)) =
      ∑ i : Fin n, z (finProdFinEquiv (i, v)) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, birkhoffEqMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  constructor
  · intro h
    exact ⟨fun i => by rw [← hrow_val i]; exact congrFun h _,
           fun v => by rw [← hcol_val v]; exact congrFun h _⟩
  · rintro ⟨hr, hc⟩
    ext r
    have hr' : r = finSumFinEquiv (finSumFinEquiv.symm r) := (Equiv.apply_symm_apply _ r).symm
    rw [hr']
    cases finSumFinEquiv.symm r with
    | inl i => rw [hrow_val i]; exact hr i
    | inr v => rw [hcol_val v]; exact hc v

/-- **Birkhoff `Θ(n^2)` `S_n`-coordinate-symmetric subspace extension of `Π_n` (Eq. (1), ambient
dimension `n * n`).** -/
noncomputable def birkhoff_coordSymSubspaceExtension (n : ℕ) :
    CoordSymSubspaceExtension (Perm (Fin n)) (permutahedronVerts n) (permutahedron n) (n * n) where
  numEq := n + n
  A_eq := birkhoffEqMatrix n
  b_eq := fun _ => 1
  proj := birkhoffProj n
  bounded := ⟨1, fun z hz idx => by
    have hrc := (birkhoffEqMatrix_mulVec_iff z).mp hz.1
    let p := finProdFinEquiv.symm idx
    have hle : z (finProdFinEquiv (p.1, p.2)) ≤ ∑ v : Fin n, z (finProdFinEquiv (p.1, v)) :=
      Finset.single_le_sum (fun v _ => hz.2 _) (Finset.mem_univ p.2)
    rw [hrc.1 p.1] at hle
    have hp : finProdFinEquiv (p.1, p.2) = idx := Equiv.apply_symm_apply _ _
    rw [hp] at hle
    rw [abs_of_nonneg (hz.2 idx)]
    exact hle⟩
  proj_eq := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz_eq, hz_nn⟩, rfl⟩
      have hrc := (birkhoffEqMatrix_mulVec_iff z).mp hz_eq
      have hz_hull := birkhoff_von_neumann_rat z hz_nn hrc.1 hrc.2
      have hsub : Set.range (permMatrixVec n) ⊆ (birkhoffProj n) ⁻¹' (permutahedron n) := by
        rintro _ ⟨ζ, rfl⟩
        change birkhoffProj n (permMatrixVec n ζ) ∈ permutahedron n
        rw [birkhoffProj_permMatrixVec]
        exact subset_convexHull ℚ _ ⟨ζ, rfl⟩
      have hconv : Convex ℚ ((birkhoffProj n) ⁻¹' (permutahedron n)) :=
        (convex_convexHull ℚ _).linear_preimage (birkhoffProj n)
      exact convexHull_min hsub hconv hz_hull
    · intro hx
      have hQ_conv : Convex ℚ {z : Fin (n * n) → ℚ |
          birkhoffEqMatrix n *ᵥ z = (fun _ => 1) ∧ ∀ idx, 0 ≤ z idx} := by
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        refine ⟨?_, fun idx =>
          add_nonneg (mul_nonneg ha (hz₁.2 idx)) (mul_nonneg hb (hz₂.2 idx))⟩
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hz₁.1, hz₂.1]
        ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      have himg_conv : Convex ℚ (birkhoffProj n '' {z |
          birkhoffEqMatrix n *ᵥ z = (fun _ => 1) ∧ ∀ idx, 0 ≤ z idx}) :=
        hQ_conv.linear_image (birkhoffProj n)
      have hsub : permutahedronVerts n ⊆ birkhoffProj n '' {z |
          birkhoffEqMatrix n *ᵥ z = (fun _ => 1) ∧ ∀ idx, 0 ≤ z idx} := by
        rintro _ ⟨ζ, rfl⟩
        refine ⟨permMatrixVec n ζ, ⟨?_, fun idx => by dsimp [permMatrixVec]; split_ifs <;> norm_num⟩,
          birkhoffProj_permMatrixVec ζ⟩
        rw [birkhoffEqMatrix_mulVec_iff]
        refine ⟨fun i => ?_, fun v => ?_⟩
        · simp only [permMatrixVec, Equiv.symm_apply_apply]
          have h1 : ∀ v : Fin n, (if ζ⁻¹ v = i then (1 : ℚ) else 0) =
              if v = ζ i then 1 else 0 := fun v => by
            by_cases hv : v = ζ i
            · subst hv; simp
            · have hne : ζ⁻¹ v ≠ i := fun h => hv (by rw [← h, perm_apply_inv])
              simp only [hne, hv, ↓reduceIte]
          rw [Finset.sum_congr rfl fun v _ => h1 v]
          simp
        · simp [permMatrixVec]
      exact convexHull_min hsub himg_conv hx
  coord_sym := fun π => by
    let σ : Perm (Fin (n * n)) :=
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin n)) π)).trans finProdFinEquiv
    have hσ_inv : ∀ i v : Fin n,
        finProdFinEquiv.symm (σ⁻¹ (finProdFinEquiv (i, v))) = (i, π⁻¹ v) := fun i v => by
      simp [σ]
    have hσ_apply : ∀ (z : Fin (n * n) → ℚ) (i v : Fin n),
        coordPermVec σ z (finProdFinEquiv (i, v)) = z (finProdFinEquiv (i, π⁻¹ v)) := fun z i v => by
      simp only [coordPermVec]
      have h1 : σ⁻¹ (finProdFinEquiv (i, v)) = finProdFinEquiv (i, π⁻¹ v) := by
        apply finProdFinEquiv.symm.injective; simpa using hσ_inv i v
      rw [h1]
    have hmem_iff : ∀ z : Fin (n * n) → ℚ,
        coordPermVec σ z ∈ {w | birkhoffEqMatrix n *ᵥ w = (fun _ => 1) ∧ ∀ idx, 0 ≤ w idx} ↔
          z ∈ {w | birkhoffEqMatrix n *ᵥ w = (fun _ => 1) ∧ ∀ idx, 0 ≤ w idx} := by
      intro z
      simp only [Set.mem_ofPred_eq, birkhoffEqMatrix_mulVec_iff]
      constructor
      · rintro ⟨⟨hr, hc⟩, hnn⟩
        refine ⟨⟨fun i => ?_, fun v => ?_⟩, fun idx => ?_⟩
        · have h1 := hr i
          simp_rw [hσ_apply] at h1
          rwa [Equiv.sum_comp π⁻¹ (fun v => z (finProdFinEquiv (i, v)))] at h1
        · have h1 := hc (π v)
          simp_rw [hσ_apply, perm_inv_apply] at h1
          exact h1
        · simpa [coordPermVec] using hnn (σ idx)
      · rintro ⟨⟨hr, hc⟩, hnn⟩
        refine ⟨⟨fun i => ?_, fun v => ?_⟩, fun idx => hnn (σ⁻¹ idx)⟩
        · simp_rw [hσ_apply]
          rw [Equiv.sum_comp π⁻¹ (fun v => z (finProdFinEquiv (i, v)))]
          exact hr i
        · simp_rw [hσ_apply]
          exact hc (π⁻¹ v)
    refine ⟨σ, ?_, ?_⟩
    · ext w
      constructor
      · rintro ⟨z, hz, rfl⟩; exact (hmem_iff z).mpr hz
      · intro hw
        refine ⟨coordPermVec σ⁻¹ w, ?_, by rw [← coordPermVec_mul, mul_inv_cancel, coordPermVec_one]⟩
        have := (hmem_iff (coordPermVec σ⁻¹ w)).mp
        rw [← coordPermVec_mul, mul_inv_cancel, coordPermVec_one] at this
        exact this hw
    · intro z _ _
      ext v
      change (birkhoffProj n (coordPermVec σ z)) v =
        permFirstN (m := 0) π (birkhoffProj n z) (Fin.castAdd 0 v)
      rw [permFirstN_castAdd]
      simp only [birkhoffProj, LinearMap.coe_mk, AddHom.coe_mk]
      have hv' : Fin.castAdd 0 (π⁻¹ v) = π⁻¹ v := Fin.ext rfl
      rw [hv']
      exact Finset.sum_congr rfl fun i _ => by rw [hσ_apply]

/-- **Birkhoff `Θ(n^2)` `S_n`-symmetric extended formulation of `Π_n` (Eq. (1), size `n * n`).** -/
noncomputable def birkhoff_symExtendedFormulation (n : ℕ) :
    SymExtendedFormulation (Perm (Fin n)) (permutahedronVerts n) (permutahedron n) (n * n) (n * n) :=
  let E := birkhoff_coordSymSubspaceExtension n
  { numEq := n + n
    A_eq := birkhoffEqMatrix n
    b_eq := fun _ => 1
    A_le := -1
    b_le := 0
    proj := birkhoffProj n
    proj_eq := by
      have hset : {y : Fin (n * n) → ℚ | birkhoffEqMatrix n *ᵥ y = (fun _ => 1) ∧
          (-1 : Matrix (Fin (n * n)) (Fin (n * n)) ℚ) *ᵥ y ≤ 0} = E.toSubspaceExtension.Q := by
        ext y
        simp only [SubspaceExtension.Q, E, birkhoff_coordSymSubspaceExtension, Set.mem_ofPred_eq,
          Matrix.neg_mulVec, Matrix.one_mulVec]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun j => by have := h2 j; change -y j ≤ 0 at this; linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun j => by change -y j ≤ 0; linarith [h2 j]⟩
      rw [hset]
      exact E.proj_eq
    sym := fun π => by
      let σ : Perm (Fin (n * n)) :=
        (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin n)) π)).trans finProdFinEquiv
      let σ_eq : Perm (Fin (n + n)) :=
        (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin n)) π⁻¹)).trans finSumFinEquiv
      refine ⟨coordPermAuto σ, σ_eq, σ⁻¹, ?_, ?_, ?_⟩
      · intro y _
        rw [coordPermAuto_apply]
        ext v
        change (birkhoffProj n (coordPermVec σ y)) v =
          permFirstN (m := 0) π (birkhoffProj n y) (Fin.castAdd 0 v)
        rw [permFirstN_castAdd]
        simp only [birkhoffProj, LinearMap.coe_mk, AddHom.coe_mk]
        have hv' : Fin.castAdd 0 (π⁻¹ v) = π⁻¹ v := Fin.ext rfl
        rw [hv']
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : σ⁻¹ (finProdFinEquiv (i, v)) = finProdFinEquiv (i, π⁻¹ v) := by
          apply finProdFinEquiv.symm.injective; simp [σ]
        simp [coordPermVec, h1]
      · intro r
        refine ⟨?_, by simp [coordPermAuto]⟩
        ext idx
        have hprod : ((birkhoffEqMatrix n * permMatrix (n * n) σ) r idx) =
            birkhoffEqMatrix n r (σ idx) := by
          simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply]
          have h1 : ∀ k : Fin (n * n),
              birkhoffEqMatrix n r k * (if σ⁻¹ k = idx then (1 : ℚ) else 0) =
                if k = σ idx then birkhoffEqMatrix n r k else 0 := fun k => by
            by_cases hk : k = σ idx
            · subst hk; simp
            · have hne : σ⁻¹ k ≠ idx := fun h => hk (by rw [← h, perm_apply_inv])
              simp only [hne, hk, ↓reduceIte, mul_zero]
          rw [Finset.sum_congr rfl fun k _ => h1 k]
          simp
        change (birkhoffEqMatrix n * permMatrix (n * n) σ) r idx = birkhoffEqMatrix n (σ_eq r) idx
        rw [hprod]
        have hr_eq : finSumFinEquiv.symm (σ_eq r) =
            Sum.map id (π⁻¹ : Perm (Fin n)) (finSumFinEquiv.symm r) := by simp [σ_eq]
        dsimp only [birkhoffEqMatrix, Matrix.of_apply]
        rw [hr_eq]
        have hσ_pair : finProdFinEquiv.symm (σ idx) =
            ((finProdFinEquiv.symm idx).1, π (finProdFinEquiv.symm idx).2) := by
          simp [σ]
        rw [hσ_pair]
        cases finSumFinEquiv.symm r with
        | inl i => rfl
        | inr v =>
          dsimp only [Sum.map_inr]
          by_cases h : π (finProdFinEquiv.symm idx).2 = v
          · have h' : (finProdFinEquiv.symm idx).2 = π⁻¹ v := by rw [← h, perm_inv_apply]
            simp only [h', perm_apply_inv, ↓reduceIte]
          · have h' : (finProdFinEquiv.symm idx).2 ≠ π⁻¹ v := fun hc =>
              h (by rw [hc, perm_apply_inv])
            simp only [h, h', ↓reduceIte]
      · intro i
        refine ⟨?_, by simp [coordPermAuto]⟩
        ext j
        change ((-1 : Matrix (Fin (n * n)) (Fin (n * n)) ℚ) * permMatrix (n * n) σ) i j =
          (-1 : Matrix (Fin (n * n)) (Fin (n * n)) ℚ) (σ⁻¹ i) j
        simp [permMatrix, Matrix.one_apply, eq_comm] }

/-- **Every vertex `Λ(ζ)` of `Π_n` is an exposed face of `Π_n`.** -/
theorem permutahedron_vertex_isExposedFace {n : ℕ} (ζ : Perm (Fin n)) :
    IsExposedFace (permutahedron n) {permVertex n ζ} := by
  let c : Fin n → ℚ := permVertex n ζ
  let γ : ℚ := c ⬝ᵥ c
  have hnorm_eq : ∀ η : Perm (Fin n), permVertex n η ⬝ᵥ permVertex n η = γ := fun η => by
    have h1 : ∀ σ : Perm (Fin n), permVertex n σ ⬝ᵥ permVertex n σ =
        ∑ u : Fin n, ((u.val : ℚ) + 1) * ((u.val : ℚ) + 1) := fun σ =>
      Equiv.sum_comp σ⁻¹ (fun u : Fin n => ((u.val : ℚ) + 1) * ((u.val : ℚ) + 1))
    dsimp only [γ, c]
    rw [h1 η, h1 ζ]
  have hvert_le : ∀ η : Perm (Fin n), c ⬝ᵥ permVertex n η ≤ γ := fun η => by
    have hsq : 0 ≤ (c - permVertex n η) ⬝ᵥ (c - permVertex n η) :=
      Finset.sum_nonneg fun v _ => mul_self_nonneg _
    have hexp : (c - permVertex n η) ⬝ᵥ (c - permVertex n η) =
        2 * γ - 2 * (c ⬝ᵥ permVertex n η) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (permVertex n η) c,
        hnorm_eq η]
      dsimp only [γ]; ring
    linarith
  have hvert_lt : ∀ η : Perm (Fin n), η ≠ ζ → c ⬝ᵥ permVertex n η < γ := fun η hne => by
    have hvne : c ≠ permVertex n η := fun heq => hne (permVertex_injective n heq).symm
    have hex : ∃ v : Fin n, c v ≠ permVertex n η v := by
      by_contra h; push Not at h; exact hvne (funext h)
    obtain ⟨v₀, hv₀⟩ := hex
    have hpos : 0 < (c - permVertex n η) ⬝ᵥ (c - permVertex n η) := by
      have hs : ∑ _v : Fin n, (0 : ℚ) <
          ∑ v : Fin n, (c v - permVertex n η v) * (c v - permVertex n η v) :=
        Finset.sum_lt_sum (fun v _ => mul_self_nonneg _)
          ⟨v₀, Finset.mem_univ v₀, mul_self_pos.mpr (sub_ne_zero.mpr hv₀)⟩
      simpa [dotProduct] using hs
    have hexp : (c - permVertex n η) ⬝ᵥ (c - permVertex n η) =
        2 * γ - 2 * (c ⬝ᵥ permVertex n η) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (permVertex n η) c,
        hnorm_eq η]
      dsimp only [γ]; ring
    linarith
  have hvalid : ∀ x ∈ permutahedron n, c ⬝ᵥ x ≤ γ := by
    have hconv : Convex ℚ {x : Fin n → ℚ | c ⬝ᵥ x ≤ γ} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc a * (c ⬝ᵥ x) + b * (c ⬝ᵥ y)
          ≤ a * γ + b * γ := add_le_add (mul_le_mul_of_nonneg_left hx ha)
            (mul_le_mul_of_nonneg_left hy hb)
        _ = γ := by rw [← add_mul, hab, one_mul]
    exact fun x hx => convexHull_min (by rintro _ ⟨η, rfl⟩; exact hvert_le η) hconv hx
  refine ⟨c, γ, hvalid, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl; exact ⟨subset_convexHull ℚ _ ⟨ζ, rfl⟩, rfl⟩
  · rintro ⟨hxP, hxγ⟩
    -- Every point in `permutahedron n` other than `c` has `c ⬝ᵥ x < γ`!
    by_contra hne
    have hstrict_set : Convex ℚ {y : Fin n → ℚ | y = c ∨ c ⬝ᵥ y < γ} := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
      rcases hy₁ with rfl | h1
      · rcases hy₂ with rfl | h2
        · left; rw [← add_smul, hab, one_smul]
        · by_cases hb0 : b = 0
          · left; have ha1 : a = 1 := by linarith
            rw [ha1, hb0, one_smul, zero_smul, add_zero]
          · right
            have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
            rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            calc a * (c ⬝ᵥ c) + b * (c ⬝ᵥ y₂)
                < a * γ + b * γ := add_lt_add_of_le_of_lt (le_of_eq rfl)
                  (mul_lt_mul_of_pos_left h2 hbpos)
              _ = γ := by rw [← add_mul, hab, one_mul]
      · by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          rw [ha0, hb1, zero_smul, one_smul, zero_add]
          exact hy₂
        · right
          have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h2le : c ⬝ᵥ y₂ ≤ γ := by rcases hy₂ with rfl | h2; exact le_rfl; exact le_of_lt h2
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          calc a * (c ⬝ᵥ y₁) + b * (c ⬝ᵥ y₂)
              < a * γ + b * γ := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hapos)
                (mul_le_mul_of_nonneg_left h2le hb)
            _ = γ := by rw [← add_mul, hab, one_mul]
    have hsub : permutahedronVerts n ⊆ {y : Fin n → ℚ | y = c ∨ c ⬝ᵥ y < γ} := by
      rintro _ ⟨η, rfl⟩
      by_cases hη : η = ζ
      · left; subst hη; rfl
      · right; exact hvert_lt η hη
    rcases convexHull_min hsub hstrict_set hxP with rfl | hlt
    · exact hne rfl
    · linarith

/-- **Non-symmetric `Ω(n log n)` lower bound for `Π_n` (`n! ≤ 2^f`, Section 1 p. 2):** every
extended formulation of `Π_n` with `f` linear inequalities satisfies `n! ≤ 2 ^ f`. -/
theorem permutahedron_nonsym_extension_lb {n d k f : ℕ}
    (A_eq : Matrix (Fin k) (Fin d) ℚ) (b_eq : Fin k → ℚ)
    (A_le : Matrix (Fin f) (Fin d) ℚ) (b_le : Fin f → ℚ)
    (proj : (Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (hproj_eq : proj '' {y | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le} = permutahedron n) :
    n.factorial ≤ 2 ^ f := by
  have h := polyhedral_extension_face_count_le A_eq b_eq A_le b_le proj hproj_eq
    (fun ζ : Perm (Fin n) => ({permVertex n ζ} : Set (Fin n → ℚ)))
    (fun ζ => permutahedron_vertex_isExposedFace ζ)
    (fun ζ => Set.singleton_nonempty _)
    (fun ζ₁ ζ₂ heq => permVertex_injective n (Set.singleton_eq_singleton_iff.mp heq))
  simpa [Fintype.card_perm, Fintype.card_fin] using h

end PermutahedronDefAndUB

/-! ## Section 3: Permutahedron `Ω(n^2)` Symmetric Lower Bound (`Lemma 8`, `G_w`, `Theorem 7`) -/

section PermutahedronSymLB

/-- **`Lemma 8` (Pashkovich Section 4, p. 9–10):** For `n ≥ 2`, `2 * ι < n - 1`, and any
nonnegative `f : Fin ι → Fin n → ℚ`, there exists `w ∈ {1, ..., n - 1}` satisfying both
Eq. (12) (`f i (w - 1) > 0 → ∑_{v ≥ w} f i v > 0`) and Eq. (13)
(`f i w > 0 → ∑_{v < w} f i v > 0`) for every `i : Fin ι`. -/
theorem pashkovich_lemma8 {n ι : ℕ} (hn : 2 ≤ n) (hι : 2 * ι < n - 1)
    (f : Fin ι → Fin n → ℚ) (hf_nn : ∀ i v, 0 ≤ f i v) :
    ∃ (w : ℕ) (hw1 : 1 ≤ w) (hwn : w < n),
      ∀ i : Fin ι,
        (0 < f i ⟨w - 1, by omega⟩ →
          0 < ∑ v ∈ Finset.univ.filter (fun u : Fin n => w ≤ u.val), f i v) ∧
        (0 < f i ⟨w, hwn⟩ →
          0 < ∑ v ∈ Finset.univ.filter (fun u : Fin n => u.val < w), f i v) := by
  classical
  let rangeW : Finset ℕ := Finset.Ico 1 n
  let bad1 : Fin ι → Finset ℕ := fun i =>
    rangeW.filter fun w =>
      ∃ hwn : w < n, 0 < f i ⟨w - 1, by omega⟩ ∧
        ¬ 0 < ∑ v ∈ Finset.univ.filter (fun u : Fin n => w ≤ u.val), f i v
  let bad2 : Fin ι → Finset ℕ := fun i =>
    rangeW.filter fun w =>
      ∃ hwn : w < n, 0 < f i ⟨w, hwn⟩ ∧
        ¬ 0 < ∑ v ∈ Finset.univ.filter (fun u : Fin n => u.val < w), f i v
  have hbad1_le : ∀ i : Fin ι, (bad1 i).card ≤ 1 := by
    intro i
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
    by_contra hne
    wlog hlt : w₁ < w₂ generalizing w₁ w₂
    · exact this w₂ hw₂ w₁ hw₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    rcases (Finset.mem_filter.mp hw₁).2 with ⟨_, _, hnot1⟩
    rcases (Finset.mem_filter.mp hw₂).2 with ⟨hwn₂, hpos2, _⟩
    have hmem : (⟨w₂ - 1, by omega⟩ : Fin n) ∈
        Finset.univ.filter (fun u : Fin n => w₁ ≤ u.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    have hsum_pos : 0 < ∑ v ∈ Finset.univ.filter (fun u : Fin n => w₁ ≤ u.val), f i v :=
      lt_of_lt_of_le hpos2 (Finset.single_le_sum (fun v _ => hf_nn i v) hmem)
    exact hnot1 hsum_pos
  have hbad2_le : ∀ i : Fin ι, (bad2 i).card ≤ 1 := by
    intro i
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
    by_contra hne
    wlog hlt : w₁ < w₂ generalizing w₁ w₂
    · exact this w₂ hw₂ w₁ hw₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    rcases (Finset.mem_filter.mp hw₁).2 with ⟨hwn₁, hpos1, _⟩
    rcases (Finset.mem_filter.mp hw₂).2 with ⟨_, _, hnot2⟩
    have hmem : (⟨w₁, hwn₁⟩ : Fin n) ∈
        Finset.univ.filter (fun u : Fin n => u.val < w₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hsum_pos : 0 < ∑ v ∈ Finset.univ.filter (fun u : Fin n => u.val < w₂), f i v :=
      lt_of_lt_of_le hpos1 (Finset.single_le_sum (fun v _ => hf_nn i v) hmem)
    exact hnot2 hsum_pos
  let badAll : Finset ℕ := Finset.univ.biUnion fun i : Fin ι => bad1 i ∪ bad2 i
  have hbad_lt : badAll.card < rangeW.card := by
    have h1 : badAll.card ≤ ∑ i : Fin ι, (bad1 i ∪ bad2 i).card := Finset.card_biUnion_le
    have h2 : ∑ i : Fin ι, (bad1 i ∪ bad2 i).card ≤ ∑ _i : Fin ι, 2 :=
      Finset.sum_le_sum fun i _ =>
        le_trans (Finset.card_union_le _ _) (by have := hbad1_le i; have := hbad2_le i; omega)
    have h3 : rangeW.card = n - 1 := Nat.card_Ico 1 n
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  have hex : (rangeW \ badAll).Nonempty := by
    rw [← Finset.card_pos]
    have hsub : badAll ⊆ rangeW := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨i, _, hi⟩
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨w, hw⟩ := hex
  have hw_in : w ∈ rangeW := (Finset.mem_sdiff.mp hw).1
  have hw_not : w ∉ badAll := (Finset.mem_sdiff.mp hw).2
  have hw1 : 1 ≤ w := (Finset.mem_Ico.mp hw_in).1
  have hwn : w < n := (Finset.mem_Ico.mp hw_in).2
  refine ⟨w, hw1, hwn, fun i => ⟨fun hpos => ?_, fun hpos => ?_⟩⟩
  · by_contra hnot
    exact hw_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw_in, hwn, hpos, hnot⟩)⟩)
  · by_contra hnot
    exact hw_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw_in, hwn, hpos, hnot⟩)⟩)

/-- **Even prefix-stabilizing subgroup `G_w = {π ∈ A_n | π([w]) = [w]}` (Pashkovich Section 4,
p. 10).** -/
def Gw (n w : ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {π : Perm (Fin n) | π ∈ alternatingGroup (Fin n) ∧
    ∀ v : Fin n, v.val < w ↔ (π v).val < w}
  one_mem' := ⟨(alternatingGroup (Fin n)).one_mem, fun _ => Iff.rfl⟩
  mul_mem' := fun {π σ} hπ hσ =>
    ⟨(alternatingGroup (Fin n)).mul_mem hπ.1 hσ.1,
     fun v => (hσ.2 v).trans (hπ.2 (σ v))⟩
  inv_mem' := fun {π} hπ =>
    ⟨(alternatingGroup (Fin n)).inv_mem hπ.1,
     fun v => by simpa [perm_apply_inv] using (hπ.2 (π⁻¹ v)).symm⟩

-- Finiteness instance for the subgroup `Gw n w ≤ Perm (Fin n)`.
noncomputable instance Gw.fintype (n w : ℕ) : Fintype (Gw n w) :=
  Fintype.ofFinite _

/-- **Prefix cardinality in `Fin n`: `|{u : Fin n | u.val < w}| = w` for `w ≤ n`.** -/
theorem card_filter_val_lt {n w : ℕ} (hw : w ≤ n) :
    (Finset.univ.filter fun u : Fin n => u.val < w).card = w := by
  have hbij : (Finset.univ.filter fun u : Fin n => u.val < w).image Fin.val = Finset.range w := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]

/-- **Transitivity of `G_w` on `{v | v.val < w}` for `n ≥ 4, 1 ≤ w < n` (`[Pashkovich14-E6]`).** -/
theorem Gw_trans_lt {n w : ℕ} (hn : 4 ≤ n) (hwn : w < n)
    {v₁ v₂ : Fin n} (hv₁ : v₁.val < w) (hv₂ : v₂.val < w) :
    ∃ π ∈ Gw n w, π v₁ = v₂ := by
  by_cases heq : v₁ = v₂
  · subst heq; exact ⟨1, (Gw n w).one_mem, rfl⟩
  · by_cases hw3 : 3 ≤ w
    · -- Pick a third element `v₃` with `v₃.val < w` distinct from `v₁, v₂` and use a 3-cycle.
      let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u.val < w
      have hScard : S.card = w := card_filter_val_lt (by omega)
      have hne3 : (S \ {v₁, v₂}).Nonempty := by
        rw [← Finset.card_pos]
        have hsub : ({v₁, v₂} : Finset (Fin n)) ⊆ S := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩
          · rw [Finset.mem_singleton.mp hu']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair heq, hScard]
        omega
      obtain ⟨v₃, hv₃⟩ := hne3
      have hv₃_lt : v₃.val < w := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv₃).1).2
      have hv₃_ne1 : v₃ ≠ v₁ := fun h => (Finset.mem_sdiff.mp hv₃).2 (by simp [h])
      have hv₃_ne2 : v₃ ≠ v₂ := fun h => (Finset.mem_sdiff.mp hv₃).2 (by simp [h])
      let σ : Perm (Fin n) := Equiv.swap v₁ v₃ * Equiv.swap v₁ v₂
      refine ⟨σ, ⟨Perm.mul_mem_alternatingGroup_of_isSwap
        ⟨v₁, v₃, hv₃_ne1.symm, rfl⟩ ⟨v₁, v₂, heq, rfl⟩,
        fun u => ?_⟩, ?_⟩
      · by_cases h1 : u = v₁
        · subst h1
          simp [σ, Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne (Ne.symm heq) hv₃_ne2.symm, hv₁, hv₂]
        · by_cases h2 : u = v₂
          · subst h2
            simp [σ, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left, hv₂, hv₃_lt]
          · by_cases h3 : u = v₃
            · subst h3
              simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hv₃_ne1 hv₃_ne2,
                Equiv.swap_apply_right, hv₃_lt, hv₁]
            · simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne h1 h3]
      · simp [σ, Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm heq) hv₃_ne2.symm]
    · -- Here `w = 2` (since `v₁ ≠ v₂ < w`), so `n - w ≥ 2`; use double swap `(v₁ v₂)(u₁ u₂)`.
      have hw2 : w = 2 := by omega
      let u₁ : Fin n := ⟨2, by omega⟩
      let u₂ : Fin n := ⟨3, by omega⟩
      have hu_ne : u₁ ≠ u₂ := by simp [u₁, u₂, Fin.ext_iff]
      have hv₁_ne_u₁ : v₁ ≠ u₁ := by simp [u₁, Fin.ext_iff]; omega
      have hv₁_ne_u₂ : v₁ ≠ u₂ := by simp [u₂, Fin.ext_iff]; omega
      have hv₂_ne_u₁ : v₂ ≠ u₁ := by simp [u₁, Fin.ext_iff]; omega
      have hv₂_ne_u₂ : v₂ ≠ u₂ := by simp [u₂, Fin.ext_iff]; omega
      let σ : Perm (Fin n) := Equiv.swap v₁ v₂ * Equiv.swap u₁ u₂
      refine ⟨σ, ⟨Perm.mul_mem_alternatingGroup_of_isSwap ⟨v₁, v₂, heq, rfl⟩ ⟨u₁, u₂, hu_ne, rfl⟩,
        fun u => ?_⟩, ?_⟩
      · by_cases h1 : u = u₁
        · subst h1
          simp [σ, Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hv₁_ne_u₂.symm hv₂_ne_u₂.symm, u₁, u₂, hw2]
        · by_cases h2 : u = u₂
          · subst h2
            simp [σ, Perm.mul_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hv₁_ne_u₁.symm hv₂_ne_u₁.symm, u₁, u₂, hw2]
          · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
            by_cases h3 : u = v₁
            · subst h3; simp [Equiv.swap_apply_left, hv₁, hv₂]
            · by_cases h4 : u = v₂
              · subst h4; simp [Equiv.swap_apply_right, hv₁, hv₂]
              · simp [Equiv.swap_apply_of_ne_of_ne h3 h4]
      · simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hv₁_ne_u₁ hv₁_ne_u₂,
          Equiv.swap_apply_left]

/-- **Transitivity of `G_w` on `{v | w ≤ v.val}` for `n ≥ 4, 1 ≤ w < n` (`[Pashkovich14-E6]`).** -/
theorem Gw_trans_ge {n w : ℕ} (hn : 4 ≤ n) (hw1 : 1 ≤ w)
    {v₁ v₂ : Fin n} (hv₁ : w ≤ v₁.val) (hv₂ : w ≤ v₂.val) :
    ∃ π ∈ Gw n w, π v₁ = v₂ := by
  by_cases heq : v₁ = v₂
  · subst heq; exact ⟨1, (Gw n w).one_mem, rfl⟩
  · by_cases hrem3 : 3 ≤ n - w
    · let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n => w ≤ u.val
      have hScard : S.card = n - w := by
        have hcompl : S = (Finset.univ.filter fun u : Fin n => u.val < w)ᶜ := by ext u; simp [S]
        rw [hcompl, Finset.card_compl, Fintype.card_fin, card_filter_val_lt (by omega)]
      have hne3 : (S \ {v₁, v₂}).Nonempty := by
        rw [← Finset.card_pos]
        have hsub : ({v₁, v₂} : Finset (Fin n)) ⊆ S := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩
          · rw [Finset.mem_singleton.mp hu']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair heq, hScard]
        omega
      obtain ⟨v₃, hv₃⟩ := hne3
      have hv₃_ge : w ≤ v₃.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv₃).1).2
      have hv₃_ne1 : v₃ ≠ v₁ := fun h => (Finset.mem_sdiff.mp hv₃).2 (by simp [h])
      have hv₃_ne2 : v₃ ≠ v₂ := fun h => (Finset.mem_sdiff.mp hv₃).2 (by simp [h])
      let σ : Perm (Fin n) := Equiv.swap v₁ v₃ * Equiv.swap v₁ v₂
      refine ⟨σ, ⟨Perm.mul_mem_alternatingGroup_of_isSwap
        ⟨v₁, v₃, hv₃_ne1.symm, rfl⟩ ⟨v₁, v₂, heq, rfl⟩,
        fun u => ?_⟩, ?_⟩
      · by_cases h1 : u = v₁
        · subst h1
          simp [σ, Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne (Ne.symm heq) hv₃_ne2.symm, not_lt.mpr hv₁, not_lt.mpr hv₂]
        · by_cases h2 : u = v₂
          · subst h2
            simp [σ, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left,
              not_lt.mpr hv₂, not_lt.mpr hv₃_ge]
          · by_cases h3 : u = v₃
            · subst h3
              simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hv₃_ne1 hv₃_ne2,
                Equiv.swap_apply_right, not_lt.mpr hv₃_ge, not_lt.mpr hv₁]
            · simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne h1 h3]
      · simp [σ, Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm heq) hv₃_ne2.symm]
    · -- Here `n - w = 2` (since `v₁ ≠ v₂ ≥ w`), so `w ≥ 2` (since `n ≥ 4`); use double swap.
      have hw_ge2 : 2 ≤ w := by omega
      let u₁ : Fin n := ⟨0, by omega⟩
      let u₂ : Fin n := ⟨1, by omega⟩
      have hu_ne : u₁ ≠ u₂ := by simp [u₁, u₂, Fin.ext_iff]
      have hv₁_ne_u₁ : v₁ ≠ u₁ := by simp [u₁, Fin.ext_iff]; omega
      have hv₁_ne_u₂ : v₁ ≠ u₂ := by simp [u₂, Fin.ext_iff]; omega
      have hv₂_ne_u₁ : v₂ ≠ u₁ := by simp [u₁, Fin.ext_iff]; omega
      have hv₂_ne_u₂ : v₂ ≠ u₂ := by simp [u₂, Fin.ext_iff]; omega
      let σ : Perm (Fin n) := Equiv.swap v₁ v₂ * Equiv.swap u₁ u₂
      refine ⟨σ, ⟨Perm.mul_mem_alternatingGroup_of_isSwap ⟨v₁, v₂, heq, rfl⟩ ⟨u₁, u₂, hu_ne, rfl⟩,
        fun u => ?_⟩, ?_⟩
      · by_cases h1 : u = u₁
        · subst h1
          have hlt1 : u₁.val < w := by simp [u₁]; omega
          have hlt2 : u₂.val < w := by simp [u₂]; omega
          simp [σ, Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hv₁_ne_u₂.symm hv₂_ne_u₂.symm, hlt1, hlt2]
        · by_cases h2 : u = u₂
          · subst h2
            have hlt1 : u₁.val < w := by simp [u₁]; omega
            have hlt2 : u₂.val < w := by simp [u₂]; omega
            simp [σ, Perm.mul_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hv₁_ne_u₁.symm hv₂_ne_u₁.symm, hlt1, hlt2]
          · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
            by_cases h3 : u = v₁
            · subst h3; simp [Equiv.swap_apply_left, not_lt.mpr hv₁, not_lt.mpr hv₂]
            · by_cases h4 : u = v₂
              · subst h4; simp [Equiv.swap_apply_right, not_lt.mpr hv₁, not_lt.mpr hv₂]
              · simp [Equiv.swap_apply_of_ne_of_ne h3 h4]
      · simp [σ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hv₁_ne_u₁ hv₁_ne_u₂,
          Equiv.swap_apply_left]

/-- **Erratum `[Pashkovich14-E6]` sharpness witness at `(n, w) = (3, 2)`:** `G_2 ≤ A_3` is trivial
and fails to act transitively on `{0, 1}`, confirming the `n ≥ 4` threshold for `Gw_trans_lt`. -/
theorem Gw_trans_fails_at_3_2 : ¬ ∃ π ∈ Gw 3 2, π 0 = 1 := by
  rintro ⟨π, ⟨hπA, hπ_pres⟩, h01⟩
  have hfix2 : π 2 = 2 := by
    have h2 : ¬ (π 2).val < 2 := by
      have := (hπ_pres 2).not; simpa using this
    omega
  have h10 : π 1 = 0 := by
    generalize hπ1 : π 1 = c
    fin_cases c
    · rfl
    · exact absurd (π.injective (h01.trans hπ1.symm)) (by decide)
    · exact absurd (π.injective (hπ1.trans hfix2.symm)) (by decide)
  have hswap : π = Equiv.swap (0 : Fin 3) 1 := by
    refine Equiv.ext fun i => ?_
    fin_cases i
    · simpa using h01
    · simpa using h10
    · change π 2 = (Equiv.swap (0 : Fin 3) 1) 2; rw [hfix2]; decide
  rw [Perm.mem_alternatingGroup, hswap, Perm.sign_swap (by decide)] at hπA
  exact absurd hπA (by decide)

/-- **Uniform fiber-count identity for `G_w` on `{v | v.val < w}`:** for every `t, u` with
`t.val < w` and `u.val < w`, `w * |{π ∈ G_w | π⁻¹ t = u}| = |G_w|`. -/
theorem Gw_fiber_card_lt {n w : ℕ} (hn : 4 ≤ n) (hwn : w < n)
    {t u : Fin n} (ht : t.val < w) (hu : u.val < w) :
    w * (Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = u).card = Fintype.card (Gw n w) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => v.val < w
  have hScard : S.card = w := card_filter_val_lt (by omega)
  have hfiber_eq : ∀ v ∈ S,
      (Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = v).card =
        (Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = u).card := by
    intro v hv
    obtain ⟨ρ, hρG, hρuv⟩ := Gw_trans_lt hn hwn (Finset.mem_filter.mp hv).2 hu
    let ρ' : Gw n w := ⟨ρ, hρG⟩
    refine Finset.card_bij (fun π _ => π * ρ'⁻¹) ?_ ?_ ?_
    · intro π hπ
      have hπeq : π.val⁻¹ t = v := (Finset.mem_filter.mp hπ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (π.val * ρ⁻¹)⁻¹ t = u
      rw [mul_inv_rev, inv_inv, Perm.mul_apply, hπeq, hρuv]
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro σ hσ
      have hσeq : σ.val⁻¹ t = u := (Finset.mem_filter.mp hσ).2
      refine ⟨σ * ρ', ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (σ.val * ρ)⁻¹ t = v
      rw [mul_inv_rev, Perm.mul_apply, hσeq, ← hρuv, perm_inv_apply]
  have hpart : Fintype.card (Gw n w) =
      ∑ v ∈ S, (Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = v).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext π
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff, S]
      refine ⟨π.val⁻¹ t, ?_, rfl⟩
      exact ((Gw n w).inv_mem π.prop).2 t |>.mp ht
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Finset.sum_congr rfl hfiber_eq, Finset.sum_const, smul_eq_mul, hScard]

/-- **Uniform fiber-count identity for `G_w` on `{v | w ≤ v.val}`:** for every `t, u` with
`w ≤ t.val` and `w ≤ u.val`, `(n - w) * |{π ∈ G_w | π⁻¹ t = u}| = |G_w|`. -/
theorem Gw_fiber_card_ge {n w : ℕ} (hn : 4 ≤ n) (hw1 : 1 ≤ w)
    {t u : Fin n} (ht : w ≤ t.val) (hu : w ≤ u.val) :
    (n - w) * (Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = u).card = Fintype.card (Gw n w) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => w ≤ v.val
  have hScard : S.card = n - w := by
    have hcompl : S = (Finset.univ.filter fun v : Fin n => v.val < w)ᶜ := by ext v; simp [S]
    rw [hcompl, Finset.card_compl, Fintype.card_fin, card_filter_val_lt (by omega)]
  have hfiber_eq : ∀ v ∈ S,
      (Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = v).card =
        (Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = u).card := by
    intro v hv
    obtain ⟨ρ, hρG, hρuv⟩ := Gw_trans_ge hn hw1 (Finset.mem_filter.mp hv).2 hu
    let ρ' : Gw n w := ⟨ρ, hρG⟩
    refine Finset.card_bij (fun π _ => π * ρ'⁻¹) ?_ ?_ ?_
    · intro π hπ
      have hπeq : π.val⁻¹ t = v := (Finset.mem_filter.mp hπ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (π.val * ρ⁻¹)⁻¹ t = u
      rw [mul_inv_rev, inv_inv, Perm.mul_apply, hπeq, hρuv]
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro σ hσ
      have hσeq : σ.val⁻¹ t = u := (Finset.mem_filter.mp hσ).2
      refine ⟨σ * ρ', ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (σ.val * ρ)⁻¹ t = v
      rw [mul_inv_rev, Perm.mul_apply, hσeq, ← hρuv, perm_inv_apply]
  have hpart : Fintype.card (Gw n w) =
      ∑ v ∈ S, (Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = v).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext π
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff, S]
      refine ⟨π.val⁻¹ t, ?_, rfl⟩
      have hpres := ((Gw n w).inv_mem π.prop).2 t
      exact not_lt.mp (fun hlt => not_lt.mpr ht (hpres.mpr hlt))
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Finset.sum_congr rfl hfiber_eq, Finset.sum_const, smul_eq_mul, hScard]

/-- **Unified 3-cycle `τ ∈ A_n` for `Theorem 7` (`w = 1` and `w ≥ 2`):** `τ ∈ A_n` satisfies
`τ⁻¹(S_w) = (S_w \ {w - 1}) ∪ {w}` (where `S_w = {v : Fin n | v.val < w}`), hence `τ ∉ G_w`. -/
theorem exists_tau_for_Gw {n w : ℕ} (hn : 4 ≤ n) (hw1 : 1 ≤ w) (hwn : w < n) :
    ∃ τ : Perm (Fin n),
      τ ∈ alternatingGroup (Fin n) ∧
      (∀ v : Fin n, (τ v).val < w ↔ (v.val < w - 1 ∨ v.val = w)) ∧
      τ ∉ Gw n w := by
  let uIn : Fin n := ⟨w - 1, by omega⟩
  let uOut : Fin n := ⟨w, hwn⟩
  have hInOut : uIn ≠ uOut := by simp [uIn, uOut, Fin.ext_iff]; omega
  by_cases hw_eq1 : w = 1
  · subst hw_eq1
    let uAux : Fin n := ⟨n - 1, by omega⟩
    have hAuxIn : uAux ≠ uIn := by simp [uAux, uIn, Fin.ext_iff]; omega
    have hAuxOut : uAux ≠ uOut := by simp [uAux, uOut, Fin.ext_iff]; omega
    -- `τ = swap uAux uIn * swap uAux uOut` sends `uOut ↦ uIn`, `uIn ↦ uAux`, `uAux ↦ uOut`.
    let τ : Perm (Fin n) := Equiv.swap uAux uIn * Equiv.swap uAux uOut
    have hτA : τ ∈ alternatingGroup (Fin n) :=
      Perm.mul_mem_alternatingGroup_of_isSwap ⟨uAux, uIn, hAuxIn, rfl⟩ ⟨uAux, uOut, hAuxOut, rfl⟩
    have hτ_iff : ∀ v : Fin n, (τ v).val < 1 ↔ (v.val < 0 ∨ v.val = 1) := by
      intro v
      by_cases h1 : v = uOut
      · subst h1
        have hval : τ uOut = uIn := by
          simp [τ, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
        rw [hval]; simp [uIn, uOut]
      · by_cases h2 : v = uIn
        · subst h2
          have hval : τ uIn = uAux := by
            simp [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hAuxIn.symm hInOut,
              Equiv.swap_apply_right]
          rw [hval]; simp [uIn, uAux]; omega
        · by_cases h3 : v = uAux
          · subst h3
            have hval : τ uAux = uOut := by
              simp [τ, Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hAuxOut.symm hInOut.symm]
            rw [hval]; simp [uOut, uAux]; omega
          · have hval : τ v = v := by
              simp [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h3 h1,
                Equiv.swap_apply_of_ne_of_ne h3 h2]
            rw [hval]
            have hv0 : v.val ≠ 0 := fun hc => h2 (Fin.ext hc)
            have hv1 : v.val ≠ 1 := fun hc => h1 (Fin.ext hc)
            omega
    refine ⟨τ, hτA, hτ_iff, fun hG => ?_⟩
    have h0 := (hG.2 uIn).mp (by simp [uIn])
    have h0' := (hτ_iff uIn).mp h0
    simp [uIn] at h0'
  · -- Case `w ≥ 2`: `uAux = 0 ∈ S_w \ {uIn}`, `τ = swap uAux uOut * swap uAux uIn`
    -- sends `uIn ↦ uOut`, `uOut ↦ uAux`, `uAux ↦ uIn`.
    have hw2 : 2 ≤ w := by omega
    let uAux : Fin n := ⟨0, by omega⟩
    have hAuxIn : uAux ≠ uIn := by simp [uAux, uIn, Fin.ext_iff]; omega
    have hAuxOut : uAux ≠ uOut := by simp [uAux, uOut, Fin.ext_iff]; omega
    let τ : Perm (Fin n) := Equiv.swap uAux uOut * Equiv.swap uAux uIn
    have hτA : τ ∈ alternatingGroup (Fin n) :=
      Perm.mul_mem_alternatingGroup_of_isSwap ⟨uAux, uOut, hAuxOut, rfl⟩ ⟨uAux, uIn, hAuxIn, rfl⟩
    have hτ_iff : ∀ v : Fin n, (τ v).val < w ↔ (v.val < w - 1 ∨ v.val = w) := by
      intro v
      by_cases h1 : v = uIn
      · subst h1
        have hval : τ uIn = uOut := by
          simp [τ, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
        rw [hval]; simp [uIn, uOut]; omega
      · by_cases h2 : v = uOut
        · subst h2
          have hval : τ uOut = uAux := by
            simp [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hAuxOut.symm hInOut.symm,
              Equiv.swap_apply_right]
          rw [hval]; simp [uOut, uAux]; omega
        · by_cases h3 : v = uAux
          · subst h3
            have hval : τ uAux = uIn := by
              simp [τ, Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hAuxIn.symm hInOut]
            rw [hval]; simp [uIn, uAux]; omega
          · have hval : τ v = v := by
              simp [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h3 h1,
                Equiv.swap_apply_of_ne_of_ne h3 h2]
            rw [hval]
            have hv1 : v.val ≠ w - 1 := fun hc => h1 (Fin.ext hc)
            have hv2 : v.val ≠ w := fun hc => h2 (Fin.ext hc)
            omega
    refine ⟨τ, hτA, hτ_iff, fun hG => ?_⟩
    have h0 := (hG.2 uIn).mp (by simp [uIn]; omega)
    have h0' := (hτ_iff uIn).mp h0
    simp [uIn] at h0'
    omega

/-- **`Theorem 7` (subspace-extension form, Pashkovich Section 4, p. 9–11):** For every `n ≥ 9`
and `2 * d < n * (n - 1)`, there exists NO `S_n`-coordinate-symmetric subspace extension of the
permutahedron `Π_n` in ambient dimension `d`. -/
theorem pashkovich_theorem7_subspace {n d : ℕ} (hn : 9 ≤ n) (hd : 2 * d < n * (n - 1)) :
    ¬ Nonempty (CoordSymSubspaceExtension (Perm (Fin n))
      (permutahedronVerts n) (permutahedron n) d) := by
  classical
  rintro ⟨E⟩
  have hXP : permutahedronVerts n ⊆ permutahedron n := subset_convexHull ℚ _
  obtain ⟨s⟩ := exists_coordSymSection (permutahedronVerts_inv (n := n)) hXP E
  obtain ⟨part⟩ := pashkovich_theorem5 (m := 0) hn hd (permutahedronVerts_inv (n := n)) s
  have hι : 2 * part.iota < n - 1 := part.two_mul_iota_lt hd
  -- Base vertex `x₁ = Λ(1)` and section values `f i v = s_{a_{i, v}}(Λ(1)) ≥ 0`.
  let x₁ : permutahedronVerts n := ⟨permVertex n 1, ⟨1, rfl⟩⟩
  let f : Fin part.iota → Fin n → ℚ := fun i v => s.toFun x₁ (part.a i v)
  have hf_nn : ∀ i v, 0 ≤ f i v := fun i v => (s.mem_Q x₁).2 (part.a i v)
  obtain ⟨w, hw1, hwn, hw_prop⟩ := pashkovich_lemma8 (by omega) hι f hf_nn
  obtain ⟨τ, hτA, hτ_iff, hτ_notG⟩ := exists_tau_for_Gw (by omega) hw1 hwn
  -- Explicit rational `ε ∈ (0, 1]` satisfying Eqs. (14) and (15).
  let Slo : Fin part.iota → ℚ := fun i =>
    ∑ v ∈ Finset.univ.filter (fun u : Fin n => u.val < w), f i v
  let Dlo : Fin part.iota → ℚ := fun i =>
    (∑ v ∈ Finset.univ.filter (fun u : Fin n => u.val < w - 1), f i v) + f i ⟨w, hwn⟩
  let Shi : Fin part.iota → ℚ := fun i =>
    ∑ v ∈ Finset.univ.filter (fun u : Fin n => w ≤ u.val), f i v
  let Dhi : Fin part.iota → ℚ := fun i =>
    (∑ v ∈ Finset.univ.filter (fun u : Fin n => w + 1 ≤ u.val), f i v) + f i ⟨w - 1, by omega⟩
  let candsLo : Finset ℚ :=
    (Finset.univ.filter fun i : Fin part.iota => 0 < f i ⟨w, hwn⟩).image fun i => Slo i / Dlo i
  let candsHi : Finset ℚ :=
    (Finset.univ.filter fun i : Fin part.iota => 0 < f i ⟨w - 1, by omega⟩).image
      fun i => Shi i / Dhi i
  let cands : Finset ℚ := insert 1 (candsLo ∪ candsHi)
  have hcands_ne : cands.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let eps : ℚ := cands.min' hcands_ne
  have heps_le1 : eps ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self 1 _)
  have heps_pos : 0 < eps := by
    rw [Finset.lt_min'_iff]
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · norm_num
    · rcases Finset.mem_union.mp hq' with hlo | hhi
      · rcases Finset.mem_image.mp hlo with ⟨i, hi, rfl⟩
        have hpos : 0 < f i ⟨w, hwn⟩ := (Finset.mem_filter.mp hi).2
        have hSpos : 0 < Slo i := (hw_prop i).2 hpos
        have hDpos : 0 < Dlo i := by
          dsimp only [Dlo]
          linarith [Finset.sum_nonneg (s := Finset.univ.filter fun u : Fin n => u.val < w - 1)
            (fun v _ => hf_nn i v)]
        exact div_pos hSpos hDpos
      · rcases Finset.mem_image.mp hhi with ⟨i, hi, rfl⟩
        have hpos : 0 < f i ⟨w - 1, by omega⟩ := (Finset.mem_filter.mp hi).2
        have hSpos : 0 < Shi i := (hw_prop i).1 hpos
        have hDpos : 0 < Dhi i := by
          dsimp only [Dhi]
          linarith [Finset.sum_nonneg (s := Finset.univ.filter fun u : Fin n => w + 1 ≤ u.val)
            (fun v _ => hf_nn i v)]
        exact div_pos hSpos hDpos
  -- Finite vertex set `X_fin` and weights `lam`.
  let X_fin : Finset (Fin n → ℚ) := Finset.univ.image (permVertex n)
  let GwSet : Finset (Perm (Fin n)) := Finset.univ.filter fun π => π ∈ Gw n w
  let GwTauSet : Finset (Perm (Fin n)) := GwSet.image (fun π => π * τ)
  have hdisj_cosets : Disjoint GwSet GwTauSet := by
    rw [Finset.disjoint_left]
    intro ζ h1 h2
    rcases Finset.mem_image.mp h2 with ⟨π, hπ, rfl⟩
    have hπG : π ∈ Gw n w := (Finset.mem_filter.mp hπ).2
    have hπτG : π * τ ∈ Gw n w := (Finset.mem_filter.mp h1).2
    have hτG : τ ∈ Gw n w := by
      have h := (Gw n w).mul_mem ((Gw n w).inv_mem hπG) hπτG
      simpa using h
    exact hτ_notG hτG
  let lamPerm : Perm (Fin n) → ℚ := fun ζ =>
    if ζ ∈ GwSet then 1 else if ζ ∈ GwTauSet then -eps else 0
  let sExt : (Fin n → ℚ) → Fin d → ℚ := fun x =>
    if h : x ∈ permutahedronVerts n then s.toFun ⟨x, h⟩ else 0
  let lam : (Fin n → ℚ) → ℚ := fun x =>
    if h : ∃ ζ : Perm (Fin n), permVertex n ζ = x then lamPerm (Classical.choose h) else 0
  have hlam_vert : ∀ ζ : Perm (Fin n), lam (permVertex n ζ) = lamPerm ζ := fun ζ => by
    have hex : ∃ η : Perm (Fin n), permVertex n η = permVertex n ζ := ⟨ζ, rfl⟩
    have hval : lam (permVertex n ζ) = lamPerm (Classical.choose hex) := by
      dsimp only [lam]; split_ifs; rfl
    rw [hval]
    exact congrArg lamPerm (permVertex_injective n (Classical.choose_spec hex))
  have hsExt_vert : ∀ ζ : Perm (Fin n), sExt (permVertex n ζ) = s.toFun ⟨permVertex n ζ, ⟨ζ, rfl⟩⟩ :=
    fun ζ => by
      have hm : permVertex n ζ ∈ permutahedronVerts n := ⟨ζ, rfl⟩
      dsimp only [sExt]; split_ifs; rfl
  have hsum_split : ∀ g : (Fin n → ℚ) → ℚ,
      ∑ x ∈ X_fin, g x * lam x =
        (∑ π : Gw n w, g (permVertex n π.val)) -
        eps * (∑ π : Gw n w, g (permVertex n (π.val * τ))) := by
    intro g
    rw [Finset.sum_image (fun _ _ _ _ h => permVertex_injective n h)]
    have h2 : ∑ ζ ∈ GwSet, g (permVertex n ζ) * lam (permVertex n ζ) =
        ∑ ζ ∈ GwSet, g (permVertex n ζ) :=
      Finset.sum_congr rfl fun ζ hζ => by rw [hlam_vert]; simp [lamPerm, hζ]
    have h3 : ∑ ζ ∈ GwTauSet, g (permVertex n ζ) * lam (permVertex n ζ) =
        ∑ ζ ∈ GwTauSet, g (permVertex n ζ) * (-eps) :=
      Finset.sum_congr rfl fun ζ hζ => by
        rw [hlam_vert]
        have hnot1 : ζ ∉ GwSet := Finset.disjoint_right.mp hdisj_cosets hζ
        simp [lamPerm, hnot1, hζ]
    have hsum_all : ∑ ζ : Perm (Fin n), g (permVertex n ζ) * lam (permVertex n ζ) =
        (∑ ζ ∈ GwSet, g (permVertex n ζ)) + ∑ ζ ∈ GwTauSet, g (permVertex n ζ) * (-eps) := by
      rw [← h2, ← h3, ← Finset.sum_union hdisj_cosets]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ζ _ hnot => ?_
      rw [hlam_vert]
      have h1' : ζ ∉ GwSet := fun h => hnot (Finset.mem_union_left _ h)
      have h2' : ζ ∉ GwTauSet := fun h => hnot (Finset.mem_union_right _ h)
      simp [lamPerm, h1', h2']
    rw [hsum_all]
    have hGw_eq : ∀ h : Perm (Fin n) → ℚ, ∑ ζ ∈ GwSet, h ζ = ∑ π : Gw n w, h π.val := fun h => by
      refine Finset.sum_bij (fun ζ hζ => (⟨ζ, (Finset.mem_filter.mp hζ).2⟩ : Gw n w))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ he => congrArg Subtype.val he)
        (fun π _ => ⟨π.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.prop⟩, rfl⟩)
        (fun _ _ => rfl)
    have hTau_eq : ∑ ζ ∈ GwTauSet, g (permVertex n ζ) * (-eps) =
        -eps * ∑ π : Gw n w, g (permVertex n (π.val * τ)) := by
      rw [Finset.sum_image (fun _ _ _ _ h => mul_right_cancel h), hGw_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun π _ => by ring
    rw [hGw_eq (fun ζ => g (permVertex n ζ)), hTau_eq]
    ring
  -- Check `∑ x ∈ X_fin, lam x = |G_w| * (1 - eps) ≥ 0`.
  have hsum_lam_nn : 0 ≤ ∑ x ∈ X_fin, lam x := by
    have h := hsum_split (fun _ => 1)
    simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    rw [h]
    have hpos : (0 : ℚ) ≤ (Fintype.card (Gw n w) : ℚ) := Nat.cast_nonneg _
    nlinarith
  -- Helper: evaluate `sExt (permVertex n ζ) j` via `part.eq9_a` and `part.eq9_b` for `ζ ∈ A_n`.
  have hvert_action : ∀ ζ : Perm (Fin n),
      (⟨permVertex n ζ, ⟨ζ, rfl⟩⟩ : permutahedronVerts n) =
        ⟨permFirstN (m := 0) ζ x₁.val, permutahedronVerts_inv ζ x₁.prop⟩ := fun ζ => by
    apply Subtype.ext
    dsimp only [x₁]
    rw [permFirstN_permVertex, mul_one]
  -- Verify Eq. (5) for every `j : Fin d` (both `j ∈ B` and `j = part.a i t`).
  have heq5 : ∀ j : Fin d, 0 ≤ ∑ x ∈ X_fin, sExt x j * lam x := by
    intro j
    rw [hsum_split (fun x => sExt x j)]
    rcases part.cover j with hjB | ⟨i, t, rfl⟩
    · -- Eq. (14): `j ∈ B`.
      have h1 : ∀ π : Gw n w, sExt (permVertex n π.val) j = s.toFun x₁ j := fun π => by
        rw [hsExt_vert, hvert_action]
        exact part.eq9_b j hjB x₁ ⟨π.val, π.prop.1⟩
      have h2 : ∀ π : Gw n w, sExt (permVertex n (π.val * τ)) j = s.toFun x₁ j := fun π => by
        rw [hsExt_vert, hvert_action]
        exact part.eq9_b j hjB x₁ ⟨π.val * τ, (alternatingGroup (Fin n)).mul_mem π.prop.1 hτA⟩
      simp only [h1, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hsj_nn : 0 ≤ s.toFun x₁ j := (s.mem_Q x₁).2 j
      have hGw_nn : (0 : ℚ) ≤ (Fintype.card (Gw n w) : ℚ) := Nat.cast_nonneg _
      have hprod_nn : 0 ≤ (Fintype.card (Gw n w) : ℚ) * s.toFun x₁ j := mul_nonneg hGw_nn hsj_nn
      nlinarith
    · -- Eq. (15): `j = part.a i t`.
      have h1 : ∀ π : Gw n w, sExt (permVertex n π.val) (part.a i t) = f i (π.val⁻¹ t) :=
        fun π => by
          rw [hsExt_vert, hvert_action]
          exact part.eq9_a i t x₁ ⟨π.val, π.prop.1⟩
      have h2 : ∀ π : Gw n w,
          sExt (permVertex n (π.val * τ)) (part.a i t) = f i ((π.val * τ)⁻¹ t) := fun π => by
        rw [hsExt_vert, hvert_action]
        exact part.eq9_a i t x₁ ⟨π.val * τ, (alternatingGroup (Fin n)).mul_mem π.prop.1 hτA⟩
      simp_rw [h1, h2]
      by_cases ht : t.val < w
      · -- Case `t.val < w` (1-based `t ≤ w`):
        let SloSet : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u.val < w
        let TloTau : Finset (Fin n) :=
          insert ⟨w, hwn⟩ (Finset.univ.filter fun u : Fin n => u.val < w - 1)
        have hsum1 : (w : ℚ) * ∑ π : Gw n w, f i (π.val⁻¹ t) =
            (Fintype.card (Gw n w) : ℚ) * Slo i := by
          have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := SloSet)
            (g := fun π : Gw n w => π.val⁻¹ t)
            (fun π _ => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ((Gw n w).inv_mem π.prop).2 t |>.mp ht⟩)
            (fun π => f i (π.val⁻¹ t))).symm
          rw [hfib, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hinner : ∑ π ∈ Finset.univ.filter (fun π : Gw n w => π.val⁻¹ t = v),
              f i (π.val⁻¹ t) =
              ((Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = v).card : ℚ) * f i v := by
            rw [Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2],
              Finset.sum_const, nsmul_eq_mul]
          rw [hinner, ← mul_assoc]
          have hcard : (w : ℚ) * ((Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = v).card : ℚ) =
              (Fintype.card (Gw n w) : ℚ) := by
            exact_mod_cast Gw_fiber_card_lt (by omega) hwn ht (Finset.mem_filter.mp hv).2
          rw [hcard]
        have hsum2 : (w : ℚ) * ∑ π : Gw n w, f i ((π.val * τ)⁻¹ t) =
            (Fintype.card (Gw n w) : ℚ) * Dlo i := by
          have hmaps : ∀ π : Gw n w, (π.val * τ)⁻¹ t ∈ TloTau := fun π => by
            have hlt : (τ ((π.val * τ)⁻¹ t)).val < w := by
              rw [mul_inv_rev, Perm.mul_apply, perm_apply_inv]
              exact ((Gw n w).inv_mem π.prop).2 t |>.mp ht
            rcases (hτ_iff _).mp hlt with hlt1 | heq
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1⟩)
            · exact Finset.mem_insert.mpr (Or.inl (Fin.ext heq))
          have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := TloTau)
            (g := fun π : Gw n w => (π.val * τ)⁻¹ t)
            (fun π _ => hmaps π)
            (fun π => f i ((π.val * τ)⁻¹ t))).symm
          have hDlo_eq : Dlo i = ∑ v ∈ TloTau, f i v := by
            have hnot : (⟨w, hwn⟩ : Fin n) ∉
                Finset.univ.filter (fun u : Fin n => u.val < w - 1) := by simp
            rw [Finset.sum_insert hnot]; dsimp only [Dlo]; ring
          rw [hfib, hDlo_eq, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hinner : ∑ π ∈ Finset.univ.filter (fun π : Gw n w => (π.val * τ)⁻¹ t = v),
              f i ((π.val * τ)⁻¹ t) =
              ((Finset.univ.filter fun π : Gw n w => (π.val * τ)⁻¹ t = v).card : ℚ) * f i v := by
            rw [Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2],
              Finset.sum_const, nsmul_eq_mul]
          rw [hinner, ← mul_assoc]
          have hfilt_eq : (Finset.univ.filter fun π : Gw n w => (π.val * τ)⁻¹ t = v) =
              (Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = τ v) := by
            ext π
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_inv_rev, Perm.mul_apply]
            constructor
            · intro h; rw [← h, perm_apply_inv]
            · intro h; rw [h, perm_inv_apply]
          have hτv_lt : (τ v).val < w := by
            rw [hτ_iff]
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact Or.inr rfl
            · exact Or.inl (Finset.mem_filter.mp hv').2
          have hcard : (w : ℚ) *
              ((Finset.univ.filter fun π : Gw n w => (π.val * τ)⁻¹ t = v).card : ℚ) =
              (Fintype.card (Gw n w) : ℚ) := by
            rw [hfilt_eq]
            exact_mod_cast Gw_fiber_card_lt (by omega) hwn ht hτv_lt
          rw [hcard]
        have hw_pos : (0 : ℚ) < (w : ℚ) := Nat.cast_pos.mpr (by omega)
        have hbracket : 0 ≤ Slo i - eps * Dlo i := by
          by_cases hfpos : 0 < f i ⟨w, hwn⟩
          · have heps_le : eps ≤ Slo i / Dlo i :=
              Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfpos⟩, rfl⟩)))
            have hDpos : 0 < Dlo i := by
              dsimp only [Dlo]
              linarith [Finset.sum_nonneg (s := Finset.univ.filter fun u : Fin n => u.val < w - 1)
                (fun v _ => hf_nn i v)]
            have hmul := (le_div_iff₀ hDpos).mp heps_le
            linarith
          · have hf0 : f i ⟨w, hwn⟩ = 0 := le_antisymm (not_lt.mp hfpos) (hf_nn i _)
            have hSlo_ge : Dlo i ≤ Slo i := by
              dsimp only [Dlo, Slo]
              rw [hf0, add_zero]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => hf_nn i u)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by have := (Finset.mem_filter.mp hu).2; omega⟩
            have hDnn : 0 ≤ Dlo i := by
              dsimp only [Dlo]
              linarith [hf_nn i ⟨w, hwn⟩,
                Finset.sum_nonneg (s := Finset.univ.filter fun u : Fin n => u.val < w - 1)
                  (fun v _ => hf_nn i v)]
            nlinarith
        have hscaled : 0 ≤ (w : ℚ) * ((∑ π : Gw n w, f i (π.val⁻¹ t)) -
            eps * ∑ π : Gw n w, f i ((π.val * τ)⁻¹ t)) := by
          rw [mul_sub, hsum1, ← mul_assoc, mul_comm (w : ℚ) eps, mul_assoc, hsum2]
          have hrew : (Fintype.card (Gw n w) : ℚ) * Slo i -
              eps * ((Fintype.card (Gw n w) : ℚ) * Dlo i) =
              (Fintype.card (Gw n w) : ℚ) * (Slo i - eps * Dlo i) := by ring
          rw [hrew]
          exact mul_nonneg (Nat.cast_nonneg _) hbracket
        exact nonneg_of_mul_nonneg_right hscaled hw_pos
      · -- Case `w ≤ t.val` (1-based `t > w`):
        have ht_ge : w ≤ t.val := not_lt.mp ht
        let ShiSet : Finset (Fin n) := Finset.univ.filter fun u : Fin n => w ≤ u.val
        let ThiTau : Finset (Fin n) :=
          insert ⟨w - 1, by omega⟩ (Finset.univ.filter fun u : Fin n => w + 1 ≤ u.val)
        have hsum1 : ((n - w : ℕ) : ℚ) * ∑ π : Gw n w, f i (π.val⁻¹ t) =
            (Fintype.card (Gw n w) : ℚ) * Shi i := by
          have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := ShiSet)
            (g := fun π : Gw n w => π.val⁻¹ t)
            (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              not_lt.mp fun hlt => not_lt.mpr ht_ge (((Gw n w).inv_mem π.prop).2 t |>.mpr hlt)⟩)
            (fun π => f i (π.val⁻¹ t))).symm
          rw [hfib, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hinner : ∑ π ∈ Finset.univ.filter (fun π : Gw n w => π.val⁻¹ t = v),
              f i (π.val⁻¹ t) =
              ((Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = v).card : ℚ) * f i v := by
            rw [Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2],
              Finset.sum_const, nsmul_eq_mul]
          rw [hinner, ← mul_assoc]
          have hcard : ((n - w : ℕ) : ℚ) *
              ((Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = v).card : ℚ) =
              (Fintype.card (Gw n w) : ℚ) := by
            exact_mod_cast Gw_fiber_card_ge (by omega) hw1 ht_ge (Finset.mem_filter.mp hv).2
          rw [hcard]
        have hsum2 : ((n - w : ℕ) : ℚ) * ∑ π : Gw n w, f i ((π.val * τ)⁻¹ t) =
            (Fintype.card (Gw n w) : ℚ) * Dhi i := by
          have hmaps : ∀ π : Gw n w, (π.val * τ)⁻¹ t ∈ ThiTau := fun π => by
            have hge : w ≤ (τ ((π.val * τ)⁻¹ t)).val := by
              rw [mul_inv_rev, Perm.mul_apply, perm_apply_inv]
              exact not_lt.mp fun hlt => not_lt.mpr ht_ge (((Gw n w).inv_mem π.prop).2 t |>.mpr hlt)
            have hnot_lt : ¬ (((π.val * τ)⁻¹ t).val < w - 1 ∨ ((π.val * τ)⁻¹ t).val = w) :=
              fun h => not_lt.mpr hge ((hτ_iff _).mpr h)
            push Not at hnot_lt
            by_cases heq : ((π.val * τ)⁻¹ t).val = w - 1
            · exact Finset.mem_insert.mpr (Or.inl (Fin.ext heq))
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by omega⟩)
          have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := ThiTau)
            (g := fun π : Gw n w => (π.val * τ)⁻¹ t)
            (fun π _ => hmaps π)
            (fun π => f i ((π.val * τ)⁻¹ t))).symm
          have hDhi_eq : Dhi i = ∑ v ∈ ThiTau, f i v := by
            have hnot : (⟨w - 1, by omega⟩ : Fin n) ∉
                Finset.univ.filter (fun u : Fin n => w + 1 ≤ u.val) := by simp
            rw [Finset.sum_insert hnot]; dsimp only [Dhi]; ring
          rw [hfib, hDhi_eq, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hinner : ∑ π ∈ Finset.univ.filter (fun π : Gw n w => (π.val * τ)⁻¹ t = v),
              f i ((π.val * τ)⁻¹ t) =
              ((Finset.univ.filter fun π : Gw n w => (π.val * τ)⁻¹ t = v).card : ℚ) * f i v := by
            rw [Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2],
              Finset.sum_const, nsmul_eq_mul]
          rw [hinner, ← mul_assoc]
          have hfilt_eq : (Finset.univ.filter fun π : Gw n w => (π.val * τ)⁻¹ t = v) =
              (Finset.univ.filter fun π : Gw n w => π.val⁻¹ t = τ v) := by
            ext π
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_inv_rev, Perm.mul_apply]
            constructor
            · intro h; rw [← h, perm_apply_inv]
            · intro h; rw [h, perm_inv_apply]
          have hτv_ge : w ≤ (τ v).val := by
            by_contra hlt
            have hcases := (hτ_iff v).mp (not_le.mp hlt)
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · simp at hcases; omega
            · have := (Finset.mem_filter.mp hv').2; omega
          have hcard : ((n - w : ℕ) : ℚ) *
              ((Finset.univ.filter fun π : Gw n w => (π.val * τ)⁻¹ t = v).card : ℚ) =
              (Fintype.card (Gw n w) : ℚ) := by
            rw [hfilt_eq]
            exact_mod_cast Gw_fiber_card_ge (by omega) hw1 ht_ge hτv_ge
          rw [hcard]
        have hrem_pos : (0 : ℚ) < ((n - w : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have hbracket : 0 ≤ Shi i - eps * Dhi i := by
          by_cases hfpos : 0 < f i ⟨w - 1, by omega⟩
          · have heps_le : eps ≤ Shi i / Dhi i :=
              Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfpos⟩, rfl⟩)))
            have hDpos : 0 < Dhi i := by
              dsimp only [Dhi]
              linarith [Finset.sum_nonneg (s := Finset.univ.filter fun u : Fin n => w + 1 ≤ u.val)
                (fun v _ => hf_nn i v)]
            have hmul := (le_div_iff₀ hDpos).mp heps_le
            linarith
          · have hf0 : f i ⟨w - 1, by omega⟩ = 0 := le_antisymm (not_lt.mp hfpos) (hf_nn i _)
            have hShi_ge : Dhi i ≤ Shi i := by
              dsimp only [Dhi, Shi]
              rw [hf0, add_zero]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => hf_nn i u)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by have := (Finset.mem_filter.mp hu).2; omega⟩
            have hDnn : 0 ≤ Dhi i := by
              dsimp only [Dhi]
              linarith [hf_nn i ⟨w - 1, by omega⟩,
                Finset.sum_nonneg (s := Finset.univ.filter fun u : Fin n => w + 1 ≤ u.val)
                  (fun v _ => hf_nn i v)]
            nlinarith
        have hscaled : 0 ≤ ((n - w : ℕ) : ℚ) * ((∑ π : Gw n w, f i (π.val⁻¹ t)) -
            eps * ∑ π : Gw n w, f i ((π.val * τ)⁻¹ t)) := by
          rw [mul_sub, hsum1, ← mul_assoc, mul_comm ((n - w : ℕ) : ℚ) eps, mul_assoc, hsum2]
          have hrew : (Fintype.card (Gw n w) : ℚ) * Shi i -
              eps * ((Fintype.card (Gw n w) : ℚ) * Dhi i) =
              (Fintype.card (Gw n w) : ℚ) * (Shi i - eps * Dhi i) := by ring
          rw [hrew]
          exact mul_nonneg (Nat.cast_nonneg _) hbracket
        exact nonneg_of_mul_nonneg_right hscaled hrem_pos
  -- Valid inequality `a_w ⬝ᵥ x ≤ b_w` representing `∑_{v < w} x_v ≥ w(w + 1)/2`.
  let Sw : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u.val < w
  have hSw_card : Sw.card = w := card_filter_val_lt (by omega)
  let a_w : Fin n → ℚ := fun v => if v.val < w then -1 else 0
  let b_w : ℚ := -(((w * (w + 1) : ℕ) : ℚ) / 2)
  have hslack_eq : ∀ x : Fin n → ℚ, b_w - a_w ⬝ᵥ x =
      (∑ v ∈ Sw, x v) - ((w * (w + 1) : ℕ) : ℚ) / 2 := by
    intro x
    have hdot : a_w ⬝ᵥ x = -(∑ v ∈ Sw, x v) := by
      simp only [dotProduct, a_w, Sw, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib]
    rw [hdot]; dsimp only [b_w]; ring
  have hvalid : ∀ x ∈ permutahedron n, a_w ⬝ᵥ x ≤ b_w := fun x hx => by
    have hge := permutahedron_valid_subset_ineq Sw hx
    rw [hSw_card] at hge
    have hs := hslack_eq x
    linarith
  -- Apply Farkas Eq. (5)–(6) non-feasibility.
  have hnonneg : 0 ≤ ∑ x ∈ X_fin, (b_w - a_w ⬝ᵥ x) * lam x := by
    refine farkas_eq5_eq6_unsat_of_sum_nonneg E.toSubspaceExtension X_fin sExt ?_ ?_ a_w b_w
      hvalid lam hsum_lam_nn heq5
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨ζ, _, rfl⟩
      rw [hsExt_vert]; exact s.mem_Q ⟨permVertex n ζ, ⟨ζ, rfl⟩⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨ζ, _, rfl⟩
      rw [hsExt_vert]; exact s.proj_eq ⟨permVertex n ζ, ⟨ζ, rfl⟩⟩
  -- Evaluate Eq. (6) explicitly: `0 - eps * |G_w| < 0`!
  have hpref_sum : ∑ u ∈ Sw, ((u.val : ℚ) + 1) = ((w * (w + 1) : ℕ) : ℚ) / 2 := by
    have hnat := sum_prefix_val_add_one (n := n) (w := w) (by omega)
    have hq : (2 : ℚ) * ∑ u ∈ Sw, (((u.val + 1 : ℕ) : ℚ)) = ((w * (w + 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hcast : ∀ u : Fin n, ((u.val : ℚ) + 1) = (((u.val + 1 : ℕ) : ℚ)) := fun u => by
      push_cast; rfl
    simp_rw [hcast]
    linarith
  have hslack_G : ∀ π : Gw n w, b_w - a_w ⬝ᵥ permVertex n π.val = 0 := fun π => by
    rw [hslack_eq]
    have himg : Sw.image (π.val⁻¹ : Perm (Fin n)) = Sw := by
      ext u
      simp only [Finset.mem_image, Sw, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ((Gw n w).inv_mem π.prop).2 v |>.mp hv
      · intro hu; exact ⟨π.val u, (π.prop.2 u).mp hu, perm_inv_apply _ _⟩
    have hsum : ∑ v ∈ Sw, permVertex n π.val v = ∑ u ∈ Sw, ((u.val : ℚ) + 1) := by
      dsimp only [permVertex]
      calc ∑ v ∈ Sw, (((π.val⁻¹ v).val : ℚ) + 1)
          = ∑ u ∈ Sw.image (π.val⁻¹ : Perm (Fin n)), ((u.val : ℚ) + 1) :=
            (Finset.sum_image (f := fun u : Fin n => ((u.val : ℚ) + 1))
              (g := (π.val⁻¹ : Perm (Fin n))) (fun _ _ _ _ h => π.val⁻¹.injective h)).symm
        _ = ∑ u ∈ Sw, ((u.val : ℚ) + 1) := by rw [himg]
    rw [hsum, hpref_sum, sub_self]
  have hslack_Tau : ∀ π : Gw n w, b_w - a_w ⬝ᵥ permVertex n (π.val * τ) = 1 := fun π => by
    rw [hslack_eq]
    let TloTau : Finset (Fin n) :=
      insert ⟨w, hwn⟩ (Sw.erase ⟨w - 1, by omega⟩)
    have himg : Sw.image ((π.val * τ)⁻¹ : Perm (Fin n)) = TloTau := by
      ext u
      simp only [Finset.mem_image, TloTau, Finset.mem_insert, Finset.mem_erase, Sw,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hlt : (τ ((π.val * τ)⁻¹ v)).val < w := by
          rw [mul_inv_rev, Perm.mul_apply, perm_apply_inv]
          exact ((Gw n w).inv_mem π.prop).2 v |>.mp hv
        rcases (hτ_iff _).mp hlt with h1 | h2
        · right; exact ⟨fun hc => by have := congrArg Fin.val hc; dsimp only at this; omega, by omega⟩
        · left; exact Fin.ext h2
      · intro hu
        have hτu_lt : (τ u).val < w := by
          rw [hτ_iff]
          rcases hu with rfl | ⟨hne, hlt⟩
          · exact Or.inr rfl
          · have hne' : u.val ≠ w - 1 := fun hc => hne (Fin.ext hc)
            exact Or.inl (by omega)
        refine ⟨π.val (τ u), (π.prop.2 (τ u)).mp hτu_lt, ?_⟩
        rw [mul_inv_rev, Perm.mul_apply, perm_inv_apply, perm_inv_apply]
    have hsum : ∑ v ∈ Sw, permVertex n (π.val * τ) v = ((w * (w + 1) : ℕ) : ℚ) / 2 + 1 := by
      dsimp only [permVertex]
      calc ∑ v ∈ Sw, ((((π.val * τ)⁻¹ v).val : ℚ) + 1)
          = ∑ u ∈ Sw.image ((π.val * τ)⁻¹ : Perm (Fin n)), ((u.val : ℚ) + 1) :=
            (Finset.sum_image (f := fun u : Fin n => ((u.val : ℚ) + 1))
              (g := ((π.val * τ)⁻¹ : Perm (Fin n)))
              (fun _ _ _ _ h => (π.val * τ)⁻¹.injective h)).symm
        _ = ∑ u ∈ TloTau, ((u.val : ℚ) + 1) := by rw [himg]
        _ = ((w : ℚ) + 1) + ∑ u ∈ Sw.erase ⟨w - 1, by omega⟩, ((u.val : ℚ) + 1) := by
            have hnot : (⟨w, hwn⟩ : Fin n) ∉ Sw.erase ⟨w - 1, by omega⟩ := by
              simp [Sw]
            rw [Finset.sum_insert hnot]
        _ = ((w * (w + 1) : ℕ) : ℚ) / 2 + 1 := by
            have hmem : (⟨w - 1, by omega⟩ : Fin n) ∈ Sw :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
            have her := Finset.add_sum_erase Sw (fun u : Fin n => ((u.val : ℚ) + 1)) hmem
            rw [hpref_sum] at her
            have hcast : ((w - 1 : ℕ) : ℚ) + 1 = (w : ℚ) := by
              have : (w - 1) + 1 = w := by omega
              exact_mod_cast this
            dsimp only at her
            linarith
    rw [hsum]; ring
  rw [hsum_split (fun x => b_w - a_w ⬝ᵥ x)] at hnonneg
  simp only [hslack_G, hslack_Tau, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, zero_sub] at hnonneg
  have hGw_pos : (0 : ℚ) < (Fintype.card (Gw n w) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

/-- **`Theorem 7` (full symmetric-extension form, Pashkovich Section 4, p. 9):** For every
`n ≥ 9` and `2 * f < n * (n - 1)`, there exists NO `S_n`-symmetric extension of the permutahedron
`Π_n` with `f` facets. Derived cleanly from `lemma2_symExtension_to_coordSymSubspace` and
`pashkovich_theorem7_subspace`. -/
theorem pashkovich_theorem7_symExtension {n d f : ℕ} (hn : 9 ≤ n) (hf : 2 * f < n * (n - 1)) :
    ¬ Nonempty (SymExtension (Perm (Fin n)) (permutahedronVerts n) (permutahedron n) d f) := by
  rintro ⟨E⟩
  have hP_nontriv : ∃ x₁ ∈ permutahedron n, ∃ x₂ ∈ permutahedron n, x₁ ≠ x₂ := by
    let s01 : Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    refine ⟨permVertex n 1, subset_convexHull ℚ _ ⟨1, rfl⟩,
      permVertex n s01, subset_convexHull ℚ _ ⟨s01, rfl⟩, ?_⟩
    intro heq
    have h1 : (1 : Perm (Fin n)) = s01 := permVertex_injective n heq
    have h0 := congrArg (fun p : Perm (Fin n) => p ⟨0, by omega⟩) h1
    simp [s01, Fin.ext_iff] at h0
  exact pashkovich_theorem7_subspace hn hf (lemma2_symExtension_to_coordSymSubspace E hP_nontriv)

end PermutahedronSymLB

/-! ## Section 4: Cardinality Indicating Polytope `P_card(n)`, Balas UB, and `n!`-Face LB -/

section CardPolytopeDefAndUB

/-- **Vertex `Λ(W) = (χ_W, e_{|W|}) ∈ ℚ^(n + (n + 1))` of the cardinality indicating polytope
`P_card(n)` (Pashkovich Section 1 p. 2, Section 5 p. 11).** -/
def cardVertex (n : ℕ) (W : Finset (Fin n)) : Fin (n + (n + 1)) → ℚ :=
  Fin.addCases (fun v => if v ∈ W then 1 else 0) (fun k => if W.card = k.val then 1 else 0)

/-- **Set of all `2^n` vertices `X_card(n) = {Λ(W) | W ⊆ [n]}` of `P_card(n)`.** -/
def cardPolytopeVerts (n : ℕ) : Set (Fin (n + (n + 1)) → ℚ) :=
  Set.range (cardVertex n)

/-- **Cardinality indicating polytope `P_card(n) = conv {Λ(W) | W ⊆ [n]} ⊆ ℚ^(2n + 1)`.** -/
def cardPolytope (n : ℕ) : Set (Fin (n + (n + 1)) → ℚ) :=
  convexHull ℚ (cardPolytopeVerts n)

/-- **`cardVertex n` on the first `n` coordinates (`x_v = χ_W(v)`).** -/
@[simp]
theorem cardVertex_castAdd {n : ℕ} (W : Finset (Fin n)) (v : Fin n) :
    cardVertex n W (Fin.castAdd (n + 1) v) = if v ∈ W then 1 else 0 := by
  simp [cardVertex]

/-- **`cardVertex n` on the last `n + 1` coordinates (`z_k = δ_{|W|, k}`).** -/
@[simp]
theorem cardVertex_natAdd {n : ℕ} (W : Finset (Fin n)) (k : Fin (n + 1)) :
    cardVertex n W (Fin.natAdd n k) = if W.card = k.val then 1 else 0 := by
  simp [cardVertex]

/-- **`cardVertex n` is injective on `Finset (Fin n)`.** -/
theorem cardVertex_injective (n : ℕ) : Function.Injective (cardVertex n) := by
  intro W₁ W₂ h
  ext v
  have hv := congrFun h (Fin.castAdd (n + 1) v)
  simp only [cardVertex_castAdd] at hv
  by_cases h1 : v ∈ W₁ <;> by_cases h2 : v ∈ W₂ <;> simp_all

/-- **`S_n`-equivariance of `cardVertex`: `permFirstN π (Λ(W)) = Λ(W.image π)`.** -/
theorem permFirstN_cardVertex {n : ℕ} (π : Perm (Fin n)) (W : Finset (Fin n)) :
    permFirstN (m := n + 1) π (cardVertex n W) = cardVertex n (W.image π) := by
  ext r
  refine Fin.addCases (fun v => ?_) (fun k => ?_) r
  · simp only [permFirstN_castAdd, cardVertex_castAdd]
    have hiff : π⁻¹ v ∈ W ↔ v ∈ W.image π := by
      simp only [Finset.mem_image]
      constructor
      · intro h; exact ⟨π⁻¹ v, h, perm_apply_inv π v⟩
      · rintro ⟨u, hu, rfl⟩; rwa [perm_inv_apply]
    exact if_congr hiff rfl rfl
  · simp only [permFirstN_natAdd, cardVertex_natAdd, Finset.card_image_of_injective W π.injective]

/-- **`cardPolytopeVerts n` is invariant under `permFirstN (m := n + 1)`.** -/
theorem cardPolytopeVerts_inv {n : ℕ} (π : Perm (Fin n)) {x : Fin (n + (n + 1)) → ℚ}
    (hx : x ∈ cardPolytopeVerts n) :
    permFirstN (m := n + 1) π x ∈ cardPolytopeVerts n := by
  rcases hx with ⟨W, rfl⟩
  exact ⟨W.image π, (permFirstN_cardVertex π W).symm⟩

/-- **First `n` coordinates of every vertex in `cardPolytopeVerts n` are `{0, 1}`-valued.** -/
theorem cardPolytopeVerts_binary {n : ℕ} {x : Fin (n + (n + 1)) → ℚ}
    (hx : x ∈ cardPolytopeVerts n) (v : Fin n) :
    x (Fin.castAdd (n + 1) v) = 0 ∨ x (Fin.castAdd (n + 1) v) = 1 := by
  rcases hx with ⟨W, rfl⟩
  simp only [cardVertex_castAdd]
  split_ifs <;> simp

/-- **Coefficient vector `a_S ∈ ℚ^(n + (n + 1))` for Pashkovich's Eq. (2) valid inequality
`∑_{v ∈ S} x_v - ∑_{0 ≤ k ≤ |S|} k z_{k+1} - |S| ∑_{|S| < k ≤ n} z_{k+1} ≤ 0`.** -/
def cardEq2Coeffs (n : ℕ) (S : Finset (Fin n)) : Fin (n + (n + 1)) → ℚ :=
  Fin.addCases (fun v => if v ∈ S then 1 else 0) (fun k => -((min k.val S.card : ℕ) : ℚ))

/-- **Exact evaluation of Eq. (2) on a vertex `cardVertex n W`:
`cardEq2Coeffs n S ⬝ᵥ cardVertex n W = |W ∩ S| - min(|W|, |S|)`.** -/
theorem cardEq2Coeffs_dot_vertex {n : ℕ} (S W : Finset (Fin n)) :
    cardEq2Coeffs n S ⬝ᵥ cardVertex n W =
      ((W ∩ S).card : ℚ) - ((min W.card S.card : ℕ) : ℚ) := by
  classical
  rw [dotProduct, Fin.sum_univ_add]
  have h1 : ∑ v : Fin n, cardEq2Coeffs n S (Fin.castAdd (n + 1) v) *
      cardVertex n W (Fin.castAdd (n + 1) v) = ((W ∩ S).card : ℚ) := by
    have hterm : ∀ v : Fin n, cardEq2Coeffs n S (Fin.castAdd (n + 1) v) *
        cardVertex n W (Fin.castAdd (n + 1) v) = if v ∈ W ∩ S then (1 : ℚ) else 0 := fun v => by
      simp only [cardEq2Coeffs, Fin.addCases_left, cardVertex_castAdd, Finset.mem_inter]
      by_cases hW : v ∈ W <;> by_cases hS : v ∈ S <;> simp [hW, hS]
    simp_rw [hterm]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : ∑ k : Fin (n + 1), cardEq2Coeffs n S (Fin.natAdd n k) *
      cardVertex n W (Fin.natAdd n k) = -((min W.card S.card : ℕ) : ℚ) := by
    have hWlt : W.card < n + 1 := Nat.lt_succ_of_le (by simpa using Finset.card_le_univ W)
    let kW : Fin (n + 1) := ⟨W.card, hWlt⟩
    rw [Finset.sum_eq_single kW]
    · simp only [cardEq2Coeffs, Fin.addCases_right, cardVertex_natAdd, kW, ↓reduceIte, mul_one]
    · intro k _ hne
      have hne' : W.card ≠ k.val := fun hc => hne (Fin.ext hc.symm)
      simp [cardVertex_natAdd, hne']
    · intro h; exact absurd (Finset.mem_univ kW) h
  rw [h1, h2]; ring

/-- **Validity of Pashkovich Eq. (2) on all of `P_card(n)`:** for every `S : Finset (Fin n)` and
every `x ∈ cardPolytope n`, `cardEq2Coeffs n S ⬝ᵥ x ≤ 0`. -/
theorem cardPolytope_valid_eq2 {n : ℕ} (S : Finset (Fin n))
    {x : Fin (n + (n + 1)) → ℚ} (hx : x ∈ cardPolytope n) :
    cardEq2Coeffs n S ⬝ᵥ x ≤ 0 := by
  have hconv : Convex ℚ {y : Fin (n + (n + 1)) → ℚ | cardEq2Coeffs n S ⬝ᵥ y ≤ 0} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb _
    simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hy₁) (mul_nonpos_of_nonneg_of_nonpos hb hy₂)
  have hsub : cardPolytopeVerts n ⊆ {y | cardEq2Coeffs n S ⬝ᵥ y ≤ 0} := by
    rintro _ ⟨W, rfl⟩
    simp only [Set.mem_ofPred_eq, cardEq2Coeffs_dot_vertex]
    have hle : (W ∩ S).card ≤ min W.card S.card :=
      le_min (Finset.card_le_card Finset.inter_subset_left)
        (Finset.card_le_card Finset.inter_subset_right)
    have hq : ((W ∩ S).card : ℚ) ≤ ((min W.card S.card : ℕ) : ℚ) := by exact_mod_cast hle
    linarith
  exact convexHull_min hsub hconv hx

/-- **Inline rational hypersimplex theorem over `ℚ` (`0` black boxes):** every vector
`w : Fin n → ℚ` with `0 ≤ w i ≤ 1` and `∑ i, w i = k` lies in the rational convex hull of
indicator vectors `{χ_W | W.card = k}`. -/
theorem hypersimplex_convexHull_rat {n k : ℕ} (w : Fin n → ℚ)
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (hsum : ∑ i : Fin n, w i = (k : ℚ)) :
    w ∈ convexHull ℚ {u : Fin n → ℚ | ∃ W : Finset (Fin n), W.card = k ∧
      u = fun i => if i ∈ W then 1 else 0} := by
  classical
  have hmain : ∀ m : ℕ, ∀ v : Fin n → ℚ,
      (∀ i, 0 ≤ v i) → (∀ i, v i ≤ 1) → (∑ i : Fin n, v i = (k : ℚ)) →
      (Finset.univ.filter fun i : Fin n => 0 < v i ∧ v i < 1).card ≤ m →
      v ∈ convexHull ℚ {u : Fin n → ℚ | ∃ W : Finset (Fin n), W.card = k ∧
        u = fun i => if i ∈ W then 1 else 0} := by
    intro m
    induction m with
    | zero =>
      intro v hv0 hv1 hvsum hfrac0
      have hbin : ∀ i : Fin n, v i = 0 ∨ v i = 1 := fun i => by
        by_contra h; push Not at h
        have hpos : 0 < (Finset.univ.filter fun j => 0 < v j ∧ v j < 1).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, lt_of_le_of_ne (hv0 i) (Ne.symm h.1),
              lt_of_le_of_ne (hv1 i) h.2⟩⟩
        omega
      let W : Finset (Fin n) := Finset.univ.filter fun i => v i = 1
      have hv_eq : v = fun i => if i ∈ W then 1 else 0 := by
        ext i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hbin i with h0' | h1'
        · simp [h0']
        · simp [h1']
      have hWcard : W.card = k := by
        have hq : (W.card : ℚ) = (k : ℚ) := by
          rw [← hvsum, hv_eq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Nat.cast_injective hq
      exact subset_convexHull ℚ _ ⟨W, hWcard, hv_eq⟩
    | succ m ih =>
      intro v hv0 hv1 hvsum hfrac
      let F : Finset (Fin n) := Finset.univ.filter fun i => 0 < v i ∧ v i < 1
      by_cases hFempty : F = ∅
      · exact ih v hv0 hv1 hvsum (by change F.card ≤ m; rw [hFempty]; simp)
      · have hFge2 : 2 ≤ F.card := by
          by_contra hlt
          have hcard1 : F.card = 1 := by
            have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hFempty)
            omega
          obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard1
          have hi₀_in : i₀ ∈ F := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
          have hi₀_frac := (Finset.mem_filter.mp hi₀_in).2
          have hoth_bin : ∀ i : Fin n, i ≠ i₀ → v i = 0 ∨ v i = 1 := fun i hi => by
            by_contra h; push Not at h
            have hmem : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i,
              lt_of_le_of_ne (hv0 i) (Ne.symm h.1), lt_of_le_of_ne (hv1 i) h.2⟩
            rw [hi₀_eq, Finset.mem_singleton] at hmem
            exact hi hmem
          let W' : Finset (Fin n) := (Finset.univ.erase i₀).filter fun i => v i = 1
          have hrem_int : ∑ i ∈ Finset.univ.erase i₀, v i = (W'.card : ℚ) := by
            have h1 : ∀ i ∈ Finset.univ.erase i₀, v i = if i ∈ W' then 1 else 0 := fun i hi => by
              simp only [W', Finset.mem_filter, hi, true_and]
              rcases hoth_bin i (Finset.ne_of_mem_erase hi) with h0' | h1'
              · simp [h0']
              · simp [h1']
            rw [Finset.sum_congr rfl h1, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrem_int] at hvsum
          have hv_lt : (W'.card : ℚ) < (k : ℚ) := by linarith [hi₀_frac.1]
          have hv_gt : (k : ℚ) < ((W'.card + 1 : ℕ) : ℚ) := by push_cast; linarith [hi₀_frac.2]
          have h1' : W'.card < k := by exact_mod_cast hv_lt
          have h2' : k < W'.card + 1 := by exact_mod_cast hv_gt
          omega
        obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
        have h1f := (Finset.mem_filter.mp hi₁).2
        have h2f := (Finset.mem_filter.mp hi₂).2
        let t₁ : ℚ := min (1 - v i₁) (v i₂)
        let t₂ : ℚ := min (v i₁) (1 - v i₂)
        have ht₁_pos : 0 < t₁ := lt_min (by linarith [h1f.2]) h2f.1
        have ht₂_pos : 0 < t₂ := lt_min h1f.1 (by linarith [h2f.2])
        let δ : Fin n → ℚ := fun i => if i = i₁ then 1 else if i = i₂ then -1 else 0
        have hδ_sum : ∑ i : Fin n, δ i = 0 := by
          have hpair : ∑ i : Fin n, δ i = ∑ i ∈ ({i₁, i₂} : Finset (Fin n)), δ i := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            have h1' : i ≠ i₁ := fun h => hi (by simp [h])
            have h2' : i ≠ i₂ := fun h => hi (by simp [h])
            simp [δ, h1', h2']
          rw [hpair, Finset.sum_pair hne]; simp [δ, hne.symm]
        let v₁ : Fin n → ℚ := v + t₁ • δ
        let v₂ : Fin n → ℚ := v - t₂ • δ
        have hv₁_bounds : (∀ i, 0 ≤ v₁ i) ∧ (∀ i, v₁ i ≤ 1) := by
          constructor <;> intro i <;> dsimp only [v₁, δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          · split_ifs with h1' h2'
            · rw [h1']; linarith [hv0 i₁, ht₁_pos]
            · rw [h2']; have := min_le_right (1 - v i₁) (v i₂); linarith
            · linarith [hv0 i]
          · split_ifs with h1' h2'
            · rw [h1']; have := min_le_left (1 - v i₁) (v i₂); linarith
            · rw [h2']; linarith [hv1 i₂, ht₁_pos]
            · linarith [hv1 i]
        have hv₂_bounds : (∀ i, 0 ≤ v₂ i) ∧ (∀ i, v₂ i ≤ 1) := by
          constructor <;> intro i <;> dsimp only [v₂, δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          · split_ifs with h1' h2'
            · rw [h1']; have := min_le_left (v i₁) (1 - v i₂); linarith
            · rw [h2']; linarith [hv0 i₂, ht₂_pos]
            · linarith [hv0 i]
          · split_ifs with h1' h2'
            · rw [h1']; linarith [hv1 i₁, ht₂_pos]
            · rw [h2']; have := min_le_right (v i₁) (1 - v i₂); linarith
            · linarith [hv1 i]
        have hv₁_sum : ∑ i : Fin n, v₁ i = (k : ℚ) := by
          simp only [v₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hvsum, hδ_sum, mul_zero, add_zero]
        have hv₂_sum : ∑ i : Fin n, v₂ i = (k : ℚ) := by
          simp only [v₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hvsum, hδ_sum, mul_zero, sub_zero]
        have hv₁_frac : (Finset.univ.filter fun i => 0 < v₁ i ∧ v₁ i < 1).card ≤ m := by
          have hsub : (Finset.univ.filter fun i => 0 < v₁ i ∧ v₁ i < 1) ⊂ F := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun heq => ?_⟩
            · have h := (Finset.mem_filter.mp hi).2
              by_cases h12 : i = i₁ ∨ i = i₂
              · rcases h12 with rfl | rfl <;> assumption
              · push Not at h12
                have hsame : v₁ i = v i := by simp [v₁, δ, h12.1, h12.2]
                rw [hsame] at h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
            · rcases min_cases (1 - v i₁) (v i₂) with ⟨ht, _⟩ | ⟨ht, _⟩
              · have h1m : i₁ ∈ Finset.univ.filter fun i => 0 < v₁ i ∧ v₁ i < 1 := heq ▸ hi₁
                have hlt := (Finset.mem_filter.mp h1m).2.2
                have hv1_i1 : v₁ i₁ = 1 := by simp [v₁, δ, t₁, ht]
                linarith
              · have h2m : i₂ ∈ Finset.univ.filter fun i => 0 < v₁ i ∧ v₁ i < 1 := heq ▸ hi₂
                have hgt := (Finset.mem_filter.mp h2m).2.1
                have hv1_i2 : v₁ i₂ = 0 := by simp [v₁, δ, hne.symm, t₁, ht]
                linarith
          have hFcard : F.card ≤ m + 1 := hfrac
          have := Finset.card_lt_card hsub; omega
        have hv₂_frac : (Finset.univ.filter fun i => 0 < v₂ i ∧ v₂ i < 1).card ≤ m := by
          have hsub : (Finset.univ.filter fun i => 0 < v₂ i ∧ v₂ i < 1) ⊂ F := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun heq => ?_⟩
            · have h := (Finset.mem_filter.mp hi).2
              by_cases h12 : i = i₁ ∨ i = i₂
              · rcases h12 with rfl | rfl <;> assumption
              · push Not at h12
                have hsame : v₂ i = v i := by simp [v₂, δ, h12.1, h12.2]
                rw [hsame] at h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
            · rcases min_cases (v i₁) (1 - v i₂) with ⟨ht, _⟩ | ⟨ht, _⟩
              · have h1m : i₁ ∈ Finset.univ.filter fun i => 0 < v₂ i ∧ v₂ i < 1 := heq ▸ hi₁
                have hgt := (Finset.mem_filter.mp h1m).2.1
                have hv2_i1 : v₂ i₁ = 0 := by simp [v₂, δ, t₂, ht]
                linarith
              · have h2m : i₂ ∈ Finset.univ.filter fun i => 0 < v₂ i ∧ v₂ i < 1 := heq ▸ hi₂
                have hlt := (Finset.mem_filter.mp h2m).2.2
                have hv2_i2 : v₂ i₂ = 1 := by simp [v₂, δ, hne.symm, t₂, ht]
                linarith
          have hFcard : F.card ≤ m + 1 := hfrac
          have := Finset.card_lt_card hsub; omega
        have hv₁_mem := ih v₁ hv₁_bounds.1 hv₁_bounds.2 hv₁_sum hv₁_frac
        have hv₂_mem := ih v₂ hv₂_bounds.1 hv₂_bounds.2 hv₂_sum hv₂_frac
        have htsum : 0 < t₁ + t₂ := add_pos ht₁_pos ht₂_pos
        have hcomb : v = (t₂ / (t₁ + t₂)) • v₁ + (t₁ / (t₁ + t₂)) • v₂ := by
          ext i; dsimp only [v₁, v₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hne' : t₁ + t₂ ≠ 0 := ne_of_gt htsum
          field_simp [hne']; ring
        rw [hcomb]
        exact (convex_convexHull ℚ _) hv₁_mem hv₂_mem
          (div_nonneg (le_of_lt ht₂_pos) (le_of_lt htsum))
          (div_nonneg (le_of_lt ht₁_pos) (le_of_lt htsum))
          (by rw [← add_div, add_comm, div_self (ne_of_gt htsum)])
  exact hmain n w h0 h1 hsum (le_trans (Finset.card_filter_le _ _) (by simp))

/-- **Balas linear projection `p_Balas : ℚ^(n(n+1) + (n+1)) → ℚ^(n + (n+1))` (Eq. (3)).** -/
def balasProj (n : ℕ) :
    (Fin (n * (n + 1) + (n + 1)) → ℚ) →ₗ[ℚ] (Fin (n + (n + 1)) → ℚ) where
  toFun yz := Fin.addCases
    (fun i => ∑ j : Fin (n + 1), yz (Fin.castAdd (n + 1) (finProdFinEquiv (i, j))))
    (fun j => yz (Fin.natAdd (n * (n + 1)) j))
  map_add' u v := by
    ext r; refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp [Finset.sum_add_distrib]
    · simp
  map_smul' c u := by
    ext r; refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp [Finset.mul_sum]
    · simp

/-- **Balas Eq. (3) equality matrix `((n + 1) + 1) × (n(n + 1) + (n + 1))`:
`∑_i y_{i,j} - j z_j = 0` for all `j : Fin (n + 1)` and `∑_j z_j = 1`.** -/
def balasEqMatrix (n : ℕ) : Matrix (Fin ((n + 1) + 1)) (Fin (n * (n + 1) + (n + 1))) ℚ :=
  Matrix.of fun r c =>
    match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
    | Sum.inl j, Sum.inl idx => if (finProdFinEquiv.symm idx).2 = j then 1 else 0
    | Sum.inl j, Sum.inr k => if k = j then -(j.val : ℚ) else 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr _, Sum.inr _ => 1

/-- **Balas Eq. (3) equality right-hand side (`0` for the first `n + 1` rows, `1` for the last).** -/
def balasEqRhs (n : ℕ) : Fin ((n + 1) + 1) → ℚ :=
  fun r => match finSumFinEquiv.symm r with | Sum.inl _ => 0 | Sum.inr _ => 1

/-- **Balas Eq. (3) inequality matrix `(2n(n + 1)) × (n(n + 1) + (n + 1))` encoding
`-y_{i,j} ≤ 0` and `y_{i,j} - z_j ≤ 0`.** -/
def balasIneqMatrix (n : ℕ) :
    Matrix (Fin (n * (n + 1) + n * (n + 1))) (Fin (n * (n + 1) + (n + 1))) ℚ :=
  Matrix.of fun r c =>
    match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
    | Sum.inl idx, Sum.inl idx' => if idx' = idx then -1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr idx, Sum.inl idx' => if idx' = idx then 1 else 0
    | Sum.inr idx, Sum.inr j => if j = (finProdFinEquiv.symm idx).2 then -1 else 0

/-- **Characterization of the Balas Eq. (3) polyhedron.** -/
theorem balas_system_iff {n : ℕ} (yz : Fin (n * (n + 1) + (n + 1)) → ℚ) :
    (balasEqMatrix n *ᵥ yz = balasEqRhs n ∧ balasIneqMatrix n *ᵥ yz ≤ 0) ↔
      (∀ j : Fin (n + 1),
        ∑ i : Fin n, yz (Fin.castAdd (n + 1) (finProdFinEquiv (i, j))) =
          (j.val : ℚ) * yz (Fin.natAdd (n * (n + 1)) j)) ∧
      (∑ j : Fin (n + 1), yz (Fin.natAdd (n * (n + 1)) j) = 1) ∧
      (∀ (i : Fin n) (j : Fin (n + 1)),
        0 ≤ yz (Fin.castAdd (n + 1) (finProdFinEquiv (i, j))) ∧
        yz (Fin.castAdd (n + 1) (finProdFinEquiv (i, j))) ≤ yz (Fin.natAdd (n * (n + 1)) j)) := by
  have hcast : ∀ idx : Fin (n * (n + 1)),
      finSumFinEquiv.symm (Fin.castAdd (n + 1) idx) = Sum.inl idx := fun idx => by
    rw [← finSumFinEquiv_apply_left]; exact Equiv.symm_apply_apply _ _
  have hnat : ∀ k : Fin (n + 1),
      finSumFinEquiv.symm (Fin.natAdd (n * (n + 1)) k) = Sum.inr k := fun k => by
    rw [← finSumFinEquiv_apply_right]; exact Equiv.symm_apply_apply _ _
  have heq_inl : ∀ j : Fin (n + 1),
      (balasEqMatrix n *ᵥ yz) (finSumFinEquiv (Sum.inl j)) =
        (∑ i : Fin n, yz (Fin.castAdd (n + 1) (finProdFinEquiv (i, j)))) -
          (j.val : ℚ) * yz (Fin.natAdd (n * (n + 1)) j) := by
    intro j
    simp only [Matrix.mulVec, dotProduct, balasEqMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Fin.sum_univ_add]
    simp_rw [hcast, hnat]
    have hL : ∑ idx : Fin (n * (n + 1)),
        (if (finProdFinEquiv.symm idx).2 = j then (1 : ℚ) else 0) * yz (Fin.castAdd (n + 1) idx) =
        ∑ i : Fin n, yz (Fin.castAdd (n + 1) (finProdFinEquiv (i, j))) := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by simp
    have hR : ∑ k : Fin (n + 1),
        (if k = j then -(j.val : ℚ) else 0) * yz (Fin.natAdd (n * (n + 1)) k) =
        -((j.val : ℚ) * yz (Fin.natAdd (n * (n + 1)) j)) := by simp [neg_mul]
    rw [hL, hR]; ring
  have heq_inr : ∀ u : Fin 1,
      (balasEqMatrix n *ᵥ yz) (finSumFinEquiv (Sum.inr u)) =
        ∑ j : Fin (n + 1), yz (Fin.natAdd (n * (n + 1)) j) := by
    intro u
    simp only [Matrix.mulVec, dotProduct, balasEqMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Fin.sum_univ_add]; simp_rw [hcast, hnat]; simp
  have hineq_inl : ∀ idx : Fin (n * (n + 1)),
      (balasIneqMatrix n *ᵥ yz) (finSumFinEquiv (Sum.inl idx)) =
        -yz (Fin.castAdd (n + 1) idx) := by
    intro idx
    simp only [Matrix.mulVec, dotProduct, balasIneqMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Fin.sum_univ_add]; simp_rw [hcast, hnat]; simp
  have hineq_inr : ∀ idx : Fin (n * (n + 1)),
      (balasIneqMatrix n *ᵥ yz) (finSumFinEquiv (Sum.inr idx)) =
        yz (Fin.castAdd (n + 1) idx) -
          yz (Fin.natAdd (n * (n + 1)) (finProdFinEquiv.symm idx).2) := by
    intro idx
    simp only [Matrix.mulVec, dotProduct, balasIneqMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Fin.sum_univ_add]; simp_rw [hcast, hnat]; simp [sub_eq_add_neg]
  constructor
  · rintro ⟨heq, hle⟩
    refine ⟨fun j => ?_, ?_, fun i j => ?_⟩
    · have h := congrFun heq (finSumFinEquiv (Sum.inl j))
      rw [heq_inl j] at h; simp [balasEqRhs] at h; linarith
    · have h := congrFun heq (finSumFinEquiv (Sum.inr 0))
      rw [heq_inr 0] at h; simpa [balasEqRhs] using h
    · have h1 := hle (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j))))
      have h2 := hle (finSumFinEquiv (Sum.inr (finProdFinEquiv (i, j))))
      rw [hineq_inl] at h1; rw [hineq_inr] at h2
      simp only [Equiv.symm_apply_apply, Pi.zero_apply] at h1 h2
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨hrow, hsum, hbounds⟩
    refine ⟨?_, ?_⟩
    · ext r
      rw [← Equiv.apply_symm_apply finSumFinEquiv r]
      cases finSumFinEquiv.symm r with
      | inl j => rw [heq_inl j]; simp [balasEqRhs, hrow j]
      | inr u => rw [heq_inr u]; simp [balasEqRhs, hsum]
    · intro r
      rw [← Equiv.apply_symm_apply finSumFinEquiv r]
      cases finSumFinEquiv.symm r with
      | inl idx =>
        rw [hineq_inl idx]
        let p := finProdFinEquiv.symm idx
        have h1 := (hbounds p.1 p.2).1
        have hp_eq : finProdFinEquiv (p.1, p.2) = idx := Equiv.apply_symm_apply _ _
        rw [hp_eq] at h1
        change -yz (Fin.castAdd (n + 1) idx) ≤ 0; linarith
      | inr idx =>
        rw [hineq_inr idx]
        let p := finProdFinEquiv.symm idx
        have h2 := (hbounds p.1 p.2).2
        have hp_eq : finProdFinEquiv (p.1, p.2) = idx := Equiv.apply_symm_apply _ _
        rw [hp_eq] at h2
        change yz (Fin.castAdd (n + 1) idx) - yz (Fin.natAdd (n * (n + 1)) p.2) ≤ 0; linarith

/-- **Balas `Θ(n^2)` `S_n`-symmetric extended formulation of `P_card(n)` (Eq. (3), exact size
`2 * n * (n + 1)` inequalities).** Proved completely over `ℚ` using `hypersimplex_convexHull_rat`. -/
noncomputable def balas_symExtendedFormulation (n : ℕ) :
    SymExtendedFormulation (Perm (Fin n)) (cardPolytopeVerts n) (cardPolytope n)
      (n * (n + 1) + (n + 1)) (n * (n + 1) + n * (n + 1)) where
  numEq := (n + 1) + 1
  A_eq := balasEqMatrix n
  b_eq := balasEqRhs n
  A_le := balasIneqMatrix n
  b_le := 0
  proj := balasProj n
  proj_eq := by
    classical
    ext x
    constructor
    · rintro ⟨yz, hyz, rfl⟩
      obtain ⟨hrow, hsumz, hbounds⟩ := (balas_system_iff yz).mp hyz
      let z : Fin (n + 1) → ℚ := fun j => yz (Fin.natAdd (n * (n + 1)) j)
      have hz_nn : ∀ j : Fin (n + 1), 0 ≤ z j := fun j => by
        cases n with
        | zero =>
          have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
          subst hj
          have h1 : z 0 = 1 := by simpa [z] using hsumz
          linarith
        | succ m =>
          have hb := hbounds ⟨0, Nat.succ_pos m⟩ j
          exact le_trans hb.1 hb.2
      -- For each `j` with `z j > 0`, define `w_j ∈ [0, 1]^n` with sum `j`, lift via hypersimplex!
      let liftJ : Fin (n + 1) → Fin (n + (n + 1)) → ℚ := fun j =>
        if h : 0 < z j then
          Fin.addCases (fun i => yz (Fin.castAdd (n + 1) (finProdFinEquiv (i, j))) / z j)
            (fun k => if k = j then 1 else 0)
        else cardVertex n ∅
      have hliftJ_mem : ∀ j : Fin (n + 1), liftJ j ∈ cardPolytope n := fun j => by
        dsimp only [liftJ]
        split_ifs with hpos
        · let wj : Fin n → ℚ := fun i => yz (Fin.castAdd (n + 1) (finProdFinEquiv (i, j))) / z j
          have hw0 : ∀ i, 0 ≤ wj i := fun i =>
            div_nonneg (hbounds i j).1 (le_of_lt hpos)
          have hw1 : ∀ i, wj i ≤ 1 := fun i =>
            (div_le_one hpos).mpr (hbounds i j).2
          have hwsum : ∑ i : Fin n, wj i = (j.val : ℚ) := by
            dsimp only [wj]
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul, hrow j, mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one]
          have hw_hull := hypersimplex_convexHull_rat wj hw0 hw1 hwsum
          -- Affine embedding `u ↦ (u, e_j)` maps `{χ_W | |W| = j}` into `cardPolytope n`.
          let emb : (Fin n → ℚ) → Fin (n + (n + 1)) → ℚ := fun u =>
            Fin.addCases u (fun k => if k = j then 1 else 0)
          have hconv : Convex ℚ {u : Fin n → ℚ | emb u ∈ cardPolytope n} := by
            intro u₁ hu₁ u₂ hu₂ a b ha hb hab
            simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
            have heq : emb (a • u₁ + b • u₂) = a • emb u₁ + b • emb u₂ := by
              ext r; refine Fin.addCases (fun i => by simp [emb]) (fun k => ?_) r
              simp only [emb, Fin.addCases_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              split_ifs <;> linarith
            rw [heq]
            exact (convex_convexHull ℚ _) hu₁ hu₂ ha hb hab
          have hsub : {u : Fin n → ℚ | ∃ W : Finset (Fin n), W.card = j.val ∧
              u = fun i => if i ∈ W then 1 else 0} ⊆ {u | emb u ∈ cardPolytope n} := by
            rintro u ⟨W, hWc, rfl⟩
            have hemb : emb (fun i => if i ∈ W then 1 else 0) = cardVertex n W := by
              ext r; refine Fin.addCases (fun i => by simp [emb]) (fun k => ?_) r
              simp only [emb, Fin.addCases_right, cardVertex_natAdd, hWc]
              by_cases hkj : k = j
              · subst hkj; simp
              · have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
                simp [hkj, hne]
            rw [Set.mem_ofPred_eq, hemb]
            exact subset_convexHull ℚ _ ⟨W, rfl⟩
          exact convexHull_min hsub hconv hw_hull
        · exact subset_convexHull ℚ _ ⟨∅, rfl⟩
      have hproj_eq_sum : balasProj n yz = ∑ j : Fin (n + 1), z j • liftJ j := by
        ext r
        refine Fin.addCases (fun i => ?_) (fun k => ?_) r
        · simp only [balasProj, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [liftJ]
          split_ifs with hpos
          · simp only [Fin.addCases_left]; rw [mul_div_cancel₀ _ (ne_of_gt hpos)]
          · have hz0 : z j = 0 := le_antisymm (not_lt.mp hpos) (hz_nn j)
            have hy0 : yz (Fin.castAdd (n + 1) (finProdFinEquiv (i, j))) = 0 :=
              le_antisymm (by have := (hbounds i j).2; linarith) (hbounds i j).1
            rw [hz0, hy0, zero_mul]
        · simp only [balasProj, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single k]
          · dsimp only [liftJ]
            split_ifs with hpos
            · simp [z]
            · have hz0 : z k = 0 := le_antisymm (not_lt.mp hpos) (hz_nn k)
              simp [z, hz0]
          · intro j _ hjk
            dsimp only [liftJ]
            split_ifs with hpos
            · simp [hjk.symm]
            · have hz0 : z j = 0 := le_antisymm (not_lt.mp hpos) (hz_nn j)
              rw [hz0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ k) h
      rw [hproj_eq_sum]
      exact convex_sum_mem (convex_convexHull ℚ _) Finset.univ z liftJ
        (fun j _ => hz_nn j) hsumz (fun j _ => hliftJ_mem j)
    · intro hx
      let Q : Set (Fin (n * (n + 1) + (n + 1)) → ℚ) :=
        {y | balasEqMatrix n *ᵥ y = balasEqRhs n ∧ balasIneqMatrix n *ᵥ y ≤ 0}
      have hQ_conv : Convex ℚ Q := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        refine ⟨?_, ?_⟩
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hy₁.1, hy₂.1]
          ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [← add_mul, hab, one_mul]
        · intro r
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
            Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hy₁.2 r))
            (mul_nonpos_of_nonneg_of_nonpos hb (hy₂.2 r))
      have hsub : cardPolytopeVerts n ⊆ balasProj n '' Q := by
        rintro _ ⟨W, rfl⟩
        let yzW : Fin (n * (n + 1) + (n + 1)) → ℚ :=
          Fin.addCases
            (fun idx => let p := finProdFinEquiv.symm idx
              if p.1 ∈ W ∧ W.card = p.2.val then 1 else 0)
            (fun j => if W.card = j.val then 1 else 0)
        refine ⟨yzW, (balas_system_iff yzW).mpr ⟨?_, ?_, ?_⟩, ?_⟩
        · intro j
          simp only [yzW, Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply]
          by_cases hWc : W.card = j.val
          · simp [hWc]
          · simp [hWc]
        · have hWlt : W.card < n + 1 := Nat.lt_succ_of_le (by simpa using Finset.card_le_univ W)
          let kW : Fin (n + 1) := ⟨W.card, hWlt⟩
          simp only [yzW, Fin.addCases_right]
          rw [Finset.sum_eq_single kW]
          · simp [kW]
          · intro j _ hne; have : W.card ≠ j.val := fun h => hne (Fin.ext h.symm); simp [this]
          · intro h; exact absurd (Finset.mem_univ kW) h
        · intro i j
          simp only [yzW, Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply]
          by_cases h1 : i ∈ W <;> by_cases h2 : W.card = j.val <;> simp [h1, h2]
        · ext r
          refine Fin.addCases (fun i => ?_) (fun k => ?_) r
          · have hWlt : W.card < n + 1 := Nat.lt_succ_of_le (by simpa using Finset.card_le_univ W)
            let kW : Fin (n + 1) := ⟨W.card, hWlt⟩
            simp only [balasProj, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left,
              cardVertex_castAdd, yzW, Equiv.symm_apply_apply]
            rw [Finset.sum_eq_single kW]
            · simp [kW]
            · intro j _ hne; have : W.card ≠ j.val := fun h => hne (Fin.ext h.symm); simp [this]
            · intro h; exact absurd (Finset.mem_univ kW) h
          · simp [balasProj, yzW]
      exact convexHull_min hsub (hQ_conv.linear_image (balasProj n)) hx
  sym := fun π => by
    let σY : Perm (Fin (n * (n + 1))) :=
      (finProdFinEquiv.symm.trans (Equiv.prodCongr π (Equiv.refl (Fin (n + 1))))).trans
        finProdFinEquiv
    let σ : Perm (Fin (n * (n + 1) + (n + 1))) :=
      (finSumFinEquiv.symm.trans (Equiv.sumCongr σY (Equiv.refl (Fin (n + 1))))).trans
        finSumFinEquiv
    let σ_le : Perm (Fin (n * (n + 1) + n * (n + 1))) :=
      (finSumFinEquiv.symm.trans (Equiv.sumCongr σY⁻¹ σY⁻¹)).trans finSumFinEquiv
    have hσ_cast : ∀ idx : Fin (n * (n + 1)),
        σ (Fin.castAdd (n + 1) idx) = Fin.castAdd (n + 1) (σY idx) := fun idx => by
      simp [σ, ← finSumFinEquiv_apply_left]
    have hσ_nat : ∀ k : Fin (n + 1),
        σ (Fin.natAdd (n * (n + 1)) k) = Fin.natAdd (n * (n + 1)) k := fun k => by
      simp [σ, ← finSumFinEquiv_apply_right]
    have hσinv_cast : ∀ idx : Fin (n * (n + 1)),
        σ⁻¹ (Fin.castAdd (n + 1) idx) = Fin.castAdd (n + 1) (σY⁻¹ idx) := fun idx => by
      apply σ.injective; rw [perm_apply_inv, hσ_cast, perm_apply_inv]
    have hσinv_nat : ∀ k : Fin (n + 1),
        σ⁻¹ (Fin.natAdd (n * (n + 1)) k) = Fin.natAdd (n * (n + 1)) k := fun k => by
      apply σ.injective; rw [perm_apply_inv, hσ_nat]
    have hσY_snd : ∀ idx : Fin (n * (n + 1)),
        (finProdFinEquiv.symm (σY idx)).2 = (finProdFinEquiv.symm idx).2 := fun idx => by
      simp [σY]
    have hσYinv_snd : ∀ idx : Fin (n * (n + 1)),
        (finProdFinEquiv.symm (σY⁻¹ idx)).2 = (finProdFinEquiv.symm idx).2 := fun idx => by
      have h := hσY_snd (σY⁻¹ idx); rw [perm_apply_inv] at h; exact h.symm
    have hmul_perm : ∀ {r' : ℕ} (M : Matrix (Fin r') (Fin (n * (n + 1) + (n + 1))) ℚ)
        (r : Fin r') (c : Fin (n * (n + 1) + (n + 1))),
        (M * permMatrix _ σ) r c = M r (σ c) := by
      intro r' M r c
      simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply]
      have h1 : ∀ k, M r k * (if σ⁻¹ k = c then (1 : ℚ) else 0) =
          if k = σ c then M r k else 0 := fun k => by
        by_cases hk : k = σ c
        · subst hk; simp
        · have hne : σ⁻¹ k ≠ c := fun h => hk (by rw [← h, perm_apply_inv])
          simp only [hne, hk, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl fun k _ => h1 k]
      simp
    refine ⟨coordPermAuto σ, 1, σ_le, ?_, ?_, ?_⟩
    · intro yz _
      rw [coordPermAuto_apply]
      ext r
      refine Fin.addCases (fun v => ?_) (fun k => ?_) r
      · change (balasProj n (coordPermVec σ yz)) (Fin.castAdd (n + 1) v) =
          permFirstN (m := n + 1) π (balasProj n yz) (Fin.castAdd (n + 1) v)
        rw [permFirstN_castAdd]
        simp only [balasProj, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, coordPermVec,
          hσinv_cast]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : σY⁻¹ (finProdFinEquiv (v, j)) = finProdFinEquiv (π⁻¹ v, j) := by
          apply σY.injective; rw [perm_apply_inv]; simp [σY]
        rw [h1]
      · change (balasProj n (coordPermVec σ yz)) (Fin.natAdd n k) =
          permFirstN (m := n + 1) π (balasProj n yz) (Fin.natAdd n k)
        rw [permFirstN_natAdd]
        simp [balasProj, coordPermVec, hσinv_nat]
    · intro r
      refine ⟨?_, by simp [coordPermAuto]⟩
      ext c
      change (balasEqMatrix n * permMatrix _ σ) r c = balasEqMatrix n r c
      rw [hmul_perm]
      have hc : finSumFinEquiv.symm (σ c) =
          Sum.map σY id (finSumFinEquiv.symm c) := by simp [σ]
      dsimp only [balasEqMatrix, Matrix.of_apply]
      rw [hc]
      cases finSumFinEquiv.symm r <;> cases finSumFinEquiv.symm c
      · simp only [Sum.map_inl, hσY_snd]
      · rfl
      · rfl
      · rfl
    · intro r
      refine ⟨?_, by simp [coordPermAuto]⟩
      ext c
      change (balasIneqMatrix n * permMatrix _ σ) r c = balasIneqMatrix n (σ_le r) c
      rw [hmul_perm]
      have hc : finSumFinEquiv.symm (σ c) = Sum.map σY id (finSumFinEquiv.symm c) := by simp [σ]
      have hr : finSumFinEquiv.symm (σ_le r) =
          Sum.map (σY⁻¹ : Perm (Fin (n * (n + 1)))) (σY⁻¹ : Perm (Fin (n * (n + 1))))
            (finSumFinEquiv.symm r) := by simp [σ_le]
      dsimp only [balasIneqMatrix, Matrix.of_apply]
      rw [hc, hr]
      cases finSumFinEquiv.symm r with
      | inl idx =>
        cases finSumFinEquiv.symm c with
        | inl idx' =>
          simp only [Sum.map_inl]
          by_cases h : σY idx' = idx
          · have h' : idx' = σY⁻¹ idx := by rw [← h, perm_inv_apply]
            simp only [h', perm_apply_inv, ↓reduceIte]
          · have h' : idx' ≠ σY⁻¹ idx := fun hc' => h (by rw [hc', perm_apply_inv])
            simp only [h, h', ↓reduceIte]
        | inr j => rfl
      | inr idx =>
        cases finSumFinEquiv.symm c with
        | inl idx' =>
          simp only [Sum.map_inr, Sum.map_inl]
          by_cases h : σY idx' = idx
          · have h' : idx' = σY⁻¹ idx := by rw [← h, perm_inv_apply]
            simp only [h', perm_apply_inv, ↓reduceIte]
          · have h' : idx' ≠ σY⁻¹ idx := fun hc' => h (by rw [hc', perm_apply_inv])
            simp only [h, h', ↓reduceIte]
        | inr j => simp only [Sum.map_inr, id_eq, hσYinv_snd]

/-- **Permutation-indexed face `F_μ` of `P_card(n)` (Pashkovich Section 1, p. 3):**
intersection of `P_card(n)` with the `n - 1` Eq. (2) facet hyperplanes for `S_q = {v | μ(v) < q}`
(`1 ≤ q ≤ n - 1`), equivalently the exposed face where the sum of those `n - 1` valid Eq. (2)
functionals vanishes. -/
def cardFace (n : ℕ) (μ : Perm (Fin n)) : Set (Fin (n + (n + 1)) → ℚ) :=
  {x ∈ cardPolytope n |
    ∀ q : ℕ, 1 ≤ q → q < n →
      cardEq2Coeffs n (Finset.univ.filter fun v : Fin n => (μ v).val < q) ⬝ᵥ x = 0}

/-- **Every `cardFace n μ` is a nonempty exposed face of `P_card(n)`.** -/
theorem cardFace_isExposedFace_and_nonempty {n : ℕ} (μ : Perm (Fin n)) :
    IsExposedFace (cardPolytope n) (cardFace n μ) ∧ (cardFace n μ).Nonempty := by
  let c : Fin (n + (n + 1)) → ℚ :=
    ∑ q ∈ Finset.Ico 1 n, cardEq2Coeffs n (Finset.univ.filter fun v : Fin n => (μ v).val < q)
  have hvalid : ∀ x ∈ cardPolytope n, c ⬝ᵥ x ≤ 0 := fun x hx => by
    rw [sum_dotProduct]
    exact Finset.sum_nonpos fun q _ => cardPolytope_valid_eq2 _ hx
  have hface_eq : cardFace n μ = {x ∈ cardPolytope n | c ⬝ᵥ x = 0} := by
    ext x
    simp only [cardFace, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxP, hall⟩
      refine ⟨hxP, ?_⟩
      rw [sum_dotProduct]
      exact Finset.sum_eq_zero fun q hq =>
        hall q (Finset.mem_Ico.mp hq).1 (Finset.mem_Ico.mp hq).2
    · rintro ⟨hxP, hsum0⟩
      refine ⟨hxP, fun q hq1 hqn => ?_⟩
      rw [sum_dotProduct] at hsum0
      have hall_le : ∀ r ∈ Finset.Ico 1 n,
          cardEq2Coeffs n (Finset.univ.filter fun v : Fin n => (μ v).val < r) ⬝ᵥ x ≤ 0 :=
        fun r _ => cardPolytope_valid_eq2 _ hxP
      have hmem : q ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hq1, hqn⟩
      by_contra hne
      have hlt : cardEq2Coeffs n (Finset.univ.filter fun v : Fin n => (μ v).val < q) ⬝ᵥ x < 0 :=
        lt_of_le_of_ne (hall_le q hmem) hne
      have hsum_lt : ∑ r ∈ Finset.Ico 1 n,
          cardEq2Coeffs n (Finset.univ.filter fun v : Fin n => (μ v).val < r) ⬝ᵥ x <
            ∑ _r ∈ Finset.Ico 1 n, (0 : ℚ) :=
        Finset.sum_lt_sum hall_le ⟨q, hmem, hlt⟩
      simp [hsum0] at hsum_lt
  have hne : (cardFace n μ).Nonempty := by
    refine ⟨cardVertex n ∅, subset_convexHull ℚ _ ⟨∅, rfl⟩, fun q _ _ => ?_⟩
    rw [cardEq2Coeffs_dot_vertex]; simp
  exact ⟨⟨c, 0, hvalid, hface_eq⟩, hne⟩

/-- **Injectivity of `cardFace n` across all `n!` permutations (Pashkovich Section 1, p. 3):**
distinct permutations `μ₁ ≠ μ₂` induce distinct faces `cardFace n μ₁ ≠ cardFace n μ₂`, witnessed
by the vertex `Λ(μ₁⁻¹([q]))` for a prefix length `1 ≤ q ≤ n - 1` where `μ₁⁻¹([q]) ≠ μ₂⁻¹([q])`. -/
theorem cardFace_injective (n : ℕ) : Function.Injective (cardFace n) := by
  intro μ₁ μ₂ heq
  by_contra hne
  -- Find `q ∈ {1, ..., n - 1}` where the prefix preimages differ.
  have hex_q : ∃ q : ℕ, 1 ≤ q ∧ q < n ∧
      (Finset.univ.filter fun v : Fin n => (μ₁ v).val < q) ≠
        (Finset.univ.filter fun v : Fin n => (μ₂ v).val < q) := by
    by_contra hall
    push Not at hall
    have hpref : ∀ q : ℕ, q ≤ n →
        (Finset.univ.filter fun v : Fin n => (μ₁ v).val < q) =
          (Finset.univ.filter fun v : Fin n => (μ₂ v).val < q) := by
      intro q hqn
      by_cases hq0 : q = 0
      · subst hq0; simp
      · by_cases hq_eq : q = n
        · subst hq_eq; ext v; simp
        · exact hall q (by omega) (by omega)
    apply hne
    ext v
    have h1 : v ∈ Finset.univ.filter fun u : Fin n => (μ₁ u).val < (μ₁ v).val + 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.lt_succ_self _⟩
    rw [hpref ((μ₁ v).val + 1) (Nat.succ_le_of_lt (μ₁ v).isLt)] at h1
    have hle1 : (μ₂ v).val ≤ (μ₁ v).val := Nat.lt_succ_iff.mp (Finset.mem_filter.mp h1).2
    have h2 : v ∈ Finset.univ.filter fun u : Fin n => (μ₂ u).val < (μ₂ v).val + 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.lt_succ_self _⟩
    rw [← hpref ((μ₂ v).val + 1) (Nat.succ_le_of_lt (μ₂ v).isLt)] at h2
    have hle2 : (μ₁ v).val ≤ (μ₂ v).val := Nat.lt_succ_iff.mp (Finset.mem_filter.mp h2).2
    omega
  obtain ⟨q, hq1, hqn, hS_ne⟩ := hex_q
  let W : Finset (Fin n) := Finset.univ.filter fun v : Fin n => (μ₁ v).val < q
  have hcard_pref : ∀ (μ : Perm (Fin n)) (r : ℕ), r ≤ n →
      (Finset.univ.filter fun v : Fin n => (μ v).val < r).card = r := by
    intro μ r hr
    have himg : (Finset.univ.filter fun v : Fin n => (μ v).val < r).image (fun v => (μ v).val) =
        Finset.range r := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hm; exact ⟨μ⁻¹ ⟨m, by omega⟩, by simp [hm], by simp⟩
    have hinj : Function.Injective (fun v : Fin n => (μ v).val) :=
      Fin.val_injective.comp μ.injective
    rw [← Finset.card_image_of_injective _ hinj, himg, Finset.card_range]
  have hW_mem1 : cardVertex n W ∈ cardFace n μ₁ := by
    refine ⟨subset_convexHull ℚ _ ⟨W, rfl⟩, fun r hr1 hrn => ?_⟩
    rw [cardEq2Coeffs_dot_vertex]
    let Sr : Finset (Fin n) := Finset.univ.filter fun v : Fin n => (μ₁ v).val < r
    have hinter : W ∩ Sr = Finset.univ.filter fun v : Fin n => (μ₁ v).val < min q r := by
      ext v; simp [W, Sr, lt_min_iff]
    rw [hinter, hcard_pref μ₁ (min q r) (by omega), hcard_pref μ₁ q (by omega),
      hcard_pref μ₁ r (by omega), sub_self]
  have hW_mem2 : cardVertex n W ∈ cardFace n μ₂ := heq ▸ hW_mem1
  have h0 := hW_mem2.2 q hq1 hqn
  rw [cardEq2Coeffs_dot_vertex] at h0
  let S₂ : Finset (Fin n) := Finset.univ.filter fun v : Fin n => (μ₂ v).val < q
  have hW_card : W.card = q := hcard_pref μ₁ q (by omega)
  have hS₂_card : S₂.card = q := hcard_pref μ₂ q (by omega)
  have hinter_eq : (W ∩ S₂).card = q := by
    have hq : ((W ∩ S₂).card : ℚ) = (q : ℚ) := by
      rw [hW_card, hS₂_card, min_self] at h0; linarith
    exact Nat.cast_injective hq
  have hsub : W ∩ S₂ = W := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hsub2 : W ∩ S₂ = S₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hS_ne (hsub.symm.trans hsub2)

/-- **Non-symmetric `Ω(n log n)` lower bound for `P_card(n)` (`n! ≤ 2^f`, Section 1 p. 3):**
every extended formulation of `P_card(n)` with `f` linear inequalities satisfies `n! ≤ 2 ^ f`. -/
theorem cardPolytope_nonsym_extension_lb {n d k f : ℕ}
    (A_eq : Matrix (Fin k) (Fin d) ℚ) (b_eq : Fin k → ℚ)
    (A_le : Matrix (Fin f) (Fin d) ℚ) (b_le : Fin f → ℚ)
    (proj : (Fin d → ℚ) →ₗ[ℚ] (Fin (n + (n + 1)) → ℚ))
    (hproj_eq : proj '' {y | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le} = cardPolytope n) :
    n.factorial ≤ 2 ^ f := by
  have h := polyhedral_extension_face_count_le A_eq b_eq A_le b_le proj hproj_eq
    (cardFace n)
    (fun μ => (cardFace_isExposedFace_and_nonempty μ).1)
    (fun μ => (cardFace_isExposedFace_and_nonempty μ).2)
    (cardFace_injective n)
  simpa [Fintype.card_perm, Fintype.card_fin] using h

end CardPolytopeDefAndUB

/-! ## Section 5: `P_card(n)` `Ω(n^2)` Symmetric LB (`Lemma 10`, Errata, `Theorem 9`) -/

section CardPolytopeSymLB

/-- **`Lemma 10` (Pashkovich Section 5, p. 12):** For `n ≥ 2`, `2 * ι < n - 1`, and any
nonnegative `c0, c1 : Fin ι → Fin (n + 1) → ℚ`, there exists `kStar ∈ {1, ..., n - 1}`
satisfying Eq. (16) for all `i : Fin ι`:
if `c0 i kStar > 0 ∨ c1 i kStar > 0`, then `∑_{k < kStar} c0 i k + ∑_{k > kStar} c1 i k > 0`. -/
theorem pashkovich_lemma10 {n ι : ℕ} (hι : 2 * ι < n - 1)
    (c0 c1 : Fin ι → Fin (n + 1) → ℚ)
    (hc0_nn : ∀ i k, 0 ≤ c0 i k) (hc1_nn : ∀ i k, 0 ≤ c1 i k) :
    ∃ (kStar : ℕ) (_ : 1 ≤ kStar) (hkn : kStar < n),
      ∀ i : Fin ι,
        (0 < c0 i ⟨kStar, by omega⟩ ∨ 0 < c1 i ⟨kStar, by omega⟩) →
        0 < (∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < kStar), c0 i k) +
            (∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => kStar < j.val), c1 i k) := by
  classical
  let rangeK : Finset ℕ := Finset.Ico 1 n
  let bad : Fin ι → Finset ℕ := fun i =>
    rangeK.filter fun k =>
      ∃ hkn : k < n,
        (0 < c0 i ⟨k, by omega⟩ ∨ 0 < c1 i ⟨k, by omega⟩) ∧
        ¬ 0 < (∑ j ∈ Finset.univ.filter (fun r : Fin (n + 1) => r.val < k), c0 i j) +
              (∑ j ∈ Finset.univ.filter (fun r : Fin (n + 1) => k < r.val), c1 i j)
  -- Each `bad i` has cardinality at most `2` (no 3 elements `k₁ < k₂ < k₃` can all lie in `bad i`).
  have hbad_le2 : ∀ i : Fin ι, (bad i).card ≤ 2 := by
    intro i
    by_contra hgt
    have hge3 : 3 ≤ (bad i).card := by omega
    have hne : (bad i).Nonempty := Finset.card_pos.mp (by omega)
    let k1 : ℕ := (bad i).min' hne
    let k3 : ℕ := (bad i).max' hne
    have hk1_mem : k1 ∈ bad i := Finset.min'_mem _ hne
    have hk3_mem : k3 ∈ bad i := Finset.max'_mem _ hne
    have hrem_ne : (((bad i).erase k1).erase k3).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : ((bad i).erase k1).card = (bad i).card - 1 := Finset.card_erase_of_mem hk1_mem
      have h2 : (bad i).card - 2 ≤ (((bad i).erase k1).erase k3).card := by
        have := Finset.card_erase_le (s := (bad i).erase k1) (a := k3)
        by_cases hk3' : k3 ∈ (bad i).erase k1
        · rw [Finset.card_erase_of_mem hk3', h1]; omega
        · rw [Finset.erase_eq_of_notMem hk3', h1]; omega
      omega
    obtain ⟨k2, hk2_rem⟩ := hrem_ne
    have hk2_ne3 : k2 ≠ k3 := (Finset.mem_erase.mp hk2_rem).1
    have hk2_in1 := (Finset.mem_erase.mp hk2_rem).2
    have hk2_ne1 : k2 ≠ k1 := (Finset.mem_erase.mp hk2_in1).1
    have hk2_mem : k2 ∈ bad i := (Finset.mem_erase.mp hk2_in1).2
    have hk12 : k1 < k2 := lt_of_le_of_ne (Finset.min'_le _ k2 hk2_mem) hk2_ne1.symm
    have hk23 : k2 < k3 := lt_of_le_of_ne (Finset.le_max' _ k2 hk2_mem) hk2_ne3
    rcases (Finset.mem_filter.mp hk1_mem).2 with ⟨_, _, hnot1⟩
    rcases (Finset.mem_filter.mp hk2_mem).2 with ⟨hk2n, hc2_pos, _⟩
    rcases (Finset.mem_filter.mp hk3_mem).2 with ⟨_, _, hnot3⟩
    rcases hc2_pos with h0pos | h1pos
    · have hmem : (⟨k2, by omega⟩ : Fin (n + 1)) ∈
          Finset.univ.filter (fun r : Fin (n + 1) => r.val < k3) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk23⟩
      have hs0 : 0 < ∑ j ∈ Finset.univ.filter (fun r : Fin (n + 1) => r.val < k3), c0 i j :=
        lt_of_lt_of_le h0pos (Finset.single_le_sum (fun j _ => hc0_nn i j) hmem)
      have hs1 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun r : Fin (n + 1) => k3 < r.val), c1 i j :=
        Finset.sum_nonneg fun j _ => hc1_nn i j
      exact hnot3 (by linarith)
    · have hmem : (⟨k2, by omega⟩ : Fin (n + 1)) ∈
          Finset.univ.filter (fun r : Fin (n + 1) => k1 < r.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk12⟩
      have hs1 : 0 < ∑ j ∈ Finset.univ.filter (fun r : Fin (n + 1) => k1 < r.val), c1 i j :=
        lt_of_lt_of_le h1pos (Finset.single_le_sum (fun j _ => hc1_nn i j) hmem)
      have hs0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun r : Fin (n + 1) => r.val < k1), c0 i j :=
        Finset.sum_nonneg fun j _ => hc0_nn i j
      exact hnot1 (by linarith)
  let badAll : Finset ℕ := Finset.univ.biUnion bad
  have hbad_lt : badAll.card < rangeK.card := by
    have h1 : badAll.card ≤ ∑ i : Fin ι, (bad i).card := Finset.card_biUnion_le
    have h2 : ∑ i : Fin ι, (bad i).card ≤ ∑ _i : Fin ι, 2 := Finset.sum_le_sum fun i _ => hbad_le2 i
    have h3 : rangeK.card = n - 1 := Nat.card_Ico 1 n
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  have hex : (rangeK \ badAll).Nonempty := by
    rw [← Finset.card_pos]
    have hsub : badAll ⊆ rangeK := fun k hk => by
      rcases Finset.mem_biUnion.mp hk with ⟨i, _, hi⟩
      exact (Finset.mem_filter.mp hi).1
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨kStar, hk⟩ := hex
  have hk_in : kStar ∈ rangeK := (Finset.mem_sdiff.mp hk).1
  have hk_not : kStar ∉ badAll := (Finset.mem_sdiff.mp hk).2
  have hk1 : 1 ≤ kStar := (Finset.mem_Ico.mp hk_in).1
  have hkn : kStar < n := (Finset.mem_Ico.mp hk_in).2
  refine ⟨kStar, hk1, hkn, fun i hpos => ?_⟩
  by_contra hnot
  exact hk_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Finset.mem_filter.mpr ⟨hk_in, hkn, hpos, hnot⟩⟩)

/-- **Erratum `[Pashkovich14-E1]` refutation:** The literal inequality printed in Section 5 of
Pashkovich (2014),
`∑_{1 ≤ v ≤ k*} x_v - ∑_{1 ≤ k ≤ k*} k z_k - ∑_{k* < k ≤ n} k* z_k ≤ 0` (shifting `z_{k+1} ↦ z_k`
and omitting `z_{n+1}`), is **invalid** on `P_card(n)`: for every `n ≥ 2` and `1 ≤ k* < n`, it
evaluates to `+k* > 0` on the vertex `Λ(Finset.univ) ∈ P_card(n)`, and evaluates to `-1` (slack
`+1 ≠ 0`, not `0`) on the empty-set vertex `Λ(∅) ∈ P_card(n)`. -/
theorem pashkovich14_e1_literal_L630_invalid {n kStar : ℕ} (hk1 : 1 ≤ kStar) (hkn : kStar < n) :
    let literalLhs : (Fin (n + (n + 1)) → ℚ) → ℚ := fun xz =>
      (∑ v ∈ Finset.univ.filter (fun u : Fin n => u.val < kStar), xz (Fin.castAdd (n + 1) v)) -
      (∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < kStar),
        ((k.val + 1 : ℕ) : ℚ) * xz (Fin.natAdd n k)) -
      (∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => kStar ≤ j.val ∧ j.val < n),
        (kStar : ℚ) * xz (Fin.natAdd n k))
    literalLhs (cardVertex n Finset.univ) = (kStar : ℚ) ∧
    0 < literalLhs (cardVertex n Finset.univ) ∧
    literalLhs (cardVertex n ∅) = -1 := by
  intro literalLhs
  have hcard_pref : (Finset.univ.filter fun u : Fin n => u.val < kStar).card = kStar :=
    card_filter_val_lt (by omega)
  have huniv : literalLhs (cardVertex n Finset.univ) = (kStar : ℚ) := by
    dsimp only [literalLhs]
    have h1 : ∑ v ∈ Finset.univ.filter (fun u : Fin n => u.val < kStar),
        cardVertex n Finset.univ (Fin.castAdd (n + 1) v) = (kStar : ℚ) := by
      simp [hcard_pref]
    have h2 : ∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < kStar),
        ((k.val + 1 : ℕ) : ℚ) * cardVertex n Finset.univ (Fin.natAdd n k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hklt : k.val < kStar := (Finset.mem_filter.mp hk).2
      have hne : n ≠ k.val := by omega
      simp [hne]
    have h3 : ∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => kStar ≤ j.val ∧ j.val < n),
        (kStar : ℚ) * cardVertex n Finset.univ (Fin.natAdd n k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hklt : k.val < n := (Finset.mem_filter.mp hk).2.2
      have hne : n ≠ k.val := by omega
      simp [hne]
    rw [h1, h2, h3]; ring
  have hempty : literalLhs (cardVertex n ∅) = -1 := by
    dsimp only [literalLhs]
    have h1 : ∑ v ∈ Finset.univ.filter (fun u : Fin n => u.val < kStar),
        cardVertex n ∅ (Fin.castAdd (n + 1) v) = 0 := by simp
    have h2 : ∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < kStar),
        ((k.val + 1 : ℕ) : ℚ) * cardVertex n ∅ (Fin.natAdd n k) = 1 := by
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro k _ hne; have h0 : (0 : ℕ) ≠ k.val := fun h => hne (Fin.ext h.symm); simp [h0]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩) h
    have h3 : ∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => kStar ≤ j.val ∧ j.val < n),
        (kStar : ℚ) * cardVertex n ∅ (Fin.natAdd n k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkge : kStar ≤ k.val := (Finset.mem_filter.mp hk).2.1
      have hne : (0 : ℕ) ≠ k.val := by omega
      simp [hne]
    rw [h1, h2, h3]; ring
  exact ⟨huniv, by rw [huniv]; exact Nat.cast_pos.mpr (by omega), hempty⟩

/-- **Erratum `[Pashkovich14-E2]` refutation:** The literal intersection `[k* - 1] ∩ {k* + 1}`
printed in Section 5 of Pashkovich (2014) is empty for every `1 ≤ k* < n`, and on `∅` the
repaired Eq. (2) slack vanishes (`0`), collapsing Eq. (6) to `0 ≮ 0`. -/
theorem pashkovich14_e2_literal_inter_empty {n kStar : ℕ} (hk1 : 1 ≤ kStar) (hkn : kStar < n) :
    let litW : Finset (Fin n) :=
      (Finset.univ.filter fun u : Fin n => u.val < kStar - 1) ∩ {⟨kStar, hkn⟩}
    let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u.val < kStar
    litW = ∅ ∧ -(cardEq2Coeffs n S ⬝ᵥ cardVertex n litW) = 0 := by
  intro litW S
  have hemp : litW = ∅ := by
    ext u
    simp only [litW, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro hlt heq
    subst heq; dsimp only at hlt; omega
  refine ⟨hemp, ?_⟩
  rw [hemp, cardEq2Coeffs_dot_vertex]; simp

/-- **`Theorem 9` (subspace-extension form, Pashkovich Section 5, p. 11–13, repaired per
`[Pashkovich14-E1..E2]`):** For every `n ≥ 9` and `2 * d < n * (n - 1)`, there exists NO
`S_n`-coordinate-symmetric subspace extension of `P_card(n)` in ambient dimension `d`. -/
theorem pashkovich_theorem9_subspace {n d : ℕ} (hn : 9 ≤ n) (hd : 2 * d < n * (n - 1)) :
    ¬ Nonempty (CoordSymSubspaceExtension (Perm (Fin n))
      (cardPolytopeVerts n) (cardPolytope n) d) := by
  classical
  rintro ⟨E⟩
  have hXP : cardPolytopeVerts n ⊆ cardPolytope n := subset_convexHull ℚ _
  obtain ⟨s⟩ := exists_coordSymSection (cardPolytopeVerts_inv (n := n)) hXP E
  obtain ⟨part, heq10, heq11⟩ := pashkovich_theorem6 hn hd (cardPolytopeVerts_inv (n := n))
    (fun _ hx => cardPolytopeVerts_binary hx) s
  have hι : 2 * part.iota < n - 1 := part.two_mul_iota_lt hd
  -- Standard prefix sets `W_k = {v : Fin n | v.val < k}` (`0 ≤ k ≤ n`) with `W_k.card = k`.
  let Wpref : Fin (n + 1) → Finset (Fin n) := fun k =>
    Finset.univ.filter fun v : Fin n => v.val < k.val
  have hWpref_card : ∀ k : Fin (n + 1), (Wpref k).card = k.val := fun k =>
    card_filter_val_lt (Nat.lt_succ_iff.mp k.isLt)
  -- Define `c0 i k`, `c1 i k`, `cb b k` via canonical representatives `Wpref k`.
  let vOut : Fin (n + 1) → Fin n := fun k =>
    if h : k.val < n then ⟨k.val, h⟩ else ⟨0, by omega⟩
  let vIn : Fin (n + 1) → Fin n := fun _ => ⟨0, by omega⟩
  let c0 : Fin part.iota → Fin (n + 1) → ℚ := fun i k =>
    if k.val < n then s.toFun ⟨cardVertex n (Wpref k), ⟨Wpref k, rfl⟩⟩ (part.a i (vOut k)) else 0
  let c1 : Fin part.iota → Fin (n + 1) → ℚ := fun i k =>
    if 0 < k.val then s.toFun ⟨cardVertex n (Wpref k), ⟨Wpref k, rfl⟩⟩ (part.a i (vIn k)) else 0
  let cb : Fin d → Fin (n + 1) → ℚ := fun b k =>
    s.toFun ⟨cardVertex n (Wpref k), ⟨Wpref k, rfl⟩⟩ b
  have hc0_nn : ∀ i k, 0 ≤ c0 i k := fun i k => by
    dsimp only [c0]; split_ifs; exact (s.mem_Q _).2 _; exact le_rfl
  have hc1_nn : ∀ i k, 0 ≤ c1 i k := fun i k => by
    dsimp only [c1]; split_ifs; exact (s.mem_Q _).2 _; exact le_rfl
  have hcb_nn : ∀ b k, 0 ≤ cb b k := fun b k => (s.mem_Q _).2 b
  -- Show `s_{b}(Λ(W)) = cb b |W|` and `s_{a_{i,v}}(Λ(W)) = c0/c1 i |W|` using `alternating_exists_smul_finset_eq`!
  have halt_img : ∀ (W : Finset (Fin n)) (k : Fin (n + 1)), W.card = k.val →
      ∃ π : alternatingGroup (Fin n), (Wpref k).image π.val = W := by
    intro W k hWc
    obtain ⟨π, hπimg⟩ := alternating_exists_smul_finset_eq (n := n) (by omega)
      (Wpref k) W (by rw [hWpref_card k, hWc])
    refine ⟨π, ?_⟩
    ext v
    have h := Set.ext_iff.mp hπimg v
    simpa [Set.mem_smul_set, Finset.mem_image, Subgroup.smul_def, Equiv.Perm.smul_def] using h
  have hs_b_eq : ∀ b ∈ part.B, ∀ (W : Finset (Fin n)) (k : Fin (n + 1)), W.card = k.val →
      s.toFun ⟨cardVertex n W, ⟨W, rfl⟩⟩ b = cb b k := by
    intro b hb W k hWc
    obtain ⟨π, himg⟩ := halt_img W k hWc
    have hact : cardVertex n W = permFirstN (m := n + 1) π.val (cardVertex n (Wpref k)) := by
      rw [permFirstN_cardVertex, himg]
    exact heq11 ⟨cardVertex n W, ⟨W, rfl⟩⟩ ⟨cardVertex n (Wpref k), ⟨Wpref k, rfl⟩⟩ b hb ⟨π, hact⟩
  have hs_a_out : ∀ (i : Fin part.iota) (W : Finset (Fin n)) (k : Fin (n + 1)) (v : Fin n),
      W.card = k.val → v ∉ W →
      s.toFun ⟨cardVertex n W, ⟨W, rfl⟩⟩ (part.a i v) = c0 i k := by
    intro i W k v hWc hv_not
    have hklt : k.val < n := by
      have h1 : W.card < (Finset.univ : Finset (Fin n)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ W, fun heq => hv_not (heq.symm ▸ Finset.mem_univ v)⟩)
      simpa [hWc] using h1
    obtain ⟨π, himg⟩ := halt_img W k hWc
    have hact : cardVertex n W = permFirstN (m := n + 1) π.val (cardVertex n (Wpref k)) := by
      rw [permFirstN_cardVertex, himg]
    have hsub : (⟨cardVertex n W, ⟨W, rfl⟩⟩ : cardPolytopeVerts n) =
        ⟨permFirstN (m := n + 1) π.val (cardVertex n (Wpref k)),
          cardPolytopeVerts_inv π.val ⟨Wpref k, rfl⟩⟩ := Subtype.ext hact
    rw [hsub, part.eq9_a i v ⟨cardVertex n (Wpref k), ⟨Wpref k, rfl⟩⟩ π]
    have hinv_not : π.val⁻¹ v ∉ Wpref k := fun hm =>
      hv_not (by
        have h1 : π.val (π.val⁻¹ v) ∈ (Wpref k).image π.val :=
          Finset.mem_image.mpr ⟨π.val⁻¹ v, hm, rfl⟩
        rw [perm_apply_inv, himg] at h1; exact h1)
    have hvOut_not : vOut k ∉ Wpref k := by simp [vOut, hklt, Wpref]
    have hsame_coord : cardVertex n (Wpref k) (Fin.castAdd (n + 1) (π.val⁻¹ v)) =
        cardVertex n (Wpref k) (Fin.castAdd (n + 1) (vOut k)) := by
      simp only [cardVertex_castAdd, hinv_not, hvOut_not, ↓reduceIte]
    rw [heq10 ⟨cardVertex n (Wpref k), ⟨Wpref k, rfl⟩⟩ i (π.val⁻¹ v) (vOut k) hsame_coord]
    simp only [c0, hklt, ↓reduceIte]
  have hs_a_in : ∀ (i : Fin part.iota) (W : Finset (Fin n)) (k : Fin (n + 1)) (v : Fin n),
      W.card = k.val → v ∈ W →
      s.toFun ⟨cardVertex n W, ⟨W, rfl⟩⟩ (part.a i v) = c1 i k := by
    intro i W k v hWc hv_in
    have hkpos : 0 < k.val := by rw [← hWc]; exact Finset.card_pos.mpr ⟨v, hv_in⟩
    obtain ⟨π, himg⟩ := halt_img W k hWc
    have hact : cardVertex n W = permFirstN (m := n + 1) π.val (cardVertex n (Wpref k)) := by
      rw [permFirstN_cardVertex, himg]
    have hsub : (⟨cardVertex n W, ⟨W, rfl⟩⟩ : cardPolytopeVerts n) =
        ⟨permFirstN (m := n + 1) π.val (cardVertex n (Wpref k)),
          cardPolytopeVerts_inv π.val ⟨Wpref k, rfl⟩⟩ := Subtype.ext hact
    rw [hsub, part.eq9_a i v ⟨cardVertex n (Wpref k), ⟨Wpref k, rfl⟩⟩ π]
    have hinv_in : π.val⁻¹ v ∈ Wpref k := by
      rw [← himg] at hv_in
      rcases Finset.mem_image.mp hv_in with ⟨u, hu, heq⟩
      have : π.val⁻¹ v = u := by rw [← heq, perm_inv_apply]
      rwa [this]
    have hvIn_in : vIn k ∈ Wpref k := by simp [vIn, Wpref, hkpos]
    have hsame_coord : cardVertex n (Wpref k) (Fin.castAdd (n + 1) (π.val⁻¹ v)) =
        cardVertex n (Wpref k) (Fin.castAdd (n + 1) (vIn k)) := by
      simp only [cardVertex_castAdd, hinv_in, hvIn_in, ↓reduceIte]
    rw [heq10 ⟨cardVertex n (Wpref k), ⟨Wpref k, rfl⟩⟩ i (π.val⁻¹ v) (vIn k) hsame_coord]
    simp only [c1, hkpos, ↓reduceIte]
  -- Apply `Lemma 10` to choose `kStar ∈ {1, ..., n - 1}`.
  obtain ⟨kStar, hk1, hkn, hkStar_prop⟩ :=
    pashkovich_lemma10 hι c0 c1 hc0_nn hc1_nn
  let kFin : Fin (n + 1) := ⟨kStar, by omega⟩
  -- Define explicit positive `ε > 0` satisfying Eq. (18) for all `i : Fin part.iota`.
  let Nval : Fin part.iota → ℚ := fun i =>
    (∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < kStar), c0 i k) +
    (∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => kStar < j.val), c1 i k)
  let cands0 : Finset ℚ :=
    (Finset.univ.filter fun i : Fin part.iota => 0 < c0 i kFin).image fun i => Nval i / c0 i kFin
  let cands1 : Finset ℚ :=
    (Finset.univ.filter fun i : Fin part.iota => 0 < c1 i kFin).image fun i => Nval i / c1 i kFin
  let cands : Finset ℚ := insert 1 (cands0 ∪ cands1)
  have hcands_ne : cands.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let eps : ℚ := cands.min' hcands_ne
  have heps_pos : 0 < eps := by
    rw [Finset.lt_min'_iff]
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · norm_num
    · rcases Finset.mem_union.mp hq' with h0 | h1
      · rcases Finset.mem_image.mp h0 with ⟨i, hi, rfl⟩
        have hpos : 0 < c0 i kFin := (Finset.mem_filter.mp hi).2
        exact div_pos (hkStar_prop i (Or.inl hpos)) hpos
      · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
        have hpos : 0 < c1 i kFin := (Finset.mem_filter.mp hi).2
        exact div_pos (hkStar_prop i (Or.inr hpos)) hpos
  -- Repaired witness subset `Wstar = [k* - 1] ∪ {k*}` (`[k* - 1] ∪ {k* + 1}` in 1-based).
  let Wstar : Finset (Fin n) :=
    insert ⟨kStar, hkn⟩ (Finset.univ.filter fun u : Fin n => u.val < kStar - 1)
  have hWstar_card : Wstar.card = kStar := by
    have hnot : (⟨kStar, hkn⟩ : Fin n) ∉
        Finset.univ.filter (fun u : Fin n => u.val < kStar - 1) := by simp
    rw [Finset.card_insert_of_notMem hnot]
    have hprev := hWpref_card ⟨kStar - 1, by omega⟩
    dsimp only [Wpref] at hprev
    omega
  have hWstar_ne_pref : ∀ k : Fin (n + 1), Wstar ≠ Wpref k := fun k heq => by
    have hmem : (⟨kStar, hkn⟩ : Fin n) ∈ Wpref k := heq ▸ Finset.mem_insert_self _ _
    have hlt : kStar < k.val := (Finset.mem_filter.mp hmem).2
    have hnot : (⟨kStar - 1, by omega⟩ : Fin n) ∉ Wstar := by
      simp [Wstar, Fin.ext_iff]; omega
    have hmem2 : (⟨kStar - 1, by omega⟩ : Fin n) ∈ Wpref k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    exact hnot (heq.symm ▸ hmem2)
  -- Finite vertex set `X_fin` (`n + 2` vertices: `Wpref 0..n` plus `Wstar`) and weights `lam`.
  let X_pref : Finset (Fin (n + (n + 1)) → ℚ) := Finset.univ.image (fun k : Fin (n + 1) => cardVertex n (Wpref k))
  let X_fin : Finset (Fin (n + (n + 1)) → ℚ) := insert (cardVertex n Wstar) X_pref
  have hWstar_notMem_pref : cardVertex n Wstar ∉ X_pref := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
    exact hWstar_ne_pref k (cardVertex_injective n hk.symm)
  have hpref_inj : Function.Injective (fun k : Fin (n + 1) => cardVertex n (Wpref k)) := by
    intro k₁ k₂ heq
    have hW := cardVertex_injective n heq
    have h1 := hWpref_card k₁; have h2 := hWpref_card k₂
    rw [hW] at h1; exact Fin.ext (h1.symm.trans h2)
  let sExt : (Fin (n + (n + 1)) → ℚ) → Fin d → ℚ := fun x =>
    if h : x ∈ cardPolytopeVerts n then s.toFun ⟨x, h⟩ else 0
  let lam : (Fin (n + (n + 1)) → ℚ) → ℚ := fun x =>
    if x = cardVertex n Wstar then -eps
    else if x = cardVertex n (Wpref kFin) then 1 + eps
    else 1
  have hsum_split : ∀ g : (Fin (n + (n + 1)) → ℚ) → ℚ,
      ∑ x ∈ X_fin, g x * lam x =
        (∑ k : Fin (n + 1), g (cardVertex n (Wpref k))) +
        eps * g (cardVertex n (Wpref kFin)) - eps * g (cardVertex n Wstar) := by
    intro g
    rw [Finset.sum_insert hWstar_notMem_pref, Finset.sum_image (fun _ _ _ _ h => hpref_inj h)]
    have hstar : g (cardVertex n Wstar) * lam (cardVertex n Wstar) =
        -eps * g (cardVertex n Wstar) := by simp [lam]; ring
    rw [hstar]
    have hpref : ∑ k : Fin (n + 1), g (cardVertex n (Wpref k)) * lam (cardVertex n (Wpref k)) =
        (∑ k : Fin (n + 1), g (cardVertex n (Wpref k))) + eps * g (cardVertex n (Wpref kFin)) := by
      have hterm : ∀ k : Fin (n + 1),
          g (cardVertex n (Wpref k)) * lam (cardVertex n (Wpref k)) =
            g (cardVertex n (Wpref k)) +
              if k = kFin then eps * g (cardVertex n (Wpref kFin)) else 0 := fun k => by
        have hne_star : cardVertex n (Wpref k) ≠ cardVertex n Wstar := fun h =>
          hWstar_ne_pref k (cardVertex_injective n h.symm)
        dsimp only [lam]
        simp only [hne_star, ↓reduceIte]
        by_cases hk : k = kFin
        · subst hk; simp; ring
        · have hne_k : cardVertex n (Wpref k) ≠ cardVertex n (Wpref kFin) := fun h =>
            hk (hpref_inj h)
          simp [hk, hne_k]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    rw [hpref]; ring
  have hsum_lam_nn : 0 ≤ ∑ x ∈ X_fin, lam x := by
    have h := hsum_split (fun _ => 1)
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h
    rw [h]; linarith
  have hsExt_vert : ∀ W : Finset (Fin n), sExt (cardVertex n W) =
      s.toFun ⟨cardVertex n W, ⟨W, rfl⟩⟩ := fun W => by
    have hm : cardVertex n W ∈ cardPolytopeVerts n := ⟨W, rfl⟩
    dsimp only [sExt]; split_ifs; rfl
  have hdisj_k : Disjoint
      (Finset.univ.filter fun j : Fin (n + 1) => j.val < kStar)
      (Finset.univ.filter fun j : Fin (n + 1) => kStar < j.val) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion_k : Finset.univ.erase kFin =
      (Finset.univ.filter fun j : Fin (n + 1) => j.val < kStar) ∪
      (Finset.univ.filter fun j : Fin (n + 1) => kStar < j.val) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
      Finset.mem_filter, kFin, ne_eq, Fin.ext_iff]
    omega
  have heq5 : ∀ j : Fin d, 0 ≤ ∑ x ∈ X_fin, sExt x j * lam x := by
    intro j
    rw [hsum_split (fun x => sExt x j)]
    simp_rw [hsExt_vert]
    rcases part.cover j with hjB | ⟨i, t, rfl⟩
    · have h1 : ∀ k : Fin (n + 1), s.toFun ⟨cardVertex n (Wpref k), ⟨Wpref k, rfl⟩⟩ j = cb j k :=
        fun _ => rfl
      have h2 : s.toFun ⟨cardVertex n Wstar, ⟨Wstar, rfl⟩⟩ j = cb j kFin :=
        hs_b_eq j hjB Wstar kFin hWstar_card
      simp_rw [h1, h2]
      have hcancel : (∑ k : Fin (n + 1), cb j k) + eps * cb j kFin - eps * cb j kFin =
          ∑ k : Fin (n + 1), cb j k := by ring
      rw [hcancel]
      exact Finset.sum_nonneg fun k _ => hcb_nn j k
    · have hpref_val : ∀ k : Fin (n + 1),
          s.toFun ⟨cardVertex n (Wpref k), ⟨Wpref k, rfl⟩⟩ (part.a i t) =
            if t.val < k.val then c1 i k else c0 i k := fun k => by
        by_cases ht : t.val < k.val
        · simp only [ht, ↓reduceIte]
          exact hs_a_in i (Wpref k) k t (hWpref_card k)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
        · simp only [ht, ↓reduceIte]
          exact hs_a_out i (Wpref k) k t (hWpref_card k) (by simp [Wpref, ht])
      have hstar_val : s.toFun ⟨cardVertex n Wstar, ⟨Wstar, rfl⟩⟩ (part.a i t) =
          if t.val < kStar - 1 ∨ t.val = kStar then c1 i kFin else c0 i kFin := by
        have hmem_iff : t ∈ Wstar ↔ t.val < kStar - 1 ∨ t.val = kStar := by
          simp only [Wstar, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.ext_iff]
          tauto
        by_cases hm : t.val < kStar - 1 ∨ t.val = kStar
        · simp only [hm, ↓reduceIte]; exact hs_a_in i Wstar kFin t hWstar_card (hmem_iff.mpr hm)
        · simp only [hm, ↓reduceIte]
          exact hs_a_out i Wstar kFin t hWstar_card (fun h => hm (hmem_iff.mp h))
      simp_rw [hpref_val, hstar_val]
      have hsum_er_eq : ∀ (hbound : t.val = kStar - 1 ∨ t.val = kStar),
          ∑ k ∈ Finset.univ.erase kFin, (if t.val < k.val then c1 i k else c0 i k) = Nval i := by
        intro hbound
        rw [hunion_k, Finset.sum_union hdisj_k]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjlt : j.val < kStar := (Finset.mem_filter.mp hj).2
          have hnot : ¬ t.val < j.val := by omega
          simp only [hnot, ↓reduceIte]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjgt : kStar < j.val := (Finset.mem_filter.mp hj).2
          have hlt : t.val < j.val := by omega
          simp only [hlt, ↓reduceIte]
      by_cases ht1 : t.val = kStar - 1
      · have hlt_k : t.val < kFin.val := by dsimp [kFin]; omega
        have hnot_star : ¬ (t.val < kStar - 1 ∨ t.val = kStar) := by omega
        simp only [hlt_k, hnot_star, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kFin),
          show (if t.val < kFin.val then c1 i kFin else c0 i kFin) = c1 i kFin from by
            simp only [hlt_k, ↓reduceIte],
          hsum_er_eq (Or.inl ht1)]
        by_cases hc0pos : 0 < c0 i kFin
        · have heps_le : eps ≤ Nval i / c0 i kFin :=
            Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc0pos⟩, rfl⟩)))
          have hmul : eps * c0 i kFin ≤ Nval i := (le_div_iff₀ hc0pos).mp heps_le
          have hc1nn := hc1_nn i kFin
          nlinarith
        · have hc00 : c0 i kFin = 0 := le_antisymm (not_lt.mp hc0pos) (hc0_nn i kFin)
          have hNnn : 0 ≤ Nval i := add_nonneg (Finset.sum_nonneg fun k _ => hc0_nn i k)
            (Finset.sum_nonneg fun k _ => hc1_nn i k)
          have hc1nn := hc1_nn i kFin
          nlinarith
      · by_cases ht2 : t.val = kStar
        · have hnot_k : ¬ t.val < kFin.val := by dsimp [kFin]; omega
          have hstar_yes : t.val < kStar - 1 ∨ t.val = kStar := Or.inr ht2
          simp only [hnot_k, hstar_yes, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kFin),
            show (if t.val < kFin.val then c1 i kFin else c0 i kFin) = c0 i kFin from by
              simp only [hnot_k, ↓reduceIte],
            hsum_er_eq (Or.inr ht2)]
          by_cases hc1pos : 0 < c1 i kFin
          · have heps_le : eps ≤ Nval i / c1 i kFin :=
              Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc1pos⟩, rfl⟩)))
            have hmul : eps * c1 i kFin ≤ Nval i := (le_div_iff₀ hc1pos).mp heps_le
            have hc0nn := hc0_nn i kFin
            nlinarith
          · have hc10 : c1 i kFin = 0 := le_antisymm (not_lt.mp hc1pos) (hc1_nn i kFin)
            have hNnn : 0 ≤ Nval i := add_nonneg (Finset.sum_nonneg fun k _ => hc0_nn i k)
              (Finset.sum_nonneg fun k _ => hc1_nn i k)
            have hc0nn := hc0_nn i kFin
            nlinarith
        · have hiff : (t.val < kFin.val) ↔ (t.val < kStar - 1 ∨ t.val = kStar) := by
            dsimp [kFin]; omega
          have hsame : (if t.val < kFin.val then c1 i kFin else c0 i kFin) =
              (if t.val < kStar - 1 ∨ t.val = kStar then c1 i kFin else c0 i kFin) :=
            if_congr hiff rfl rfl
          rw [hsame, add_sub_cancel_right]
          exact Finset.sum_nonneg fun k _ => by split_ifs; exact hc1_nn i k; exact hc0_nn i k
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u.val < kStar
  have hS_card : S.card = kStar := hWpref_card kFin
  have hnonneg : 0 ≤ ∑ x ∈ X_fin, (0 - cardEq2Coeffs n S ⬝ᵥ x) * lam x := by
    refine farkas_eq5_eq6_unsat_of_sum_nonneg E.toSubspaceExtension X_fin sExt ?_ ?_
      (cardEq2Coeffs n S) 0 (fun x hx => cardPolytope_valid_eq2 S hx) lam hsum_lam_nn heq5
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rw [hsExt_vert]; exact s.mem_Q ⟨cardVertex n Wstar, ⟨Wstar, rfl⟩⟩
      · rcases Finset.mem_image.mp hx' with ⟨k, _, rfl⟩
        rw [hsExt_vert]; exact s.mem_Q ⟨cardVertex n (Wpref k), ⟨Wpref k, rfl⟩⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rw [hsExt_vert]; exact s.proj_eq ⟨cardVertex n Wstar, ⟨Wstar, rfl⟩⟩
      · rcases Finset.mem_image.mp hx' with ⟨k, _, rfl⟩
        rw [hsExt_vert]; exact s.proj_eq ⟨cardVertex n (Wpref k), ⟨Wpref k, rfl⟩⟩
  -- Evaluate Eq. (6) explicitly: `0 + 0 - eps * 1 = -eps < 0`!
  have hslack_pref : ∀ k : Fin (n + 1), 0 - cardEq2Coeffs n S ⬝ᵥ cardVertex n (Wpref k) = 0 := by
    intro k
    rw [cardEq2Coeffs_dot_vertex, hWpref_card k, hS_card]
    have hinter : Wpref k ∩ S = Wpref ⟨min k.val kStar, by omega⟩ := by
      ext v; simp [Wpref, S, lt_min_iff]
    rw [hinter, hWpref_card ⟨min k.val kStar, by omega⟩]; simp
  have hslack_star : 0 - cardEq2Coeffs n S ⬝ᵥ cardVertex n Wstar = 1 := by
    rw [cardEq2Coeffs_dot_vertex, hWstar_card, hS_card, min_self]
    have hinter : Wstar ∩ S = Wpref ⟨kStar - 1, by omega⟩ := by
      ext v
      simp only [Wstar, S, Wpref, Finset.mem_inter, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    rw [hinter, hWpref_card ⟨kStar - 1, by omega⟩]
    have hcast : ((kStar - 1 : ℕ) : ℚ) + 1 = (kStar : ℚ) := by
      have : (kStar - 1) + 1 = kStar := by omega
      exact_mod_cast this
    linarith
  rw [hsum_split (fun x => 0 - cardEq2Coeffs n S ⬝ᵥ x)] at hnonneg
  simp only [hslack_pref, hslack_star, Finset.sum_const_zero, mul_zero, mul_one, add_zero,
    zero_sub] at hnonneg
  linarith

/-- **`Theorem 9` (full symmetric-extension form, Pashkovich Section 5, p. 11):** For every
`n ≥ 9` and `2 * f < n * (n - 1)`, there exists NO `S_n`-symmetric extension of `P_card(n)`
with `f` facets. Derived cleanly from `lemma2_symExtension_to_coordSymSubspace` and
`pashkovich_theorem9_subspace`. -/
theorem pashkovich_theorem9_symExtension {n d f : ℕ} (hn : 9 ≤ n) (hf : 2 * f < n * (n - 1)) :
    ¬ Nonempty (SymExtension (Perm (Fin n)) (cardPolytopeVerts n) (cardPolytope n) d f) := by
  rintro ⟨E⟩
  have hP_nontriv : ∃ x₁ ∈ cardPolytope n, ∃ x₂ ∈ cardPolytope n, x₁ ≠ x₂ := by
    refine ⟨cardVertex n ∅, subset_convexHull ℚ _ ⟨∅, rfl⟩,
      cardVertex n Finset.univ, subset_convexHull ℚ _ ⟨Finset.univ, rfl⟩, ?_⟩
    intro heq
    have hW := cardVertex_injective n heq
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := hW ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ h0
  exact pashkovich_theorem9_subspace hn hf (lemma2_symExtension_to_coordSymSubspace E hP_nontriv)

end CardPolytopeSymLB

end PNP.Pashkovich14PermutahedronAndCardLBTheorem
