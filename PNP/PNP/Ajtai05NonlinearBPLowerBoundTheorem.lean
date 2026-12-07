/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ajtai05BooleanBPCore
import PNP.Ajtai05RamseyRectangleCore
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Ajtai's Non-Linear Time Lower Bound for Deterministic Boolean Branching Programs

This module proves the main time-space lower bounds of Miklós Ajtai (*A Non-linear Time Lower
Bound for Boolean Branching Programs*, *Theory of Computing* 1(1):149–176, 2005,
`doi:10.4086/toc.2005.v001a008`, preliminary version FOCS 1999):

1. **Multi-Scale Hankel Matrix Rigidity over $\mathbb{F}_2$ (`Section 1`):**
   - `ajtai05_sumset_square_sub` (Ajtai 2005, Lemma 4.3): any two $t^2$-element subsets of $\mathbb{N}$
     contain $t$-element subsets whose sumset has full cardinality $t^2$.
   - `ajtai05_hankel_enlarge_rank_contradiction` (Lemma 4.5) and `ajtai05_hankel_blocks_rank_count`
     (Lemma 4.7): counting Hankel matrices of low submatrix rank via block-diagonal enlargement.
   - `ajtai05_exists_rigid_hankel_matrix` (Theorem 4.2 & Lemma 3.7): uniform existence of a single
     Hankel generator `h : Fin (n + n) → ZMod 2` such that every `q × q` submatrix at every scale
     `r_scale ≥ 1` with `n ≤ q * 2 ^ r_scale` has `ZMod 2`-rank at least
     `q / (8192 * (r_scale + 16) ^ 2)`.
2. **Upper-Triangular Hankel Quadratic Form & Monochromatic Rectangle Impossibility (`Section 2`):**
   - `hankelQuadForm`: Boolean quadratic form `∑_{i < j} h(i + j) · x_i · x_j (mod 2)`.
   - `hankelQuadForm_on_ordered_rect`: on any strictly ordered `EmbeddedRect n` (`W₁ < W₂`),
     `hankelQuadForm h` decomposes as the exact `W₁ × W₂` bilinear form plus unary terms in `η₁`
     and `η₂` plus a constant.
   - `ajtai05_ordered_rect_impossible_for_rigid_hankel` and
     `ajtai05_hankel_quadform_linear_time_exp_size_lb`: combining BRS bilinear non-constancy with
     embedded-rectangle extraction yields `2 ^ (n / ajtai05SizeExpDiv k) < B.size` for every
     length-`k * n` deterministic Boolean branching program computing `hankelQuadForm h`.
3. **Explicit Polynomial-Time Boolean Function `hankelEval` & Matching Upper Bounds (`Section 3`):**
   - `hankelEval m : Input (3 * m) → Bool`: completely explicit, uniform, constructive polynomial-time
     Boolean function taking `x` (`m` bits) and a Hankel generator `h` (`2 * m` bits) and outputting
     `hankelQuadForm h x`.
   - `ajtai05_linear_time_exp_size_lb`: for every constant `k ≥ 1` and `m ≥ ajtai05MinN (3 * k)`,
     every `BoolBP (3 * m)` computing `hankelEval m` in length `≤ k * (3 * m)` requires size
     `> 2 ^ (m / ajtai05SizeExpDiv (3 * k))`.
   - `ajtai05_superlinear_time_lb_for_poly_size`: every polynomial-size `BoolBP (3 * m)` computing
     `hankelEval m` requires superlinear length `T > k * (3 * m)` for every fixed `k ≥ 1` and all
     sufficiently large `m`.
   - `ajtai05_time_space_tradeoff_boolean` and `ajtai05_read_once_exp_size_lb` (`k = 1` specialization).
   - Matching upper bounds: `hankelEval_poly_size_quadratic_time_bp` (explicit width-4, length-`3 * m²`,
     size-`12 * m² + 4` deterministic Boolean BP computing `hankelEval m`) and
     `hankelEval_linear_time_exp_size_bp` (explicit length-`3 * m`, size-`2 ^ (3 * m + 1)` decision-tree
     Boolean BP).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace PNP.Ajtai05NonlinearBPLowerBoundTheorem

open scoped BigOperators
open PNP.Ajtai05BooleanBPCore
open PNP.Ajtai05RamseyRectangleCore

/-! ## Section 1: Multi-Scale Hankel Matrix Rigidity over `ZMod 2` -/

/-- **Ajtai's Sumset-Square Lemma (Ajtai 2005, Lemma 4.3):**
For any `t > 0` and any `U, V : Finset Nat` with `U.card = t * t` and `V.card = t * t`, there
exist `t`-element subsets `U' ⊆ U` and `V' ⊆ V` whose sumset `(U' ×ˢ V').image (· + ·)` has
full cardinality `t * t` (all `t^2` pairwise sums are distinct). -/
theorem ajtai05_sumset_square_sub {t : Nat} (ht : 0 < t)
    (U V : Finset Nat) (hU : U.card = t * t) (hV : V.card = t * t) :
    ∃ U' ⊆ U, ∃ V' ⊆ V,
      U'.card = t ∧ V'.card = t ∧
      ((U' ×ˢ V').image (fun p => p.1 + p.2)).card = t * t := by
  let uEmb : Fin (t * t) ↪o Nat := U.orderEmbOfFin hU
  let vEmb : Fin (t * t) ↪o Nat := V.orderEmbOfFin hV
  have htt : t ≤ t * t := Nat.le_mul_of_pos_right t ht
  have hwin_pos : 0 < t * t - t + 1 := by omega
  let winIdx : Finset (Fin (t * t - t + 1)) := Finset.univ
  have hwin_ne : winIdx.Nonempty := ⟨⟨0, hwin_pos⟩, Finset.mem_univ _⟩
  let uGap : Fin (t * t - t + 1) → Nat := fun i =>
    uEmb ⟨i.val + t - 1, by omega⟩ - uEmb ⟨i.val, by omega⟩
  let vGap : Fin (t * t - t + 1) → Nat := fun i =>
    vEmb ⟨i.val + t - 1, by omega⟩ - vEmb ⟨i.val, by omega⟩
  obtain ⟨iu, _, hiu_min⟩ := Finset.exists_min_image winIdx uGap hwin_ne
  obtain ⟨iv, _, hiv_min⟩ := Finset.exists_min_image winIdx vGap hwin_ne
  have hbuild : ∀ (A B : Finset Nat) (hA : A.card = t * t) (hB : B.card = t * t)
      (aEmb : Fin (t * t) ↪o Nat) (bEmb : Fin (t * t) ↪o Nat)
      (haEmb : aEmb = A.orderEmbOfFin hA) (hbEmb : bEmb = B.orderEmbOfFin hB)
      (s : Fin (t * t - t + 1)),
      (∀ i : Fin (t * t - t + 1),
        aEmb ⟨s.val + t - 1, by omega⟩ - aEmb ⟨s.val, by omega⟩ ≤
          bEmb ⟨i.val + t - 1, by omega⟩ - bEmb ⟨i.val, by omega⟩) →
      ∃ A' ⊆ A, ∃ B' ⊆ B,
        A'.card = t ∧ B'.card = t ∧
        ((A' ×ˢ B').image (fun p => p.1 + p.2)).card = t * t := by
    intro A B hA hB aEmb bEmb haEmb hbEmb s hle
    let fA : Fin t → Nat := fun j => aEmb ⟨s.val + j.val, by omega⟩
    let fB : Fin t → Nat := fun j => bEmb ⟨j.val * t, by
      have hj := j.isLt
      have : j.val * t + t ≤ t * t := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right t (Nat.succ_le_of_lt hj)
      omega⟩
    have hfA_inj : Function.Injective fA := by
      intro j₁ j₂ heq
      have h1 := aEmb.injective heq
      exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
    have hfB_inj : Function.Injective fB := by
      intro j₁ j₂ heq
      have h1 := bEmb.injective heq
      have h2 : j₁.val * t = j₂.val * t := by simpa using congrArg Fin.val h1
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right ht h2)
    let A' := (Finset.univ : Finset (Fin t)).image fA
    let B' := (Finset.univ : Finset (Fin t)).image fB
    have hA'sub : A' ⊆ A := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      dsimp only [fA]
      rw [haEmb]
      exact Finset.orderEmbOfFin_mem A hA _
    have hB'sub : B' ⊆ B := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      dsimp only [fB]
      rw [hbEmb]
      exact Finset.orderEmbOfFin_mem B hB _
    have hA'card : A'.card = t := by
      rw [Finset.card_image_of_injective _ hfA_inj]
      simp
    have hB'card : B'.card = t := by
      rw [Finset.card_image_of_injective _ hfB_inj]
      simp
    have hsum_inj :
        Set.InjOn (fun p : Nat × Nat => p.1 + p.2) ((A' ×ˢ B' : Finset (Nat × Nat)) : Set (Nat × Nat)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp ha1
      obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp hb1
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp ha2
      obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hb2
      have hgap_a : ∀ a₁ a₂ : Fin t, fA a₁ ≤ fA a₂ →
          fA a₂ - fA a₁ ≤ aEmb ⟨s.val + t - 1, by omega⟩ - aEmb ⟨s.val, by omega⟩ := by
        intro a₁ a₂ _
        have hlo : aEmb ⟨s.val, by omega⟩ ≤ fA a₁ :=
          aEmb.monotone (show (⟨s.val, by omega⟩ : Fin (t * t)) ≤ ⟨s.val + a₁.val, by omega⟩ by
            exact Fin.mk_le_mk.mpr (by omega))
        have hhi : fA a₂ ≤ aEmb ⟨s.val + t - 1, by omega⟩ :=
          aEmb.monotone (show (⟨s.val + a₂.val, by omega⟩ : Fin (t * t)) ≤
              ⟨s.val + t - 1, by omega⟩ by
            exact Fin.mk_le_mk.mpr (by have := a₂.isLt; omega))
        omega
      have hgap_b : ∀ b₁ b₂ : Fin t, b₁.val < b₂.val →
          aEmb ⟨s.val + t - 1, by omega⟩ - aEmb ⟨s.val, by omega⟩ < fB b₂ - fB b₁ := by
        intro b₁ b₂ hlt
        have hb1_le : b₁.val * t ≤ t * t - t := by
          have : b₁.val * t + t ≤ t * t := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right t (Nat.succ_le_of_lt b₁.isLt)
          omega
        have hstep1 : bEmb ⟨b₁.val * t + t - 1, by omega⟩ < fB b₂ := by
          apply bEmb.strictMono
          change b₁.val * t + t - 1 < b₂.val * t
          have : (b₁.val + 1) * t ≤ b₂.val * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hlt)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        have hmin := hle ⟨b₁.val * t, by omega⟩
        dsimp only at hmin
        have hfb1 : fB b₁ = bEmb ⟨b₁.val * t, by omega⟩ := rfl
        have hle_b : bEmb ⟨b₁.val * t, by omega⟩ ≤ bEmb ⟨b₁.val * t + t - 1, by omega⟩ :=
          bEmb.monotone (Fin.mk_le_mk.mpr (by omega))
        omega
      have hsum_eq : fA i₁ + fB j₁ = fA i₂ + fB j₂ := by
        dsimp only at heq
        rw [hi₁, hj₁, hi₂, hj₂]
        exact heq
      have hj_eq : j₁ = j₂ := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hb := hgap_b j₁ j₂ hlt
          have hle_a : fA i₂ ≤ fA i₁ := by
            have : fB j₁ < fB j₂ := by
              apply bEmb.strictMono
              exact Nat.mul_lt_mul_of_pos_right hlt ht
            omega
          have ha := hgap_a i₂ i₁ hle_a
          omega
        · have hb := hgap_b j₂ j₁ hgt
          have hle_a : fA i₁ ≤ fA i₂ := by
            have : fB j₂ < fB j₁ := by
              apply bEmb.strictMono
              exact Nat.mul_lt_mul_of_pos_right hgt ht
            omega
          have ha := hgap_a i₁ i₂ hle_a
          omega
      subst hj_eq
      have hp2 : p₁.2 = p₂.2 := hj₁.symm.trans hj₂
      have hp1 : p₁.1 = p₂.1 := by
        have : fA i₁ = fA i₂ := by omega
        exact hi₁.symm.trans (this.trans hi₂)
      exact Prod.ext hp1 hp2
    refine ⟨A', hA'sub, B', hB'sub, hA'card, hB'card, ?_⟩
    rw [Finset.card_image_of_injOn hsum_inj, Finset.card_product, hA'card, hB'card]
  by_cases hcmp : uGap iu ≤ vGap iv
  · exact hbuild U V hU hV uEmb vEmb rfl rfl iu fun i =>
      hcmp.trans (hiv_min i (Finset.mem_univ i))
  · have hcmp' : vGap iv ≤ uGap iu := by omega
    obtain ⟨V', hV'sub, U', hU'sub, hV'card, hU'card, hsum⟩ :=
      hbuild V U hV hU vEmb uEmb rfl rfl iv fun i =>
        hcmp'.trans (hiu_min i (Finset.mem_univ i))
    refine ⟨U', hU'sub, V', hV'sub, hU'card, hV'card, ?_⟩
    have heq : (U' ×ˢ V').image (fun p => p.1 + p.2) = (V' ×ˢ U').image (fun p => p.1 + p.2) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact ⟨⟨b, a⟩, ⟨hb, ha⟩, Nat.add_comm b a⟩
      · rintro ⟨⟨b, a⟩, ⟨hb, ha⟩, rfl⟩
        exact ⟨⟨a, b⟩, ⟨ha, hb⟩, Nat.add_comm a b⟩
    rw [heq]
    exact hsum

/-- An `n₁ × n₂` Hankel matrix over `ZMod 2` generated by `h : Fin (n₁ + n₂) → ZMod 2`,
with `(i, j)`-entry `h (i + j)`. -/
def hankelMatrix (n₁ n₂ : Nat) (h : Fin (n₁ + n₂) → ZMod 2) :
    Matrix (Fin n₁) (Fin n₂) (ZMod 2) :=
  fun i j => h ⟨i.val + j.val, by omega⟩

/-- Submatrix of `A` restricted to row finset `S` and column finset `T`. -/
def submatrixOfFinset {n₁ n₂ : Nat} (A : Matrix (Fin n₁) (Fin n₂) (ZMod 2))
    (S : Finset (Fin n₁)) (T : Finset (Fin n₂)) : Matrix S T (ZMod 2) :=
  A.submatrix Subtype.val Subtype.val

/-- `ZMod 2`-rank of the submatrix `submatrixOfFinset A S T`. -/
noncomputable def subRank {n₁ n₂ : Nat} (A : Matrix (Fin n₁) (Fin n₂) (ZMod 2))
    (S : Finset (Fin n₁)) (T : Finset (Fin n₂)) : Nat :=
  (submatrixOfFinset A S T).rank

/-- Monotonicity of `subRank` under inclusion of row and column sets. -/
theorem subRank_mono {n₁ n₂ : Nat} (A : Matrix (Fin n₁) (Fin n₂) (ZMod 2))
    {S₁ S₂ : Finset (Fin n₁)} {T₁ T₂ : Finset (Fin n₂)}
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    subRank A S₁ T₁ ≤ subRank A S₂ T₂ := by
  classical
  unfold subRank submatrixOfFinset
  let M₁ : Matrix S₁ T₁ (ZMod 2) := A.submatrix Subtype.val Subtype.val
  let M₂ : Matrix S₂ T₂ (ZMod 2) := A.submatrix Subtype.val Subtype.val
  -- `M₁` is a submatrix of `M₂` via the subtype inclusions `S₁ → S₂` and `T₁ → T₂`.
  let ιS : S₁ → S₂ := fun s => ⟨s.1, hS s.2⟩
  let ιT : T₁ → T₂ := fun t => ⟨t.1, hT t.2⟩
  -- Factor `M₁.mulVecLin` as `resS ∘ M₂.mulVecLin ∘ extT`:
  let extT : (T₁ → ZMod 2) →ₗ[ZMod 2] (T₂ → ZMod 2) :=
    { toFun := fun v t => if h : t.1 ∈ T₁ then v ⟨t.1, h⟩ else 0
      map_add' := fun v₁ v₂ => by ext t; by_cases h : t.1 ∈ T₁ <;> simp [h]
      map_smul' := fun c v => by ext t; by_cases h : t.1 ∈ T₁ <;> simp [h] }
  let resS : (S₂ → ZMod 2) →ₗ[ZMod 2] (S₁ → ZMod 2) :=
    { toFun := fun w s => w (ιS s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfac : M₁.mulVecLin = resS.comp (M₂.mulVecLin.comp extT) := by
    apply LinearMap.ext
    intro v
    funext s
    simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, resS, extT,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
    have hιT_inj : Function.Injective ιT := by
      intro a b hab
      exact Subtype.ext (congrArg (fun z : T₂ => z.1) hab)
    let imgT : Finset T₂ := Finset.univ.image ιT
    have hzero : ∀ t ∈ (Finset.univ : Finset T₂), t ∉ imgT →
        M₂ (ιS s) t * (if h : t.1 ∈ T₁ then v ⟨t.1, h⟩ else 0) = 0 := by
      intro t _ hnot
      have hnt : t.1 ∉ T₁ := by
        intro ht1
        apply hnot
        exact Finset.mem_image.mpr ⟨⟨t.1, ht1⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      simp [hnt]
    have hsub := Finset.sum_subset (Finset.subset_univ imgT) hzero
    rw [← hsub, Finset.sum_image (fun a _ b _ hab => hιT_inj hab)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [ιT, ιS, M₁, M₂, t.2]
  show Module.finrank (ZMod 2) (LinearMap.range M₁.mulVecLin) ≤
    Module.finrank (ZMod 2) (LinearMap.range M₂.mulVecLin)
  rw [hfac, LinearMap.range_comp]
  calc
    Module.finrank (ZMod 2) (Submodule.map resS (LinearMap.range (M₂.mulVecLin.comp extT)))
        ≤ Module.finrank (ZMod 2) (LinearMap.range (M₂.mulVecLin.comp extT)) :=
          Submodule.finrank_map_le resS _
    _ ≤ Module.finrank (ZMod 2) (LinearMap.range M₂.mulVecLin) :=
          Submodule.finrank_mono (LinearMap.range_comp_le_range extT M₂.mulVecLin)

/-- **Hankel Single-Entry Rank Enlargement Contradiction (Ajtai 2005, Lemma 4.5 core):**
If two vectors `h₁, h₂ : Fin (n₁ + n₂) → ZMod 2` agree on every entry in
`(Γ × insert j Λ) ∪ ({i} × Λ)` and disagree at `(i, j)`, then it is impossible for BOTH
Hankel matrices to fail to increase rank when extending `(Γ, Λ)` to `(insert i Γ, insert j Λ)`. -/
theorem ajtai05_hankel_enlarge_rank_contradiction {n₁ n₂ : Nat}
    (h₁ h₂ : Fin (n₁ + n₂) → ZMod 2)
    (Γ : Finset (Fin n₁)) (Λ : Finset (Fin n₂))
    (i : Fin n₁) (j : Fin n₂)
    (hagree_left : ∀ a ∈ Γ, ∀ b ∈ insert j Λ,
      h₁ ⟨a.val + b.val, by omega⟩ = h₂ ⟨a.val + b.val, by omega⟩)
    (hagree_bot : ∀ b ∈ Λ,
      h₁ ⟨i.val + b.val, by omega⟩ = h₂ ⟨i.val + b.val, by omega⟩)
    (hdiff : h₁ ⟨i.val + j.val, by omega⟩ ≠ h₂ ⟨i.val + j.val, by omega⟩)
    (hrk₁ : subRank (hankelMatrix n₁ n₂ h₁) (insert i Γ) (insert j Λ) ≤
      subRank (hankelMatrix n₁ n₂ h₁) Γ Λ)
    (hrk₂ : subRank (hankelMatrix n₁ n₂ h₂) (insert i Γ) (insert j Λ) ≤
      subRank (hankelMatrix n₁ n₂ h₂) Γ Λ) : False := by
  classical
  set S' := insert i Γ
  set T' := insert j Λ
  set A₁ := hankelMatrix n₁ n₂ h₁
  set A₂ := hankelMatrix n₁ n₂ h₂
  set M₁ := submatrixOfFinset A₁ S' T'
  set M₂ := submatrixOfFinset A₂ S' T'
  set N₁ := submatrixOfFinset A₁ S' Λ
  set N₂ := submatrixOfFinset A₂ S' Λ
  have hN_eq : N₁ = N₂ := by
    ext s t
    change h₁ ⟨s.1.val + t.1.val, by omega⟩ = h₂ ⟨s.1.val + t.1.val, by omega⟩
    rcases Finset.mem_insert.mp s.2 with hs | hsΓ
    · have hfin : (⟨s.1.val + t.1.val, by omega⟩ : Fin (n₁ + n₂)) =
          ⟨i.val + t.1.val, by omega⟩ := Fin.ext (by dsimp only; rw [hs])
      rw [hfin]
      exact hagree_bot t.1 t.2
    · exact hagree_left s.1 hsΓ t.1 (Finset.mem_insert_of_mem t.2)
  set C := LinearMap.range N₁.mulVecLin
  set R₁ := LinearMap.range M₁.mulVecLin
  set R₂ := LinearMap.range M₂.mulVecLin
  have hCR₁ : C ≤ R₁ := by
    intro w hw
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
    refine LinearMap.mem_range.mpr ⟨fun t : T' => if h : t.1 ∈ Λ then v ⟨t.1, h⟩ else 0, ?_⟩
    ext s
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    let ιΛ : Λ → T' := fun t => ⟨t.1, Finset.mem_insert_of_mem t.2⟩
    have hιΛ_inj : Function.Injective ιΛ := fun a b hab =>
      Subtype.ext (congrArg (fun z : T' => z.1) hab)
    let imgΛ : Finset T' := Finset.univ.image ιΛ
    have hzero : ∀ t ∈ (Finset.univ : Finset T'), t ∉ imgΛ →
        M₁ s t * (if h : t.1 ∈ Λ then v ⟨t.1, h⟩ else 0) = 0 := by
      intro t _ hnot
      have hnt : t.1 ∉ Λ := fun ht =>
        hnot (Finset.mem_image.mpr ⟨⟨t.1, ht⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      simp [hnt]
    rw [← Finset.sum_subset (Finset.subset_univ imgΛ) hzero,
      Finset.sum_image (fun a _ b _ hab => hιΛ_inj hab)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [ιΛ, M₁, N₁, submatrixOfFinset, t.2]
  have hCR₂ : C ≤ R₂ := by
    intro w hw
    have hw' : w ∈ LinearMap.range N₂.mulVecLin := hN_eq ▸ hw
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw'
    refine LinearMap.mem_range.mpr ⟨fun t : T' => if h : t.1 ∈ Λ then v ⟨t.1, h⟩ else 0, ?_⟩
    ext s
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    let ιΛ : Λ → T' := fun t => ⟨t.1, Finset.mem_insert_of_mem t.2⟩
    have hιΛ_inj : Function.Injective ιΛ := fun a b hab =>
      Subtype.ext (congrArg (fun z : T' => z.1) hab)
    let imgΛ : Finset T' := Finset.univ.image ιΛ
    have hzero : ∀ t ∈ (Finset.univ : Finset T'), t ∉ imgΛ →
        M₂ s t * (if h : t.1 ∈ Λ then v ⟨t.1, h⟩ else 0) = 0 := by
      intro t _ hnot
      have hnt : t.1 ∉ Λ := fun ht =>
        hnot (Finset.mem_image.mpr ⟨⟨t.1, ht⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      simp [hnt]
    rw [← Finset.sum_subset (Finset.subset_univ imgΛ) hzero,
      Finset.sum_image (fun a _ b _ hab => hιΛ_inj hab)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [ιΛ, M₂, N₂, submatrixOfFinset, t.2]
  let π : (S' → ZMod 2) →ₗ[ZMod 2] (Γ → ZMod 2) :=
    { toFun := fun w s => w ⟨s.1, Finset.mem_insert_of_mem s.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπC : Submodule.map π C = LinearMap.range (submatrixOfFinset A₁ Γ Λ).mulVecLin := by
    ext u
    simp only [Submodule.mem_map, LinearMap.mem_range, C]
    constructor
    · rintro ⟨w, ⟨v, rfl⟩, rfl⟩
      refine ⟨v, ?_⟩
      ext s
      rfl
    · rintro ⟨v, rfl⟩
      refine ⟨N₁.mulVecLin v, ⟨v, rfl⟩, ?_⟩
      ext s
      rfl
  have hfin_πC : Module.finrank (ZMod 2) (Submodule.map π C) = subRank A₁ Γ Λ := by
    rw [hπC]
    rfl
  have hbase_eq : subRank A₁ Γ Λ = subRank A₂ Γ Λ := by
    unfold subRank submatrixOfFinset
    congr 1
    ext s t
    exact hagree_left s.1 s.2 t.1 (Finset.mem_insert_of_mem t.2)
  have hle_C : subRank A₁ Γ Λ ≤ Module.finrank (ZMod 2) C := by
    rw [← hfin_πC]
    exact Submodule.finrank_map_le π C
  have hC_eq_R₁ : C = R₁ :=
    Submodule.eq_of_le_of_finrank_le hCR₁ (by
      have : Module.finrank (ZMod 2) R₁ ≤ subRank A₁ Γ Λ := hrk₁
      omega)
  have hC_eq_R₂ : C = R₂ :=
    Submodule.eq_of_le_of_finrank_le hCR₂ (by
      have : Module.finrank (ZMod 2) R₂ ≤ subRank A₂ Γ Λ := hrk₂
      omega)
  have hfin_C_eq : Module.finrank (ZMod 2) C = subRank A₁ Γ Λ := by
    have h1 : Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) R₁ := Submodule.finrank_mono hCR₁
    have h2 : Module.finrank (ZMod 2) R₁ ≤ subRank A₁ Γ Λ := hrk₁
    omega
  have hπ_inj : ∀ w ∈ C, π w = 0 → w = 0 := by
    intro w hw hπw
    have hrk := LinearMap.finrank_range_add_finrank_ker (π.domRestrict C)
    have hrg : LinearMap.range (π.domRestrict C) = Submodule.map π C := by
      ext u
      simp [Submodule.mem_map]
    rw [hrg, hfin_πC, hfin_C_eq] at hrk
    have hker0 : Module.finrank (ZMod 2) (LinearMap.ker (π.domRestrict C)) = 0 := by omega
    have hbot : LinearMap.ker (π.domRestrict C) = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    have hmem : (⟨w, hw⟩ : C) ∈ LinearMap.ker (π.domRestrict C) := by
      rw [LinearMap.mem_ker]
      exact hπw
    rw [hbot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  let ej : T' → ZMod 2 := Pi.single ⟨j, Finset.mem_insert_self j Λ⟩ (1 : ZMod 2)
  let col₁ : S' → ZMod 2 := M₁.mulVecLin ej
  let col₂ : S' → ZMod 2 := M₂.mulVecLin ej
  have hcol₁ : col₁ ∈ C := by
    rw [hC_eq_R₁]
    exact LinearMap.mem_range.mpr ⟨ej, rfl⟩
  have hcol₂ : col₂ ∈ C := by
    rw [hC_eq_R₂]
    exact LinearMap.mem_range.mpr ⟨ej, rfl⟩
  have hcol_apply₁ : ∀ s : S', col₁ s = h₁ ⟨s.1.val + j.val, by omega⟩ := by
    intro s
    simp [col₁, ej, M₁, A₁, submatrixOfFinset, hankelMatrix]
  have hcol_apply₂ : ∀ s : S', col₂ s = h₂ ⟨s.1.val + j.val, by omega⟩ := by
    intro s
    simp [col₂, ej, M₂, A₂, submatrixOfFinset, hankelMatrix]
  have hπ_diff : π (col₁ - col₂) = 0 := by
    ext s
    simp only [map_sub, Pi.sub_apply, Pi.zero_apply, π, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hcol_apply₁, hcol_apply₂, hagree_left s.1 s.2 j (Finset.mem_insert_self j Λ), sub_self]
  have hdiff0 : col₁ - col₂ = 0 := hπ_inj (col₁ - col₂) (C.sub_mem hcol₁ hcol₂) hπ_diff
  have hi_eq := congrFun hdiff0 ⟨i, Finset.mem_insert_self i Γ⟩
  simp only [Pi.sub_apply, Pi.zero_apply] at hi_eq
  rw [hcol_apply₁, hcol_apply₂, sub_eq_zero] at hi_eq
  exact hdiff hi_eq

/-- Prefix union of the first `k` blocks of a block sequence `U : Fin l → Finset (Fin n)`. -/
private def prefixUnion {n l : Nat} (U : Fin l → Finset (Fin n)) (k : Nat) : Finset (Fin n) :=
  (Finset.univ.filter (fun q : Fin l => q.val < k)).biUnion U

/-- **Hankel Block-Rank Failure Counting Bound (Ajtai 2005, Lemma 4.7):**
Given `l` strictly increasing row blocks `U p ⊆ Fin n₁` and column blocks `V p ⊆ Fin n₂`
whose pairwise sumsets `D p = U p + V p` each have cardinality `≥ m`, the number of
Hankel generators `h : Fin (n₁ + n₂) → ZMod 2` for which the submatrix on `(⋃_p U p, ⋃_p V p)`
has rank `< l - r` (with `r ≤ l`) is at most `Nat.choose l r * 2 ^ (n₁ + n₂ - r * m)`. -/
theorem ajtai05_hankel_blocks_rank_count {n₁ n₂ l m r : Nat} (hr : r ≤ l)
    (U : Fin l → Finset (Fin n₁)) (V : Fin l → Finset (Fin n₂))
    (hU_mono : ∀ p q : Fin l, p.val < q.val → ∀ i ∈ U p, ∀ i' ∈ U q, i.val < i'.val)
    (hV_mono : ∀ p q : Fin l, p.val < q.val → ∀ j ∈ V p, ∀ j' ∈ V q, j.val < j'.val)
    (hD_card : ∀ p : Fin l,
      m ≤ ((U p ×ˢ V p).image (fun ab => (⟨ab.1.val + ab.2.val, by omega⟩ : Fin (n₁ + n₂)))).card) :
    ((Finset.univ : Finset (Fin (n₁ + n₂) → ZMod 2)).filter (fun h =>
      subRank (hankelMatrix n₁ n₂ h) (Finset.univ.biUnion U) (Finset.univ.biUnion V) < l - r)).card ≤
      Nat.choose l r * 2 ^ (n₁ + n₂ - r * m) := by
  classical
  let D : Fin l → Finset (Fin (n₁ + n₂)) := fun p =>
    (U p ×ˢ V p).image (fun ab => (⟨ab.1.val + ab.2.val, by omega⟩ : Fin (n₁ + n₂)))
  have hD_disj : ∀ p q : Fin l, p ≠ q → Disjoint (D p) (D q) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro x hxp hxq
    obtain ⟨⟨i₁, j₁⟩, hp1, hx1⟩ := Finset.mem_image.mp hxp
    obtain ⟨⟨i₂, j₂⟩, hp2, hx2⟩ := Finset.mem_image.mp hxq
    obtain ⟨hi1, hj1⟩ := Finset.mem_product.mp hp1
    obtain ⟨hi2, hj2⟩ := Finset.mem_product.mp hp2
    have hval : i₁.val + j₁.val = i₂.val + j₂.val := by
      have := congrArg Fin.val (hx1.trans hx2.symm)
      simpa using this
    rcases Nat.lt_or_gt_of_ne (fun h => hpq (Fin.ext h)) with hlt | hgt
    · have hi := hU_mono p q hlt i₁ hi1 i₂ hi2
      have hj := hV_mono p q hlt j₁ hj1 j₂ hj2
      omega
    · have hi := hU_mono q p hgt i₂ hi2 i₁ hi1
      have hj := hV_mono q p hgt j₂ hj2 j₁ hj1
      omega
  let BadE : Finset (Fin l) → Finset (Fin (n₁ + n₂) → ZMod 2) := fun E =>
    Finset.univ.filter (fun h =>
      ∀ p ∈ E, subRank (hankelMatrix n₁ n₂ h) (prefixUnion U (p.val + 1)) (prefixUnion V (p.val + 1)) ≤
        subRank (hankelMatrix n₁ n₂ h) (prefixUnion U p.val) (prefixUnion V p.val))
  have hBadE_card : ∀ E : Finset (Fin l), E.card = r →
      (BadE E).card ≤ 2 ^ (n₁ + n₂ - r * m) := by
    intro E hE
    let DE : Finset (Fin (n₁ + n₂)) := E.biUnion D
    have hDE_card : r * m ≤ DE.card := by
      rw [Finset.card_biUnion (fun p _ q _ hpq => hD_disj p q hpq)]
      calc
        r * m = ∑ _p ∈ E, m := by rw [Finset.sum_const, smul_eq_mul, hE]
        _ ≤ ∑ p ∈ E, (D p).card := Finset.sum_le_sum fun p _ => hD_card p
    let compDE := {x : Fin (n₁ + n₂) // x ∉ DE}
    let proj : (Fin (n₁ + n₂) → ZMod 2) → (compDE → ZMod 2) := fun h x => h x.1
    have hinj : Set.InjOn proj (BadE E : Set (Fin (n₁ + n₂) → ZMod 2)) := by
      intro h₁ hh₁ h₂ hh₂ hproj
      by_contra hne
      have hdiff_ne : (Finset.univ.filter (fun x : Fin (n₁ + n₂) => h₁ x ≠ h₂ x)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hne
        funext x
        by_contra hxe
        have : x ∈ Finset.univ.filter (fun y : Fin (n₁ + n₂) => h₁ y ≠ h₂ y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxe⟩
        rw [hempty] at this
        exact Finset.notMem_empty x this
      obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
        Finset.exists_min_image _ (fun x : Fin (n₁ + n₂) => x.val) hdiff_ne
      have hx₀_diff : h₁ x₀ ≠ h₂ x₀ := (Finset.mem_filter.mp hx₀_mem).2
      have hx₀_DE : x₀ ∈ DE := by
        by_contra hnot
        have := congrFun hproj ⟨x₀, hnot⟩
        exact hx₀_diff this
      obtain ⟨p, hpE, hx₀_Dp⟩ := Finset.mem_biUnion.mp hx₀_DE
      obtain ⟨⟨i, j⟩, hij_mem, hij_eq⟩ := Finset.mem_image.mp hx₀_Dp
      obtain ⟨hiU, hjV⟩ := Finset.mem_product.mp hij_mem
      have hmin_agree : ∀ y : Fin (n₁ + n₂), y.val < x₀.val → h₁ y = h₂ y := by
        intro y hy
        by_contra hyne
        have hymem : y ∈ Finset.univ.filter (fun z : Fin (n₁ + n₂) => h₁ z ≠ h₂ z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyne⟩
        have hle := hx₀_min y hymem
        omega
      have hx₀_val : i.val + j.val = x₀.val := by
        have := congrArg Fin.val hij_eq
        simpa using this
      have hagree_left : ∀ a ∈ prefixUnion U p.val, ∀ b ∈ insert j (prefixUnion V p.val),
          h₁ ⟨a.val + b.val, by omega⟩ = h₂ ⟨a.val + b.val, by omega⟩ := by
        intro a ha b hb
        obtain ⟨q₁, hq₁, haUq₁⟩ := Finset.mem_biUnion.mp ha
        have hq₁lt : q₁.val < p.val := (Finset.mem_filter.mp hq₁).2
        have ha_lt : a.val < i.val := hU_mono q₁ p hq₁lt a haUq₁ i hiU
        have hb_le : b.val ≤ j.val := by
          rcases Finset.mem_insert.mp hb with rfl | hbΛ
          · exact le_rfl
          · obtain ⟨q₂, hq₂, hbVq₂⟩ := Finset.mem_biUnion.mp hbΛ
            exact Nat.le_of_lt (hV_mono q₂ p (Finset.mem_filter.mp hq₂).2 b hbVq₂ j hjV)
        exact hmin_agree ⟨a.val + b.val, by omega⟩ (show a.val + b.val < x₀.val by omega)
      have hagree_bot : ∀ b ∈ prefixUnion V p.val,
          h₁ ⟨i.val + b.val, by omega⟩ = h₂ ⟨i.val + b.val, by omega⟩ := by
        intro b hb
        obtain ⟨q₂, hq₂, hbVq₂⟩ := Finset.mem_biUnion.mp hb
        have hb_lt : b.val < j.val := hV_mono q₂ p (Finset.mem_filter.mp hq₂).2 b hbVq₂ j hjV
        exact hmin_agree ⟨i.val + b.val, by omega⟩ (show i.val + b.val < x₀.val by omega)
      have hdiff_ij : h₁ ⟨i.val + j.val, by omega⟩ ≠ h₂ ⟨i.val + j.val, by omega⟩ := by
        have heq_fin : (⟨i.val + j.val, by omega⟩ : Fin (n₁ + n₂)) = x₀ := Fin.ext hx₀_val
        rw [heq_fin]
        exact hx₀_diff
      have hsubU : insert i (prefixUnion U p.val) ⊆ prefixUnion U (p.val + 1) := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega⟩, hiU⟩
        · obtain ⟨q, hq, haq⟩ := Finset.mem_biUnion.mp ha'
          have hqlt := (Finset.mem_filter.mp hq).2
          exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, by omega⟩, haq⟩
      have hsubV : insert j (prefixUnion V p.val) ⊆ prefixUnion V (p.val + 1) := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega⟩, hjV⟩
        · obtain ⟨q, hq, hbq⟩ := Finset.mem_biUnion.mp hb'
          have hqlt := (Finset.mem_filter.mp hq).2
          exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, by omega⟩, hbq⟩
      have hrk₁ : subRank (hankelMatrix n₁ n₂ h₁) (insert i (prefixUnion U p.val))
            (insert j (prefixUnion V p.val)) ≤
          subRank (hankelMatrix n₁ n₂ h₁) (prefixUnion U p.val) (prefixUnion V p.val) :=
        (subRank_mono _ hsubU hsubV).trans ((Finset.mem_filter.mp (Finset.mem_coe.mp hh₁)).2 p hpE)
      have hrk₂ : subRank (hankelMatrix n₁ n₂ h₂) (insert i (prefixUnion U p.val))
            (insert j (prefixUnion V p.val)) ≤
          subRank (hankelMatrix n₁ n₂ h₂) (prefixUnion U p.val) (prefixUnion V p.val) :=
        (subRank_mono _ hsubU hsubV).trans ((Finset.mem_filter.mp (Finset.mem_coe.mp hh₂)).2 p hpE)
      exact ajtai05_hankel_enlarge_rank_contradiction h₁ h₂
        (prefixUnion U p.val) (prefixUnion V p.val) i j
        hagree_left hagree_bot hdiff_ij hrk₁ hrk₂
    have hcard_le : (BadE E).card ≤ Fintype.card (compDE → ZMod 2) := by
      calc
        (BadE E).card = ((BadE E).image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (compDE → ZMod 2)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (compDE → ZMod 2) := Finset.card_univ
    have hcomp_card : Fintype.card compDE = n₁ + n₂ - DE.card := by
      have := Fintype.card_subtype_compl (fun x : Fin (n₁ + n₂) => x ∈ DE)
      simp [compDE, this]
    rw [Fintype.card_fun, ZMod.card, hcomp_card] at hcard_le
    exact hcard_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hcover :
      (Finset.univ : Finset (Fin (n₁ + n₂) → ZMod 2)).filter (fun h =>
        subRank (hankelMatrix n₁ n₂ h) (Finset.univ.biUnion U) (Finset.univ.biUnion V) < l - r) ⊆
      ((Finset.univ : Finset (Fin l)).powersetCard r).biUnion BadE := by
    intro h hh
    have hlt := (Finset.mem_filter.mp hh).2
    let A := hankelMatrix n₁ n₂ h
    let incSet := (Finset.univ : Finset (Fin l)).filter (fun p =>
      subRank A (prefixUnion U p.val) (prefixUnion V p.val) <
        subRank A (prefixUnion U (p.val + 1)) (prefixUnion V (p.val + 1)))
    have htele : ∀ k : Nat, k ≤ l →
        ((Finset.univ : Finset (Fin l)).filter (fun p =>
          p.val < k ∧ subRank A (prefixUnion U p.val) (prefixUnion V p.val) <
            subRank A (prefixUnion U (p.val + 1)) (prefixUnion V (p.val + 1)))).card ≤
          subRank A (prefixUnion U k) (prefixUnion V k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          have hih := ih (by omega)
          have hmono : subRank A (prefixUnion U k) (prefixUnion V k) ≤
              subRank A (prefixUnion U (k + 1)) (prefixUnion V (k + 1)) := by
            refine subRank_mono A ?_ ?_
            · intro a ha
              obtain ⟨q, hq, haq⟩ := Finset.mem_biUnion.mp ha
              have hqlt := (Finset.mem_filter.mp hq).2
              exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, by omega⟩, haq⟩
            · intro b hb
              obtain ⟨q, hq, hbq⟩ := Finset.mem_biUnion.mp hb
              have hqlt := (Finset.mem_filter.mp hq).2
              exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, by omega⟩, hbq⟩
          let pk : Fin l := ⟨k, hk⟩
          have hsub_ins :
              (Finset.univ : Finset (Fin l)).filter (fun p =>
                p.val < k + 1 ∧ subRank A (prefixUnion U p.val) (prefixUnion V p.val) <
                  subRank A (prefixUnion U (p.val + 1)) (prefixUnion V (p.val + 1))) ⊆
              insert pk ((Finset.univ : Finset (Fin l)).filter (fun p =>
                p.val < k ∧ subRank A (prefixUnion U p.val) (prefixUnion V p.val) <
                  subRank A (prefixUnion U (p.val + 1)) (prefixUnion V (p.val + 1)))) := by
            intro p hp
            obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hp
            by_cases hpk : p.val = k
            · have hp_eq : p = pk := Fin.ext hpk
              rw [hp_eq]
              exact Finset.mem_insert_self pk _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega, hp2⟩)
          by_cases hinc : subRank A (prefixUnion U k) (prefixUnion V k) <
              subRank A (prefixUnion U (k + 1)) (prefixUnion V (k + 1))
          · have hcard_le := (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le _ _)
            omega
          · have hsub_eq :
                (Finset.univ : Finset (Fin l)).filter (fun p =>
                  p.val < k + 1 ∧ subRank A (prefixUnion U p.val) (prefixUnion V p.val) <
                    subRank A (prefixUnion U (p.val + 1)) (prefixUnion V (p.val + 1))) ⊆
                (Finset.univ : Finset (Fin l)).filter (fun p =>
                  p.val < k ∧ subRank A (prefixUnion U p.val) (prefixUnion V p.val) <
                    subRank A (prefixUnion U (p.val + 1)) (prefixUnion V (p.val + 1))) := by
              intro p hp
              obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hp
              have hne : p.val ≠ k := fun hpk => hinc (hpk ▸ hp2)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega, hp2⟩
            exact ((Finset.card_le_card hsub_eq).trans hih).trans hmono
    have hpreU : prefixUnion U l = Finset.univ.biUnion U := by
      ext a
      simp [prefixUnion]
    have hpreV : prefixUnion V l = Finset.univ.biUnion V := by
      ext b
      simp [prefixUnion]
    have hinc_card : incSet.card < l - r := by
      have h1 := htele l le_rfl
      rw [hpreU, hpreV] at h1
      have hfilt : (Finset.univ : Finset (Fin l)).filter (fun p =>
          p.val < l ∧ subRank A (prefixUnion U p.val) (prefixUnion V p.val) <
            subRank A (prefixUnion U (p.val + 1)) (prefixUnion V (p.val + 1))) = incSet := by
        ext p
        simp [incSet]
      rw [hfilt] at h1
      have hlt' : subRank A (Finset.univ.biUnion U) (Finset.univ.biUnion V) < l - r := hlt
      omega
    let flatSet := (Finset.univ : Finset (Fin l)).filter (fun p =>
      subRank A (prefixUnion U (p.val + 1)) (prefixUnion V (p.val + 1)) ≤
        subRank A (prefixUnion U p.val) (prefixUnion V p.val))
    have hpart : incSet.card + flatSet.card = l := by
      have hdisj : Disjoint incSet flatSet := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        omega
      have hunion : incSet ∪ flatSet = (Finset.univ : Finset (Fin l)) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_univ, iff_true, incSet, flatSet, Finset.mem_filter,
          true_and]
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hflat_ge : r ≤ flatSet.card := by omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hflat_ge
    refine Finset.mem_biUnion.mpr ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, hEcard⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, fun p hpE => ?_⟩
    exact (Finset.mem_filter.mp (hEsub hpE)).2
  calc
    ((Finset.univ : Finset (Fin (n₁ + n₂) → ZMod 2)).filter (fun h =>
      subRank (hankelMatrix n₁ n₂ h) (Finset.univ.biUnion U) (Finset.univ.biUnion V) < l - r)).card
        ≤ (((Finset.univ : Finset (Fin l)).powersetCard r).biUnion BadE).card :=
          Finset.card_le_card hcover
    _ ≤ ∑ E ∈ (Finset.univ : Finset (Fin l)).powersetCard r, (BadE E).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _E ∈ (Finset.univ : Finset (Fin l)).powersetCard r, 2 ^ (n₁ + n₂ - r * m) :=
          Finset.sum_le_sum fun E hE => hBadE_card E (Finset.mem_powersetCard.mp hE).2
    _ = ((Finset.univ : Finset (Fin l)).powersetCard r).card * 2 ^ (n₁ + n₂ - r * m) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.choose l r * 2 ^ (n₁ + n₂ - r * m) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Helper inequality: `32 * (r + 16) ≤ 2 ^ (r + 10)` for all `r ≥ 1`. -/
private theorem linear_le_pow_two_shift : ∀ r : Nat, 1 ≤ r → 32 * (r + 16) ≤ 2 ^ (r + 10)
  | 0, h => by omega
  | 1, _ => by decide
  | r + 2, _ => by
      have ih := linear_le_pow_two_shift (r + 1) (by omega)
      have hpow : 2 ^ (r + 2 + 10) = 2 * 2 ^ (r + 1 + 10) := by
        rw [show r + 2 + 10 = (r + 1 + 10) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega

/-- Helper: `a * 2 ^ b < 2 ^ c` when `a ≤ 2 ^ d` and `d + b < c`. -/
private theorem mul_pow_lt_pow_of_le {a b c d : Nat} (ha : a ≤ 2 ^ d) (hsum : d + b < c) :
    a * 2 ^ b < 2 ^ c := by
  calc
    a * 2 ^ b ≤ 2 ^ d * 2 ^ b := Nat.mul_le_mul_right _ ha
    _ = 2 ^ (d + b) := (Nat.pow_add 2 d b).symm
    _ < 2 ^ c := Nat.pow_lt_pow_right (by omega) hsum

/-- Partition a sorted finset `U' : Finset (Fin n)` of size `l * t` into `l` consecutive
strictly increasing blocks of size `t`. -/
private def sortedBlock {n l t : Nat} (U' : Finset (Fin n)) (hU' : U'.card = l * t)
    (p : Fin l) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin t)).image (fun j =>
    U'.orderEmbOfFin hU' ⟨p.val * t + j.val, by
      have hp := p.isLt
      have hj := j.isLt
      have hmul : (p.val + 1) * t ≤ l * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hp)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega⟩)

private theorem sortedBlock_biUnion {n l t : Nat} (U' : Finset (Fin n)) (hU' : U'.card = l * t)
    (ht : 0 < t) :
    (Finset.univ : Finset (Fin l)).biUnion (sortedBlock U' hU') = U' := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sortedBlock, Finset.mem_image]
  constructor
  · rintro ⟨p, j, rfl⟩
    exact Finset.orderEmbOfFin_mem U' hU' _
  · intro hx
    have hmem : x ∈ Set.range (U'.orderEmbOfFin hU') := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr hx
    obtain ⟨idx, rfl⟩ := hmem
    refine ⟨⟨idx.val / t, Nat.div_lt_of_lt_mul (Nat.mul_comm l t ▸ idx.isLt)⟩,
      ⟨idx.val % t, Nat.mod_lt idx.val ht⟩, ?_⟩
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx.val t

private theorem sortedBlock_strictMono {n l t : Nat} (U' : Finset (Fin n)) (hU' : U'.card = l * t)
    (p q : Fin l) (hpq : p.val < q.val) :
    ∀ i ∈ sortedBlock U' hU' p, ∀ i' ∈ sortedBlock U' hU' q, i.val < i'.val := by
  intro i hi i' hi'
  obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hi'
  have hlt : p.val * t + j₁.val < q.val * t + j₂.val := by
    have h1 : (p.val + 1) * t ≤ q.val * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hpq)
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hj1 := j₁.isLt
    omega
  exact (U'.orderEmbOfFin hU').strictMono (Fin.mk_lt_mk.mpr hlt)

/-- If `W p ⊆ Fin n` are `l` strictly increasing blocks each of size `t`, then their union `U'`
has cardinality `l * t` and `sortedBlock U' _ p = W p` for every `p : Fin l`. -/
private theorem sortedBlock_eq_of_strictMono {n l t : Nat} (ht : 0 < t)
    (W : Fin l → Finset (Fin n))
    (hcard : ∀ p : Fin l, (W p).card = t)
    (hmono : ∀ p q : Fin l, p.val < q.val → ∀ i ∈ W p, ∀ i' ∈ W q, i.val < i'.val) :
    ∃ hU' : (Finset.univ.biUnion W).card = l * t,
      ∀ p : Fin l, sortedBlock (Finset.univ.biUnion W) hU' p = W p := by
  have hdisj : ∀ p q : Fin l, p ≠ q → Disjoint (W p) (W q) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro x hxp hxq
    rcases Nat.lt_or_gt_of_ne (fun h => hpq (Fin.ext h)) with hlt | hgt
    · exact absurd (hmono p q hlt x hxp x hxq) (lt_irrefl _)
    · exact absurd (hmono q p hgt x hxq x hxp) (lt_irrefl _)
  have hU' : (Finset.univ.biUnion W).card = l * t := by
    rw [Finset.card_biUnion (fun p _ q _ hpq => hdisj p q hpq)]
    simp [hcard]
  refine ⟨hU', ?_⟩
  -- Build the unique strictly monotone `Fin (l * t) ↪o Fin n` with range `Finset.univ.biUnion W`.
  let g : Fin (l * t) → Fin n := fun idx =>
    (W ⟨idx.val / t, Nat.div_lt_of_lt_mul (Nat.mul_comm l t ▸ idx.isLt)⟩).orderEmbOfFin
      (hcard _) ⟨idx.val % t, Nat.mod_lt idx.val ht⟩
  have hg_strict : StrictMono g := by
    intro a b hab
    have hab' : a.val < b.val := hab
    by_cases hdiv : a.val / t = b.val / t
    · have hmod : a.val % t < b.val % t := by
        have ha := Nat.div_add_mod a.val t
        have hb := Nat.div_add_mod b.val t
        rw [hdiv] at ha
        omega
      dsimp only [g]
      have hfin : (⟨a.val / t, Nat.div_lt_of_lt_mul (Nat.mul_comm l t ▸ a.isLt)⟩ : Fin l) =
          ⟨b.val / t, Nat.div_lt_of_lt_mul (Nat.mul_comm l t ▸ b.isLt)⟩ := Fin.ext hdiv
      rw [hfin]
      exact ((W _).orderEmbOfFin (hcard _)).strictMono (Fin.mk_lt_mk.mpr hmod)
    · have hdiv_lt : a.val / t < b.val / t := by
        have hle : a.val / t ≤ b.val / t := Nat.div_le_div_right (Nat.le_of_lt hab')
        omega
      exact hmono _ _ hdiv_lt _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)
  let gEmb : Fin (l * t) ↪o Fin n := OrderEmbedding.ofStrictMono g hg_strict
  have hg_range : Set.range gEmb = (Finset.univ.biUnion W : Set (Fin n)) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨idx, rfl⟩
      exact ⟨⟨idx.val / t, _⟩, Finset.orderEmbOfFin_mem (W _) (hcard _) _⟩
    · rintro ⟨p, hxp⟩
      have hmem : x ∈ Set.range ((W p).orderEmbOfFin (hcard p)) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr hxp
      obtain ⟨j, rfl⟩ := hmem
      have hidx_lt : p.val * t + j.val < l * t := by
        have hmul : (p.val + 1) * t ≤ l * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt p.isLt)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hj := j.isLt
        omega
      refine ⟨⟨p.val * t + j.val, hidx_lt⟩, ?_⟩
      change g ⟨p.val * t + j.val, hidx_lt⟩ = (W p).orderEmbOfFin (hcard p) j
      dsimp only [g]
      have hdiv : (p.val * t + j.val) / t = p.val := by
        rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (p.val * t + j.val) % t = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hfinp : (⟨(p.val * t + j.val) / t,
          Nat.div_lt_of_lt_mul (Nat.mul_comm l t ▸ hidx_lt)⟩ : Fin l) = p := Fin.ext hdiv
      have hfinj : (⟨(p.val * t + j.val) % t, Nat.mod_lt _ ht⟩ : Fin t) = j := Fin.ext hmod
      simp only [hfinp, hfinj]
  have hemb_eq : (Finset.univ.biUnion W).orderEmbOfFin hU' = gEmb :=
    (Finset.orderEmbOfFin_unique' hU' (fun i => by
      have : gEmb i ∈ Set.range gEmb := ⟨i, rfl⟩
      rw [hg_range] at this
      exact Finset.mem_coe.mp this)).symm
  intro p
  ext x
  simp only [sortedBlock, Finset.mem_image, Finset.mem_univ, true_and, hemb_eq]
  constructor
  · rintro ⟨j, rfl⟩
    have hidx_lt : p.val * t + j.val < l * t := by
      have hmul : (p.val + 1) * t ≤ l * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt p.isLt)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hj := j.isLt
      omega
    change g ⟨p.val * t + j.val, hidx_lt⟩ ∈ W p
    dsimp only [g]
    have hdiv : (p.val * t + j.val) / t = p.val := by
      rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hfinp : (⟨(p.val * t + j.val) / t,
        Nat.div_lt_of_lt_mul (Nat.mul_comm l t ▸ hidx_lt)⟩ : Fin l) = p := Fin.ext hdiv
    rw [hfinp]
    exact Finset.orderEmbOfFin_mem (W p) (hcard p) _
  · intro hxp
    have hmem : x ∈ Set.range ((W p).orderEmbOfFin (hcard p)) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr hxp
    obtain ⟨j, rfl⟩ := hmem
    refine ⟨j, ?_⟩
    have hidx_lt : p.val * t + j.val < l * t := by
      have hmul : (p.val + 1) * t ≤ l * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt p.isLt)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hj := j.isLt
      omega
    change g ⟨p.val * t + j.val, hidx_lt⟩ = (W p).orderEmbOfFin (hcard p) j
    dsimp only [g]
    have hdiv : (p.val * t + j.val) / t = p.val := by
      rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (p.val * t + j.val) % t = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hfinp : (⟨(p.val * t + j.val) / t,
        Nat.div_lt_of_lt_mul (Nat.mul_comm l t ▸ hidx_lt)⟩ : Fin l) = p := Fin.ext hdiv
    have hfinj : (⟨(p.val * t + j.val) % t, Nat.mod_lt _ ht⟩ : Fin t) = j := Fin.ext hmod
    simp only [hfinp, hfinj]

/-- Computable search for the smallest scale exponent `r ≥ 1` with `n ≤ q * 2 ^ r`. -/
private def minScaleAux (n q r : Nat) : Nat → Nat
  | 0 => r
  | fuel + 1 => if n ≤ q * 2 ^ r then r else minScaleAux n q (r + 1) fuel

private def minScale (n q : Nat) : Nat :=
  minScaleAux n q 1 n

private theorem minScaleAux_ge (n q : Nat) : ∀ fuel r, r ≤ minScaleAux n q r fuel
  | 0, _ => le_rfl
  | fuel + 1, r => by
      unfold minScaleAux
      split_ifs
      · exact le_rfl
      · exact (Nat.le_succ r).trans (minScaleAux_ge n q fuel (r + 1))

private theorem minScaleAux_spec (n q : Nat) :
    ∀ fuel r, n ≤ q * 2 ^ (r + fuel) → n ≤ q * 2 ^ (minScaleAux n q r fuel)
  | 0, r, h => by simpa [minScaleAux] using h
  | fuel + 1, r, h => by
      unfold minScaleAux
      split_ifs with hle
      · exact hle
      · refine minScaleAux_spec n q fuel (r + 1) ?_
        simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using h

private theorem minScaleAux_le (n q k : Nat) (hk : n ≤ q * 2 ^ k) :
    ∀ fuel r, r ≤ k → minScaleAux n q r fuel ≤ k
  | 0, _, hrk => hrk
  | fuel + 1, r, hrk => by
      unfold minScaleAux
      split_ifs with hle
      · exact hrk
      · have hne : r ≠ k := fun heq => hle (heq ▸ hk)
        exact minScaleAux_le n q k hk fuel (r + 1) (by omega)

private theorem minScale_ge_one (n q : Nat) : 1 ≤ minScale n q :=
  minScaleAux_ge n q n 1

private theorem minScale_spec {n q : Nat} (hq : 1 ≤ q) : n ≤ q * 2 ^ (minScale n q) := by
  refine minScaleAux_spec n q n 1 ?_
  have hn : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow : 2 ^ n ≤ 2 ^ (1 + n) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    n ≤ 2 ^ (1 + n) := hn.trans hpow
    _ = 1 * 2 ^ (1 + n) := (Nat.one_mul _).symm
    _ ≤ q * 2 ^ (1 + n) := Nat.mul_le_mul_right _ hq

private theorem minScale_le {n q r : Nat} (hr : 1 ≤ r) (hn : n ≤ q * 2 ^ r) :
    minScale n q ≤ r :=
  minScaleAux_le n q r hn n 1 hr

/-- **Existence of a Rigid $\mathbb{F}_2$ Hankel Matrix (Ajtai 2005, Theorem 4.2 & Lemma 3.7):**
For every `n : Nat`, there exists a single `n × n` Hankel matrix over `ZMod 2`
(generated by `h : Fin (n + n) → ZMod 2`) such that for EVERY scale `r_scale ≥ 1` and EVERY
`q × q` submatrix `(S, T)` with `n ≤ q * 2 ^ r_scale`, its `ZMod 2`-rank is at least
`q / (8192 * (r_scale + 16) ^ 2)`. -/
theorem ajtai05_exists_rigid_hankel_matrix (n : Nat) :
    ∃ h : Fin (n + n) → ZMod 2,
      ∀ (r_scale q : Nat) (S T : Finset (Fin n)),
        1 ≤ r_scale →
        n ≤ q * 2 ^ r_scale →
        S.card = q → T.card = q →
        q / (8192 * (r_scale + 16) ^ 2) ≤ subRank (hankelMatrix n n h) S T := by
  classical
  let tOf : Nat → Nat := fun q => 32 * (minScale n q + 16)
  let validQ : Finset Nat :=
    (Finset.range (n + 1)).filter (fun q => 1 ≤ q ∧ 8 * (tOf q * tOf q) ≤ q)
  let badForQ : Nat → Finset (Fin (n + n) → ZMod 2) := fun q =>
    let t := tOf q
    let l := q / (t * t)
    let Q' := l * t
    let r := l / 2
    let pairs := ((Finset.univ : Finset (Fin n)).powersetCard Q') ×ˢ
      ((Finset.univ : Finset (Fin n)).powersetCard Q')
    pairs.biUnion (fun uv =>
      if hcard : uv.1.card = l * t ∧ uv.2.card = l * t then
        if ∀ p : Fin l, t * t ≤ ((sortedBlock uv.1 hcard.1 p ×ˢ sortedBlock uv.2 hcard.2 p).image
            (fun ab => (⟨ab.1.val + ab.2.val, by omega⟩ : Fin (n + n)))).card then
          (Finset.univ : Finset (Fin (n + n) → ZMod 2)).filter (fun h =>
            subRank (hankelMatrix n n h) uv.1 uv.2 < l - r)
        else ∅
      else ∅)
  have hbad_bound : ∀ q ∈ validQ, (badForQ q).card * (n + 1) < 2 ^ (n + n) := by
    intro q hq
    obtain ⟨hq_lt, hq_pos, hq_ge⟩ := Finset.mem_filter.mp hq
    have hq_le_n : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_lt)
    set r_scale := minScale n q
    have hr : 1 ≤ r_scale := minScale_ge_one n q
    have hn_le : n ≤ q * 2 ^ r_scale := minScale_spec hq_pos
    set t := tOf q
    have ht_eq : t = 32 * (r_scale + 16) := rfl
    have ht_pos : 0 < t := by omega
    have ht_ge : 544 ≤ t := by omega
    set l := q / (t * t)
    set Q' := l * t
    set r := l / 2
    have hl_ge : 8 ≤ l := (Nat.le_div_iff_mul_le (by positivity)).mpr hq_ge
    have hlt2_le : l * (t * t) ≤ q := Nat.div_mul_le_self q (t * t)
    have hq_lt_succ : q < (l + 1) * (t * t) := by
      have hdiv := Nat.div_add_mod q (t * t)
      have hmod := Nat.mod_lt q (by positivity : 0 < t * t)
      have hrew : (l + 1) * (t * t) = (t * t) * (q / (t * t)) + t * t := by
        dsimp [l]; ring
      calc
        q = (t * t) * (q / (t * t)) + q % (t * t) := hdiv.symm
        _ < (t * t) * (q / (t * t)) + t * t := Nat.add_lt_add_left hmod _
        _ = (l + 1) * (t * t) := hrew.symm
    have hQ'_le_q : Q' * t ≤ q := by
      have heq : Q' * t = l * (t * t) := by dsimp [Q']; ring
      exact heq.le.trans hlt2_le
    have hQ'_le_n : Q' ≤ n :=
      (Nat.le_mul_of_pos_right Q' ht_pos).trans (hQ'_le_q.trans hq_le_n)
    have hcard_q : (badForQ q).card ≤
        (Nat.choose n Q') ^ 2 * (Nat.choose l r * 2 ^ (n + n - r * (t * t))) := by
      have hpair_card :
          (((Finset.univ : Finset (Fin n)).powersetCard Q') ×ˢ
            ((Finset.univ : Finset (Fin n)).powersetCard Q')).card = (Nat.choose n Q') ^ 2 := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, sq]
      calc
        (badForQ q).card
            ≤ ∑ uv ∈ ((Finset.univ : Finset (Fin n)).powersetCard Q') ×ˢ
                ((Finset.univ : Finset (Fin n)).powersetCard Q'),
                (if hcard : uv.1.card = l * t ∧ uv.2.card = l * t then
                  if ∀ p : Fin l, t * t ≤ ((sortedBlock uv.1 hcard.1 p ×ˢ
                      sortedBlock uv.2 hcard.2 p).image
                      (fun ab => (⟨ab.1.val + ab.2.val, by omega⟩ : Fin (n + n)))).card then
                    (Finset.univ : Finset (Fin (n + n) → ZMod 2)).filter (fun h =>
                      subRank (hankelMatrix n n h) uv.1 uv.2 < l - r)
                  else ∅
                else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _uv ∈ ((Finset.univ : Finset (Fin n)).powersetCard Q') ×ˢ
                ((Finset.univ : Finset (Fin n)).powersetCard Q'),
                (Nat.choose l r * 2 ^ (n + n - r * (t * t))) := by
              refine Finset.sum_le_sum fun uv _ => ?_
              split_ifs with hcard hsum
              · have hlem := ajtai05_hankel_blocks_rank_count (n₁ := n) (n₂ := n)
                  (l := l) (m := t * t) (r := r) (by omega)
                  (sortedBlock uv.1 hcard.1) (sortedBlock uv.2 hcard.2)
                  (sortedBlock_strictMono uv.1 hcard.1)
                  (sortedBlock_strictMono uv.2 hcard.2)
                  hsum
                rw [sortedBlock_biUnion uv.1 hcard.1 ht_pos,
                    sortedBlock_biUnion uv.2 hcard.2 ht_pos] at hlem
                exact hlem
              · simp
              · simp
        _ = (Nat.choose n Q') ^ 2 * (Nat.choose l r * 2 ^ (n + n - r * (t * t))) := by
              rw [Finset.sum_const, smul_eq_mul, hpair_card]
    set s := 2 * r_scale + 16
    have ht_pow : t ≤ 2 ^ (r_scale + 10) := linear_le_pow_two_shift r_scale hr
    have h2s_ge : 64 * t * 2 ^ r_scale ≤ 2 ^ s := by
      have hs_eq : 2 ^ s = 64 * 2 ^ (r_scale + 10) * 2 ^ r_scale := by
        have : s = 6 + (r_scale + 10) + r_scale := by omega
        rw [this, Nat.pow_add, Nat.pow_add]
      rw [hs_eq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 ht_pow)
    have hn_div_le : n / 2 ^ s ≤ q / (64 * t) := by
      have h1 : n / 2 ^ s ≤ (q * 2 ^ r_scale) / (64 * t * 2 ^ r_scale) :=
        (Nat.div_le_div_right hn_le).trans (Nat.div_le_div_left h2s_ge (by positivity))
      rwa [Nat.mul_div_mul_right q (64 * t) (by positivity)] at h1
    have hch_n : Nat.choose n Q' ≤ 2 ^ (s * Q' + 2 * (n / 2 ^ s + 1)) :=
      choose_le_pow_two hQ'_le_n s
    have hch_sq : (Nat.choose n Q') ^ 2 ≤ 2 ^ (2 * (s * Q' + 2 * (n / 2 ^ s + 1))) := by
      rw [sq, two_mul, Nat.pow_add]
      exact Nat.mul_le_mul hch_n hch_n
    have hch_l : Nat.choose l r ≤ 2 ^ l := by
      have hsum := Nat.sum_range_choose l
      have hmem : r ∈ Finset.range (l + 1) := Finset.mem_range.mpr (by omega)
      calc
        Nat.choose l r ≤ ∑ j ∈ Finset.range (l + 1), Nat.choose l j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        _ = 2 ^ l := hsum
    have hexp_ch : 2 * (s * Q' + 2 * (n / 2 ^ s + 1)) ≤ q / 8 + 4 := by
      have h16 : 16 * s + 16 ≤ t := by omega
      have hA : 16 * s * Q' + 16 * Q' ≤ q := by
        calc
          16 * s * Q' + 16 * Q' = (16 * s + 16) * Q' := by ring
          _ ≤ t * Q' := Nat.mul_le_mul_right Q' h16
          _ = Q' * t := Nat.mul_comm t Q'
          _ ≤ q := hQ'_le_q
      have hB1 : 32 * (n / 2 ^ s) ≤ q / (2 * t) := by
        refine (Nat.mul_le_mul_left 32 hn_div_le).trans ?_
        rw [Nat.le_div_iff_mul_le (by positivity)]
        have hrew : 32 * (q / (64 * t)) * (2 * t) = (q / (64 * t)) * (64 * t) := by ring
        rw [hrew]
        exact Nat.div_mul_le_self q (64 * t)
      have hB2 : q / (2 * t) ≤ 16 * Q' := by
        have hq2 : q ≤ (2 * t) * Q' := by
          have h1 : (l + 1) * (t * t) ≤ 2 * l * (t * t) :=
            Nat.mul_le_mul_right (t * t) (by omega)
          have h2 : 2 * l * (t * t) = (2 * t) * Q' := by dsimp [Q']; ring
          exact (Nat.le_of_lt hq_lt_succ).trans (h1.trans h2.le)
        have hdivQ : q / (2 * t) ≤ Q' :=
          (Nat.div_le_div_right hq2).trans (by rw [Nat.mul_div_cancel_left Q' (by positivity)])
        exact hdivQ.trans (Nat.le_mul_of_pos_left Q' (by decide : 0 < 16))
      have hB : 32 * (n / 2 ^ s) ≤ 16 * Q' := hB1.trans hB2
      have htight : 8 * (2 * s * Q' + 4 * (n / 2 ^ s)) ≤ q := by
        have hrew : 8 * (2 * s * Q' + 4 * (n / 2 ^ s)) = 16 * s * Q' + 32 * (n / 2 ^ s) := by ring
        rw [hrew]
        exact (Nat.add_le_add_left hB _).trans hA
      have hdiv8 : 2 * s * Q' + 4 * (n / 2 ^ s) ≤ q / 8 :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact htight)
      have hrew2 : 2 * (s * Q' + 2 * (n / 2 ^ s + 1)) = (2 * s * Q' + 4 * (n / 2 ^ s)) + 4 := by
        ring
      rw [hrew2]
      exact Nat.add_le_add_right hdiv8 4
    have hl_le : l ≤ q / 64 := by
      have h64 : 64 ≤ t * t := by
        exact (show 64 ≤ 544 * 544 by decide).trans (Nat.mul_le_mul ht_ge ht_ge)
      have h64l : 64 * l ≤ q :=
        (Nat.mul_le_mul_right l h64).trans (by rw [Nat.mul_comm]; exact hlt2_le)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h64l)
    have hq_big : 8 * (544 * 544) ≤ q :=
      (Nat.mul_le_mul_left 8 (Nat.mul_le_mul ht_ge ht_ge)).trans hq_ge
    have hn1_pow : n + 1 ≤ 2 ^ (q / 16) := by
      have hq32_ge : 1000 ≤ q / 32 := by omega
      have hq1_pow32 : q + 1 ≤ 2 ^ (q / 32) := by
        set u := q / 32
        have hcube := cube_le_pow_two u (by omega)
        have hqlt : q < (u + 1) * 32 := by omega
        have hu2 : 1000 * u ≤ u * u := Nat.mul_le_mul_right u hq32_ge
        have hu3 : 1000 * u * u ≤ u * u * u := Nat.mul_le_mul_right u hu2
        have hpow3 : u ^ 3 = u * u * u := by ring
        have hle1 : q + 1 ≤ 1000 * u := by omega
        have hle2 : 1000 * u ≤ 1000 * u * u := Nat.le_mul_of_pos_right _ (by omega)
        exact (hle1.trans (hle2.trans (hu3.trans hpow3.symm.le))).trans hcube
      have hr_le32 : r_scale ≤ q / 32 := by
        have h1 : 8 * (544 * t) ≤ q :=
          (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right t ht_ge)).trans hq_ge
        have h2 : 32 * r_scale ≤ t := by omega
        have h3 : 8 * (544 * (32 * r_scale)) ≤ q :=
          (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 544 h2)).trans h1
        have h4 : 32 * r_scale ≤ 8 * (544 * (32 * r_scale)) := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h4.trans h3)
      have hn1_le : n + 1 ≤ (q + 1) * 2 ^ r_scale := by
        have h2r : 1 ≤ 2 ^ r_scale := Nat.one_le_pow r_scale 2 (by omega)
        have hadd : q * 2 ^ r_scale + 1 ≤ q * 2 ^ r_scale + 2 ^ r_scale :=
          Nat.add_le_add_left h2r _
        have hrew : q * 2 ^ r_scale + 2 ^ r_scale = (q + 1) * 2 ^ r_scale := by ring
        exact (Nat.add_le_add_right hn_le 1).trans (hadd.trans hrew.le)
      calc
        n + 1 ≤ (q + 1) * 2 ^ r_scale := hn1_le
        _ ≤ 2 ^ (q / 32) * 2 ^ (q / 32) :=
              Nat.mul_le_mul hq1_pow32 (Nat.pow_le_pow_right (by omega) hr_le32)
        _ = 2 ^ (q / 32 + q / 32) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (q / 16) := Nat.pow_le_pow_right (by omega) (by omega)
    have hrm_ge : q / 3 < r * (t * t) := by
      have h3r : l + 1 ≤ 3 * r := by omega
      have hmul3 : (l + 1) * (t * t) ≤ 3 * (r * (t * t)) :=
        (Nat.mul_le_mul_right (t * t) h3r).trans (by rw [Nat.mul_assoc])
      have hq_lt_3rm : q < 3 * (r * (t * t)) := hq_lt_succ.trans_le hmul3
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hq_lt_3rm)
    have hrm_le_2n : r * (t * t) ≤ n + n := by
      have hr_le_l : r ≤ l := by omega
      exact (Nat.mul_le_mul_right (t * t) hr_le_l).trans
        (hlt2_le.trans (hq_le_n.trans (Nat.le_add_right n n)))
    have hexp_strict : (q / 8 + 4) + l + (q / 16) < r * (t * t) := by
      omega
    calc
      (badForQ q).card * (n + 1)
          ≤ (Nat.choose n Q') ^ 2 * (Nat.choose l r * 2 ^ (n + n - r * (t * t))) * (n + 1) :=
            Nat.mul_le_mul_right (n + 1) hcard_q
      _ ≤ 2 ^ (q / 8 + 4) * (2 ^ l * 2 ^ (n + n - r * (t * t))) * 2 ^ (q / 16) := by
            refine Nat.mul_le_mul (Nat.mul_le_mul ?_ (Nat.mul_le_mul_right _ hch_l)) hn1_pow
            exact hch_sq.trans (Nat.pow_le_pow_right (by omega) hexp_ch)
      _ = 2 ^ ((q / 8 + 4) + l + (q / 16) + (n + n - r * (t * t))) := by
            rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
            ring
      _ < 2 ^ (n + n) := by
            refine Nat.pow_lt_pow_right (by omega) ?_
            omega
  let allBad : Finset (Fin (n + n) → ZMod 2) := validQ.biUnion badForQ
  have hallBad_lt : allBad.card < 2 ^ (n + n) := by
    by_cases hne : validQ.Nonempty
    · have hvalid_card : validQ.card ≤ n + 1 := by
        calc
          validQ.card ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
          _ = n + 1 := Finset.card_range (n + 1)
      have hmul_lt : allBad.card * (n + 1) < 2 ^ (n + n) * (n + 1) := by
        calc
          allBad.card * (n + 1)
              ≤ (∑ q ∈ validQ, (badForQ q).card) * (n + 1) :=
                Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ q ∈ validQ, (badForQ q).card * (n + 1) := Finset.sum_mul _ _ _
          _ < ∑ _q ∈ validQ, 2 ^ (n + n) :=
                Finset.sum_lt_sum_of_nonempty hne (fun q hq => hbad_bound q hq)
          _ = validQ.card * 2 ^ (n + n) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (n + 1) * 2 ^ (n + n) := Nat.mul_le_mul_right _ hvalid_card
          _ = 2 ^ (n + n) * (n + 1) := Nat.mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [allBad, hne]
  have hexists : ∃ h : Fin (n + n) → ZMod 2, h ∉ allBad := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin (n + n) → ZMod 2)) ⊆ allBad := fun h _ => hall h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
    omega
  obtain ⟨h, hh_good⟩ := hexists
  refine ⟨h, fun r_scale q S T hr hn_le hS hT => ?_⟩
  by_cases hq_pos : 1 ≤ q
  · set t := tOf q
    have hr_le : minScale n q ≤ r_scale := minScale_le hr hn_le
    have hdenom_le : 8 * (t * t) ≤ 8192 * (r_scale + 16) ^ 2 := by
      have : 8 * (t * t) = 8192 * (minScale n q + 16) ^ 2 := by dsimp [t, tOf]; ring
      rw [this]
      exact Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left (by omega) 2)
    have hdiv_mono : q / (8192 * (r_scale + 16) ^ 2) ≤ q / (8 * (t * t)) :=
      Nat.div_le_div_left hdenom_le (by dsimp [t, tOf]; positivity)
    refine hdiv_mono.trans ?_
    by_cases hq_ge : 8 * (t * t) ≤ q
    · have ht_pos : 0 < t := by dsimp [t, tOf]; omega
      have hq_le_n : q ≤ n := by
        rw [← hS]
        exact (Finset.card_le_univ S).trans (by simp)
      have hq_valid : q ∈ validQ :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le_n), hq_pos, hq_ge⟩
      have hh_not_q : h ∉ badForQ q := fun hmem =>
        hh_good (Finset.mem_biUnion.mpr ⟨q, hq_valid, hmem⟩)
      set l := q / (t * t)
      set Q' := l * t
      set r := l / 2
      have hl_ge : 8 ≤ l := (Nat.le_div_iff_mul_le (by positivity)).mpr hq_ge
      have hlt2_le : l * (t * t) ≤ q := Nat.div_mul_le_self q (t * t)
      let Sblk : Fin l → Finset (Fin n) := fun p =>
        (Finset.univ : Finset (Fin (t * t))).image (fun j =>
          S.orderEmbOfFin hS ⟨p.val * (t * t) + j.val, by
            have h1 : (p.val + 1) * (t * t) ≤ l * (t * t) :=
              Nat.mul_le_mul_right (t * t) (Nat.succ_le_of_lt p.isLt)
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hj := j.isLt
            omega⟩)
      let Tblk : Fin l → Finset (Fin n) := fun p =>
        (Finset.univ : Finset (Fin (t * t))).image (fun j =>
          T.orderEmbOfFin hT ⟨p.val * (t * t) + j.val, by
            have h1 : (p.val + 1) * (t * t) ≤ l * (t * t) :=
              Nat.mul_le_mul_right (t * t) (Nat.succ_le_of_lt p.isLt)
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hj := j.isLt
            omega⟩)
      have hSblk_sub : ∀ p, Sblk p ⊆ S := fun p x hx => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.orderEmbOfFin_mem S hS _
      have hTblk_sub : ∀ p, Tblk p ⊆ T := fun p x hx => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.orderEmbOfFin_mem T hT _
      have hSblk_card : ∀ p, (Sblk p).card = t * t := fun p => by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          have := (S.orderEmbOfFin hS).injective hab
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      have hTblk_card : ∀ p, (Tblk p).card = t * t := fun p => by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          have := (T.orderEmbOfFin hT).injective hab
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      have hSblk_mono : ∀ p q' : Fin l, p.val < q'.val →
          ∀ i ∈ Sblk p, ∀ i' ∈ Sblk q', i.val < i'.val := by
        intro p q' hpq i hi i' hi'
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hi'
        have h1 : (p.val + 1) * (t * t) ≤ q'.val * (t * t) :=
          Nat.mul_le_mul_right (t * t) (Nat.succ_le_of_lt hpq)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hj1 := j₁.isLt
        exact (S.orderEmbOfFin hS).strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hTblk_mono : ∀ p q' : Fin l, p.val < q'.val →
          ∀ i ∈ Tblk p, ∀ i' ∈ Tblk q', i.val < i'.val := by
        intro p q' hpq i hi i' hi'
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hi'
        have h1 : (p.val + 1) * (t * t) ≤ q'.val * (t * t) :=
          Nat.mul_le_mul_right (t * t) (Nat.succ_le_of_lt hpq)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hj1 := j₁.isLt
        exact (T.orderEmbOfFin hT).strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hex_sub : ∀ p : Fin l, ∃ W₁ ⊆ Sblk p, ∃ W₂ ⊆ Tblk p,
          W₁.card = t ∧ W₂.card = t ∧
          ((W₁ ×ˢ W₂).image (fun ab => (⟨ab.1.val + ab.2.val, by omega⟩ : Fin (n + n)))).card =
            t * t := by
        intro p
        have h1 : ((Sblk p).image Fin.val).card = t * t := by
          rw [Finset.card_image_of_injective _ Fin.val_injective, hSblk_card p]
        have h2 : ((Tblk p).image Fin.val).card = t * t := by
          rw [Finset.card_image_of_injective _ Fin.val_injective, hTblk_card p]
        obtain ⟨A', hA'sub, B', hB'sub, hA'card, hB'card, hsum⟩ :=
          ajtai05_sumset_square_sub ht_pos ((Sblk p).image Fin.val) ((Tblk p).image Fin.val) h1 h2
        let W₁ := (Sblk p).filter (fun i => i.val ∈ A')
        let W₂ := (Tblk p).filter (fun j => j.val ∈ B')
        have hW₁_img : W₁.image Fin.val = A' := by
          ext k
          simp only [W₁, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨i, ⟨_, hiA⟩, rfl⟩; exact hiA
          · intro hk
            obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (hA'sub hk)
            exact ⟨i, ⟨hiS, hk⟩, rfl⟩
        have hW₂_img : W₂.image Fin.val = B' := by
          ext k
          simp only [W₂, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨j, ⟨_, hjB⟩, rfl⟩; exact hjB
          · intro hk
            obtain ⟨j, hjT, rfl⟩ := Finset.mem_image.mp (hB'sub hk)
            exact ⟨j, ⟨hjT, hk⟩, rfl⟩
        have hW₁_card : W₁.card = t := by
          rw [← Finset.card_image_of_injective W₁ Fin.val_injective, hW₁_img, hA'card]
        have hW₂_card : W₂.card = t := by
          rw [← Finset.card_image_of_injective W₂ Fin.val_injective, hW₂_img, hB'card]
        refine ⟨W₁, Finset.filter_subset _ _, W₂, Finset.filter_subset _ _, hW₁_card, hW₂_card, ?_⟩
        have hsum_img :
            ((W₁ ×ˢ W₂).image (fun ab => (⟨ab.1.val + ab.2.val, by omega⟩ : Fin (n + n)))).image Fin.val =
            (A' ×ˢ B').image (fun ab => ab.1 + ab.2) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_product, ← hW₁_img, ← hW₂_img]
          constructor
          · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, rfl⟩
            exact ⟨(a.val, b.val), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
          · rintro ⟨⟨k₁, k₂⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
            exact ⟨⟨a.val + b.val, by omega⟩, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hsum_img, hsum]
      choose W₁ hW₁_sub W₂ hW₂_sub hW₁_card hW₂_card hW_sum using hex_sub
      have hW₁_mono : ∀ p q' : Fin l, p.val < q'.val →
          ∀ i ∈ W₁ p, ∀ i' ∈ W₁ q', i.val < i'.val := fun p q' hpq i hi i' hi' =>
        hSblk_mono p q' hpq i (hW₁_sub p hi) i' (hW₁_sub q' hi')
      have hW₂_mono : ∀ p q' : Fin l, p.val < q'.val →
          ∀ j ∈ W₂ p, ∀ j' ∈ W₂ q', j.val < j'.val := fun p q' hpq j hj j' hj' =>
        hTblk_mono p q' hpq j (hW₂_sub p hj) j' (hW₂_sub q' hj')
      obtain ⟨hU'card, hU'blk⟩ := sortedBlock_eq_of_strictMono ht_pos W₁ hW₁_card hW₁_mono
      obtain ⟨hV'card, hV'blk⟩ := sortedBlock_eq_of_strictMono ht_pos W₂ hW₂_card hW₂_mono
      set U' := Finset.univ.biUnion W₁
      set V' := Finset.univ.biUnion W₂
      have hU'sub : U' ⊆ S := by
        intro x hx
        obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx
        exact hSblk_sub p (hW₁_sub p hxp)
      have hV'sub : V' ⊆ T := by
        intro x hx
        obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx
        exact hTblk_sub p (hW₂_sub p hxp)
      have hsum_cond : ∀ p : Fin l,
          t * t ≤ ((sortedBlock U' hU'card p ×ˢ sortedBlock V' hV'card p).image
            (fun ab => (⟨ab.1.val + ab.2.val, by omega⟩ : Fin (n + n)))).card := by
        intro p
        rw [hU'blk p, hV'blk p, hW_sum p]
      have hrk_ge : l - r ≤ subRank (hankelMatrix n n h) U' V' := by
        by_contra hlt
        push Not at hlt
        apply hh_not_q
        dsimp only [badForQ]
        refine Finset.mem_biUnion.mpr ⟨(U', V'), ?_, ?_⟩
        · exact Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U', hU'card⟩,
             Finset.mem_powersetCard.mpr ⟨Finset.subset_univ V', hV'card⟩⟩
        · dsimp only
          rw [dite_eq_left_of_eq_true (eq_true (And.intro hU'card hV'card))]
          split_ifs with h2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, hlt⟩
          · exact absurd hsum_cond h2
      have hmono_rk : subRank (hankelMatrix n n h) U' V' ≤ subRank (hankelMatrix n n h) S T :=
        subRank_mono _ hU'sub hV'sub
      have hq_div_le : q / (8 * (t * t)) ≤ l - r := by
        have : q / (8 * (t * t)) = l / 8 := by
          dsimp [l]
          rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
        omega
      exact hq_div_le.trans (hrk_ge.trans hmono_rk)
    · have hzero : q / (8 * (t * t)) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hzero]
      exact Nat.zero_le _
  · have hq0 : q = 0 := by omega
    subst hq0
    simp


/-! ## Section 2: Hankel Quadratic Form & Monochromatic Rectangle Impossibility -/

/-- Cast a Boolean bit to `ZMod 2` (`true ↦ 1`, `false ↦ 0`). -/
def bitZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- `bitZ2` is injective on `Bool`. -/
theorem bitZ2_injective : Function.Injective bitZ2 := by
  intro a b h
  cases a <;> cases b <;> simp [bitZ2] at h ⊢

/-- Round-trip identity `bitZ2 (decide (z = 1)) = z` on `ZMod 2`. -/
theorem bitZ2_decide_eq_one (z : ZMod 2) : bitZ2 (decide (z = 1)) = z := by
  fin_cases z <;> rfl

/-- Strictly upper-triangular `ZMod 2` quadratic form induced by a Hankel generator
`h : Fin (n + n) → ZMod 2`: outputs `true` iff `∑_{i < j} h(i + j) · x_i · x_j = 1 (mod 2)`. -/
def hankelQuadForm {n : Nat} (h : Fin (n + n) → ZMod 2) (x : Input n) : Bool :=
  let A := hankelMatrix n n h
  let val : ZMod 2 :=
    ∑ i : Fin n, ∑ j : Fin n,
      if i < j then A i j * bitZ2 (x i) * bitZ2 (x j) else 0
  decide (val = 1)

/-- Reindexing a matrix by row and column bijections preserves its `ZMod 2`-rank. -/
private theorem rank_submatrix_equiv {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (M : Matrix α β (ZMod 2)) (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (M.submatrix e₁ e₂).rank = M.rank := by
  unfold Matrix.rank
  let L₁ : (α → ZMod 2) ≃ₗ[ZMod 2] (α' → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e₁
  let L₂ : (β' → ZMod 2) ≃ₗ[ZMod 2] (β → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e₂.symm
  have hcomp : (M.submatrix e₁ e₂).mulVecLin =
      L₁.toLinearMap.comp (M.mulVecLin.comp L₂.toLinearMap) := by
    ext v i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, L₁, L₂,
      LinearEquiv.funCongrLeft_apply]
    refine Fintype.sum_equiv e₂ _ _ fun j => ?_
    simp
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range L₂, Submodule.map_top, LinearEquiv.finrank_map_eq]

/-- `subRank A S T` equals the rank of the `q × q` matrix indexed via `orderEmbOfFin`. -/
theorem subRank_eq_orderEmb_rank {n q : Nat} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    {S T : Finset (Fin n)} (hS : S.card = q) (hT : T.card = q) :
    (Matrix.of (fun i j : Fin q => A (S.orderEmbOfFin hS i) (T.orderEmbOfFin hT j))).rank =
      subRank A S T := by
  let eS : Fin q ≃ S :=
    Equiv.ofBijective (fun i => ⟨S.orderEmbOfFin hS i, Finset.orderEmbOfFin_mem S hS i⟩)
      ⟨fun i₁ i₂ h => (S.orderEmbOfFin hS).injective (congrArg Subtype.val h),
       fun s => by
         have hmem : s.1 ∈ Set.range (S.orderEmbOfFin hS) := by
           rw [Finset.range_orderEmbOfFin S hS]; exact s.2
         obtain ⟨i, hi⟩ := hmem
         exact ⟨i, Subtype.ext hi⟩⟩
  let eT : Fin q ≃ T :=
    Equiv.ofBijective (fun j => ⟨T.orderEmbOfFin hT j, Finset.orderEmbOfFin_mem T hT j⟩)
      ⟨fun j₁ j₂ h => (T.orderEmbOfFin hT).injective (congrArg Subtype.val h),
       fun t => by
         have hmem : t.1 ∈ Set.range (T.orderEmbOfFin hT) := by
           rw [Finset.range_orderEmbOfFin T hT]; exact t.2
         obtain ⟨j, hj⟩ := hmem
         exact ⟨j, Subtype.ext hj⟩⟩
  have hmat : Matrix.of (fun i j : Fin q => A (S.orderEmbOfFin hS i) (T.orderEmbOfFin hT j)) =
      (submatrixOfFinset A S T).submatrix eS eT := by
    ext i j; rfl
  rw [hmat, rank_submatrix_equiv]
  rfl

/-- **Bilinear Decomposition on Strictly Ordered Embedded Rectangles:**
On any strictly ordered `EmbeddedRect n` (`∀ i ∈ W₁, ∀ j ∈ W₂, i < j`), the `ZMod 2` value of
`hankelQuadForm h (rect.evalPoint η₁ η₂)` equals the exact `W₁ × W₂` Hankel bilinear form plus
unary functions `g₁ η₁`, `g₂ η₂`, and a constant `c₀`. -/
theorem hankelQuadForm_on_ordered_rect {n : Nat} (h : Fin (n + n) → ZMod 2)
    (rect : EmbeddedRect n) (hord : rect.IsOrdered) :
    ∃ (g₁ : (rect.W₁ → Bool) → ZMod 2) (g₂ : (rect.W₂ → Bool) → ZMod 2) (c₀ : ZMod 2),
      ∀ (η₁ : rect.W₁ → Bool) (η₂ : rect.W₂ → Bool),
        bitZ2 (hankelQuadForm h (rect.evalPoint η₁ η₂)) =
          (∑ i : rect.W₁, ∑ j : rect.W₂,
            hankelMatrix n n h i.1 j.1 * bitZ2 (η₁ i) * bitZ2 (η₂ j)) +
          g₁ η₁ + g₂ η₂ + c₀ := by
  classical
  let A := hankelMatrix n n h
  let term : Input n → Fin n → Fin n → ZMod 2 :=
    fun x i j => if i < j then A i j * bitZ2 (x i) * bitZ2 (x j) else 0
  let x₁ : (rect.W₁ → Bool) → Input n := fun η₁ => override rect.base rect.W₁ η₁
  let x₂ : (rect.W₂ → Bool) → Input n := fun η₂ => override rect.base rect.W₂ η₂
  let g₁ : (rect.W₁ → Bool) → ZMod 2 := fun η₁ =>
    ∑ i : Fin n, ∑ j : Fin n,
      if (i ∈ rect.W₁ ∨ j ∈ rect.W₁) ∧ ¬ (i ∈ rect.W₁ ∧ j ∈ rect.W₂) ∧ ¬ (i ∈ rect.W₂ ∧ j ∈ rect.W₁)
      then term (x₁ η₁) i j else 0
  let g₂ : (rect.W₂ → Bool) → ZMod 2 := fun η₂ =>
    ∑ i : Fin n, ∑ j : Fin n,
      if (i ∈ rect.W₂ ∨ j ∈ rect.W₂) ∧ ¬ (i ∈ rect.W₁ ∧ j ∈ rect.W₂) ∧ ¬ (i ∈ rect.W₂ ∧ j ∈ rect.W₁)
      then term (x₂ η₂) i j else 0
  let c₀ : ZMod 2 :=
    ∑ i : Fin n, ∑ j : Fin n,
      if i ∉ rect.W₁ ∧ j ∉ rect.W₁ ∧ i ∉ rect.W₂ ∧ j ∉ rect.W₂
      then term rect.base i j else 0
  refine ⟨g₁, g₂, c₀, fun η₁ η₂ => ?_⟩
  unfold hankelQuadForm
  rw [bitZ2_decide_eq_one]
  set pt := rect.evalPoint η₁ η₂
  have hpt_x1 : ∀ v : Fin n, v ∉ rect.W₂ → pt v = x₁ η₁ v := fun v hv2 => by
    dsimp only [pt, EmbeddedRect.evalPoint, x₁]
    exact override_not_mem _ _ _ hv2
  have hpt_x2 : ∀ v : Fin n, v ∉ rect.W₁ → pt v = x₂ η₂ v := fun v hv1 => by
    by_cases hv2 : v ∈ rect.W₂
    · dsimp only [pt, x₂]
      rw [EmbeddedRect.evalPoint_mem_right rect η₁ η₂ hv2, override_mem _ _ _ hv2]
    · dsimp only [pt, x₂]
      rw [EmbeddedRect.evalPoint_not_mem rect η₁ η₂ hv1 hv2, override_not_mem _ _ _ hv2]
  have hpw : ∀ i j : Fin n,
      term pt i j =
        (if hi : i ∈ rect.W₁ then if hj : j ∈ rect.W₂ then
          A i j * bitZ2 (η₁ ⟨i, hi⟩) * bitZ2 (η₂ ⟨j, hj⟩) else 0 else 0) +
        (if (i ∈ rect.W₁ ∨ j ∈ rect.W₁) ∧ ¬ (i ∈ rect.W₁ ∧ j ∈ rect.W₂) ∧ ¬ (i ∈ rect.W₂ ∧ j ∈ rect.W₁)
          then term (x₁ η₁) i j else 0) +
        (if (i ∈ rect.W₂ ∨ j ∈ rect.W₂) ∧ ¬ (i ∈ rect.W₁ ∧ j ∈ rect.W₂) ∧ ¬ (i ∈ rect.W₂ ∧ j ∈ rect.W₁)
          then term (x₂ η₂) i j else 0) +
        (if i ∉ rect.W₁ ∧ j ∉ rect.W₁ ∧ i ∉ rect.W₂ ∧ j ∉ rect.W₂
          then term rect.base i j else 0) := by
    intro i j
    by_cases hi1 : i ∈ rect.W₁
    · have hi2 : i ∉ rect.W₂ := Finset.disjoint_left.mp rect.disj hi1
      by_cases hj2 : j ∈ rect.W₂
      · have hj1 : j ∉ rect.W₁ := Finset.disjoint_right.mp rect.disj hj2
        have hilt : i < j := hord i hi1 j hj2
        simp [term, hi1, hi2, hj1, hj2, hilt, pt]
      · simp only [hi1, hi2, hj2, true_or, and_false, false_and, not_false_eq_true, and_self,
          or_false, false_and, not_true_eq_false, ↓reduceDIte, ↓reduceIte, zero_add, add_zero]
        dsimp only [term]
        rw [hpt_x1 i hi2, hpt_x1 j hj2]
    · by_cases hi2 : i ∈ rect.W₂
      · by_cases hj1 : j ∈ rect.W₁
        · have hj2 : j ∉ rect.W₂ := Finset.disjoint_left.mp rect.disj hj1
          have hnotlt : ¬ i < j := not_lt_of_gt (hord j hj1 i hi2)
          simp [term, hi1, hi2, hj1, hj2, hnotlt]
        · simp only [hi1, hi2, hj1, or_self, false_and, true_or, not_false_eq_true, and_self,
            not_true_eq_false, and_false, ↓reduceDIte, ↓reduceIte, zero_add, add_zero]
          dsimp only [term]
          rw [hpt_x2 i hi1, hpt_x2 j hj1]
      · by_cases hj1 : j ∈ rect.W₁
        · have hj2 : j ∉ rect.W₂ := Finset.disjoint_left.mp rect.disj hj1
          simp only [hi1, hi2, hj1, hj2, or_true, false_and, not_false_eq_true, and_self,
            or_false, not_true_eq_false, and_false, ↓reduceDIte, ↓reduceIte, zero_add, add_zero]
          dsimp only [term]
          rw [hpt_x1 i hi2, hpt_x1 j hj2]
        · by_cases hj2 : j ∈ rect.W₂
          · simp only [hi1, hi2, hj1, hj2, or_false, false_and, or_true, not_false_eq_true,
              and_self, not_true_eq_false, and_false, ↓reduceDIte, ↓reduceIte, zero_add, add_zero]
            dsimp only [term]
            rw [hpt_x2 i hi1, hpt_x2 j hj1]
          · simp only [hi1, hi2, hj1, hj2, or_self, false_and, not_false_eq_true, and_self,
              ↓reduceDIte, ↓reduceIte, zero_add]
            dsimp only [term, pt]
            rw [EmbeddedRect.evalPoint_not_mem rect η₁ η₂ hi1 hi2,
              EmbeddedRect.evalPoint_not_mem rect η₁ η₂ hj1 hj2]
  have hsum_split :
      (∑ i : Fin n, ∑ j : Fin n, term pt i j) =
      (∑ i : Fin n, ∑ j : Fin n,
        if hi : i ∈ rect.W₁ then if hj : j ∈ rect.W₂ then
          A i j * bitZ2 (η₁ ⟨i, hi⟩) * bitZ2 (η₂ ⟨j, hj⟩) else 0 else 0) +
      g₁ η₁ + g₂ η₂ + c₀ := by
    dsimp only [g₁, g₂, c₀]
    simp_rw [hpw, Finset.sum_add_distrib]
  have hcross :
      (∑ i : Fin n, ∑ j : Fin n,
        if hi : i ∈ rect.W₁ then if hj : j ∈ rect.W₂ then
          A i j * bitZ2 (η₁ ⟨i, hi⟩) * bitZ2 (η₂ ⟨j, hj⟩) else 0 else 0) =
      ∑ i : rect.W₁, ∑ j : rect.W₂, A i.1 j.1 * bitZ2 (η₁ i) * bitZ2 (η₂ j) := by
    have hinner : ∀ (i : Fin n) (hi : i ∈ rect.W₁),
        (∑ j : Fin n, if hj : j ∈ rect.W₂ then
          A i j * bitZ2 (η₁ ⟨i, hi⟩) * bitZ2 (η₂ ⟨j, hj⟩) else 0) =
        ∑ j : rect.W₂, A i j.1 * bitZ2 (η₁ ⟨i, hi⟩) * bitZ2 (η₂ j) := by
      intro i hi
      rw [← Finset.sum_subset (Finset.subset_univ rect.W₂) (fun j _ hj => by simp [hj])]
      rw [← Finset.sum_attach (s := rect.W₂)]
      rw [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun j _ => by simp [j.2]
    have houter :
        (∑ i : Fin n, ∑ j : Fin n,
          if hi : i ∈ rect.W₁ then if hj : j ∈ rect.W₂ then
            A i j * bitZ2 (η₁ ⟨i, hi⟩) * bitZ2 (η₂ ⟨j, hj⟩) else 0 else 0) =
        ∑ i : Fin n, if hi : i ∈ rect.W₁ then
          ∑ j : rect.W₂, A i j.1 * bitZ2 (η₁ ⟨i, hi⟩) * bitZ2 (η₂ j) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ rect.W₁
      · simp only [hi, ↓reduceDIte]
        exact hinner i hi
      · simp [hi]
    rw [houter]
    rw [← Finset.sum_subset (Finset.subset_univ rect.W₁) (fun i _ hi => by simp [hi])]
    rw [← Finset.sum_attach (s := rect.W₁)]
    rw [Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun i _ => by simp [i.2]
  simpa only [term, A, hcross] using hsum_split

/-- Two-value pigeonhole principle over `ZMod 2`: some fiber has at least half the elements. -/
private theorem pigeonhole_zmod2 {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ZMod 2) :
    ∃ c : ZMod 2, S.card ≤ 2 * (S.filter (fun x => f x = c)).card := by
  let S0 := S.filter (fun x => f x = 0)
  let S1 := S.filter (fun x => f x = 1)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    rw [e0] at e1
    exact absurd e1 (by decide)
  have hunion : S0 ∪ S1 = S := by
    ext x
    simp only [Finset.mem_union, S0, S1, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hcases : f x = 0 ∨ f x = 1 := by
        generalize f x = z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hcases with h0 | h1
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h1⟩
  have hsum : S0.card + S1.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_cases hle : S1.card ≤ S0.card
  · exact ⟨0, by dsimp only [S0, S1] at hsum hle; omega⟩
  · exact ⟨1, by dsimp only [S0, S1] at hsum hle; omega⟩

/-- **Ordered Monochromatic Rectangle Impossibility for Rigid Hankel Quadratic Forms:**
No strictly ordered monochromatic embedded rectangle for `hankelQuadForm h` can simultaneously
achieve `|Y₁|, |Y₂| ≥ 2 ^ (q - q / (65536 * (r_scale + 16)^2))` when
`subRank (hankelMatrix n n h) rect.W₂ rect.W₁ ≥ q / (8192 * (r_scale + 16)^2) ≥ 16`. -/
theorem ajtai05_ordered_rect_impossible_for_rigid_hankel {n r_scale q : Nat}
    (h : Fin (n + n) → ZMod 2) (rect : EmbeddedRect n) (b : Bool)
    (hmono : rect.IsMonochromatic (hankelQuadForm h) b)
    (hord : rect.IsOrdered)
    (hW₁ : rect.W₁.card = q) (hW₂ : rect.W₂.card = q)
    (hrk : q / (8192 * (r_scale + 16) ^ 2) ≤ subRank (hankelMatrix n n h) rect.W₂ rect.W₁)
    (hq16 : 16 ≤ q / (8192 * (r_scale + 16) ^ 2))
    (hY₁ : 2 ^ (q - q / (65536 * (r_scale + 16) ^ 2)) ≤ rect.Y₁.card)
    (hY₂ : 2 ^ (q - q / (65536 * (r_scale + 16) ^ 2)) ≤ rect.Y₂.card) :
    False := by
  classical
  obtain ⟨g₁, g₂, c₀, hdecomp⟩ := hankelQuadForm_on_ordered_rect h rect hord
  obtain ⟨c₁, hc₁⟩ := pigeonhole_zmod2 rect.Y₁ g₁
  obtain ⟨c₂, hc₂⟩ := pigeonhole_zmod2 rect.Y₂ g₂
  set Y₁' := rect.Y₁.filter (fun η₁ => g₁ η₁ = c₁)
  set Y₂' := rect.Y₂.filter (fun η₂ => g₂ η₂ = c₂)
  set D₂ := (r_scale + 16) ^ 2
  set R := q / (8192 * D₂)
  set d₀ := q / (65536 * D₂)
  have hd₀_8 : 8 * d₀ ≤ R := by
    have hdiv : d₀ = R / 8 := by
      dsimp only [d₀, R]
      have h65 : 65536 * D₂ = (8192 * D₂) * 8 := by ring
      rw [h65, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    exact Nat.mul_div_le R 8
  have hR_le_q : R ≤ q := Nat.div_le_self q _
  have hd1_le_q : d₀ + 1 ≤ q := by omega
  have hY₁'_lb : 2 ^ (q - (d₀ + 1)) ≤ Y₁'.card := by
    have hpow : 2 * 2 ^ (q - (d₀ + 1)) = 2 ^ (q - d₀) := by
      have hsub : q - d₀ = (q - (d₀ + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    have hmul : 2 * 2 ^ (q - (d₀ + 1)) ≤ 2 * Y₁'.card := by
      rw [hpow]
      exact hY₁.trans hc₁
    omega
  have hY₂'_lb : 2 ^ (q - (d₀ + 1)) ≤ Y₂'.card := by
    have hpow : 2 * 2 ^ (q - (d₀ + 1)) = 2 ^ (q - d₀) := by
      have hsub : q - d₀ = (q - (d₀ + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    have hmul : 2 * 2 ^ (q - (d₀ + 1)) ≤ 2 * Y₂'.card := by
      rw [hpow]
      exact hY₂.trans hc₂
    omega
  let e₁ := rect.W₁.orderEmbOfFin hW₁
  let e₂ := rect.W₂.orderEmbOfFin hW₂
  let enc₁ : (rect.W₁ → Bool) → (Fin q → ZMod 2) :=
    fun η₁ i => bitZ2 (η₁ ⟨e₁ i, Finset.orderEmbOfFin_mem rect.W₁ hW₁ i⟩)
  let enc₂ : (rect.W₂ → Bool) → (Fin q → ZMod 2) :=
    fun η₂ j => bitZ2 (η₂ ⟨e₂ j, Finset.orderEmbOfFin_mem rect.W₂ hW₂ j⟩)
  have henc₁_inj : Function.Injective enc₁ := by
    intro a₁ a₂ heq
    funext s
    have hmem : s.1 ∈ Set.range e₁ := by
      rw [Finset.range_orderEmbOfFin rect.W₁ hW₁]; exact s.2
    obtain ⟨i, hi⟩ := hmem
    have hval := bitZ2_injective (congrFun heq i)
    have hsub : (⟨e₁ i, Finset.orderEmbOfFin_mem rect.W₁ hW₁ i⟩ : rect.W₁) = s := Subtype.ext hi
    rwa [hsub] at hval
  have henc₂_inj : Function.Injective enc₂ := by
    intro a₁ a₂ heq
    funext s
    have hmem : s.1 ∈ Set.range e₂ := by
      rw [Finset.range_orderEmbOfFin rect.W₂ hW₂]; exact s.2
    obtain ⟨j, hj⟩ := hmem
    have hval := bitZ2_injective (congrFun heq j)
    have hsub : (⟨e₂ j, Finset.orderEmbOfFin_mem rect.W₂ hW₂ j⟩ : rect.W₂) = s := Subtype.ext hj
    rwa [hsub] at hval
  set X := Y₁'.image enc₁
  set Y := Y₂'.image enc₂
  have hX_card : 2 ^ (q - (d₀ + 1)) ≤ X.card := by
    rw [Finset.card_image_of_injective _ henc₁_inj]; exact hY₁'_lb
  have hY_card : 2 ^ (q - (d₀ + 1)) ≤ Y.card := by
    rw [Finset.card_image_of_injective _ henc₂_inj]; exact hY₂'_lb
  let B : Matrix (Fin q) (Fin q) (ZMod 2) :=
    Matrix.of (fun j i : Fin q => hankelMatrix n n h (e₂ j) (e₁ i))
  have hBrank : R ≤ B.rank := by
    rw [subRank_eq_orderEmb_rank (hankelMatrix n n h) hW₂ hW₁]
    exact hrk
  have hdim : 2 * q < (q - (d₀ + 1)) + (q - (d₀ + 1)) + R := by omega
  refine ajtai05_bilinear_nonconstant B hBrank X Y hX_card hY_card hdim ?_
  refine ⟨bitZ2 b - (c₁ + c₂ + c₀), fun u hu v hv => ?_⟩
  obtain ⟨η₁, hη₁, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨η₂, hη₂, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hη₁Y, hg₁⟩ := Finset.mem_filter.mp hη₁
  obtain ⟨hη₂Y, hg₂⟩ := Finset.mem_filter.mp hη₂
  have hform_eq :
      dotProduct (B.mulVec (enc₁ η₁)) (enc₂ η₂) =
      ∑ i : rect.W₁, ∑ j : rect.W₂,
        hankelMatrix n n h i.1 j.1 * bitZ2 (η₁ i) * bitZ2 (η₂ j) := by
    simp only [dotProduct, Matrix.mulVec, B, Matrix.of_apply, enc₁, enc₂, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsym : ∀ (i j : Fin q),
        hankelMatrix n n h (e₂ j) (e₁ i) = hankelMatrix n n h (e₁ i) (e₂ j) := by
      intro i j
      unfold hankelMatrix
      congr 1
      ext
      exact Nat.add_comm _ _
    simp_rw [hsym]
    let σ₁ : Fin q ≃ rect.W₁ :=
      Equiv.ofBijective (fun i => ⟨e₁ i, Finset.orderEmbOfFin_mem rect.W₁ hW₁ i⟩)
        ⟨fun i₁ i₂ he => e₁.injective (congrArg Subtype.val he),
         fun s => by
           have hm : s.1 ∈ Set.range e₁ := by
             rw [Finset.range_orderEmbOfFin rect.W₁ hW₁]; exact s.2
           obtain ⟨i, hi⟩ := hm; exact ⟨i, Subtype.ext hi⟩⟩
    let σ₂ : Fin q ≃ rect.W₂ :=
      Equiv.ofBijective (fun j => ⟨e₂ j, Finset.orderEmbOfFin_mem rect.W₂ hW₂ j⟩)
        ⟨fun j₁ j₂ he => e₂.injective (congrArg Subtype.val he),
         fun s => by
           have hm : s.1 ∈ Set.range e₂ := by
             rw [Finset.range_orderEmbOfFin rect.W₂ hW₂]; exact s.2
           obtain ⟨j, hj⟩ := hm; exact ⟨j, Subtype.ext hj⟩⟩
    refine Fintype.sum_equiv σ₁ _ _ fun i => ?_
    refine Fintype.sum_equiv σ₂ _ _ fun j => ?_
    rfl
  have hval := hdecomp η₁ η₂
  rw [hmono η₁ hη₁Y η₂ hη₂Y, hg₁, hg₂, ← hform_eq] at hval
  have heq : bitZ2 b = dotProduct (B.mulVec (enc₁ η₁)) (enc₂ η₂) + (c₁ + c₂ + c₀) := by
    rw [hval]; ring
  rw [heq, add_sub_cancel_right]

/-- **Linear-Time Exponential Size Lower Bound for Rigid Hankel Quadratic Forms (Ajtai 2005):**
For every `k ≥ 1` and every `n ≥ ajtai05MinN k`, there exists a Hankel generator
`h : Fin (n + n) → ZMod 2` such that every deterministic Boolean branching program `B : BoolBP n`
computing `hankelQuadForm h` in length `B.length ≤ k * n` satisfies
`2 ^ (n / ajtai05SizeExpDiv k) < B.size`. -/
theorem ajtai05_hankel_quadform_linear_time_exp_size_lb {n k : Nat}
    (hk : 1 ≤ k) (hn : ajtai05MinN k ≤ n) :
    ∃ h : Fin (n + n) → ZMod 2,
      ∀ B : BoolBP n,
        (∀ x : Input n, B.eval x = hankelQuadForm h x) →
        B.length ≤ k * n →
        2 ^ (n / ajtai05SizeExpDiv k) < B.size := by
  obtain ⟨h, hrigid⟩ := ajtai05_exists_rigid_hankel_matrix n
  refine ⟨h, fun B heval hlen => ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨rect, b, r_scale, q, hmono, hord, hW₁, hW₂, hr_ge, hn_q, hq16, hY₁, hY₂⟩ :=
    ajtai05_embedded_rectangle_extraction hk hn B hlen hle
  have hmono_h : rect.IsMonochromatic (hankelQuadForm h) b := fun η₁ h1 η₂ h2 => by
    rw [← heval]; exact hmono η₁ h1 η₂ h2
  have hrk := hrigid r_scale q rect.W₂ rect.W₁ hr_ge hn_q hW₂ hW₁
  exact ajtai05_ordered_rect_impossible_for_rigid_hankel h rect b hmono_h hord hW₁ hW₂ hrk hq16
    hY₁ hY₂

/-! ## Section 3: Explicit Polynomial-Time Boolean Function `hankelEval` & Flagship Theorems -/

/-- **Explicit Uniform Polynomial-Time Boolean Function `hankelEval` (Ajtai 2005 Bilinear
Evaluation on `3 * m` Bits):**
Splits the `3 * m`-bit input `xh` into `x : Input m` (first `m` bits) and a Hankel generator
`h : Fin (m + m) → ZMod 2` (remaining `2 * m` bits), and evaluates
`hankelQuadForm h x = ∑_{i < j < m} h(i + j) · x_i · x_j (mod 2)`. -/
def hankelEval (m : Nat) (xh : Input (3 * m)) : Bool :=
  let x : Input m := fun i => xh ⟨i.val, by omega⟩
  let h : Fin (m + m) → ZMod 2 := fun idx => bitZ2 (xh ⟨m + idx.val, by omega⟩)
  hankelQuadForm h x

/-- Combine `x : Input m` and `h : Fin (m + m) → ZMod 2` into an input `Input (3 * m)`. -/
def combineInput {m : Nat} (x : Input m) (h : Fin (m + m) → ZMod 2) : Input (3 * m) :=
  fun i => if hi : i.val < m then x ⟨i.val, hi⟩ else decide (h ⟨i.val - m, by omega⟩ = 1)

/-- Evaluating `hankelEval m` on `combineInput x h` recovers `hankelQuadForm h x`. -/
theorem hankelEval_combineInput {m : Nat} (x : Input m) (h : Fin (m + m) → ZMod 2) :
    hankelEval m (combineInput x h) = hankelQuadForm h x := by
  unfold hankelEval combineInput
  have hx : (fun i : Fin m =>
      if hi : i.val < m then x ⟨i.val, hi⟩ else decide (h ⟨i.val - m, by omega⟩ = 1)) = x := by
    funext i; simp [i.isLt]
  have hh : (fun idx : Fin (m + m) =>
      bitZ2 (if hi : m + idx.val < m then x ⟨m + idx.val, hi⟩
        else decide (h ⟨m + idx.val - m, by omega⟩ = 1))) = h := by
    funext idx
    have hnot : ¬ (m + idx.val < m) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact bitZ2_decide_eq_one (h idx)
  rw [hx, hh]

/-- Hardwire the last `2 * m` input bits of `B : BoolBP (3 * m)` to a fixed Hankel generator
`h : Fin (m + m) → ZMod 2`, preserving `size` and `length` exactly. -/
def restrictTail {m : Nat} (hm : 0 < m) (B : BoolBP (3 * m))
    (h : Fin (m + m) → ZMod 2) : BoolBP m where
  size := B.size
  size_pos := B.size_pos
  length := B.length
  start := B.start
  isSink := B.isSink
  var := fun s =>
    let q := B.var s
    if hq : q.val < m then ⟨q.val, hq⟩ else ⟨0, hm⟩
  next := fun s b =>
    let q := B.var s
    if q.val < m then B.next s b else B.next s (decide (h ⟨q.val - m, by omega⟩ = 1))
  out := B.out
  halts := by
    intro x
    have hst : ∀ t : Nat,
        stepFrom B.isSink
          (fun s => if hq : (B.var s).val < m then ⟨(B.var s).val, hq⟩ else ⟨0, hm⟩)
          (fun s b => if (B.var s).val < m then B.next s b
            else B.next s (decide (h ⟨(B.var s).val - m, by omega⟩ = 1)))
          x B.start t = B.stateAt (combineInput x h) t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
          dsimp only [stepFrom, BoolBP.stateAt] at ih ⊢
          rw [ih]
          set cur := stepFrom B.isSink B.var B.next (combineInput x h) B.start t
          by_cases hs : B.isSink cur = true
          · simp [hs]
          · simp only [hs, Bool.false_eq_true, ↓reduceIte]
            by_cases hq : (B.var cur).val < m
            · simp [hq, combineInput]
            · simp [hq, combineInput]
    rw [hst B.length]
    exact B.halts (combineInput x h)

/-- `restrictTail` simulates `B` on `combineInput x h` at every step `t`. -/
theorem restrictTail_stateAt {m : Nat} (hm : 0 < m) (B : BoolBP (3 * m))
    (h : Fin (m + m) → ZMod 2) (x : Input m) (t : Nat) :
    (restrictTail hm B h).stateAt x t = B.stateAt (combineInput x h) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [BoolBP.stateAt_succ, BoolBP.stateAt_succ, ih]
      dsimp only [BoolBP.step, restrictTail]
      set cur := B.stateAt (combineInput x h) t
      by_cases hs : B.isSink cur = true
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        by_cases hq : (B.var cur).val < m
        · simp [hq, combineInput]
        · simp [hq, combineInput]

/-- `restrictTail` evaluates to `B.eval (combineInput x h)`. -/
theorem restrictTail_eval {m : Nat} (hm : 0 < m) (B : BoolBP (3 * m))
    (h : Fin (m + m) → ZMod 2) (x : Input m) :
    (restrictTail hm B h).eval x = B.eval (combineInput x h) := by
  unfold BoolBP.eval
  exact congrArg B.out (restrictTail_stateAt hm B h x B.length)

/-- **Flagship Theorem 1 — Ajtai's Linear-Time Exponential Size Lower Bound (`ajtai05_linear_time_exp_size_lb`):**
For every constant `k ≥ 1` and every `m ≥ ajtai05MinN (3 * k)`, every deterministic Boolean
branching program `B : BoolBP (3 * m)` computing the explicit polynomial-time Boolean function
`hankelEval m` in length `B.length ≤ k * (3 * m)` requires exponential size
`2 ^ (m / ajtai05SizeExpDiv (3 * k)) < B.size`. -/
theorem ajtai05_linear_time_exp_size_lb {m k : Nat} (hk : 1 ≤ k)
    (hm : ajtai05MinN (3 * k) ≤ m)
    (B : BoolBP (3 * m))
    (heval : ∀ xh : Input (3 * m), B.eval xh = hankelEval m xh)
    (hlen : B.length ≤ k * (3 * m)) :
    2 ^ (m / ajtai05SizeExpDiv (3 * k)) < B.size := by
  have hk3 : 1 ≤ 3 * k := by omega
  have hm_pos : 0 < m := by
    have hC1 : 1 ≤ ajtai05SizeExpDiv (3 * k) := by
      unfold ajtai05SizeExpDiv
      refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _))
        (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    have hN : 1 ≤ ajtai05MinN (3 * k) := by
      unfold ajtai05MinN
      exact Nat.mul_pos (Nat.mul_pos (by omega) hC1) hC1
    omega
  obtain ⟨h, hlb⟩ := ajtai05_hankel_quadform_linear_time_exp_size_lb (n := m) hk3 hm
  let Bm : BoolBP m := restrictTail hm_pos B h
  have hBm_eval : ∀ x : Input m, Bm.eval x = hankelQuadForm h x := fun x => by
    rw [restrictTail_eval, heval, hankelEval_combineInput]
  have hBm_len : Bm.length ≤ (3 * k) * m := by
    change B.length ≤ (3 * k) * m
    have : k * (3 * m) = (3 * k) * m := by ring
    omega
  exact hlb Bm hBm_eval hBm_len

/-- Helper: `s * s ≤ 2 ^ s` for all `s ≥ 4`. -/
private theorem sq_le_pow_two : ∀ s : Nat, 4 ≤ s → s * s ≤ 2 ^ s
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | s + 5, _ => by
      have ih := sq_le_pow_two (s + 4) (by omega)
      have hlin : (s + 5) * (s + 5) ≤ 2 * ((s + 4) * (s + 4)) := by nlinarith
      calc
        (s + 5) * (s + 5) ≤ 2 * ((s + 4) * (s + 4)) := hlin
        _ ≤ 2 * 2 ^ (s + 4) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (s + 5) := by rw [Nat.mul_comm, ← Nat.pow_succ]

/-- **Flagship Theorem 2 — Ajtai's Superlinear Time Lower Bound for Polynomial-Size Boolean BPs
(`ajtai05_superlinear_time_lb_for_poly_size`):**
For every polynomial size bound `c, d : Nat` (`B.size ≤ c * (3 * m) ^ d + c`) and every linear
time factor `k ≥ 1`, there exists an explicit threshold `M₀` such that for all `m ≥ M₀`, every
deterministic Boolean branching program `B : BoolBP (3 * m)` of size `≤ c * (3 * m) ^ d + c`
computing `hankelEval m` must satisfy `k * (3 * m) < B.length` (superlinear time `T = ω(n)`). -/
theorem ajtai05_superlinear_time_lb_for_poly_size (c d k : Nat) (hk : 1 ≤ k) :
    ∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m →
      ∀ B : BoolBP (3 * m),
        (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
        B.size ≤ c * (3 * m) ^ d + c →
        k * (3 * m) < B.length := by
  let K := ajtai05SizeExpDiv (3 * k)
  have hK_pos : 1 ≤ K := by
    dsimp only [K, ajtai05SizeExpDiv]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _))
      (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  let Bstep := K * (d + 1)
  have hBstep_pos : 1 ≤ Bstep := Nat.mul_pos hK_pos (Nat.succ_pos d)
  let P := 6 * (c + 1) * Bstep + 4
  refine ⟨max (ajtai05MinN (3 * k)) (Bstep * P), fun m hm B heval hsz => ?_⟩
  by_contra hlen
  push Not at hlen
  have hlb := ajtai05_linear_time_exp_size_lb hk ((le_max_left _ _).trans hm) B heval hlen
  have hm_ge : Bstep * P ≤ m := (le_max_right _ _).trans hm
  set s := m / Bstep
  have hs_ge : P ≤ s := (Nat.le_div_iff_mul_le hBstep_pos).mpr (by rw [Nat.mul_comm]; exact hm_ge)
  have hs_4 : 4 ≤ s := by dsimp only [P] at hs_ge; omega
  have hm_le : m + 1 ≤ 2 * Bstep * s := by
    have hdiv := Nat.div_add_mod m Bstep
    have hmod : m % Bstep < Bstep := Nat.mod_lt m hBstep_pos
    have h1 : Bstep * s + Bstep = Bstep * (s + 1) := by ring
    have h2 : s + 1 ≤ 2 * s := by omega
    have h3 : Bstep * (s + 1) ≤ Bstep * (2 * s) := Nat.mul_le_mul_left Bstep h2
    have h4 : Bstep * (2 * s) = 2 * Bstep * s := by ring
    dsimp only [s] at h1 h3 h4 ⊢
    omega
  have hbase : 3 * (c + 1) * (m + 1) ≤ 2 ^ s := by
    calc
      3 * (c + 1) * (m + 1) ≤ 3 * (c + 1) * (2 * Bstep * s) := Nat.mul_le_mul_left _ hm_le
      _ = (6 * (c + 1) * Bstep) * s := by ring
      _ ≤ P * s := Nat.mul_le_mul_right s (by dsimp only [P]; omega)
      _ ≤ s * s := Nat.mul_le_mul_right s hs_ge
      _ ≤ 2 ^ s := sq_le_pow_two s hs_4
  have hpoly_le : c * (3 * m) ^ d + c ≤ (3 * (c + 1) * (m + 1)) ^ (d + 1) := by
    have h3m : 3 * m ≤ 3 * (c + 1) * (m + 1) := by
      have hc1 : 1 ≤ c + 1 := Nat.succ_pos c
      have hm1 : m ≤ m + 1 := Nat.le_succ m
      calc
        3 * m = 3 * 1 * m := by ring
        _ ≤ 3 * (c + 1) * (m + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hc1) hm1
    have hcoef : c + 1 ≤ 3 * (c + 1) * (m + 1) := by
      have : 1 ≤ 3 * (m + 1) := by omega
      calc
        c + 1 = (c + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (c + 1) * (3 * (m + 1)) := Nat.mul_le_mul_left _ this
        _ = 3 * (c + 1) * (m + 1) := by ring
    cases d with
    | zero =>
        simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one]
        rw [← two_mul]
        have h2c : 2 * c ≤ 3 * (c + 1) * 1 := by omega
        exact h2c.trans (Nat.mul_le_mul_left _ (Nat.succ_pos m))
    | succ d' =>
        have hpow : (3 * m) ^ (d' + 1) ≤ (3 * (c + 1) * (m + 1)) ^ (d' + 1) :=
          Nat.pow_le_pow_left h3m (d' + 1)
        have hd1 : 1 ≤ (3 * (c + 1) * (m + 1)) ^ d' := Nat.one_le_pow _ _ (by positivity)
        have hc1 : c ≤ 1 * (3 * (c + 1) * (m + 1)) ^ (d' + 1) := by
          calc
            c ≤ c + 1 := Nat.le_succ c
            _ ≤ 3 * (c + 1) * (m + 1) := hcoef
            _ = (3 * (c + 1) * (m + 1)) * 1 := (Nat.mul_one _).symm
            _ ≤ (3 * (c + 1) * (m + 1)) * (3 * (c + 1) * (m + 1)) ^ d' :=
                Nat.mul_le_mul_left _ hd1
            _ = 1 * (3 * (c + 1) * (m + 1)) ^ (d' + 1) := by
                rw [Nat.one_mul, Nat.mul_comm, ← Nat.pow_succ]
        calc
          c * (3 * m) ^ (d' + 1) + c
              ≤ c * (3 * (c + 1) * (m + 1)) ^ (d' + 1) + 1 * (3 * (c + 1) * (m + 1)) ^ (d' + 1) :=
                Nat.add_le_add (Nat.mul_le_mul_left c hpow) hc1
          _ = (c + 1) * (3 * (c + 1) * (m + 1)) ^ (d' + 1) := by ring
          _ ≤ (3 * (c + 1) * (m + 1)) * (3 * (c + 1) * (m + 1)) ^ (d' + 1) :=
                Nat.mul_le_mul_right _ hcoef
          _ = (3 * (c + 1) * (m + 1)) ^ (d' + 1 + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hsd_le : (d + 1) * s ≤ m / K := by
    have hmul : ((d + 1) * s) * K ≤ m := by
      have : ((d + 1) * s) * K = s * Bstep := by dsimp only [Bstep]; ring
      rw [this]
      exact Nat.div_mul_le_self m Bstep
    exact (Nat.le_div_iff_mul_le hK_pos).mpr hmul
  have hsz_le_exp : B.size ≤ 2 ^ (m / K) := by
    calc
      B.size ≤ c * (3 * m) ^ d + c := hsz
      _ ≤ (3 * (c + 1) * (m + 1)) ^ (d + 1) := hpoly_le
      _ ≤ (2 ^ s) ^ (d + 1) := Nat.pow_le_pow_left hbase (d + 1)
      _ = 2 ^ ((d + 1) * s) := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ (m / K) := Nat.pow_le_pow_right (by omega) hsd_le
  exact absurd hsz_le_exp (not_le_of_gt hlb)

/-- **Flagship Theorem 3 — Unified Boolean Time-Space Trade-off (`ajtai05_time_space_tradeoff_boolean`):**
Combines the linear-time exponential size lower bound (valid for every `k ≥ 1`) with the
superlinear time lower bound for arbitrary polynomial-size deterministic Boolean branching programs
on `hankelEval`. -/
theorem ajtai05_time_space_tradeoff_boolean :
    (∀ (k m : Nat), 1 ≤ k → ajtai05MinN (3 * k) ≤ m →
      ∀ B : BoolBP (3 * m),
        (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
        B.length ≤ k * (3 * m) →
        2 ^ (m / ajtai05SizeExpDiv (3 * k)) < B.size) ∧
    (∀ (c d k : Nat), 1 ≤ k →
      ∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m →
        ∀ B : BoolBP (3 * m),
          (∀ xh : Input (3 * m), B.eval xh = hankelEval m xh) →
          B.size ≤ c * (3 * m) ^ d + c →
          k * (3 * m) < B.length) :=
  ⟨fun _ _ hk hm B hev hlen => ajtai05_linear_time_exp_size_lb hk hm B hev hlen,
   fun c d k hk => ajtai05_superlinear_time_lb_for_poly_size c d k hk⟩

/-- **Read-Once (`k = 1`) Exponential Size Specialization (`ajtai05_read_once_exp_size_lb`):**
Specializing `ajtai05_linear_time_exp_size_lb` to `k = 1` shows that every length-`≤ 3 * m`
deterministic Boolean branching program computing `hankelEval m` requires exponential size
`> 2 ^ (m / ajtai05SizeExpDiv 3)`. -/
theorem ajtai05_read_once_exp_size_lb {m : Nat} (hm : ajtai05MinN 3 ≤ m)
    (B : BoolBP (3 * m))
    (heval : ∀ xh : Input (3 * m), B.eval xh = hankelEval m xh)
    (hlen : B.length ≤ 3 * m) :
    2 ^ (m / ajtai05SizeExpDiv 3) < B.size := by
  have h1 : 1 ≤ 1 := le_rfl
  exact ajtai05_linear_time_exp_size_lb (k := 1) h1 hm B heval (by simpa using hlen)

/-! ### Matching Constructive Upper Bounds for `hankelEval` -/

/-- State transition helper for the width-4 quadratic-time Boolean BP computing `hankelEval m`. -/
private def quadBPNext (m : Nat) (s : Fin (4 * (3 * (m * m) + 1))) (b : Bool) :
    Fin (4 * (3 * (m * m) + 1)) :=
  let step := s.val / 4
  let phase := step % 3
  let p := step / 3
  let st := s.val % 4
  let acc : Bool := decide (st % 2 = 1)
  let flag : Bool := decide (st / 2 = 1)
  if hstep : step < 3 * (m * m) then
    let i := p / m
    let j := p % m
    let nextSt : Nat :=
      if phase = 0 then
        (if b && decide (i < j) then 2 else 0) + (if acc then 1 else 0)
      else if phase = 1 then
        (if flag && b then 2 else 0) + (if acc then 1 else 0)
      else
        if xor acc (flag && b) then 1 else 0
    ⟨4 * (step + 1) + nextSt, by
      have hst_lt : nextSt < 4 := by
        dsimp only [nextSt]; split_ifs <;> omega
      omega⟩
  else
    s

/-- Query variable helper for the width-4 quadratic-time Boolean BP computing `hankelEval m`. -/
private def quadBPVar (m : Nat) (hm : 0 < m) (s : Fin (4 * (3 * (m * m) + 1))) : Fin (3 * m) :=
  let step := s.val / 4
  let phase := step % 3
  let p := step / 3
  if hstep : step < 3 * (m * m) then
    have hp : p < m * m := by omega
    have hi : p / m < m := Nat.div_lt_of_lt_mul hp
    have hj : p % m < m := Nat.mod_lt p hm
    if phase = 0 then ⟨p / m, by omega⟩
    else if phase = 1 then ⟨p % m, by omega⟩
    else ⟨m + (p / m + p % m), by omega⟩
  else
    ⟨0, by omega⟩

/-- Explicit width-4, length-`3 * m^2`, size-`(12 * m^2 + 4)` deterministic Boolean branching
program computing `hankelEval m`. -/
def quadHankelBP (m : Nat) (hm : 0 < m) : BoolBP (3 * m) where
  size := 4 * (3 * (m * m) + 1)
  size_pos := by positivity
  length := 3 * (m * m)
  start := ⟨0, by positivity⟩
  isSink := fun s => decide (3 * (m * m) ≤ s.val / 4)
  var := quadBPVar m hm
  next := quadBPNext m
  out := fun s => decide (s.val % 4 % 2 = 1)
  halts := by
    intro xh
    have hstep_adv : ∀ t : Nat, t ≤ 3 * (m * m) →
        (stepFrom (fun s : Fin (4 * (3 * (m * m) + 1)) => decide (3 * (m * m) ≤ s.val / 4))
          (quadBPVar m hm) (quadBPNext m) xh ⟨0, by positivity⟩ t).val / 4 = t := by
      intro t ht
      induction t with
      | zero => simp [stepFrom]
      | succ t ih =>
          dsimp only [stepFrom]
          set cur := stepFrom (fun s : Fin (4 * (3 * (m * m) + 1)) => decide (3 * (m * m) ≤ s.val / 4))
            (quadBPVar m hm) (quadBPNext m) xh ⟨0, by positivity⟩ t
          have hcur : cur.val / 4 = t := ih (by omega)
          have hnot : ¬ (3 * (m * m) ≤ t) := by omega
          have hlt : t < 3 * (m * m) := by omega
          simp only [hcur, hnot, decide_false, Bool.false_eq_true, ↓reduceIte, quadBPNext,
            hlt, ↓reduceDIte]
          set ns := if t % 3 = 0 then
              (if xh (quadBPVar m hm cur) && decide (t / 3 / m < t / 3 % m) then 2 else 0) +
                (if decide (cur.val % 4 % 2 = 1) then 1 else 0)
            else if t % 3 = 1 then
              (if decide (cur.val % 4 / 2 = 1) && xh (quadBPVar m hm cur) then 2 else 0) +
                (if decide (cur.val % 4 % 2 = 1) then 1 else 0)
            else if xor (decide (cur.val % 4 % 2 = 1))
                (decide (cur.val % 4 / 2 = 1) && xh (quadBPVar m hm cur)) then 1 else 0
          have hns_lt : ns < 4 := by dsimp only [ns]; split_ifs <;> omega
          omega
    rw [hstep_adv (3 * (m * m)) le_rfl]
    simp

/-- Helper: `bitZ2 (xor a b) = bitZ2 a + bitZ2 b` in `ZMod 2`. -/
private theorem bitZ2_xor (a b : Bool) : bitZ2 (xor a b) = bitZ2 a + bitZ2 b := by
  cases a <;> cases b <;> decide

/-- Helper: `bitZ2 (a && b) = bitZ2 a * bitZ2 b` in `ZMod 2`. -/
private theorem bitZ2_and (a b : Bool) : bitZ2 (a && b) = bitZ2 a * bitZ2 b := by
  cases a <;> cases b <;> decide

/-- Partial-sum invariant for `quadHankelBP`: after `3 * p` steps (`p ≤ m * m`), the program is
at step `3 * p` with auxiliary flag `0` and parity bit equal to the first `p` pairs' sum. -/
private theorem quadHankelBP_invariant (m : Nat) (hm : 0 < m) (xh : Input (3 * m)) :
    ∀ p : Nat, p ≤ m * m →
      let s := (quadHankelBP m hm).stateAt xh (3 * p)
      s.val / 4 = 3 * p ∧
      s.val % 4 < 2 ∧
      bitZ2 (decide (s.val % 4 = 1)) =
        ∑ q ∈ Finset.range p,
          if hq : q < m * m then
            if q / m < q % m then
              bitZ2 (xh ⟨m + (q / m + q % m), by
                have : q / m < m := Nat.div_lt_of_lt_mul hq
                have : q % m < m := Nat.mod_lt q hm
                omega⟩) *
              bitZ2 (xh ⟨q / m, by
                have : q / m < m := Nat.div_lt_of_lt_mul hq
                omega⟩) *
              bitZ2 (xh ⟨q % m, by
                have : q % m < m := Nat.mod_lt q hm
                omega⟩)
            else 0
          else 0 := by
  intro p
  induction p with
  | zero =>
      intro _
      simp [quadHankelBP, bitZ2]
  | succ p ih =>
      intro hp
      obtain ⟨hdiv0, hmod0, hsum0⟩ := ih (by omega)
      set s0 := (quadHankelBP m hm).stateAt xh (3 * p)
      set acc0 : Bool := decide (s0.val % 4 = 1)
      have hacc0_eq : decide (s0.val % 4 % 2 = 1) = acc0 := by
        dsimp only [acc0]
        have : s0.val % 4 = 0 ∨ s0.val % 4 = 1 := by omega
        rcases this with h0 | h1
        · simp [h0]
        · simp [h1]
      have hlt0 : 3 * p < 3 * (m * m) := by omega
      have hlt1 : 3 * p + 1 < 3 * (m * m) := by omega
      have hlt2 : 3 * p + 2 < 3 * (m * m) := by omega
      have hi : p / m < m := Nat.div_lt_of_lt_mul (by omega)
      have hj : p % m < m := Nat.mod_lt p hm
      set xi : Bool := xh ⟨p / m, by omega⟩
      set xj : Bool := xh ⟨p % m, by omega⟩
      set hij : Bool := xh ⟨m + (p / m + p % m), by omega⟩
      -- Step 1: `3 * p → 3 * p + 1` (reads `x_i`).
      have hs1 : ((quadHankelBP m hm).stateAt xh (3 * p + 1)).val =
          4 * (3 * p + 1) + ((if xi && decide (p / m < p % m) then 2 else 0) +
            (if acc0 then 1 else 0)) := by
        rw [BoolBP.stateAt_succ]
        change ((quadHankelBP m hm).step xh s0).val = _
        unfold BoolBP.step
        have hns : (quadHankelBP m hm).isSink s0 = false := by
          change decide (3 * (m * m) ≤ s0.val / 4) = false; rw [hdiv0]; simp; omega
        rw [hns]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change (quadBPNext m s0 (xh (quadBPVar m hm s0))).val = _
        simp only [quadBPNext, quadBPVar, hdiv0, hlt0, ↓reduceDIte]
        have hm0 : (3 * p) % 3 = 0 := by omega
        have hd0 : (3 * p) / 3 = p := by omega
        simp only [hm0, hd0, ↓reduceIte, hacc0_eq, xi]
      -- Step 2: `3 * p + 1 → 3 * p + 2` (reads `x_j`).
      set s1 := (quadHankelBP m hm).stateAt xh (3 * p + 1)
      have hs1_div : s1.val / 4 = 3 * p + 1 := by
        have h1 : (if xi && decide (p / m < p % m) then 2 else 0) + (if acc0 then 1 else 0) < 4 := by
          split_ifs <;> omega
        omega
      have hs1_flag : decide (s1.val % 4 / 2 = 1) = (xi && decide (p / m < p % m)) := by
        have : s1.val % 4 = (if xi && decide (p / m < p % m) then 2 else 0) +
            (if acc0 then 1 else 0) := by
          have h1 : (if xi && decide (p / m < p % m) then 2 else 0) + (if acc0 then 1 else 0) < 4 := by
            split_ifs <;> omega
          omega
        rw [this]
        cases (xi && decide (p / m < p % m)) <;> cases acc0 <;> decide
      have hs1_acc : decide (s1.val % 4 % 2 = 1) = acc0 := by
        have : s1.val % 4 = (if xi && decide (p / m < p % m) then 2 else 0) +
            (if acc0 then 1 else 0) := by
          have h1 : (if xi && decide (p / m < p % m) then 2 else 0) + (if acc0 then 1 else 0) < 4 := by
            split_ifs <;> omega
          omega
        rw [this]
        cases (xi && decide (p / m < p % m)) <;> cases acc0 <;> decide
      have hs2 : ((quadHankelBP m hm).stateAt xh (3 * p + 2)).val =
          4 * (3 * p + 2) + ((if (xi && decide (p / m < p % m)) && xj then 2 else 0) +
            (if acc0 then 1 else 0)) := by
        rw [show 3 * p + 2 = (3 * p + 1) + 1 from rfl, BoolBP.stateAt_succ]
        change ((quadHankelBP m hm).step xh s1).val = _
        unfold BoolBP.step
        have hns : (quadHankelBP m hm).isSink s1 = false := by
          change decide (3 * (m * m) ≤ s1.val / 4) = false; rw [hs1_div]; simp; omega
        rw [hns]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change (quadBPNext m s1 (xh (quadBPVar m hm s1))).val = _
        simp only [quadBPNext, quadBPVar, hs1_div, hlt1, ↓reduceDIte]
        have hm1 : (3 * p + 1) % 3 = 1 := by omega
        have hd1 : (3 * p + 1) / 3 = p := by omega
        simp only [hm1, hd1, one_ne_zero, ↓reduceIte, hs1_flag, hs1_acc, xj]
      -- Step 3: `3 * p + 2 → 3 * (p + 1)` (reads `h(i + j)` and updates `acc`).
      set s2 := (quadHankelBP m hm).stateAt xh (3 * p + 2)
      have hs2_div : s2.val / 4 = 3 * p + 2 := by
        have h1 : (if (xi && decide (p / m < p % m)) && xj then 2 else 0) +
            (if acc0 then 1 else 0) < 4 := by split_ifs <;> omega
        omega
      have hs2_flag : decide (s2.val % 4 / 2 = 1) = ((xi && decide (p / m < p % m)) && xj) := by
        have : s2.val % 4 = (if (xi && decide (p / m < p % m)) && xj then 2 else 0) +
            (if acc0 then 1 else 0) := by
          have h1 : (if (xi && decide (p / m < p % m)) && xj then 2 else 0) +
              (if acc0 then 1 else 0) < 4 := by split_ifs <;> omega
          omega
        rw [this]
        cases ((xi && decide (p / m < p % m)) && xj) <;> cases acc0 <;> decide
      have hs2_acc : decide (s2.val % 4 % 2 = 1) = acc0 := by
        have : s2.val % 4 = (if (xi && decide (p / m < p % m)) && xj then 2 else 0) +
            (if acc0 then 1 else 0) := by
          have h1 : (if (xi && decide (p / m < p % m)) && xj then 2 else 0) +
              (if acc0 then 1 else 0) < 4 := by split_ifs <;> omega
          omega
        rw [this]
        cases ((xi && decide (p / m < p % m)) && xj) <;> cases acc0 <;> decide
      set acc1 : Bool := xor acc0 (((xi && decide (p / m < p % m)) && xj) && hij)
      have hs3 : ((quadHankelBP m hm).stateAt xh (3 * (p + 1))).val =
          4 * (3 * (p + 1)) + (if acc1 then 1 else 0) := by
        rw [show 3 * (p + 1) = (3 * p + 2) + 1 from by omega, BoolBP.stateAt_succ]
        change ((quadHankelBP m hm).step xh s2).val = _
        unfold BoolBP.step
        have hns : (quadHankelBP m hm).isSink s2 = false := by
          change decide (3 * (m * m) ≤ s2.val / 4) = false; rw [hs2_div]; simp; omega
        rw [hns]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change (quadBPNext m s2 (xh (quadBPVar m hm s2))).val = _
        simp only [quadBPNext, quadBPVar, hs2_div, hlt2, ↓reduceDIte]
        have hm2 : (3 * p + 2) % 3 = 2 := by omega
        have hd2 : (3 * p + 2) / 3 = p := by omega
        have h20 : (2 : Nat) ≠ 0 := by decide
        have h21 : (2 : Nat) ≠ 1 := by decide
        simp only [hm2, hd2, h20, h21, ↓reduceIte, hs2_flag, hs2_acc, hij, acc1]
      have hdiv3 : ((quadHankelBP m hm).stateAt xh (3 * (p + 1))).val / 4 = 3 * (p + 1) := by
        cases hacc1 : acc1 <;> simp only [hacc1, Bool.false_eq_true, ↓reduceIte] at hs3 <;> omega
      have hmod3_lt : ((quadHankelBP m hm).stateAt xh (3 * (p + 1))).val % 4 < 2 := by
        cases hacc1 : acc1 <;> simp only [hacc1, Bool.false_eq_true, ↓reduceIte] at hs3 <;> omega
      refine ⟨hdiv3, hmod3_lt, ?_⟩
      have hmod3 : decide (((quadHankelBP m hm).stateAt xh (3 * (p + 1))).val % 4 = 1) = acc1 := by
        cases hacc1 : acc1 <;> simp only [hacc1, Bool.false_eq_true, ↓reduceIte] at hs3 ⊢
        · rw [decide_eq_false_iff_not]; omega
        · rw [decide_eq_true_iff]; omega
      rw [hmod3, Finset.sum_range_succ]
      dsimp only [acc1]
      rw [bitZ2_xor, hsum0]
      congr 1
      have hp_lt : p < m * m := by omega
      rw [dite_eq_left_of_eq_true (eq_true hp_lt)]
      by_cases hlt : p / m < p % m
      · simp only [hlt, decide_true, Bool.and_true, ↓reduceIte, bitZ2_and]
        dsimp only [xi, xj, hij]
        ring
      · simp [hlt, bitZ2]

/-- **Matching Upper Bound 1 (`hankelEval_poly_size_quadratic_time_bp`):**
For every `m ≥ 1`, `hankelEval m` is computed by an explicit deterministic Boolean branching
program of quadratic length `3 * m^2` and quadratic size `12 * m^2 + 4` (width 4 at every layer),
confirming that `hankelEval` lies in `P` (indeed constant-width polynomial-size BP). -/
theorem hankelEval_poly_size_quadratic_time_bp (m : Nat) (hm : 0 < m) :
    ∃ B : BoolBP (3 * m),
      B.length = 3 * (m * m) ∧
      B.size = 12 * (m * m) + 4 ∧
      ∀ xh : Input (3 * m), B.eval xh = hankelEval m xh := by
  refine ⟨quadHankelBP m hm, rfl, by dsimp [quadHankelBP]; ring, fun xh => ?_⟩
  obtain ⟨_, hmod, hsum⟩ := quadHankelBP_invariant m hm xh (m * m) le_rfl
  unfold BoolBP.eval
  change decide (((quadHankelBP m hm).stateAt xh (3 * (m * m))).val % 4 % 2 = 1) = hankelEval m xh
  have hout : decide (((quadHankelBP m hm).stateAt xh (3 * (m * m))).val % 4 % 2 = 1) =
      decide (((quadHankelBP m hm).stateAt xh (3 * (m * m))).val % 4 = 1) := by
    have : ((quadHankelBP m hm).stateAt xh (3 * (m * m))).val % 4 = 0 ∨
        ((quadHankelBP m hm).stateAt xh (3 * (m * m))).val % 4 = 1 := by omega
    rcases this with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hout]
  apply bitZ2_injective
  rw [hsum]
  unfold hankelEval hankelQuadForm
  rw [bitZ2_decide_eq_one]
  -- Reindex `∑ q ∈ Finset.range (m * m)` into `∑ i : Fin m, ∑ j : Fin m`.
  let e : Fin (m * m) ≃ Fin m × Fin m :=
    { toFun := fun q => (⟨q.val / m, Nat.div_lt_of_lt_mul q.isLt⟩, ⟨q.val % m, Nat.mod_lt q.val hm⟩)
      invFun := fun ij => ⟨ij.1.val * m + ij.2.val, by
        have h1 : ij.1.val * m + m ≤ m * m := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m (Nat.succ_le_of_lt ij.1.isLt)
        omega⟩
      left_inv := fun q => Fin.ext (by
        dsimp only
        rw [Nat.mul_comm]
        exact Nat.div_add_mod q.val m)
      right_inv := fun ij => by
        ext
        · dsimp only
          rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt ij.2.isLt, Nat.add_zero]
        · dsimp only
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ij.2.isLt] }
  let gFin : Fin (m * m) → ZMod 2 := fun q =>
    if q.val / m < q.val % m then
      bitZ2 (xh ⟨m + (q.val / m + q.val % m), by
        have := Nat.div_lt_of_lt_mul q.isLt; have := Nat.mod_lt q.val hm; omega⟩) *
      bitZ2 (xh ⟨q.val / m, by have := Nat.div_lt_of_lt_mul q.isLt; omega⟩) *
      bitZ2 (xh ⟨q.val % m, by have := Nat.mod_lt q.val hm; omega⟩)
    else 0
  have hfin_eq : (∑ q ∈ Finset.range (m * m),
      if hq : q < m * m then
        if q / m < q % m then
          bitZ2 (xh ⟨m + (q / m + q % m), by
            have := Nat.div_lt_of_lt_mul hq; have := Nat.mod_lt q hm; omega⟩) *
          bitZ2 (xh ⟨q / m, by have := Nat.div_lt_of_lt_mul hq; omega⟩) *
          bitZ2 (xh ⟨q % m, by have := Nat.mod_lt q hm; omega⟩)
        else 0
      else 0) = ∑ q : Fin (m * m), gFin q :=
    (Finset.sum_fin_eq_sum_range gFin).symm
  rw [hfin_eq]
  have hrew : (∑ q : Fin (m * m), gFin q) =
      ∑ ij : Fin m × Fin m,
        if ij.1 < ij.2 then
          hankelMatrix m m (fun idx => bitZ2 (xh ⟨m + idx.val, by omega⟩)) ij.1 ij.2 *
            bitZ2 (xh ⟨ij.1.val, by omega⟩) * bitZ2 (xh ⟨ij.2.val, by omega⟩)
        else 0 := by
    refine Fintype.sum_equiv e _ _ fun q => ?_
    simp only [gFin, e, Equiv.coe_fn_mk, Fin.lt_def, hankelMatrix]
  rw [hrew, Fintype.sum_prod_type]

/-- Explicit complete-binary-tree Boolean BP of length `N` and size `2 ^ (N + 1)` computing any
Boolean function `f : Input N → Bool` by recording the entire input in a binary heap index. -/
def decisionTreeBP {N : Nat} (hN : 0 < N) (f : Input N → Bool) : BoolBP N where
  size := 2 ^ (N + 1)
  size_pos := Nat.pow_pos (by omega)
  length := N
  start := ⟨1, by
    have : 2 ≤ 2 ^ (N + 1) := by
      calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega⟩
  isSink := fun s => decide (2 ^ N ≤ s.val)
  var := fun s =>
    if h : Nat.log 2 s.val < N then ⟨Nat.log 2 s.val, h⟩ else ⟨0, hN⟩
  next := fun s b =>
    if h : 2 * s.val + (if b then 1 else 0) < 2 ^ (N + 1) then
      ⟨2 * s.val + (if b then 1 else 0), h⟩
    else s
  out := fun s =>
    let code := s.val - 2 ^ N
    f (fun i => decide ((code / 2 ^ (N - 1 - i.val)) % 2 = 1))
  halts := by
    intro x
    have hinv : ∀ t : Nat, t ≤ N →
        let s := stepFrom (fun s : Fin (2 ^ (N + 1)) => decide (2 ^ N ≤ s.val))
          (fun s => if h : Nat.log 2 s.val < N then ⟨Nat.log 2 s.val, h⟩ else ⟨0, hN⟩)
          (fun s b => if h : 2 * s.val + (if b then 1 else 0) < 2 ^ (N + 1) then
            ⟨2 * s.val + (if b then 1 else 0), h⟩ else s)
          x ⟨1, by
            have : 2 ≤ 2 ^ (N + 1) :=
              (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_le_pow_right (by omega) (by omega)
            omega⟩ t
        2 ^ t ≤ s.val ∧ s.val < 2 ^ (t + 1) := by
      intro t ht
      induction t with
      | zero => simp [stepFrom]
      | succ t ih =>
          dsimp only [stepFrom]
          set cur := stepFrom (fun s : Fin (2 ^ (N + 1)) => decide (2 ^ N ≤ s.val))
            (fun s => if h : Nat.log 2 s.val < N then ⟨Nat.log 2 s.val, h⟩ else ⟨0, hN⟩)
            (fun s b => if h : 2 * s.val + (if b then 1 else 0) < 2 ^ (N + 1) then
              ⟨2 * s.val + (if b then 1 else 0), h⟩ else s)
            x ⟨1, by
              have : 2 ≤ 2 ^ (N + 1) :=
                (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_le_pow_right (by omega) (by omega)
              omega⟩ t
          obtain ⟨hlo, hhi⟩ := ih (by omega)
          have hpow_le : 2 ^ (t + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) ht
          have hns : decide (2 ^ N ≤ cur.val) = false := by simp; omega
          simp only [hns, Bool.false_eq_true, ↓reduceIte]
          have h2le : 2 * cur.val + 1 < 2 ^ (N + 1) := by
            have : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
          have hcond : 2 * cur.val + (if x (if h : Nat.log 2 cur.val < N then ⟨Nat.log 2 cur.val, h⟩
              else ⟨0, hN⟩) then 1 else 0) < 2 ^ (N + 1) := by
            split_ifs <;> omega
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
          dsimp only
          have hp1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
          have hp2 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          split_ifs <;> omega
    have hN' := (hinv N le_rfl).1
    simp [hN']

/-- **Matching Upper Bound 2 (`hankelEval_linear_time_exp_size_bp`):**
With unrestricted exponential size `2 ^ (3 * m + 1)`, `hankelEval m` is computed in exact linear
length `3 * m` by the decision-tree branching program, showing that the exponential size lower
bound in `ajtai05_linear_time_exp_size_lb` cannot be removed without exceeding linear length. -/
theorem hankelEval_linear_time_exp_size_bp (m : Nat) (hm : 0 < m) :
    ∃ B : BoolBP (3 * m),
      B.length = 3 * m ∧
      B.size = 2 ^ (3 * m + 1) ∧
      ∀ xh : Input (3 * m), B.eval xh = hankelEval m xh := by
  have h3m : 0 < 3 * m := by omega
  refine ⟨decisionTreeBP h3m (hankelEval m), rfl, rfl, fun xh => ?_⟩
  -- Prove by induction on `t ≤ 3 * m` that `s.val = 2^t + ∑_{i < t} bit(xh i) * 2^(t - 1 - i)`.
  have hinv : ∀ (t : Nat) (ht : t ≤ 3 * m),
      let s := (decisionTreeBP h3m (hankelEval m)).stateAt xh t
      2 ^ t ≤ s.val ∧ s.val < 2 ^ (t + 1) ∧
      ∀ (i : Nat) (hi : i < t),
        decide (((s.val - 2 ^ t) / 2 ^ (t - 1 - i)) % 2 = 1) = xh ⟨i, by omega⟩ := by
    intro t
    induction t with
    | zero =>
        intro _
        refine ⟨by simp [decisionTreeBP], by simp [decisionTreeBP], fun i hi => by omega⟩
    | succ t ih =>
        intro ht
        obtain ⟨hlo, hhi, hbits⟩ := ih (by omega)
        set cur := (decisionTreeBP h3m (hankelEval m)).stateAt xh t
        have hpow_le : 2 ^ (t + 1) ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by omega) ht
        have hns : (decisionTreeBP h3m (hankelEval m)).isSink cur = false := by
          dsimp only [decisionTreeBP]; simp; omega
        have hlog : Nat.log 2 cur.val = t :=
          Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩) |>.mpr ⟨hlo, hhi⟩
        have hlog_lt : Nat.log 2 cur.val < 3 * m := by rw [hlog]; omega
        have h2le : 2 * cur.val + 1 < 2 ^ (3 * m + 1) := by
          have : 2 ^ (3 * m + 1) = 2 * 2 ^ (3 * m) := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        set bit : Nat := if xh ⟨t, by omega⟩ then 1 else 0
        have hstep_val : ((decisionTreeBP h3m (hankelEval m)).stateAt xh (t + 1)).val =
            2 * cur.val + bit := by
          rw [BoolBP.stateAt_succ]
          change ((decisionTreeBP h3m (hankelEval m)).step xh cur).val = _
          dsimp only [BoolBP.step]
          rw [hns]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hvar : (decisionTreeBP h3m (hankelEval m)).var cur = ⟨t, by omega⟩ := by
            dsimp only [decisionTreeBP]
            rw [dite_eq_left_of_eq_true (eq_true hlog_lt)]
            exact Fin.ext hlog
          rw [hvar]
          have hnext_val : ∀ (s : Fin (2 ^ (3 * m + 1))) (b : Bool),
              2 * s.val + (if b then 1 else 0) < 2 ^ (3 * m + 1) →
              ((decisionTreeBP h3m (hankelEval m)).next s b).val =
                2 * s.val + (if b then 1 else 0) := fun s b hc => by
            dsimp only [decisionTreeBP]
            rw [dite_eq_left_of_eq_true (eq_true hc)]
          have hcond : 2 * cur.val + (if xh ⟨t, by omega⟩ then 1 else 0) < 2 ^ (3 * m + 1) := by
            split_ifs <;> omega
          exact hnext_val cur (xh ⟨t, by omega⟩) hcond
        have hp1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
        have hp2 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hlo' : 2 ^ (t + 1) ≤ ((decisionTreeBP h3m (hankelEval m)).stateAt xh (t + 1)).val := by
          rw [hstep_val]; dsimp only [bit]; split_ifs <;> omega
        have hhi' : ((decisionTreeBP h3m (hankelEval m)).stateAt xh (t + 1)).val < 2 ^ (t + 2) := by
          rw [hstep_val]; dsimp only [bit]; split_ifs <;> omega
        refine ⟨hlo', hhi', fun i hi => ?_⟩
        have hsub : ((decisionTreeBP h3m (hankelEval m)).stateAt xh (t + 1)).val - 2 ^ (t + 1) =
            2 * (cur.val - 2 ^ t) + bit := by
          rw [hstep_val, hp1]; omega
        rw [hsub]
        by_cases hit : i = t
        · subst hit
          have hz : i + 1 - 1 - i = 0 := by omega
          rw [hz, Nat.pow_zero, Nat.div_one, Nat.mul_add_mod]
          dsimp only [bit]
          have hbool : ∀ b : Bool, decide ((if b = true then 1 else 0) % 2 = 1) = b := by
            intro b; cases b <;> rfl
          exact hbool (xh ⟨i, by omega⟩)
        · have hi' : i < t := by omega
          have he : t + 1 - 1 - i = (t - 1 - i) + 1 := by omega
          rw [he, Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul]
          have hdiv2 : (2 * (cur.val - 2 ^ t) + bit) / 2 = cur.val - 2 ^ t := by
            dsimp only [bit]; split_ifs <;> omega
          rw [hdiv2]
          exact hbits i hi'
  obtain ⟨_, _, hbits⟩ := hinv (3 * m) le_rfl
  unfold BoolBP.eval decisionTreeBP
  dsimp only
  congr 1
  funext i
  exact hbits i.val i.isLt

end PNP.Ajtai05NonlinearBPLowerBoundTheorem
