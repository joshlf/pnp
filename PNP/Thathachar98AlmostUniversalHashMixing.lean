/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Thathachar98PseudoRectangleChebyshev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Floor
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-Universal Hash Mixing, Box-Balanced Colorings, and Exact Mod-3 Exponential Lower Bounds

Formalizes Lemmas 7–15 and the `HSP_3^{k+1}` / `CHSP_3^{k+1}` exponential lower bounds of
Thathachar (1998, `doi:10.1145/276698.276881`) for syntactic read-`k` branching programs:

1. **Pairwise-Uniform Hash Mixing & Combinatorial-Box Balanced 2-Coloring (`Section 1`):**
   - Formalizes pairwise-uniform hash families (`IsPairwiseUniform`, instantiated explicitly via
     `affineHashZMod` over `ZMod p`) and exact second-moment hash mixing (`almost_universal_mixing_variance`).
   - Proves a self-contained rational Hoeffding-MGF balance theorem (`exists_box_balanced_partition`)
     partitioning `[s]^{k+1}` into equal-size disjoint `N`-sets `(A, B)` balanced on every large
     combinatorial box `S_0 × ⋯ × S_k`.
2. **Exact `GF(3)` Eisenstein Fourier Mixing & Orthogonal Cap Bound (`Section 2`):**
   - Defines rational Eisenstein numbers `EisensteinQ` (`ℚ[ω]`, `ω^2 + ω + 1 = 0`), proving exact
     character orthogonality (`chi3_ortho`), rational Cauchy-Schwarz (`eisenstein_sq_normSq_sum_le`),
     single-block Lindsey (`lindsey_zmod3_single`), the `GF(3)^r` orthogonal cap bound
     (`zmod3_orthogonal_cap_bound`), and two-block `CHSP` Lindsey discrepancy bounds
     (`lindsey_zmod3_two_block`, `chsp_box_fourier_bound`).
3. **Hyperplane Trimming, Identity-Pair Extraction, & Global Balance (`Section 3`):**
   - Extracts `r = s / pairDivisor k` cross-coordinate identity pairs `(a_t, b_t)` (`G_{t,t'} = δ_{t,t'}`)
     between heavy subsets `(U', W')` inside `(A, B)` via light-hyperplane trimming and AM-GM
     projection bounds (`exists_identity_pair_system`), proves diagonal decomposition
     (`hspForm_substPairs_decomp`), and establishes the global `HSP_3^{k+1}` acceptance lower bound
     (`hsp_global_accept_lower_bound`) and `CHSP_3^{k+1}` balance (`chsp_global_balance`). The
     exponential `NBP_k` and `BPBP_k^ε` lower bounds follow in `PNP.Thathachar98ExpLowerBoundsTheorem`.
-/

set_option autoImplicit false

namespace PNP.Thathachar98

open scoped BigOperators

/-! ## Section 1: Pairwise-Uniform Hash Mixing and Rational Hoeffding Box-Balance -/

/-- Pairwise uniformity predicate for a finite hash family `H : σ → α → γ` with image size `q`. -/
structure IsPairwiseUniform {σ α γ : Type*} [Fintype σ] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) (q : Nat) : Prop where
  -- Cardinality of the output alphabet equals `q`.
  card_eq : Fintype.card γ = q
  -- Positivity of the range cardinality `q`.
  q_pos : 0 < q
  -- Marginal uniformity on every single key `a`.
  unif_one : ∀ (a : α) (x : γ),
    (Finset.univ.filter fun s : σ => H s a = x).card * q = Fintype.card σ
  -- Pairwise uniformity on every pair of distinct keys `a ≠ b`.
  unif_two : ∀ (a b : α), a ≠ b → ∀ (x y : γ),
    (Finset.univ.filter fun s : σ => H s a = x ∧ H s b = y).card * (q * q) = Fintype.card σ

/-- Explicit 2-universal affine hash family `(a, b) ↦ (x ↦ a * x + b)` over `ZMod p`. -/
def affineHashZMod (p : Nat) (s : ZMod p × ZMod p) (x : ZMod p) : ZMod p :=
  s.1 * x + s.2

/-- Over any prime field `ZMod p`, `affineHashZMod p` is pairwise uniform with `q = p`. -/
theorem affineHashZMod_pairwiseUniform (p : Nat) [Fact p.Prime] :
    IsPairwiseUniform (affineHashZMod p) p := by
  have hpPos : 0 < p := Nat.Prime.pos Fact.out
  have : NeZero p := ⟨Nat.ne_of_gt hpPos⟩
  refine ⟨ZMod.card p, hpPos, ?_, ?_⟩
  · intro a x
    have hBij : (Finset.univ.filter fun s : ZMod p × ZMod p => affineHashZMod p s a = x).card = p := by
      conv_rhs => rw [← ZMod.card p, ← Finset.card_univ (α := ZMod p)]
      refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hEq
        dsimp only at hEq
        subst hEq
        have h1' : a1 * a + b1 = x := (Finset.mem_filter.mp h1).2
        have h2' : a1 * a + b2 = x := (Finset.mem_filter.mp h2).2
        have hb : b1 = b2 := add_left_cancel (h1'.trans h2'.symm)
        subst hb
        rfl
      · intro s1 _
        refine ⟨(s1, x - s1 * a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        dsimp only [affineHashZMod]
        ring
    rw [hBij, Fintype.card_prod, ZMod.card]
  · intro a b hab x y
    have hSubNe : a - b ≠ 0 := sub_ne_zero.mpr hab
    let a0 : ZMod p := (x - y) / (a - b)
    let b0 : ZMod p := x - a0 * a
    have hSing : (Finset.univ.filter fun s : ZMod p × ZMod p =>
        affineHashZMod p s a = x ∧ affineHashZMod p s b = y) = {(a0, b0)} := by
      ext ⟨s1, s2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      dsimp only [affineHashZMod]
      constructor
      · rintro ⟨h1, h2⟩
        have hDiff : s1 * (a - b) = x - y := by
          calc
            s1 * (a - b) = (s1 * a + s2) - (s1 * b + s2) := by ring
            _ = x - y := by rw [h1, h2]
        have hs1 : s1 = a0 := eq_div_of_mul_eq hSubNe hDiff
        have hs2 : s2 = b0 := by
          dsimp only [b0]
          rw [← hs1, ← h1]
          ring
        exact ⟨hs1, hs2⟩
      · rintro ⟨rfl, rfl⟩
        have ha0 : a0 * (a - b) = x - y := by
          dsimp only [a0]
          exact div_mul_cancel₀ (x - y) hSubNe
        refine ⟨by dsimp only [b0]; ring, ?_⟩
        calc
          a0 * b + (x - a0 * a) = x - a0 * (a - b) := by ring
          _ = x - (x - y) := by rw [ha0]
          _ = y := by ring
    rw [hSing, Finset.card_singleton, one_mul, Fintype.card_prod, ZMod.card]

/-- Exact second-moment hash-mixing identity for any pairwise-uniform hash family `H` on a finite
subset `S`: the sum of squared deviations of bucket sizes around `|S|/q` is `|σ| * |S| * (1/q - 1/q²)`. -/
theorem almost_universal_mixing_variance {σ α γ : Type*} [Fintype σ] [Fintype γ]
    [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) (q : Nat) (hPair : IsPairwiseUniform H q) (S : Finset α) (c : γ) :
    (Finset.univ : Finset σ).sum
        (fun s => (((S.filter fun a => H s a = c).card : ℚ) - (S.card : ℚ) / (q : ℚ)) ^ 2) =
      (Fintype.card σ : ℚ) * (S.card : ℚ) * ((1 : ℚ) / (q : ℚ) - (1 : ℚ) / ((q : ℚ) * (q : ℚ))) := by
  have hqPos : (0 : ℚ) < q := Nat.cast_pos.mpr hPair.q_pos
  have hqNe : (q : ℚ) ≠ 0 := ne_of_gt hqPos
  let μ : ℚ := (S.card : ℚ) / (q : ℚ)
  let T : ℚ := (Fintype.card σ : ℚ)
  let ind : σ → α → ℚ := fun s a => if H s a = c then 1 else 0
  have hCardEq : ∀ s : σ, ((S.filter fun a => H s a = c).card : ℚ) = S.sum (fun a => ind s a) := by
    intro s
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [ind]
    split_ifs <;> norm_num
  have hSum1 : (Finset.univ : Finset σ).sum (fun s => S.sum (fun a => ind s a)) = T * μ := by
    rw [Finset.sum_comm]
    have hPer : ∀ a : α, (Finset.univ : Finset σ).sum (fun s => ind s a) = T / (q : ℚ) := by
      intro a
      dsimp only [ind]
      have hCnt : ((Finset.univ.filter fun s : σ => H s a = c).card : ℚ) * (q : ℚ) =
          (Fintype.card σ : ℚ) := by
        exact_mod_cast hPair.unif_one a c
      have hSumInd : (Finset.univ : Finset σ).sum (fun s => if H s a = c then (1 : ℚ) else 0) =
          ((Finset.univ.filter fun s : σ => H s a = c).card : ℚ) := by
        rw [← Finset.sum_filter]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hSumInd]
      exact (eq_div_iff hqNe).mpr hCnt
    calc
      S.sum (fun a => (Finset.univ : Finset σ).sum (fun s => ind s a))
          = S.sum (fun _ => T / (q : ℚ)) := Finset.sum_congr rfl fun a _ => hPer a
      _ = (S.card : ℚ) * (T / (q : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = T * μ := by dsimp only [μ]; ring
  have hSum2 : (Finset.univ : Finset σ).sum (fun s => (S.sum (fun a => ind s a)) ^ 2) =
      T * (S.card : ℚ) / (q : ℚ) +
        T * ((S.card : ℚ) * ((S.card : ℚ) - 1)) / ((q : ℚ) * (q : ℚ)) := by
    have hExpand : ∀ s : σ, (S.sum (fun a => ind s a)) ^ 2 =
        S.sum (fun a => S.sum (fun b => ind s a * ind s b)) := by
      intro s
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    simp_rw [hExpand]
    rw [Finset.sum_comm]
    have hSwap2 : S.sum (fun a => (Finset.univ : Finset σ).sum (fun s => S.sum (fun b => ind s a * ind s b))) =
        S.sum (fun a => S.sum (fun b => (Finset.univ : Finset σ).sum (fun s => ind s a * ind s b))) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hSwap2]
    have hPairTerm : ∀ a b : α, (Finset.univ : Finset σ).sum (fun s => ind s a * ind s b) =
        if a = b then T / (q : ℚ) else T / ((q : ℚ) * (q : ℚ)) := by
      intro a b
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        have hEqInd : ∀ s : σ, ind s a * ind s a = if H s a = c then (1 : ℚ) else 0 := by
          intro s; dsimp only [ind]; split_ifs <;> norm_num
        simp_rw [hEqInd]
        have hSumInd : (Finset.univ : Finset σ).sum (fun s => if H s a = c then (1 : ℚ) else 0) =
            ((Finset.univ.filter fun s : σ => H s a = c).card : ℚ) := by
          rw [← Finset.sum_filter]; simp [Finset.sum_const, nsmul_eq_mul]
        have hCnt : ((Finset.univ.filter fun s : σ => H s a = c).card : ℚ) * (q : ℚ) =
            (Fintype.card σ : ℚ) := by
          exact_mod_cast hPair.unif_one a c
        rw [hSumInd]
        exact (eq_div_iff hqNe).mpr hCnt
      · simp only [hab, ↓reduceIte]
        have hEqInd : ∀ s : σ, ind s a * ind s b =
            if H s a = c ∧ H s b = c then (1 : ℚ) else 0 := by
          intro s; dsimp only [ind]; split_ifs <;> simp_all
        simp_rw [hEqInd]
        have hSumInd : (Finset.univ : Finset σ).sum (fun s => if H s a = c ∧ H s b = c then (1 : ℚ) else 0) =
            ((Finset.univ.filter fun s : σ => H s a = c ∧ H s b = c).card : ℚ) := by
          rw [← Finset.sum_filter]; simp [Finset.sum_const, nsmul_eq_mul]
        have hCnt : ((Finset.univ.filter fun s : σ => H s a = c ∧ H s b = c).card : ℚ) *
            ((q : ℚ) * (q : ℚ)) = (Fintype.card σ : ℚ) := by
          exact_mod_cast hPair.unif_two a b hab c c
        rw [hSumInd]
        exact (eq_div_iff (mul_ne_zero hqNe hqNe)).mpr hCnt
    have hDiagSplit : ∀ a ∈ S, S.sum (fun b => if a = b then T / (q : ℚ) else T / ((q : ℚ) * (q : ℚ))) =
        T / (q : ℚ) + ((S.card : ℚ) - 1) * (T / ((q : ℚ) * (q : ℚ))) := by
      intro a ha
      rw [← Finset.add_sum_erase S _ ha]
      simp only [↓reduceIte]
      have hRest : (S.erase a).sum (fun b => if a = b then T / (q : ℚ) else T / ((q : ℚ) * (q : ℚ))) =
          (S.erase a).sum (fun _ => T / ((q : ℚ) * (q : ℚ))) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hNe : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        simp [hNe]
      rw [hRest, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ha]
      have hPos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha⟩
      rw [Nat.cast_sub hPos, Nat.cast_one]
    calc
      S.sum (fun a => S.sum (fun b => (Finset.univ : Finset σ).sum (fun s => ind s a * ind s b)))
          = S.sum (fun a => S.sum (fun b => if a = b then T / (q : ℚ) else T / ((q : ℚ) * (q : ℚ)))) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hPairTerm a b
      _ = S.sum (fun _ => T / (q : ℚ) + ((S.card : ℚ) - 1) * (T / ((q : ℚ) * (q : ℚ)))) :=
            Finset.sum_congr rfl fun a ha => hDiagSplit a ha
      _ = (S.card : ℚ) * (T / (q : ℚ) + ((S.card : ℚ) - 1) * (T / ((q : ℚ) * (q : ℚ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = T * (S.card : ℚ) / (q : ℚ) +
            T * ((S.card : ℚ) * ((S.card : ℚ) - 1)) / ((q : ℚ) * (q : ℚ)) := by ring
  have hSub : ∀ s : σ,
      (((S.filter fun a => H s a = c).card : ℚ) - (S.card : ℚ) / (q : ℚ)) ^ 2 =
        (S.sum (fun a => ind s a)) ^ 2 - 2 * μ * S.sum (fun a => ind s a) + μ ^ 2 := by
    intro s
    rw [hCardEq s]
    dsimp only [μ]
    ring
  simp_rw [hSub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hSum2, hSum1]
  change T * (S.card : ℚ) / (q : ℚ) +
      T * ((S.card : ℚ) * ((S.card : ℚ) - 1)) / ((q : ℚ) * (q : ℚ)) -
      2 * μ * (T * μ) + T * μ ^ 2 =
    T * (S.card : ℚ) * ((1 : ℚ) / (q : ℚ) - (1 : ℚ) / ((q : ℚ) * (q : ℚ)))
  dsimp only [μ]
  field_simp
  ring

/-- Combinatorial box `S_0 × S_1 × ⋯ × S_k ⊆ Fin (s ^ (k + 1))` embedded via `gridEquiv`. -/
def combBox {k s : Nat} (hs : 0 < s) (S : Fin (k + 1) → Finset (Fin s)) :
    Finset (Fin (s ^ (k + 1))) :=
  Finset.univ.filter fun v => ∀ j : Fin (k + 1), (gridEquiv k s hs).symm v j ∈ S j

private theorem card_piFilter_eq_prod {s : Nat} :
    ∀ (m : Nat) (S : Fin m → Finset (Fin s)),
      (Finset.univ.filter fun g : Fin m → Fin s => ∀ j : Fin m, g j ∈ S j).card =
        ∏ j : Fin m, (S j).card
  | 0, S => by
      have hSub : (Finset.univ.filter fun g : Fin 0 → Fin s => ∀ j : Fin 0, g j ∈ S j) =
          {Fin.elim0} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext j; exact Fin.elim0 j
        · intro _ j; exact Fin.elim0 j
      rw [hSub, Finset.card_singleton, Fin.prod_univ_zero]
  | m + 1, S => by
      have ih := card_piFilter_eq_prod m (fun i => S i.succ)
      rw [Fin.prod_univ_succ, ← ih, ← Finset.card_product]
      refine Finset.card_bij (fun g _ => (g 0, fun i : Fin m => g i.succ)) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine Finset.mem_product.mpr ⟨hg 0, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun i => hg i.succ
      · intro g1 _ g2 _ hEq
        have h0 : g1 0 = g2 0 := (Prod.mk.inj hEq).1
        have hTail := (Prod.mk.inj hEq).2
        funext j
        cases j using Fin.cases with
        | zero => exact h0
        | succ i => exact congrFun hTail i
      · rintro ⟨x0, gt⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hx0, hgt⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgt
        refine ⟨Fin.cons x0 gt, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro j
          cases j using Fin.cases with
          | zero => simpa using hx0
          | succ i => simpa using hgt i
        · ext <;> simp

/-- Exact cardinality of `combBox hs S` equals the product of its axis-fiber cardinalities. -/
theorem combBox_card {k s : Nat} (hs : 0 < s) (S : Fin (k + 1) → Finset (Fin s)) :
    (combBox hs S).card = ∏ j : Fin (k + 1), (S j).card := by
  dsimp only [combBox]
  rw [← card_piFilter_eq_prod (k + 1) S]
  refine Finset.card_bij (fun v _ => (gridEquiv k s hs).symm v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv
  · intro v1 _ v2 _ hEq
    exact (gridEquiv k s hs).symm.injective hEq
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨gridEquiv k s hs g, ?_, (gridEquiv k s hs).symm_apply_apply g⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (gridEquiv k s hs).symm_apply_apply]
    exact hg

/-- Bernoulli lower bound `(1 : ℚ) - m * x ≤ (1 - x) ^ m` for `0 ≤ x ≤ 1`. -/
theorem bernoulli_sub_le (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : Nat, (1 : ℚ) - (m : ℚ) * x ≤ (1 - x) ^ m
  | 0 => by norm_num
  | m + 1 => by
      have ih := bernoulli_sub_le x hx0 hx1 m
      have hNonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hMul : ((1 : ℚ) - (m : ℚ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
        mul_le_mul_of_nonneg_right ih hNonneg
      have hSq : 0 ≤ (m : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
      rw [pow_succ, Nat.cast_succ]
      nlinarith

/-- Bernoulli lower bound `(1 : ℚ) + m * x ≤ (1 + x) ^ m` for `0 ≤ x`. -/
theorem bernoulli_add_le (x : ℚ) (hx0 : 0 ≤ x) :
    ∀ m : Nat, (1 : ℚ) + (m : ℚ) * x ≤ (1 + x) ^ m
  | 0 => by norm_num
  | m + 1 => by
      have ih := bernoulli_add_le x hx0 m
      have hNonneg : 0 ≤ 1 + x := by linarith
      have hMul : ((1 : ℚ) + (m : ℚ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
        mul_le_mul_of_nonneg_right ih hNonneg
      have hSq : 0 ≤ (m : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
      rw [pow_succ, Nat.cast_succ]
      nlinarith

/-- Polynomial-vs-exponential bound: for all `A, m : Nat`, `8 * (A + 1) ^ 2 ≤ m → m ^ A ≤ 2 ^ (m / 2)`. -/
theorem nat_pow_le_two_pow_half (A m : Nat) (hm : 8 * (A + 1) ^ 2 ≤ m) :
    m ^ A ≤ 2 ^ (m / 2) := by
  let M₀ := 8 * (A + 1) ^ 2
  have hStep : ∀ k : Nat, 4 * A ≤ k → (k + 2) ^ A ≤ 2 * k ^ A := by
    intro k hk
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · simp
    · have hkPos : (0 : ℚ) < k := by
        have : 1 ≤ k := by omega
        exact Nat.cast_pos.mpr this
      let x : ℚ := (2 : ℚ) / ((k : ℚ) + 2)
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by
        dsimp only [x]
        rw [div_le_one (by linarith)]
        linarith
      have hBern := bernoulli_sub_le x hx0 hx1 A
      have hkQ : (4 * (A : ℚ)) ≤ k := by exact_mod_cast hk
      have hAxLe : (A : ℚ) * x ≤ 1 / 2 := by
        dsimp only [x]
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        nlinarith
      have hHalf : (1 / 2 : ℚ) ≤ (1 : ℚ) - (A : ℚ) * x := by linarith
      have hPowFrac : ((k : ℚ) / ((k : ℚ) + 2)) ^ A = (1 - x) ^ A := by
        congr 1
        dsimp only [x]
        field_simp
        ring
      have hRat : (1 / 2 : ℚ) * (((k : ℚ) + 2) ^ A) ≤ (k : ℚ) ^ A := by
        have hPosDen : (0 : ℚ) < ((k : ℚ) + 2) ^ A := by positivity
        have h1 : (1 / 2 : ℚ) ≤ ((k : ℚ) / ((k : ℚ) + 2)) ^ A :=
          le_trans hHalf (hPowFrac ▸ hBern)
        rw [div_pow] at h1
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hPosDen)
        rwa [div_mul_cancel₀ _ (ne_of_gt hPosDen)] at this
      have hQ : ((k + 2 : Nat) : ℚ) ^ A ≤ (2 : ℚ) * (k : ℚ) ^ A := by
        push_cast
        linarith
      exact_mod_cast hQ
  have hBase : ∀ u : Nat, M₀ ≤ u → u ≤ M₀ + 1 → u ^ A ≤ 2 ^ (u / 2) := by
    intro u huLo huHi
    have hABound : A + 1 < 2 ^ (A + 1) := Nat.lt_two_pow_self
    have huLe : u ≤ 2 ^ (2 * (A + 1) + 4) := by
      have hSq : (A + 1) ^ 2 ≤ (2 ^ (A + 1)) ^ 2 := Nat.pow_le_pow_left (le_of_lt hABound) 2
      have hExp : (2 ^ (A + 1)) ^ 2 = 2 ^ (2 * (A + 1)) := by
        rw [← Nat.pow_mul, Nat.mul_comm]
      have hM : M₀ + 1 ≤ 2 ^ 4 * 2 ^ (2 * (A + 1)) := by
        have hA1 : 1 ≤ (A + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos A)
        dsimp only [M₀]
        omega
      calc
        u ≤ M₀ + 1 := huHi
        _ ≤ 2 ^ 4 * 2 ^ (2 * (A + 1)) := hM
        _ = 2 ^ (2 * (A + 1) + 4) := by rw [← Nat.pow_add, Nat.add_comm]
    have hExpLe : (2 * (A + 1) + 4) * A ≤ M₀ / 2 := by
      have hMdiv : M₀ / 2 = 4 * (A + 1) ^ 2 := by
        dsimp only [M₀]
        omega
      rw [hMdiv]
      nlinarith
    calc
      u ^ A ≤ (2 ^ (2 * (A + 1) + 4)) ^ A := Nat.pow_le_pow_left huLe A
      _ = 2 ^ ((2 * (A + 1) + 4) * A) := by rw [← Nat.pow_mul]
      _ ≤ 2 ^ (M₀ / 2) := Nat.pow_le_pow_right (by decide) hExpLe
      _ ≤ 2 ^ (u / 2) := Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right huLo)
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases hHi : m ≤ M₀ + 1
      · exact hBase m hm hHi
      · have hPrevGe : M₀ ≤ m - 2 := by omega
        have hPrevLt : m - 2 < m := by omega
        have h4A : 4 * A ≤ m - 2 := by
          have : 4 * A ≤ M₀ := by dsimp only [M₀]; nlinarith
          omega
        have hSt := hStep (m - 2) h4A
        have hIH := ih (m - 2) hPrevLt hPrevGe
        have hmEq : m - 2 + 2 = m := by omega
        have hmDiv : (m - 2) / 2 + 1 = m / 2 := by omega
        rw [hmEq] at hSt
        calc
          m ^ A ≤ 2 * (m - 2) ^ A := hSt
          _ ≤ 2 * 2 ^ ((m - 2) / 2) := Nat.mul_le_mul_left 2 hIH
          _ = 2 ^ ((m - 2) / 2 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ = 2 ^ (m / 2) := by rw [hmDiv]

/-- Exponential MGF box weight `∏_{i ∈ C} (1 ± η)` evaluating a coloring `φ` on subset `C`. -/
def mgfWeight {n : Nat} (C : Finset (Fin n)) (η : ℚ) (φ : Fin n → Bool) : ℚ :=
  C.prod (fun i => if φ i = false then 1 + η else 1 - η)

/-- Exact expectation identity: summing `mgfWeight C η φ` over all `2^n` colorings gives `2^n`. -/
theorem sum_mgfWeight_eq {n : Nat} (C : Finset (Fin n)) (η : ℚ) :
    (Finset.univ : Finset (Fin n → Bool)).sum (fun φ => mgfWeight C η φ) = (2 : ℚ) ^ n := by
  classical
  induction C using Finset.induction_on with
  | empty =>
      simp [mgfWeight, Finset.sum_const, Fintype.card_bool, nsmul_eq_mul]
  | @insert i C hi ih =>
      have hFactor : ∀ φ : Fin n → Bool,
          mgfWeight (insert i C) η φ =
            (if φ i = false then 1 + η else 1 - η) * mgfWeight C η φ := fun φ => by
        dsimp only [mgfWeight]
        rw [Finset.prod_insert hi]
      simp_rw [hFactor]
      have hSplit := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin n → Bool)) (fun φ => φ i = false)
        (fun φ => (if φ i = false then 1 + η else 1 - η) * mgfWeight C η φ)
      have hF : (Finset.univ.filter fun φ : Fin n → Bool => φ i = false).sum
          (fun φ => (if φ i = false then 1 + η else 1 - η) * mgfWeight C η φ) =
          (1 + η) * (Finset.univ.filter fun φ : Fin n → Bool => φ i = false).sum
            (fun φ => mgfWeight C η φ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun φ hφ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
        simp [hφ]
      have hT : (Finset.univ.filter fun φ : Fin n → Bool => ¬ φ i = false).sum
          (fun φ => (if φ i = false then 1 + η else 1 - η) * mgfWeight C η φ) =
          (1 - η) * (Finset.univ.filter fun φ : Fin n → Bool => ¬ φ i = false).sum
            (fun φ => mgfWeight C η φ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun φ hφ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
        simp [hφ]
      have hInv : ∀ φ : Fin n → Bool,
          mgfWeight C η (Function.update φ i (!φ i)) = mgfWeight C η φ := by
        intro φ
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := fun hEq => hi (hEq ▸ hj)
        simp [Function.update_of_ne hne]
      have hPair : (Finset.univ.filter fun φ : Fin n → Bool => ¬ φ i = false).sum
          (fun φ => mgfWeight C η φ) =
          (Finset.univ.filter fun φ : Fin n → Bool => φ i = false).sum
            (fun φ => mgfWeight C η φ) := by
        refine Finset.sum_bij (fun φ _ => Function.update φ i (!φ i)) ?_ ?_ ?_ ?_
        · intro φ hφ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
          have ht : φ i = true := Bool.eq_true_of_not_eq_false hφ
          simp [Function.update_self, ht]
        · intro φ1 _ φ2 _ hEq
          have hAt := congrFun hEq i
          simp only [Function.update_self] at hAt
          funext j
          by_cases hj : j = i
          · subst hj; cases h1 : φ1 j <;> cases h2 : φ2 j <;> simp_all
          · have hJ := congrFun hEq j
            simpa [Function.update_of_ne hj] using hJ
        · intro φ hφ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
          refine ⟨Function.update φ i (!φ i), ?_, ?_⟩
          · simp [Function.update_self, hφ]
          · funext j
            by_cases hj : j = i
            · subst hj; simp [Function.update_self]
            · simp [Function.update_of_ne hj]
        · intro φ _
          exact (hInv φ).symm
      have hSumAll := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin n → Bool)) (fun φ => φ i = false) (fun φ => mgfWeight C η φ)
      rw [← hSplit, hF, hT, hPair]
      rw [hPair, ← two_mul] at hSumAll
      rw [ih] at hSumAll
      linarith

/-- Denominator parameter `h(k) = 2 ^ (k + 6)` governing Hoeffding box balance. -/
def hoeffdingDenom (k : Nat) : Nat :=
  2 ^ (k + 6)

/-- Minimum grid side length `s₀(k)` guaranteeing simultaneous balance of all large boxes. -/
def hoeffdingMinS (k : Nat) : Nat :=
  (k + 4) * 2 ^ (3 * k + 15)

private theorem mgfWeight_ge_of_unbalanced {n : Nat} (C : Finset (Fin n)) (h : Nat)
    (h128 : 128 ≤ h) (hd4 : 4 ∣ h) (φ : Fin n → Bool)
    (hBig : (h + 2) * C.card ≤ 2 * h * (C.filter fun i => φ i = false).card) :
    (1 / 2 : ℚ) * (2 : ℚ) ^ (C.card / (h * h)) ≤ mgfWeight C ((1 : ℚ) / (h : ℚ)) φ := by
  let M := C.card
  let C₀ := C.filter fun i => φ i = false
  let C₁ := C.filter fun i => ¬ φ i = false
  let c₀ := C₀.card
  let c₁ := C₁.card
  have hSumC : c₀ + c₁ = M := Finset.card_filter_add_card_filter_not (fun i => φ i = false)
  have hc1LeC0 : c₁ ≤ c₀ := by nlinarith
  have hDiff : 2 * M ≤ h * (c₀ - c₁) ∧ c₁ ≤ c₀ ∧ 2 * c₁ ≤ M := by
    refine ⟨?_, hc1LeC0, by omega⟩
    zify [hc1LeC0]
    nlinarith [show (128 : ℤ) ≤ h by exact_mod_cast h128,
      show ((h : ℤ) + 2) * (M : ℤ) ≤ 2 * h * c₀ by exact_mod_cast hBig,
      show (c₀ : ℤ) + c₁ = M by exact_mod_cast hSumC]
  let η : ℚ := (1 : ℚ) / (h : ℚ)
  have hPos : (0 : ℚ) < h := by positivity
  have hFactor : mgfWeight C η φ = (1 + η) ^ c₀ * (1 - η) ^ c₁ := by
    dsimp only [mgfWeight]
    have hSplit := Finset.prod_filter_mul_prod_filter_not C (fun i => φ i = false)
      (fun i => if φ i = false then 1 + η else 1 - η)
    rw [← hSplit]
    have hP0 : C₀.prod (fun i => if φ i = false then 1 + η else 1 - η) = (1 + η) ^ c₀ := by
      calc
        C₀.prod (fun i => if φ i = false then 1 + η else 1 - η)
            = C₀.prod (fun _ => 1 + η) := Finset.prod_congr rfl fun i hi => by
              simp [(Finset.mem_filter.mp hi).2]
        _ = (1 + η) ^ c₀ := by rw [Finset.prod_const]
    have hP1 : C₁.prod (fun i => if φ i = false then 1 + η else 1 - η) = (1 - η) ^ c₁ := by
      calc
        C₁.prod (fun i => if φ i = false then 1 + η else 1 - η)
            = C₁.prod (fun _ => 1 - η) := Finset.prod_congr rfl fun i hi => by
              simp [(Finset.mem_filter.mp hi).2]
        _ = (1 - η) ^ c₁ := by rw [Finset.prod_const]
    rw [hP0, hP1]
  have hPowSplit : (1 + η) ^ c₀ * (1 - η) ^ c₁ =
      (1 - η ^ 2) ^ c₁ * (1 + η) ^ (c₀ - c₁) := by
    have hC0 : c₀ = c₁ + (c₀ - c₁) := by omega
    conv_lhs => rw [hC0, pow_add]
    calc
      (1 + η) ^ c₁ * (1 + η) ^ (c₀ - c₁) * (1 - η) ^ c₁
          = ((1 + η) * (1 - η)) ^ c₁ * (1 + η) ^ (c₀ - c₁) := by rw [mul_pow]; ring
      _ = (1 - η ^ 2) ^ c₁ * (1 + η) ^ (c₀ - c₁) := by
          congr 1; ring
  have hOneSub0 : (0 : ℚ) ≤ 1 - η ^ 2 := by
    dsimp only [η]
    have hLe : (1 : ℚ) / (h : ℚ) ≤ 1 := by rw [div_le_one hPos]; exact_mod_cast (by omega : 1 ≤ h)
    have hNonneg : (0 : ℚ) ≤ (1 : ℚ) / (h : ℚ) := by positivity
    nlinarith
  have hOneSub1 : 1 - η ^ 2 ≤ 1 := by
    dsimp only [η]; nlinarith [sq_nonneg ((1 : ℚ) / (h : ℚ))]
  have hOneAdd1 : 1 ≤ 1 + η := by
    dsimp only [η]
    have hNonneg : (0 : ℚ) ≤ (1 : ℚ) / (h : ℚ) := by positivity
    linarith
  rcases hd4 with ⟨h₄, hhEq⟩
  have hh4 : 32 ≤ h₄ := by omega
  let q := M / h
  have hqDiff : 2 * q ≤ c₀ - c₁ := by
    have hhq : h * q ≤ M := Nat.mul_div_le M h
    have : h * (2 * q) ≤ h * (c₀ - c₁) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hc1Le : c₁ ≤ h₄ * (2 * q) + 2 * h₄ := by
    have hLt : M < h * (q + 1) := Nat.lt_mul_div_succ M (by omega)
    nlinarith
  have hPow1 : (1 - η ^ 2) ^ (h₄ * (2 * q) + 2 * h₄) ≤ (1 - η ^ 2) ^ c₁ :=
    pow_le_pow_of_le_one hOneSub0 hOneSub1 hc1Le
  have hPow2 : (1 + η) ^ (2 * q) ≤ (1 + η) ^ (c₀ - c₁) :=
    pow_le_pow_right₀ hOneAdd1 hqDiff
  have hStepMul : (1 - η ^ 2) ^ (2 * h₄) *
      (((1 - η ^ 2) ^ h₄ * (1 + η)) ^ (2 * q)) ≤
      (1 - η ^ 2) ^ c₁ * (1 + η) ^ (c₀ - c₁) := by
    have hRewrite : (1 - η ^ 2) ^ (2 * h₄) * (((1 - η ^ 2) ^ h₄ * (1 + η)) ^ (2 * q)) =
        (1 - η ^ 2) ^ (h₄ * (2 * q) + 2 * h₄) * (1 + η) ^ (2 * q) := by
      rw [mul_pow, ← pow_mul, pow_add]
      ring
    rw [hRewrite]
    exact mul_le_mul hPow1 hPow2 (by positivity) (by positivity)
  have hTail : (1 / 2 : ℚ) ≤ (1 - η ^ 2) ^ (2 * h₄) := by
    have hB := bernoulli_sub_le (η ^ 2) (sq_nonneg η) (by nlinarith) (2 * h₄)
    have hEst : (1 / 2 : ℚ) ≤ (1 : ℚ) - ((2 * h₄ : Nat) : ℚ) * η ^ 2 := by
      dsimp only [η]
      have hhEqQ : (h : ℚ) = 4 * (h₄ : ℚ) := by exact_mod_cast hhEq
      rw [hhEqQ]
      push_cast
      have hh4Q : (32 : ℚ) ≤ h₄ := by exact_mod_cast hh4
      field_simp
      nlinarith
    exact le_trans hEst hB
  have hCore : 1 + (1 : ℚ) / (2 * (h : ℚ)) ≤ (1 - η ^ 2) ^ h₄ * (1 + η) := by
    have hB := bernoulli_sub_le (η ^ 2) (sq_nonneg η) (by nlinarith) h₄
    have hSub : (1 : ℚ) - 1 / (4 * (h : ℚ)) ≤ (1 : ℚ) - (h₄ : ℚ) * η ^ 2 := by
      dsimp only [η]
      have hhEqQ : (h : ℚ) = 4 * (h₄ : ℚ) := by exact_mod_cast hhEq
      rw [hhEqQ]
      field_simp
      ring_nf
      exact le_rfl
    have hProd : ((1 : ℚ) - 1 / (4 * (h : ℚ))) * (1 + η) ≤ (1 - η ^ 2) ^ h₄ * (1 + η) :=
      mul_le_mul_of_nonneg_right (le_trans hSub hB) (by linarith)
    have hAlg : 1 + (1 : ℚ) / (2 * (h : ℚ)) ≤ ((1 : ℚ) - 1 / (4 * (h : ℚ))) * (1 + η) := by
      dsimp only [η]
      have h128Q : (128 : ℚ) ≤ h := by exact_mod_cast h128
      field_simp
      nlinarith
    exact le_trans hAlg hProd
  let t := M / (h * h)
  have htLe : t * (2 * h) ≤ 2 * q := by
    have hDiv : M / (h * h) * h ≤ M / h := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_mul_le_self (M / h) h
    calc
      t * (2 * h) = 2 * (t * h) := by ring
      _ ≤ 2 * q := Nat.mul_le_mul_left 2 hDiv
  have hCorePow : (2 : ℚ) ^ t ≤ ((1 - η ^ 2) ^ h₄ * (1 + η)) ^ (2 * q) := by
    have hOneLe : 1 ≤ 1 + (1 : ℚ) / (2 * (h : ℚ)) := by
      have h0 : (0 : ℚ) ≤ (1 : ℚ) / (2 * (h : ℚ)) := by positivity
      linarith
    have h2Le : (2 : ℚ) ≤ (1 + (1 : ℚ) / (2 * (h : ℚ))) ^ (2 * h) := by
      have hB := bernoulli_add_le ((1 : ℚ) / (2 * (h : ℚ))) (by positivity) (2 * h)
      have hEq : (1 : ℚ) + ((2 * h : Nat) : ℚ) * ((1 : ℚ) / (2 * (h : ℚ))) = 2 := by
        push_cast
        field_simp
        ring
      rwa [hEq] at hB
    calc
      (2 : ℚ) ^ t ≤ ((1 + (1 : ℚ) / (2 * (h : ℚ))) ^ (2 * h)) ^ t :=
        pow_le_pow_left₀ (by norm_num) h2Le t
      _ = (1 + (1 : ℚ) / (2 * (h : ℚ))) ^ (t * (2 * h)) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (1 + (1 : ℚ) / (2 * (h : ℚ))) ^ (2 * q) :=
        pow_le_pow_right₀ hOneLe htLe
      _ ≤ ((1 - η ^ 2) ^ h₄ * (1 + η)) ^ (2 * q) :=
        pow_le_pow_left₀ (by positivity) hCore (2 * q)
  rw [hFactor, hPowSplit]
  have hMulFinal := mul_le_mul hTail hCorePow (by positivity) (by positivity)
  exact le_trans hMulFinal hStepMul

/-- Balanced partition of `Fin (s ^ (k + 1))` into two disjoint equal-sized `N`-sets `(A, B)`
violating neither global cardinality balance nor any large combinatorial box by `> 1 / h`. -/
structure BoxBalancedPartition (k s N : Nat) (hs : 0 < s) where
  -- First balanced subset `A ⊆ [s]^{k+1}`.
  A : Finset (Fin (s ^ (k + 1)))
  -- Second balanced subset `B ⊆ [s]^{k+1}`.
  B : Finset (Fin (s ^ (k + 1)))
  -- Disjointness between `A` and `B`.
  hDisj : Disjoint A B
  -- Exact cardinality `|A| = N`.
  hCardA : A.card = N
  -- Exact cardinality `|B| = N`.
  hCardB : B.card = N
  -- Lower bound on `N` relative to `(2^(k+5) - 1)/2^(k+6)` of the full cube.
  hNGe : (2 ^ (k + 5) - 1) * s ^ (k + 1) / 2 ^ (k + 6) ≤ N
  -- Every large combinatorial box hits `A` at most `(1/2 + 1/h)` fraction.
  hBoxA : ∀ S : Fin (k + 1) → Finset (Fin s),
    s ^ (k + 1) / 2 ^ (k + 2) ≤ (combBox hs S).card →
    2 * hoeffdingDenom k * (A ∩ combBox hs S).card < (hoeffdingDenom k + 2) * (combBox hs S).card
  -- Every large combinatorial box hits `B` at most `(1/2 + 1/h)` fraction.
  hBoxB : ∀ S : Fin (k + 1) → Finset (Fin s),
    s ^ (k + 1) / 2 ^ (k + 2) ≤ (combBox hs S).card →
    2 * hoeffdingDenom k * (B ∩ combBox hs S).card < (hoeffdingDenom k + 2) * (combBox hs S).card

private theorem mgfWeight_nonneg {n h : Nat} (hh : 1 ≤ h) (C : Finset (Fin n)) (φ : Fin n → Bool) :
    0 ≤ mgfWeight C ((1 : ℚ) / (h : ℚ)) φ := by
  dsimp only [mgfWeight]
  refine Finset.prod_nonneg fun i _ => ?_
  have hPos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
  have hDivNonneg : (0 : ℚ) ≤ 1 / (h : ℚ) := by positivity
  have hLe : (1 : ℚ) / (h : ℚ) ≤ 1 := by
    rw [div_le_one hPos]
    exact_mod_cast hh
  split_ifs <;> linarith

private theorem exp_gap_hoeffding (k s : Nat) (hk : 1 ≤ k) (hsMin : hoeffdingMinS k ≤ s) :
    (k + 1) * s + 2 < (s ^ (k + 1) / 2 ^ (k + 2)) / (hoeffdingDenom k * hoeffdingDenom k) := by
  have hMinPos : 0 < hoeffdingMinS k := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have hs : 0 < s := lt_of_lt_of_le hMinPos hsMin
  have hDivEq : (s ^ (k + 1) / 2 ^ (k + 2)) / (hoeffdingDenom k * hoeffdingDenom k) =
      s ^ (k + 1) / 2 ^ (3 * k + 14) := by
    rw [Nat.div_div_eq_div_mul]
    congr 1
    dsimp only [hoeffdingDenom]
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [hDivEq]
  have hMul : ((k + 1) * s + 3) * 2 ^ (3 * k + 14) ≤ s ^ (k + 1) := by
    have h1 : (k + 1) * s + 3 ≤ (k + 4) * s := by nlinarith
    have h2 : (k + 4) * 2 ^ (3 * k + 14) ≤ s := by
      have hEqMin : hoeffdingMinS k = 2 * ((k + 4) * 2 ^ (3 * k + 14)) := by
        dsimp only [hoeffdingMinS]
        rw [show 3 * k + 15 = (3 * k + 14) + 1 by omega, Nat.pow_succ]
        ring
      omega
    have hSk : s ≤ s ^ k := by
      have := Nat.pow_le_pow_right hs hk
      simpa using this
    calc
      ((k + 1) * s + 3) * 2 ^ (3 * k + 14) ≤ (k + 4) * s * 2 ^ (3 * k + 14) :=
        Nat.mul_le_mul_right _ h1
      _ = ((k + 4) * 2 ^ (3 * k + 14)) * s := by ring
      _ ≤ s * s := Nat.mul_le_mul_right s h2
      _ ≤ s ^ k * s := Nat.mul_le_mul_right s hSk
      _ = s ^ (k + 1) := by rw [Nat.pow_succ]
  have hLt := Nat.div_le_div_right (c := 2 ^ (3 * k + 14)) hMul
  rw [Nat.mul_div_cancel _ (Nat.pow_pos (by decide))] at hLt
  omega

private theorem box_raw_card_ge (n h h2k5 cA cB : Nat) (hDiv : 2 ≤ h) (hh : h = 2 * h2k5)
    (hSum : cA + cB = n) (hUp : 2 * h * cB < (h + 2) * n) :
    (h2k5 - 1) * n / (2 * h2k5) ≤ cA := by
  have hSub : (h - 2) * n < 2 * h * cA := by
    have hhZ : (h : Int) ≥ 2 := by exact_mod_cast hDiv
    have hZ : ((h - 2 : Nat) : Int) = (h : Int) - 2 := Nat.cast_sub hDiv
    have hUpZ : (2 : Int) * h * cB < (h + 2) * n := by exact_mod_cast hUp
    have hSumZ : (cA : Int) + cB = n := by exact_mod_cast hSum
    have hOut : ((h - 2 : Nat) : Int) * n < 2 * h * cA := by rw [hZ]; nlinarith
    exact_mod_cast hOut
  have hMulN : (h2k5 - 1) * n ≤ 2 * h2k5 * cA := by
    have h2 : h = 2 * h2k5 := hh
    have hp : 1 ≤ h2k5 := by omega
    have hSub2 : h - 2 = 2 * (h2k5 - 1) := by omega
    rw [hSub2, h2] at hSub
    nlinarith
  exact Nat.div_le_of_le_mul hMulN

/-- **Lemma 8 (Existence of Combinatorial-Box Balanced 2-Coloring via Rational Hoeffding MGF)**:
for all `k ≥ 1` and `s ≥ hoeffdingMinS k`, there exists a disjoint equal-sized partition `(A, B)`
of `[s]^{k+1}` satisfying uniform `1/2 ± 1/h` balance across every large combinatorial box. -/
theorem exists_box_balanced_partition (k s : Nat) (hk : 1 ≤ k) (hsMin : hoeffdingMinS k ≤ s) :
    ∃ N : Nat, Nonempty (BoxBalancedPartition k s N (by
      have hMinPos : 0 < hoeffdingMinS k :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
      exact lt_of_lt_of_le hMinPos hsMin)) := by
  classical
  have hMinPos : 0 < hoeffdingMinS k :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have hs : 0 < s := lt_of_lt_of_le hMinPos hsMin
  let n := s ^ (k + 1)
  let h := hoeffdingDenom k
  let η : ℚ := (1 : ℚ) / (h : ℚ)
  have hh128 : 128 ≤ h := by
    have hPow : 2 ^ 7 ≤ 2 ^ (k + 6) := Nat.pow_le_pow_right (by decide) (by omega)
    exact hPow
  have hd4 : 4 ∣ h := ⟨2 ^ (k + 4), by
    dsimp only [h, hoeffdingDenom]
    rw [show k + 6 = 2 + (k + 4) by omega, Nat.pow_add]⟩
  let largeBoxes : Finset (Fin (k + 1) → Finset (Fin s)) :=
    Finset.univ.filter fun S => n / 2 ^ (k + 2) ≤ (combBox hs S).card
  let totalPhi : (Fin n → Bool) → ℚ := fun φ =>
    largeBoxes.sum fun S =>
      mgfWeight (combBox hs S) η φ + mgfWeight (combBox hs S) η (fun i => !φ i)
  have hSumTot : (Finset.univ : Finset (Fin n → Bool)).sum totalPhi =
      (2 : ℚ) * (largeBoxes.card : ℚ) * (2 : ℚ) ^ n := by
    dsimp only [totalPhi]
    rw [Finset.sum_comm]
    have hPerBox : ∀ S : Fin (k + 1) → Finset (Fin s),
        (Finset.univ : Finset (Fin n → Bool)).sum
          (fun φ => mgfWeight (combBox hs S) η φ + mgfWeight (combBox hs S) η (fun i => !φ i)) =
          (2 : ℚ) * (2 : ℚ) ^ n := by
      intro S
      rw [Finset.sum_add_distrib, sum_mgfWeight_eq]
      have hFlip : (Finset.univ : Finset (Fin n → Bool)).sum
          (fun φ => mgfWeight (combBox hs S) η (fun i => !φ i)) = (2 : ℚ) ^ n := by
        rw [← sum_mgfWeight_eq (combBox hs S) η]
        refine Finset.sum_bij (fun φ _ => fun i => !φ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro φ1 _ φ2 _ hEq
          funext i
          have hAt := congrFun hEq i
          cases h1 : φ1 i <;> cases h2 : φ2 i <;> simp_all
        · intro φ _
          refine ⟨fun i => !φ i, Finset.mem_univ _, ?_⟩
          funext i; simp
        · intro _ _; rfl
      rw [hFlip, two_mul]
    calc
      largeBoxes.sum (fun S => (Finset.univ : Finset (Fin n → Bool)).sum
          (fun φ => mgfWeight (combBox hs S) η φ + mgfWeight (combBox hs S) η (fun i => !φ i)))
          = largeBoxes.sum (fun _ => (2 : ℚ) * (2 : ℚ) ^ n) :=
            Finset.sum_congr rfl fun S _ => hPerBox S
      _ = (largeBoxes.card : ℚ) * ((2 : ℚ) * (2 : ℚ) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 : ℚ) * (largeBoxes.card : ℚ) * (2 : ℚ) ^ n := by ring
  rcases Finset.exists_min_image (Finset.univ : Finset (Fin n → Bool)) totalPhi
      Finset.univ_nonempty with ⟨φ₀, _, hMin⟩
  have hTotLe : totalPhi φ₀ ≤ (2 : ℚ) * (2 : ℚ) ^ ((k + 1) * s) := by
    have hSumGe : (2 : ℚ) ^ n * totalPhi φ₀ ≤
        (Finset.univ : Finset (Fin n → Bool)).sum totalPhi := by
      calc
        (2 : ℚ) ^ n * totalPhi φ₀
            = (Finset.univ : Finset (Fin n → Bool)).sum (fun _ => totalPhi φ₀) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin]
              simp [nsmul_eq_mul]
        _ ≤ (Finset.univ : Finset (Fin n → Bool)).sum totalPhi :=
              Finset.sum_le_sum fun φ _ => hMin φ (Finset.mem_univ φ)
    have hBoxesCard : largeBoxes.card ≤ 2 ^ ((k + 1) * s) := by
      calc
        largeBoxes.card ≤ Fintype.card (Fin (k + 1) → Finset (Fin s)) := Finset.card_le_univ _
        _ = (2 ^ s) ^ (k + 1) := by
            simp [Fintype.card_finset]
        _ = 2 ^ ((k + 1) * s) := by rw [← Nat.pow_mul, Nat.mul_comm s (k + 1)]
    have hPowPos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    have hBoxesQ : (largeBoxes.card : ℚ) ≤ (2 : ℚ) ^ ((k + 1) * s) := by exact_mod_cast hBoxesCard
    have h1 : (2 : ℚ) ^ n * totalPhi φ₀ ≤
        (2 : ℚ) ^ n * ((2 : ℚ) * (2 : ℚ) ^ ((k + 1) * s)) := by
      have hTot := hSumTot
      nlinarith
    exact le_of_mul_le_mul_left h1 hPowPos
  have hWtNonneg : ∀ (C : Finset (Fin n)) (φ : Fin n → Bool), 0 ≤ mgfWeight C η φ :=
    fun C φ => mgfWeight_nonneg (by omega : 1 ≤ h) C φ
  have hEachLe : ∀ S ∈ largeBoxes,
      mgfWeight (combBox hs S) η φ₀ ≤ (2 : ℚ) ^ ((k + 1) * s + 1) ∧
      mgfWeight (combBox hs S) η (fun i => !φ₀ i) ≤ (2 : ℚ) ^ ((k + 1) * s + 1) := by
    intro S hS
    have hTermLe : mgfWeight (combBox hs S) η φ₀ +
        mgfWeight (combBox hs S) η (fun i => !φ₀ i) ≤ totalPhi φ₀ :=
      Finset.single_le_sum (fun T _ => add_nonneg (hWtNonneg _ _) (hWtNonneg _ _)) hS
    have hBound : (2 : ℚ) * (2 : ℚ) ^ ((k + 1) * s) = (2 : ℚ) ^ ((k + 1) * s + 1) := by
      rw [pow_succ]; ring
    have h1 : mgfWeight (combBox hs S) η φ₀ ≤ (2 : ℚ) ^ ((k + 1) * s + 1) := by
      linarith [hWtNonneg (combBox hs S) (fun i => !φ₀ i)]
    have h2 : mgfWeight (combBox hs S) η (fun i => !φ₀ i) ≤ (2 : ℚ) ^ ((k + 1) * s + 1) := by
      linarith [hWtNonneg (combBox hs S) φ₀]
    exact ⟨h1, h2⟩
  have hExpGap : (k + 1) * s + 2 < (n / 2 ^ (k + 2)) / (h * h) :=
    exp_gap_hoeffding k s hk hsMin
  have hNoBad : ∀ S ∈ largeBoxes,
      2 * h * ((combBox hs S).filter fun i => φ₀ i = false).card < (h + 2) * (combBox hs S).card ∧
      2 * h * ((combBox hs S).filter fun i => φ₀ i = true).card < (h + 2) * (combBox hs S).card := by
    intro S hS
    have hBoxMin : n / 2 ^ (k + 2) ≤ (combBox hs S).card := (Finset.mem_filter.mp hS).2
    have hExpCard : (k + 1) * s + 2 < (combBox hs S).card / (h * h) :=
      lt_of_lt_of_le hExpGap (Nat.div_le_div_right hBoxMin)
    have hContr : (2 : ℚ) ^ ((k + 1) * s + 1) < (1 / 2 : ℚ) * (2 : ℚ) ^ ((combBox hs S).card / (h * h)) := by
      have hGe : (k + 1) * s + 2 + 1 ≤ (combBox hs S).card / (h * h) := hExpCard
      have hPowGe : (2 : ℚ) ^ ((k + 1) * s + 2) ≤ (2 : ℚ) ^ ((combBox hs S).card / (h * h) - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hHalfPow : (2 : ℚ) ^ ((combBox hs S).card / (h * h) - 1) =
          (1 / 2 : ℚ) * (2 : ℚ) ^ ((combBox hs S).card / (h * h)) := by
        have hPosE : 1 ≤ (combBox hs S).card / (h * h) := by omega
        conv_rhs => rw [show (combBox hs S).card / (h * h) = (combBox hs S).card / (h * h) - 1 + 1 by omega, pow_succ]
        ring
      rw [← hHalfPow]
      have hStrictPow : (2 : ℚ) ^ ((k + 1) * s + 1) < (2 : ℚ) ^ ((k + 1) * s + 2) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      exact lt_of_lt_of_le hStrictPow hPowGe
    have ⟨hLe1, hLe2⟩ := hEachLe S hS
    constructor
    · by_contra hBad
      push Not at hBad
      have := mgfWeight_ge_of_unbalanced (combBox hs S) h hh128 hd4 φ₀ hBad
      linarith
    · by_contra hBad
      push Not at hBad
      have hEqFilt : ((combBox hs S).filter fun i => (!φ₀ i) = false) =
          ((combBox hs S).filter fun i => φ₀ i = true) := by
        ext i; simp
      rw [← hEqFilt] at hBad
      have := mgfWeight_ge_of_unbalanced (combBox hs S) h hh128 hd4 (fun i => !φ₀ i) hBad
      linarith
  let S_univ : Fin (k + 1) → Finset (Fin s) := fun _ => Finset.univ
  have hUnivBox : combBox hs S_univ = Finset.univ := by
    ext v; simp [combBox, S_univ]
  have hUnivMem : S_univ ∈ largeBoxes := by
    simp only [largeBoxes, Finset.mem_filter, Finset.mem_univ, true_and, hUnivBox, Finset.card_univ,
      Fintype.card_fin]
    exact Nat.div_le_self n _
  have hGlob := hNoBad S_univ hUnivMem
  rw [hUnivBox] at hGlob
  let N := (2 ^ (k + 5) - 1) * n / 2 ^ (k + 6)
  let A_raw := (Finset.univ : Finset (Fin n)).filter fun i => φ₀ i = false
  let B_raw := (Finset.univ : Finset (Fin n)).filter fun i => φ₀ i = true
  have hSumRaw : A_raw.card + B_raw.card = n := by
    have hAB := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => φ₀ i = false)
    have hB : (Finset.univ.filter fun i : Fin n => ¬ φ₀ i = false) = B_raw := by
      ext i; simp [B_raw]
    rw [hB, Finset.card_univ, Fintype.card_fin] at hAB
    exact hAB
  have hhEq2 : h = 2 * 2 ^ (k + 5) := by
    dsimp only [h, hoeffdingDenom]; rw [show k + 6 = (k + 5) + 1 by omega, Nat.pow_succ]; ring
  have hARawGe : N ≤ A_raw.card := by
    have hBUp : 2 * h * B_raw.card < (h + 2) * n := by
      simpa [B_raw, Fintype.card_fin] using hGlob.2
    have hRaw := box_raw_card_ge n h (2 ^ (k + 5)) A_raw.card B_raw.card (by omega) hhEq2 hSumRaw hBUp
    rwa [show 2 * 2 ^ (k + 5) = 2 ^ (k + 6) by rw [Nat.pow_succ]; ring] at hRaw
  have hBRawGe : N ≤ B_raw.card := by
    have hAUp : 2 * h * A_raw.card < (h + 2) * n := by
      simpa [A_raw, Fintype.card_fin] using hGlob.1
    have hRaw := box_raw_card_ge n h (2 ^ (k + 5)) B_raw.card A_raw.card (by omega) hhEq2
      (by omega) hAUp
    rwa [show 2 * 2 ^ (k + 5) = 2 ^ (k + 6) by rw [Nat.pow_succ]; ring] at hRaw
  rcases Finset.exists_subset_card_eq hARawGe with ⟨A, hAsub, hACard⟩
  rcases Finset.exists_subset_card_eq hBRawGe with ⟨B, hBsub, hBCard⟩
  have hDisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have hf := (Finset.mem_filter.mp (hAsub hiA)).2
    have ht := (Finset.mem_filter.mp (hBsub hiB)).2
    rw [hf] at ht
    cases ht
  refine ⟨N, ⟨{
    A := A
    B := B
    hDisj := hDisjAB
    hCardA := hACard
    hCardB := hBCard
    hNGe := le_rfl
    hBoxA := fun S hS => by
      have hMem : S ∈ largeBoxes := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
      have hSub : A ∩ combBox hs S ⊆ (combBox hs S).filter fun i => φ₀ i = false := by
        intro i hi
        rcases Finset.mem_inter.mp hi with ⟨hiA, hiBox⟩
        exact Finset.mem_filter.mpr ⟨hiBox, (Finset.mem_filter.mp (hAsub hiA)).2⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.card_le_card hSub)) (hNoBad S hMem).1
    hBoxB := fun S hS => by
      have hMem : S ∈ largeBoxes := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
      have hSub : B ∩ combBox hs S ⊆ (combBox hs S).filter fun i => φ₀ i = true := by
        intro i hi
        rcases Finset.mem_inter.mp hi with ⟨hiB, hiBox⟩
        exact Finset.mem_filter.mpr ⟨hiBox, (Finset.mem_filter.mp (hBsub hiB)).2⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.card_le_card hSub)) (hNoBad S hMem).2 }⟩⟩

/-! ## Section 2: Rational Eisenstein Mod-3 Fourier Analysis and Lindsey Mixing -/

/-- Exact rational Eisenstein integers `ℚ[ω]` (`re + im * ω` with `ω^2 + ω + 1 = 0`). -/
@[ext] structure EisensteinQ where
  -- Coefficient of `1`.
  re : ℚ
  -- Coefficient of `ω`.
  im : ℚ
  deriving DecidableEq

instance : Zero EisensteinQ := ⟨⟨0, 0⟩⟩
instance : One EisensteinQ := ⟨⟨1, 0⟩⟩
instance : Add EisensteinQ := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg EisensteinQ := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub EisensteinQ := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul EisensteinQ :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re - z.im * w.im⟩⟩

/-- Rational coordinate of `0 : EisensteinQ`. -/
@[simp] theorem EisensteinQ.re_zero : (0 : EisensteinQ).re = 0 := rfl
/-- `ω`-coordinate of `0 : EisensteinQ`. -/
@[simp] theorem EisensteinQ.im_zero : (0 : EisensteinQ).im = 0 := rfl
/-- Rational coordinate of `1 : EisensteinQ`. -/
@[simp] theorem EisensteinQ.re_one : (1 : EisensteinQ).re = 1 := rfl
/-- `ω`-coordinate of `1 : EisensteinQ`. -/
@[simp] theorem EisensteinQ.im_one : (1 : EisensteinQ).im = 0 := rfl
/-- Rational coordinate of `z + w` in `EisensteinQ`. -/
@[simp] theorem EisensteinQ.re_add (z w : EisensteinQ) : (z + w).re = z.re + w.re := rfl
/-- `ω`-coordinate of `z + w` in `EisensteinQ`. -/
@[simp] theorem EisensteinQ.im_add (z w : EisensteinQ) : (z + w).im = z.im + w.im := rfl
/-- Rational coordinate of `-z` in `EisensteinQ`. -/
@[simp] theorem EisensteinQ.re_neg (z : EisensteinQ) : (-z).re = -z.re := rfl
/-- `ω`-coordinate of `-z` in `EisensteinQ`. -/
@[simp] theorem EisensteinQ.im_neg (z : EisensteinQ) : (-z).im = -z.im := rfl
/-- Rational coordinate of `z - w` in `EisensteinQ`. -/
@[simp] theorem EisensteinQ.re_sub (z w : EisensteinQ) : (z - w).re = z.re - w.re := rfl
/-- `ω`-coordinate of `z - w` in `EisensteinQ`. -/
@[simp] theorem EisensteinQ.im_sub (z w : EisensteinQ) : (z - w).im = z.im - w.im := rfl
/-- Rational coordinate of `z * w` in `EisensteinQ`. -/
@[simp] theorem EisensteinQ.re_mul (z w : EisensteinQ) :
    (z * w).re = z.re * w.re - z.im * w.im := rfl
/-- `ω`-coordinate of `z * w` in `EisensteinQ`. -/
@[simp] theorem EisensteinQ.im_mul (z w : EisensteinQ) :
    (z * w).im = z.re * w.im + z.im * w.re - z.im * w.im := rfl

instance instCommRingEisensteinQ : CommRing EisensteinQ where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Canonical embedding of a rational scalar `q : ℚ` into `EisensteinQ`. -/
def EisensteinQ.ofRat (q : ℚ) : EisensteinQ := ⟨q, 0⟩

/-- Rational coordinate of `EisensteinQ.ofRat q`. -/
@[simp] theorem EisensteinQ.re_ofRat (q : ℚ) : (EisensteinQ.ofRat q).re = q := rfl
/-- `ω`-coordinate of `EisensteinQ.ofRat q`. -/
@[simp] theorem EisensteinQ.im_ofRat (q : ℚ) : (EisensteinQ.ofRat q).im = 0 := rfl

/-- Rational ring homomorphism `EisensteinQ.ofRat` as a `RingHom`. -/
def EisensteinQ.ofRatHom : ℚ →+* EisensteinQ where
  toFun := EisensteinQ.ofRat
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

/-- `EisensteinQ.ofRat` maps `0` to `0`. -/
@[simp] theorem EisensteinQ.ofRat_zero : EisensteinQ.ofRat 0 = 0 := rfl
/-- `EisensteinQ.ofRat` maps `1` to `1`. -/
@[simp] theorem EisensteinQ.ofRat_one : EisensteinQ.ofRat 1 = 1 := rfl
/-- `EisensteinQ.ofRat` preserves rational addition. -/
@[simp] theorem EisensteinQ.ofRat_add (a b : ℚ) :
    EisensteinQ.ofRat (a + b) = EisensteinQ.ofRat a + EisensteinQ.ofRat b := by
  ext <;> simp [EisensteinQ.ofRat]
/-- `EisensteinQ.ofRat` preserves natural-number casts. -/
@[simp] theorem EisensteinQ.ofRat_natCast (n : Nat) :
    EisensteinQ.ofRat (n : ℚ) = (n : EisensteinQ) :=
  map_natCast EisensteinQ.ofRatHom n

/-- Eisenstein conjugation sending `ω ↦ ω^2 = -1 - ω`. -/
def EisensteinQ.conjHom : EisensteinQ →+* EisensteinQ where
  toFun z := ⟨z.re - z.im, -z.im⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp <;> ring

/-- Euclidean norm squared `|a + b ω|^2 = a^2 - a b + b^2 : ℚ` on `EisensteinQ`. -/
def EisensteinQ.normSq (z : EisensteinQ) : ℚ :=
  z.re ^ 2 - z.re * z.im + z.im ^ 2

/-- Rational real part `Re(a + b ω) = a - b / 2 : ℚ` on `EisensteinQ`. -/
def EisensteinQ.rePart (z : EisensteinQ) : ℚ :=
  z.re - z.im / 2

/-- Nonnegativity of the Euclidean norm squared on `EisensteinQ`. -/
theorem EisensteinQ.normSq_nonneg (z : EisensteinQ) : 0 ≤ z.normSq := by
  dsimp only [EisensteinQ.normSq]
  linarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

/-- Multiplicativity of `EisensteinQ.normSq`. -/
theorem EisensteinQ.normSq_mul (z w : EisensteinQ) :
    (z * w).normSq = z.normSq * w.normSq := by
  dsimp only [EisensteinQ.normSq]
  simp
  ring

/-- Invariance of `EisensteinQ.normSq` under Eisenstein conjugation. -/
theorem EisensteinQ.normSq_conj (z : EisensteinQ) :
    (EisensteinQ.conjHom z).normSq = z.normSq := by
  dsimp only [EisensteinQ.normSq, EisensteinQ.conjHom]
  dsimp
  ring

/-- Law of cosines for `EisensteinQ.normSq (z - w)`. -/
theorem EisensteinQ.normSq_sub (z w : EisensteinQ) :
    (z - w).normSq = z.normSq + w.normSq - 2 * (z * EisensteinQ.conjHom w).rePart := by
  dsimp only [EisensteinQ.normSq, EisensteinQ.rePart, EisensteinQ.conjHom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  simp
  ring

/-- Squared real part is bounded above by the Euclidean norm squared. -/
theorem EisensteinQ.rePart_sq_le_normSq (z : EisensteinQ) :
    z.rePart ^ 2 ≤ z.normSq := by
  dsimp only [EisensteinQ.rePart, EisensteinQ.normSq]
  linarith [sq_nonneg z.im]

/-- Real part of an embedded rational scalar equals the scalar itself. -/
theorem EisensteinQ.rePart_ofRat (q : ℚ) :
    (EisensteinQ.ofRat q).rePart = q := by
  simp [EisensteinQ.rePart]

/-- Real part of `z * conj z` equals `z.normSq`. -/
theorem EisensteinQ.rePart_mul_conj_self (z : EisensteinQ) :
    (z * EisensteinQ.conjHom z).rePart = z.normSq := by
  dsimp only [EisensteinQ.rePart, EisensteinQ.normSq, EisensteinQ.conjHom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  simp
  ring

/-- Additivity of `EisensteinQ.rePart`. -/
theorem EisensteinQ.rePart_add (z w : EisensteinQ) :
    (z + w).rePart = z.rePart + w.rePart := by
  dsimp only [EisensteinQ.rePart]
  simp
  ring

/-- Finite-sum linearity of `EisensteinQ.rePart`. -/
theorem EisensteinQ.rePart_sum {α : Type*} (s : Finset α) (v : α → EisensteinQ) :
    (s.sum v).rePart = s.sum (fun a => (v a).rePart) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EisensteinQ.rePart]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, EisensteinQ.rePart_add, ih]

/-- Primitive cube root of unity `ω = ⟨0, 1⟩ ∈ ℚ[ω]`. -/
def omega3 : EisensteinQ := ⟨0, 1⟩

/-- Rational coordinate of `omega3`. -/
@[simp] theorem omega3_re : omega3.re = 0 := rfl
/-- `ω`-coordinate of `omega3`. -/
@[simp] theorem omega3_im : omega3.im = 1 := rfl

/-- Cube identity `ω^3 = 1` in `EisensteinQ`. -/
theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [show (3 : Nat) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one]
  ext <;> simp

/-- Cyclotomic relation `1 + ω + ω^2 = 0` in `EisensteinQ`. -/
theorem one_add_omega3_add_sq : 1 + omega3 + omega3 ^ 2 = 0 := by
  rw [sq]
  ext <;> simp

private theorem sum_zmod3 {M : Type*} [AddCommMonoid M] (g : ZMod 3 → M) :
    (Finset.univ : Finset (ZMod 3)).sum g = g 0 + g 1 + g 2 := by
  have hU : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ← add_assoc]

/-- Additive `ZMod 3` Fourier character `chi3 z = ω^(z.val)`. -/
def chi3 (z : ZMod 3) : EisensteinQ := omega3 ^ z.val

/-- Zero evaluation `chi3 0 = 1`. -/
@[simp] theorem chi3_zero : chi3 0 = 1 := rfl

private theorem zmod3_cases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide

private theorem chi3_zero_val : chi3 0 = 1 := rfl
private theorem chi3_one_val : chi3 1 = omega3 := by
  dsimp [chi3]; rw [show (1 : ZMod 3).val = 1 by rfl, pow_one]
private theorem chi3_two_val : chi3 2 = ⟨-1, -1⟩ := by
  dsimp [chi3]; rw [show (2 : ZMod 3).val = 2 by rfl, sq]; ext <;> simp

/-- Additivity `chi3 (a + b) = chi3 a * chi3 b` over `ZMod 3`. -/
theorem chi3_add (a b : ZMod 3) : chi3 (a + b) = chi3 a * chi3 b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    simp only [show (0 + 0 : ZMod 3) = 0 by decide, show (0 + 1 : ZMod 3) = 1 by decide,
      show (0 + 2 : ZMod 3) = 2 by decide, show (1 + 0 : ZMod 3) = 1 by decide,
      show (1 + 1 : ZMod 3) = 2 by decide, show (1 + 2 : ZMod 3) = 0 by decide,
      show (2 + 0 : ZMod 3) = 2 by decide, show (2 + 1 : ZMod 3) = 0 by decide,
      show (2 + 2 : ZMod 3) = 1 by decide, chi3_zero_val, chi3_one_val, chi3_two_val] <;>
    (ext <;> simp)

/-- Conjugation flips character sign: `conjHom (chi3 a) = chi3 (-a)`. -/
theorem chi3_conj (a : ZMod 3) : EisensteinQ.conjHom (chi3 a) = chi3 (-a) := by
  rcases zmod3_cases a with rfl | rfl | rfl <;>
    simp only [show (-0 : ZMod 3) = 0 by decide, show (-1 : ZMod 3) = 2 by decide,
      show (-2 : ZMod 3) = 1 by decide, chi3_zero_val, chi3_one_val, chi3_two_val] <;>
    (ext <;> simp [EisensteinQ.conjHom])

/-- Unit norm squared `normSq (chi3 a) = 1` for every `a : ZMod 3`. -/
theorem normSq_chi3 (a : ZMod 3) : (chi3 a).normSq = 1 := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · simp [EisensteinQ.normSq]
  · simp [chi3_one_val, EisensteinQ.normSq]
  · simp [chi3_two_val, EisensteinQ.normSq]

/-- Crucial off-diagonal unit norm: `normSq (1 + chi3 d) = if d = 0 then 4 else 1`. -/
theorem normSq_one_add_chi3 (d : ZMod 3) :
    (1 + chi3 d).normSq = if d = 0 then 4 else 1 := by
  have hNe1 : (1 : ZMod 3) ≠ 0 := by decide
  have hNe2 : (2 : ZMod 3) ≠ 0 := by decide
  rcases zmod3_cases d with rfl | rfl | rfl
  · simp [EisensteinQ.normSq]; norm_num
  · simp [hNe1, chi3_one_val, EisensteinQ.normSq]
  · simp [hNe2, chi3_two_val, EisensteinQ.normSq]

/-- Exact character orthogonality over `ZMod 3`. -/
theorem chi3_ortho (c : ZMod 3) :
    (Finset.univ : Finset (ZMod 3)).sum (fun x => chi3 (c * x)) =
      if c = 0 then EisensteinQ.ofRat 3 else 0 := by
  rcases zmod3_cases c with rfl | rfl | rfl
  · rw [sum_zmod3]; simp; (ext <;> simp [EisensteinQ.ofRat]); norm_num
  · rw [sum_zmod3]; simp [chi3_one_val, chi3_two_val]; ext <;> simp
  · rw [sum_zmod3]
    simp only [mul_zero, mul_one, show (2 * 2 : ZMod 3) = 1 by decide,
      chi3_zero_val, chi3_one_val, chi3_two_val]
    have hNe : (2 : ZMod 3) ≠ 0 := by decide
    simp only [hNe, ↓reduceIte]
    ext <;> simp

/-- Exact zero indicator identity over `ZMod 3`: `∑_{c} chi3 (c * u) = if u = 0 then 3 else 0`. -/
theorem chi3_zero_indicator (u : ZMod 3) :
    (Finset.univ : Finset (ZMod 3)).sum (fun c => chi3 (c * u)) =
      if u = 0 then EisensteinQ.ofRat 3 else 0 := by
  have hComm : (Finset.univ : Finset (ZMod 3)).sum (fun c => chi3 (c * u)) =
      (Finset.univ : Finset (ZMod 3)).sum (fun c => chi3 (u * c)) := by
    refine Finset.sum_congr rfl fun c _ => by rw [mul_comm]
  rw [hComm, chi3_ortho u]

/-- Rational Cauchy-Schwarz on `EisensteinQ`: `normSq (∑ v) ≤ |s| * ∑ normSq v`. -/
theorem eisenstein_sq_normSq_sum_le {α : Type*} (s : Finset α) (v : α → EisensteinQ) :
    (s.sum v).normSq ≤ (s.card : ℚ) * s.sum (fun a => (v a).normSq) := by
  have hDiffNonneg : 0 ≤ s.sum (fun a => s.sum (fun b => (v a - v b).normSq)) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => (v a - v b).normSq_nonneg
  have hExpand : s.sum (fun a => s.sum (fun b => (v a - v b).normSq)) =
      2 * (s.card : ℚ) * s.sum (fun a => (v a).normSq) - 2 * (s.sum v).normSq := by
    have hTerm : ∀ a b, (v a - v b).normSq =
        (v a).normSq + (v b).normSq - 2 * (v a * EisensteinQ.conjHom (v b)).rePart :=
      fun a b => EisensteinQ.normSq_sub (v a) (v b)
    have hSumConj : s.sum (fun a => s.sum (fun b => 2 * (v a * EisensteinQ.conjHom (v b)).rePart)) =
        2 * (s.sum v).normSq := by
      have hFact : ∀ a, s.sum (fun b => 2 * (v a * EisensteinQ.conjHom (v b)).rePart) =
          2 * (v a * EisensteinQ.conjHom (s.sum v)).rePart := fun a => by
        rw [← Finset.mul_sum, ← EisensteinQ.rePart_sum, ← Finset.mul_sum, ← map_sum]
      simp_rw [hFact, ← Finset.mul_sum, ← EisensteinQ.rePart_sum, ← Finset.sum_mul,
        EisensteinQ.rePart_mul_conj_self]
    simp_rw [hTerm, Finset.sum_sub_distrib]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hSumConj, ← Finset.mul_sum]
    ring
  linarith

/-- Rational Cauchy-Schwarz inequality `(∑_{a ∈ s} v a) ^ 2 ≤ |s| * ∑_{a ∈ s} (v a) ^ 2`. -/
theorem rat_sum_sq_le {α : Type*} (s : Finset α) (v : α → ℚ) :
    (s.sum v) ^ 2 ≤ (s.card : ℚ) * s.sum (fun a => v a ^ 2) := by
  have hSum : (s.sum fun a => EisensteinQ.ofRat (v a)) = EisensteinQ.ofRat (s.sum v) := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EisensteinQ.ofRat_add]
  have hE := eisenstein_sq_normSq_sum_le s (fun a => EisensteinQ.ofRat (v a))
  have hNorm : ∀ q : ℚ, (EisensteinQ.ofRat q).normSq = q ^ 2 := fun q => by
    simp [EisensteinQ.normSq]
  rw [hSum, hNorm] at hE
  simpa [hNorm] using hE

private theorem prod_normSq {ι : Type*} (s : Finset ι) (v : ι → EisensteinQ) :
    (s.prod v).normSq = s.prod (fun i => (v i).normSq) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EisensteinQ.normSq]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, EisensteinQ.normSq_mul, ih]

private theorem prod_chi3 {ι : Type} (s : Finset ι) (g : ι → ZMod 3) :
    s.prod (fun t => chi3 (g t)) = chi3 (s.sum g) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert t s ht ih =>
      rw [Finset.prod_insert ht, Finset.sum_insert ht, chi3_add, ih]

/-- **Single-Block Exact `GF(3)` Fourier Lindsey Inequality**: for any diagonal nonzero weights
`w : Fin r → ZMod 3` (`w t ≠ 0`), any `c ≠ 0` in `ZMod 3`, and any subsets `A', B' ⊆ (Fin r → Bool)`,
`normSq (∑_{(α, β) ∈ A' × B'} chi3 (c * (f α + g β + ∑ t, w t * α_t * β_t))) ≤ |A'| * |B'| * 3^r`. -/
theorem lindsey_zmod3_single {r : Nat} (c : ZMod 3) (hc : c ≠ 0)
    (w : Fin r → ZMod 3) (hw : ∀ t, w t ≠ 0)
    (A' B' : Finset (Fin r → Bool)) (f g : (Fin r → Bool) → ZMod 3) :
    (A'.sum (fun α => B'.sum (fun β =>
      chi3 (c * (f α + g β + Finset.univ.sum (fun t =>
        w t * (if α t then 1 else 0) * (if β t then 1 else 0))))))).normSq ≤
      (A'.card : ℚ) * (B'.card : ℚ) * (3 : ℚ) ^ r := by
  classical
  have hCS := eisenstein_sq_normSq_sum_le A' (fun α => B'.sum (fun β =>
    chi3 (c * (f α + g β + Finset.univ.sum (fun t =>
      w t * (if α t then 1 else 0) * (if β t then 1 else 0))))))
  have hPullF : ∀ α : Fin r → Bool,
      (B'.sum (fun β => chi3 (c * (f α + g β + Finset.univ.sum (fun t =>
        w t * (if α t then 1 else 0) * (if β t then 1 else 0)))))).normSq =
      (B'.sum (fun β => chi3 (c * (g β + Finset.univ.sum (fun t =>
        w t * (if α t then 1 else 0) * (if β t then 1 else 0)))))).normSq := by
    intro α
    have hEq : B'.sum (fun β => chi3 (c * (f α + g β + Finset.univ.sum (fun t =>
        w t * (if α t then 1 else 0) * (if β t then 1 else 0))))) =
        chi3 (c * f α) * B'.sum (fun β => chi3 (c * (g β + Finset.univ.sum (fun t =>
          w t * (if α t then 1 else 0) * (if β t then 1 else 0))))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← chi3_add]
      congr 1; ring
    rw [hEq, EisensteinQ.normSq_mul, normSq_chi3, one_mul]
  let S_full : ℚ := (Finset.univ : Finset (Fin r → Bool)).sum (fun α =>
    (B'.sum (fun β => chi3 (c * (g β + Finset.univ.sum (fun t =>
      w t * (if α t then 1 else 0) * (if β t then 1 else 0)))))).normSq)
  have hExt : A'.sum (fun α => (B'.sum (fun β => chi3 (c * (f α + g β + Finset.univ.sum (fun t =>
      w t * (if α t then 1 else 0) * (if β t then 1 else 0)))))).normSq) ≤ S_full := by
    simp_rw [hPullF]
    exact Finset.sum_le_univ_sum_of_nonneg fun α => EisensteinQ.normSq_nonneg _
  have hSFullLe : S_full ≤ (B'.card : ℚ) * (3 : ℚ) ^ r := by
    have hExpandS : S_full = B'.sum (fun β₁ => B'.sum (fun β₂ =>
        (Finset.univ : Finset (Fin r → Bool)).sum (fun α =>
          (chi3 (c * (g β₁ - g β₂)) * Finset.univ.prod (fun t =>
            chi3 (c * w t * (if α t then 1 else 0) *
              ((if β₁ t then (1 : ZMod 3) else 0) - (if β₂ t then 1 else 0))))).rePart))) := by
      dsimp only [S_full]
      have hTerm : ∀ α : Fin r → Bool,
          (B'.sum (fun β => chi3 (c * (g β + Finset.univ.sum (fun t =>
            w t * (if α t then 1 else 0) * (if β t then 1 else 0)))))).normSq =
          B'.sum (fun β₁ => B'.sum (fun β₂ =>
            (chi3 (c * (g β₁ - g β₂)) * Finset.univ.prod (fun t =>
              chi3 (c * w t * (if α t then 1 else 0) *
                ((if β₁ t then (1 : ZMod 3) else 0) - (if β₂ t then 1 else 0))))).rePart)) := by
        intro α
        rw [← EisensteinQ.rePart_mul_conj_self, Finset.sum_mul, EisensteinQ.rePart_sum]
        refine Finset.sum_congr rfl fun β₁ _ => ?_
        rw [map_sum, Finset.mul_sum, EisensteinQ.rePart_sum]
        refine Finset.sum_congr rfl fun β₂ _ => ?_
        rw [chi3_conj]
        congr 1
        rw [← chi3_add]
        have hProdChi : Finset.univ.prod (fun t : Fin r =>
            chi3 (c * w t * (if α t then 1 else 0) *
              ((if β₁ t then (1 : ZMod 3) else 0) - (if β₂ t then 1 else 0)))) =
            chi3 (Finset.univ.sum fun t => c * w t * (if α t then 1 else 0) *
              ((if β₁ t then (1 : ZMod 3) else 0) - (if β₂ t then 1 else 0))) :=
          prod_chi3 Finset.univ _
        rw [hProdChi, ← chi3_add]
        congr 1
        have hSumDiff : Finset.univ.sum (fun t : Fin r =>
            c * (w t * (if α t then 1 else 0) * (if β₁ t then 1 else 0))) +
          -(Finset.univ.sum (fun t : Fin r =>
            c * (w t * (if α t then 1 else 0) * (if β₂ t then 1 else 0)))) =
          Finset.univ.sum (fun t : Fin r => c * w t * (if α t then 1 else 0) *
            ((if β₁ t then (1 : ZMod 3) else 0) - (if β₂ t then 1 else 0))) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        calc
          c * (g β₁ + ∑ t, w t * (if α t then 1 else 0) * (if β₁ t then 1 else 0)) +
              -(c * (g β₂ + ∑ t, w t * (if α t then 1 else 0) * (if β₂ t then 1 else 0)))
              = c * (g β₁ - g β₂) +
                  ((∑ t, c * (w t * (if α t then 1 else 0) * (if β₁ t then 1 else 0))) +
                   -(∑ t, c * (w t * (if α t then 1 else 0) * (if β₂ t then 1 else 0)))) := by
                simp only [mul_add, Finset.mul_sum]; ring
          _ = c * (g β₁ - g β₂) + ∑ t, c * w t * (if α t then 1 else 0) *
                ((if β₁ t then 1 else 0) - (if β₂ t then 1 else 0)) := by rw [hSumDiff]
      simp_rw [hTerm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β₁ _ => Finset.sum_comm
    rw [hExpandS]
    have hPairEst : ∀ β₁ β₂ : Fin r → Bool,
        ((Finset.univ : Finset (Fin r → Bool)).sum (fun α =>
          (chi3 (c * (g β₁ - g β₂)) * Finset.univ.prod (fun t =>
            chi3 (c * w t * (if α t then 1 else 0) *
              ((if β₁ t then (1 : ZMod 3) else 0) - (if β₂ t then 1 else 0))))).rePart)) ≤
        Finset.univ.prod (fun t : Fin r => if β₁ t = β₂ t then (2 : ℚ) else 1) := by
      intro β₁ β₂
      let P_prod := Finset.univ.prod (fun t : Fin r =>
        1 + chi3 (c * w t * ((if β₁ t then (1 : ZMod 3) else 0) - (if β₂ t then 1 else 0))))
      have hSumProd : (Finset.univ : Finset (Fin r → Bool)).sum (fun α =>
          Finset.univ.prod (fun t : Fin r =>
            chi3 (c * w t * (if α t then 1 else 0) *
              ((if β₁ t then (1 : ZMod 3) else 0) - (if β₂ t then 1 else 0))))) = P_prod := by
        dsimp only [P_prod]
        rw [← Fintype.prod_sum (fun (t : Fin r) (b : Bool) =>
          chi3 (c * w t * (if b then 1 else 0) *
            ((if β₁ t then (1 : ZMod 3) else 0) - (if β₂ t then 1 else 0))))]
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, mul_one, add_comm]
        rfl
      have hReEq : (Finset.univ : Finset (Fin r → Bool)).sum (fun α =>
          (chi3 (c * (g β₁ - g β₂)) * Finset.univ.prod (fun t =>
            chi3 (c * w t * (if α t then 1 else 0) *
              ((if β₁ t then (1 : ZMod 3) else 0) - (if β₂ t then 1 else 0))))).rePart) =
          (chi3 (c * (g β₁ - g β₂)) * P_prod).rePart := by
        rw [← EisensteinQ.rePart_sum, ← Finset.mul_sum, hSumProd]
      rw [hReEq]
      have hSqLe : (chi3 (c * (g β₁ - g β₂)) * P_prod).rePart ^ 2 ≤
          (Finset.univ.prod (fun t : Fin r => if β₁ t = β₂ t then (2 : ℚ) else 1)) ^ 2 := by
        calc
          (chi3 (c * (g β₁ - g β₂)) * P_prod).rePart ^ 2
              ≤ (chi3 (c * (g β₁ - g β₂)) * P_prod).normSq := EisensteinQ.rePart_sq_le_normSq _
          _ = P_prod.normSq := by rw [EisensteinQ.normSq_mul, normSq_chi3, one_mul]
          _ = Finset.univ.prod (fun t : Fin r =>
                (1 + chi3 (c * w t * ((if β₁ t then 1 else 0) - (if β₂ t then 1 else 0)))).normSq) :=
              prod_normSq _ _
          _ = Finset.univ.prod (fun t : Fin r => (if β₁ t = β₂ t then (2 : ℚ) else 1) ^ 2) := by
              refine Finset.prod_congr rfl fun t _ => ?_
              rw [normSq_one_add_chi3]
              by_cases hEqB : β₁ t = β₂ t
              · simp [hEqB]; norm_num
              · have hDNe : (if β₁ t then (1 : ZMod 3) else 0) - (if β₂ t then 1 else 0) ≠ 0 := by
                  cases h1 : β₁ t <;> cases h2 : β₂ t <;> simp_all
                have hNz : c * w t * ((if β₁ t then (1 : ZMod 3) else 0) -
                    (if β₂ t then 1 else 0)) ≠ 0 :=
                  mul_ne_zero (mul_ne_zero hc (hw t)) hDNe
                simp [hEqB, hNz]
          _ = (Finset.univ.prod (fun t : Fin r => if β₁ t = β₂ t then (2 : ℚ) else 1)) ^ 2 := by
              rw [Finset.prod_pow]
      have hKNonneg : 0 ≤ Finset.univ.prod (fun t : Fin r => if β₁ t = β₂ t then (2 : ℚ) else 1) :=
        Finset.prod_nonneg fun t _ => by split_ifs <;> norm_num
      exact le_of_sq_le_sq hSqLe hKNonneg
    have hBetaSum : ∀ β₁ : Fin r → Bool,
        B'.sum (fun β₂ => Finset.univ.prod (fun t : Fin r => if β₁ t = β₂ t then (2 : ℚ) else 1)) ≤
        (3 : ℚ) ^ r := by
      intro β₁
      calc
        B'.sum (fun β₂ => Finset.univ.prod (fun t : Fin r => if β₁ t = β₂ t then (2 : ℚ) else 1))
            ≤ (Finset.univ : Finset (Fin r → Bool)).sum (fun β₂ =>
                Finset.univ.prod (fun t : Fin r => if β₁ t = β₂ t then (2 : ℚ) else 1)) :=
              Finset.sum_le_univ_sum_of_nonneg fun β₂ =>
                Finset.prod_nonneg fun t _ => by split_ifs <;> norm_num
        _ = Finset.univ.prod (fun t : Fin r =>
              (Finset.univ : Finset Bool).sum (fun b => if β₁ t = b then (2 : ℚ) else 1)) :=
            (Fintype.prod_sum (fun t b => if β₁ t = b then (2 : ℚ) else 1)).symm
        _ = Finset.univ.prod (fun _ : Fin r => (3 : ℚ)) := by
            refine Finset.prod_congr rfl fun t _ => ?_
            rw [Fintype.sum_bool]
            cases β₁ t <;> norm_num
        _ = (3 : ℚ) ^ r := by rw [Finset.prod_const, Finset.card_fin]
    calc
      B'.sum (fun β₁ => B'.sum (fun β₂ => (Finset.univ : Finset (Fin r → Bool)).sum (fun α =>
          (chi3 (c * (g β₁ - g β₂)) * Finset.univ.prod (fun t =>
            chi3 (c * w t * (if α t then 1 else 0) *
              ((if β₁ t then (1 : ZMod 3) else 0) - (if β₂ t then 1 else 0))))).rePart)))
          ≤ B'.sum (fun β₁ => B'.sum (fun β₂ =>
              Finset.univ.prod (fun t : Fin r => if β₁ t = β₂ t then (2 : ℚ) else 1))) :=
            Finset.sum_le_sum fun β₁ _ => Finset.sum_le_sum fun β₂ _ => hPairEst β₁ β₂
      _ ≤ B'.sum (fun _ => (3 : ℚ) ^ r) := Finset.sum_le_sum fun β₁ _ => hBetaSum β₁
      _ = (B'.card : ℚ) * (3 : ℚ) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    EisensteinQ.normSq (A'.sum fun α => B'.sum fun β =>
        chi3 (c * (f α + g β + Finset.univ.sum fun t =>
          w t * (if α t then 1 else 0) * (if β t then 1 else 0))))
        ≤ (A'.card : ℚ) * S_full := le_trans hCS (mul_le_mul_of_nonneg_left hExt
        (Nat.cast_nonneg _))
    _ ≤ (A'.card : ℚ) * ((B'.card : ℚ) * (3 : ℚ) ^ r) :=
        mul_le_mul_of_nonneg_left hSFullLe (Nat.cast_nonneg _)
    _ = (A'.card : ℚ) * (B'.card : ℚ) * (3 : ℚ) ^ r := by ring

/-- **`GF(3)^r` Orthogonal Subspace Cap Bound**: any combinatorial rectangle `A' × B'` in
`{0, 1}^r × {0, 1}^r` where `f α + g β + ∑ t, w t * α_t * β_t = 0 (mod 3)` vanishes identically
(with nonzero diagonal weights `w t ≠ 0`) has cardinality `|A'| * |B'| ≤ 3^r`. -/
theorem zmod3_orthogonal_cap_bound {r : Nat} (w : Fin r → ZMod 3) (hw : ∀ t, w t ≠ 0)
    (A' B' : Finset (Fin r → Bool)) (f g : (Fin r → Bool) → ZMod 3)
    (hZero : ∀ α ∈ A', ∀ β ∈ B',
      f α + g β + Finset.univ.sum (fun t => w t * (if α t then 1 else 0) * (if β t then 1 else 0)) = 0) :
    A'.card * B'.card ≤ 3 ^ r := by
  by_cases hEmpty : A'.card * B'.card = 0
  · rw [hEmpty]; exact Nat.zero_le _
  · have hPos : (0 : ℚ) < (A'.card : ℚ) * (B'.card : ℚ) := by
      have : 0 < A'.card * B'.card := Nat.pos_of_ne_zero hEmpty
      exact_mod_cast this
    have hL := lindsey_zmod3_single 1 (by decide) w hw A' B' f g
    have hEqSum : A'.sum (fun α => B'.sum (fun β =>
        chi3 (1 * (f α + g β + Finset.univ.sum (fun t =>
          w t * (if α t then 1 else 0) * (if β t then 1 else 0)))))) =
        EisensteinQ.ofRat ((A'.card : ℚ) * (B'.card : ℚ)) := by
      have hConst : ∀ α ∈ A', B'.sum (fun β => chi3 (1 * (f α + g β + Finset.univ.sum (fun t =>
          w t * (if α t then 1 else 0) * (if β t then 1 else 0))))) =
          B'.sum (fun _ => (1 : EisensteinQ)) := fun α hα =>
        Finset.sum_congr rfl fun β hβ => by rw [one_mul, hZero α hα β hβ]; rfl
      rw [Finset.sum_congr rfl hConst, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
        nsmul_eq_mul, mul_one, ← Nat.cast_mul, ← EisensteinQ.ofRat_natCast, Nat.cast_mul]
    have hNorm : (EisensteinQ.ofRat ((A'.card : ℚ) * (B'.card : ℚ))).normSq =
        ((A'.card : ℚ) * (B'.card : ℚ)) ^ 2 := by
      simp [EisensteinQ.normSq]
    rw [hEqSum, hNorm] at hL
    have hQ : (A'.card : ℚ) * (B'.card : ℚ) ≤ (3 : ℚ) ^ r := by nlinarith
    exact_mod_cast hQ

private theorem two_block_single_axis {r : Nat} (c : ZMod 3) (hc : c ≠ 0)
    (w : Fin r → ZMod 3) (hw : ∀ t, w t ≠ 0)
    (Asub Bsub : Finset ((Fin r → Bool) × (Fin r → Bool)))
    (f g : (Fin r → Bool) → ZMod 3) :
    let form := fun αL βL =>
      f αL + g βL + Finset.univ.sum (fun t => w t * (if αL t then 1 else 0) * (if βL t then 1 else 0))
    (Asub.sum (fun α => Bsub.sum (fun β => chi3 (c * form α.1 β.1)))).normSq ≤
      (12 : ℚ) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ) := by
  classical
  intro form
  have hSlice : ∀ (S : Finset ((Fin r → Bool) × (Fin r → Bool))) (v : (Fin r → Bool) → EisensteinQ),
      S.sum (fun α => v α.1) = (Finset.univ : Finset (Fin r → Bool)).sum (fun αR =>
        ((S.filter fun α => α.2 = αR).image Prod.fst).sum v) := by
    intro S v
    have hFib : S.sum (fun α => v α.1) = (Finset.univ : Finset (Fin r → Bool)).sum (fun αR =>
        (S.filter fun α => α.2 = αR).sum (fun α => v α.1)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp [Finset.sum_ite_eq]
    rw [hFib]
    refine Finset.sum_congr rfl fun αR _ => ?_
    rw [Finset.sum_image]
    intro a ha b hb hEq
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact Prod.ext hEq (ha.2.trans hb.2.symm)
  let AL : (Fin r → Bool) → Finset (Fin r → Bool) := fun αR =>
    (Asub.filter fun α => α.2 = αR).image Prod.fst
  let BL : (Fin r → Bool) → Finset (Fin r → Bool) := fun βR =>
    (Bsub.filter fun β => β.2 = βR).image Prod.fst
  have hSumEq : Asub.sum (fun α => Bsub.sum (fun β => chi3 (c * form α.1 β.1))) =
      (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).sum (fun p =>
        (AL p.1).sum (fun αL => (BL p.2).sum (fun βL => chi3 (c * form αL βL)))) := by
    rw [hSlice Asub (fun αL => Bsub.sum (fun β => chi3 (c * form αL β.1)))]
    have hSub : ∀ αR : Fin r → Bool,
        (AL αR).sum (fun αL => Bsub.sum (fun β => chi3 (c * form αL β.1))) =
        (Finset.univ : Finset (Fin r → Bool)).sum (fun βR =>
          (AL αR).sum (fun αL => (BL βR).sum (fun βL => chi3 (c * form αL βL)))) := by
      intro αR
      have h1 : ∀ αL ∈ AL αR, Bsub.sum (fun β => chi3 (c * form αL β.1)) =
          (Finset.univ : Finset (Fin r → Bool)).sum (fun βR =>
            (BL βR).sum (fun βL => chi3 (c * form αL βL))) := fun αL _ =>
        hSlice Bsub (fun βL => chi3 (c * form αL βL))
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun αR _ => hSub αR]
    exact (Fintype.sum_prod_type (fun p : (Fin r → Bool) × (Fin r → Bool) =>
      (AL p.1).sum (fun αL => (BL p.2).sum (fun βL => chi3 (c * form αL βL))))).symm
  rw [hSumEq]
  have hCS := eisenstein_sq_normSq_sum_le
    (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool)))
    (fun p => (AL p.1).sum (fun αL => (BL p.2).sum (fun βL => chi3 (c * form αL βL))))
  have hUnivCard : ((Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).card : ℚ) =
      (4 : ℚ) ^ r := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rw [← mul_pow]; norm_num
  have hCardFib : ∀ S : Finset ((Fin r → Bool) × (Fin r → Bool)),
      (Finset.univ : Finset (Fin r → Bool)).sum
        (fun xR => (((S.filter fun x => x.2 = xR).image Prod.fst).card : ℚ)) = (S.card : ℚ) := by
    intro S
    have hF : ∀ xR, ((S.filter fun x => x.2 = xR).image Prod.fst).card =
        (S.filter fun x => x.2 = xR).card := fun xR => by
      rw [Finset.card_image_of_injOn]
      intro a ha b hb hEq
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact Prod.ext hEq (ha.2.trans hb.2.symm)
    simp_rw [hF, ← Nat.cast_sum]
    congr 1
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one]
  have hSumTerms : (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).sum (fun p =>
      ((AL p.1).sum (fun αL => (BL p.2).sum (fun βL => chi3 (c * form αL βL)))).normSq) ≤
      (Asub.card : ℚ) * (Bsub.card : ℚ) * (3 : ℚ) ^ r := by
    calc
      (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).sum _
          ≤ (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).sum (fun p =>
              ((AL p.1).card : ℚ) * ((BL p.2).card : ℚ) * (3 : ℚ) ^ r) :=
            Finset.sum_le_sum fun p _ => lindsey_zmod3_single c hc w hw (AL p.1) (BL p.2) f g
      _ = (Finset.univ : Finset (Fin r → Bool)).sum (fun αR =>
            (Finset.univ : Finset (Fin r → Bool)).sum (fun βR =>
              ((AL αR).card : ℚ) * ((BL βR).card : ℚ) * (3 : ℚ) ^ r)) := Fintype.sum_prod_type _
      _ = ((Finset.univ : Finset (Fin r → Bool)).sum (fun αR => ((AL αR).card : ℚ))) *
            ((Finset.univ : Finset (Fin r → Bool)).sum (fun βR => ((BL βR).card : ℚ))) *
            (3 : ℚ) ^ r := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun αR _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = (Asub.card : ℚ) * (Bsub.card : ℚ) * (3 : ℚ) ^ r := by
            rw [hCardFib Asub, hCardFib Bsub]
  rw [hUnivCard] at hCS
  calc
    EisensteinQ.normSq ((Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).sum fun p =>
        (AL p.1).sum (fun αL => (BL p.2).sum (fun βL => chi3 (c * form αL βL))))
        ≤ (4 : ℚ) ^ r * ((Asub.card : ℚ) * (Bsub.card : ℚ) * (3 : ℚ) ^ r) :=
          le_trans hCS (mul_le_mul_of_nonneg_left hSumTerms (by positivity))
    _ = ((4 : ℚ) * 3) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ) := by
        rw [mul_pow]; ring
    _ = (12 : ℚ) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ) := by norm_num

/-- **Two-Block `CHSP` Lindsey Discrepancy Bound**: for any `c₁, c₂ : ZMod 3` not both zero
and any rectangle `A_sub × B_sub ⊆ ({0,1}^r × {0,1}^r) × ({0,1}^r × {0,1}^r)` where left/right
hyperplanar forms decompose diagonally (`f_L + g_L + w_L·`, `f_R + g_R + w_R·`), the character
sum norm squared is at most `12^r * |A_sub| * |B_sub|`. -/
theorem lindsey_zmod3_two_block {r : Nat} (c₁ c₂ : ZMod 3) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    (wL wR : Fin r → ZMod 3) (hwL : ∀ t, wL t ≠ 0) (hwR : ∀ t, wR t ≠ 0)
    (Asub Bsub : Finset ((Fin r → Bool) × (Fin r → Bool)))
    (fL gL fR gR : (Fin r → Bool) → ZMod 3) :
    (Asub.sum (fun α => Bsub.sum (fun β =>
      chi3 (c₁ * (fL α.1 + gL β.1 + Finset.univ.sum (fun t =>
          wL t * (if α.1 t then 1 else 0) * (if β.1 t then 1 else 0))) +
        c₂ * (fR α.2 + gR β.2 + Finset.univ.sum (fun t =>
          wR t * (if α.2 t then 1 else 0) * (if β.2 t then 1 else 0))))))).normSq ≤
      (12 : ℚ) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ) := by
  classical
  let formL : (Fin r → Bool) → (Fin r → Bool) → ZMod 3 := fun αL βL =>
    fL αL + gL βL + Finset.univ.sum (fun t => wL t * (if αL t then 1 else 0) * (if βL t then 1 else 0))
  let formR : (Fin r → Bool) → (Fin r → Bool) → ZMod 3 := fun αR βR =>
    fR αR + gR βR + Finset.univ.sum (fun t => wR t * (if αR t then 1 else 0) * (if βR t then 1 else 0))
  by_cases hc1 : c₁ ≠ 0
  · by_cases hc2 : c₂ ≠ 0
    · let enc : (Fin r → Bool) × (Fin r → Bool) → (Fin (r + r) → Bool) := fun p i =>
        if h : i.val < r then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - r, by omega⟩
      let dec : (Fin (r + r) → Bool) → (Fin r → Bool) × (Fin r → Bool) := fun q =>
        (fun i => q ⟨i.val, by omega⟩, fun i => q ⟨r + i.val, by omega⟩)
      have hInjEnc : Function.Injective enc := by
        intro p1 p2 hEq
        ext t
        · have hL := congrFun hEq ⟨t.val, by omega⟩
          simpa [enc, t.isLt] using hL
        · have hR := congrFun hEq ⟨r + t.val, by omega⟩
          simpa [enc] using hR
      let A2 := Asub.image enc
      let B2 := Bsub.image enc
      let w2 : Fin (r + r) → ZMod 3 := fun t =>
        if h : t.val < r then c₁ * wL ⟨t.val, h⟩ else c₂ * wR ⟨t.val - r, by omega⟩
      have hw2 : ∀ t, w2 t ≠ 0 := fun t => by
        dsimp only [w2]
        split_ifs with h
        · exact mul_ne_zero hc1 (hwL _)
        · exact mul_ne_zero hc2 (hwR _)
      let f2 : (Fin (r + r) → Bool) → ZMod 3 := fun α => c₁ * fL (dec α).1 + c₂ * fR (dec α).2
      let g2 : (Fin (r + r) → Bool) → ZMod 3 := fun β => c₁ * gL (dec β).1 + c₂ * gR (dec β).2
      have hEqSum : Asub.sum (fun α => Bsub.sum (fun β =>
          chi3 (c₁ * formL α.1 β.1 + c₂ * formR α.2 β.2))) =
          A2.sum (fun α2 => B2.sum (fun β2 => chi3 (1 * (f2 α2 + g2 β2 + Finset.univ.sum (fun t =>
            w2 t * (if α2 t then 1 else 0) * (if β2 t then 1 else 0)))))) := by
        rw [Finset.sum_image (fun x _ y _ h => hInjEnc h)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_image (fun x _ y _ h => hInjEnc h)]
        refine Finset.sum_congr rfl fun β _ => ?_
        congr 1
        have hDecA : dec (enc α) = α := by ext t <;> simp [dec, enc, t.isLt]
        have hDecB : dec (enc β) = β := by ext t <;> simp [dec, enc, t.isLt]
        have hSumSplit : Finset.univ.sum (fun t : Fin (r + r) =>
            w2 t * (if enc α t then 1 else 0) * (if enc β t then 1 else 0)) =
            Finset.univ.sum (fun t : Fin r =>
              c₁ * wL t * (if α.1 t then 1 else 0) * (if β.1 t then 1 else 0)) +
            Finset.univ.sum (fun t : Fin r =>
              c₂ * wR t * (if α.2 t then 1 else 0) * (if β.2 t then 1 else 0)) := by
          rw [Fin.sum_univ_add]
          congr 1
          · refine Finset.sum_congr rfl fun t _ => ?_
            simp [w2, enc, Fin.castAdd, t.isLt]
          · refine Finset.sum_congr rfl fun t _ => ?_
            simp [w2, enc, Fin.natAdd]
        rw [one_mul]
        dsimp only [f2, g2]
        rw [hDecA, hDecB, hSumSplit]
        dsimp only [formL, formR]
        simp only [mul_add, Finset.mul_sum]
        simp_rw [mul_assoc]
        ring
      have hL := lindsey_zmod3_single 1 (by decide) w2 hw2 A2 B2 f2 g2
      rw [← hEqSum] at hL
      have hCA : A2.card = Asub.card := Finset.card_image_of_injective _ hInjEnc
      have hCB : B2.card = Bsub.card := Finset.card_image_of_injective _ hInjEnc
      have h9Le12 : (3 : ℚ) ^ (r + r) ≤ (12 : ℚ) ^ r := by
        have hEq : (3 : ℚ) ^ (r + r) = (9 : ℚ) ^ r := by
          rw [← two_mul, pow_mul]; norm_num
        rw [hEq]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) r
      rw [hCA, hCB] at hL
      calc
        EisensteinQ.normSq (Asub.sum fun α => Bsub.sum fun β =>
            chi3 (c₁ * formL α.1 β.1 + c₂ * formR α.2 β.2))
            ≤ (Asub.card : ℚ) * (Bsub.card : ℚ) * (3 : ℚ) ^ (r + r) := hL
        _ ≤ (Asub.card : ℚ) * (Bsub.card : ℚ) * (12 : ℚ) ^ r :=
            mul_le_mul_of_nonneg_left h9Le12 (by positivity)
        _ = (12 : ℚ) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ) := by ring
    · have hc2Zero : c₂ = 0 := not_ne_iff.mp hc2
      subst hc2Zero
      have hClean : Asub.sum (fun α => Bsub.sum (fun β =>
          chi3 (c₁ * formL α.1 β.1 + 0 * formR α.2 β.2))) =
          Asub.sum (fun α => Bsub.sum (fun β => chi3 (c₁ * formL α.1 β.1))) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by simp
      rw [hClean]
      exact two_block_single_axis c₁ hc1 wL hwL Asub Bsub fL gL
  · have hc1Zero : c₁ = 0 := not_ne_iff.mp hc1
    have hc2 : c₂ ≠ 0 := by rcases hc with h | h; exact absurd h hc1; exact h
    subst hc1Zero
    have hSwap : Asub.sum (fun α => Bsub.sum (fun β =>
        chi3 (0 * formL α.1 β.1 + c₂ * formR α.2 β.2))) =
        (Asub.image Prod.swap).sum (fun α => (Bsub.image Prod.swap).sum (fun β =>
          chi3 (c₂ * formR α.1 β.1))) := by
      rw [Finset.sum_image (fun x _ y _ h => Prod.swap_injective h)]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_image (fun x _ y _ h => Prod.swap_injective h)]
      refine Finset.sum_congr rfl fun β _ => by simp
    rw [hSwap]
    have hBound := two_block_single_axis c₂ hc2 wR hwR (Asub.image Prod.swap)
      (Bsub.image Prod.swap) fR gR
    rwa [Finset.card_image_of_injective _ Prod.swap_injective,
      Finset.card_image_of_injective _ Prod.swap_injective] at hBound

private def chspTerms : Fin 8 → ZMod 3 × ZMod 3 × ℚ
  | 0 => (1, 0, -2)
  | 1 => (2, 0, -2)
  | 2 => (0, 1, -2)
  | 3 => (0, 2, -2)
  | 4 => (1, 1, 1)
  | 5 => (1, 2, 1)
  | 6 => (2, 1, 1)
  | 7 => (2, 2, 1)

/-- **Two-Block `CHSP` Rectangle Fourier Bound**: for any combinatorial rectangle `Asub × Bsub`
on `({0,1}^r × {0,1}^r)` where the two `HSP` predicates split diagonally (`formL`, `formR`), the
number `N₁` of `CHSP = true` pairs (`formL ≠ 0 ∧ formR ≠ 0`) satisfies
`(N₁ - (4/9) * |Asub| * |Bsub|) ^ 2 ≤ 2 * 12^r * |Asub| * |Bsub|`. -/
theorem chsp_box_fourier_bound {r : Nat} (wL wR : Fin r → ZMod 3)
    (hwL : ∀ t, wL t ≠ 0) (hwR : ∀ t, wR t ≠ 0)
    (Asub Bsub : Finset ((Fin r → Bool) × (Fin r → Bool)))
    (fL gL fR gR : (Fin r → Bool) → ZMod 3) :
    let formL := fun αL βL =>
      fL αL + gL βL + Finset.univ.sum (fun t => wL t * (if αL t then 1 else 0) * (if βL t then 1 else 0))
    let formR := fun αR βR =>
      fR αR + gR βR + Finset.univ.sum (fun t => wR t * (if αR t then 1 else 0) * (if βR t then 1 else 0))
    let N₁ : ℚ := Asub.sum fun α => Bsub.sum fun β =>
      if formL α.1 β.1 ≠ 0 ∧ formR α.2 β.2 ≠ 0 then (1 : ℚ) else 0
    (N₁ - (4 / 9 : ℚ) * (Asub.card : ℚ) * (Bsub.card : ℚ)) ^ 2 ≤
      2 * (12 : ℚ) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ) := by
  classical
  intro formL formR N₁
  have hPoint : ∀ (u v : ZMod 3),
      (EisensteinQ.ofRat (if u ≠ 0 ∧ v ≠ 0 then (9 : ℚ) else 0) - EisensteinQ.ofRat 4) =
      (Finset.univ : Finset (Fin 8)).sum (fun i =>
        EisensteinQ.ofRat (chspTerms i).2.2 * chi3 ((chspTerms i).1 * u + (chspTerms i).2.1 * v)) := by
    intro u v
    have hu : EisensteinQ.ofRat 3 - (Finset.univ : Finset (ZMod 3)).sum (fun c => chi3 (c * u)) =
        if u = 0 then 0 else EisensteinQ.ofRat 3 := by
      rw [chi3_zero_indicator]
      split_ifs <;> simp [EisensteinQ.ofRat]
    have hv : EisensteinQ.ofRat 3 - (Finset.univ : Finset (ZMod 3)).sum (fun c => chi3 (c * v)) =
        if v = 0 then 0 else EisensteinQ.ofRat 3 := by
      rw [chi3_zero_indicator]
      split_ifs <;> simp [EisensteinQ.ofRat]
    have hProd : (if u = 0 then (0 : EisensteinQ) else EisensteinQ.ofRat 3) *
        (if v = 0 then 0 else EisensteinQ.ofRat 3) =
        EisensteinQ.ofRat (if u ≠ 0 ∧ v ≠ 0 then (9 : ℚ) else 0) := by
      by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0
      · simp [hu0, hv0, EisensteinQ.ofRat_zero]
      · simp [hu0, hv0, EisensteinQ.ofRat_zero]
      · simp [hu0, hv0, EisensteinQ.ofRat_zero]
      · simp only [hu0, hv0, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
        (ext <;> simp [EisensteinQ.ofRat]); norm_num
    have hExpandU : EisensteinQ.ofRat 3 - (Finset.univ : Finset (ZMod 3)).sum (fun c => chi3 (c * u)) =
        EisensteinQ.ofRat 2 - chi3 (1 * u) - chi3 (2 * u) := by
      have hSum3 : (Finset.univ : Finset (ZMod 3)).sum (fun c => chi3 (c * u)) =
          1 + chi3 (1 * u) + chi3 (2 * u) := by
        rw [sum_zmod3]; simp [chi3]
      have hR3 : EisensteinQ.ofRat 3 = 3 := by simpa using EisensteinQ.ofRat_natCast 3
      have hR2 : EisensteinQ.ofRat 2 = 2 := by simpa using EisensteinQ.ofRat_natCast 2
      rw [hSum3, hR3, hR2]
      ring
    have hExpandV : EisensteinQ.ofRat 3 - (Finset.univ : Finset (ZMod 3)).sum (fun c => chi3 (c * v)) =
        EisensteinQ.ofRat 2 - chi3 (1 * v) - chi3 (2 * v) := by
      have hSum3 : (Finset.univ : Finset (ZMod 3)).sum (fun c => chi3 (c * v)) =
          1 + chi3 (1 * v) + chi3 (2 * v) := by
        rw [sum_zmod3]; simp [chi3]
      have hR3 : EisensteinQ.ofRat 3 = 3 := by simpa using EisensteinQ.ofRat_natCast 3
      have hR2 : EisensteinQ.ofRat 2 = 2 := by simpa using EisensteinQ.ofRat_natCast 2
      rw [hSum3, hR3, hR2]
      ring
    have hLHS : (EisensteinQ.ofRat 2 - chi3 (1 * u) - chi3 (2 * u)) *
        (EisensteinQ.ofRat 2 - chi3 (1 * v) - chi3 (2 * v)) =
        EisensteinQ.ofRat (if u ≠ 0 ∧ v ≠ 0 then (9 : ℚ) else 0) := by
      rw [← hExpandU, ← hExpandV, hu, hv, hProd]
    rw [← hLHS, Fin.sum_univ_eight]
    simp only [chspTerms, zero_mul, add_zero, zero_add, chi3_add]
    have hRat2 : EisensteinQ.ofRat 2 = 2 := by simpa using EisensteinQ.ofRat_natCast 2
    have hRat4 : EisensteinQ.ofRat 4 = 4 := by simpa using EisensteinQ.ofRat_natCast 4
    have hRatM2 : EisensteinQ.ofRat (-2) = -2 := by
      change EisensteinQ.ofRatHom (-2) = -2
      rw [map_neg]
      simpa using congrArg Neg.neg (map_natCast EisensteinQ.ofRatHom 2)
    have hRat1 : EisensteinQ.ofRat 1 = 1 := rfl
    rw [hRat2, hRat4, hRatM2, hRat1]
    ring
  let S_char : Fin 8 → EisensteinQ := fun i =>
    Asub.sum fun α => Bsub.sum fun β =>
      chi3 ((chspTerms i).1 * formL α.1 β.1 + (chspTerms i).2.1 * formR α.2 β.2)
  have hDiffRe : 9 * N₁ - 4 * (Asub.card : ℚ) * (Bsub.card : ℚ) =
      ((Finset.univ : Finset (Fin 8)).sum (fun i =>
        EisensteinQ.ofRat (chspTerms i).2.2 * S_char i)).rePart := by
    have hLHS_re : (Asub.sum fun α => Bsub.sum fun β =>
        (EisensteinQ.ofRat (if formL α.1 β.1 ≠ 0 ∧ formR α.2 β.2 ≠ 0 then (9 : ℚ) else 0) -
          EisensteinQ.ofRat 4)).rePart =
        9 * N₁ - 4 * (Asub.card : ℚ) * (Bsub.card : ℚ) := by
      rw [EisensteinQ.rePart_sum]
      simp_rw [EisensteinQ.rePart_sum]
      dsimp only [N₁]
      have hConst4 : Asub.sum (fun _ => Bsub.sum (fun _ => (4 : ℚ))) =
          4 * (Asub.card : ℚ) * (Bsub.card : ℚ) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
      have h9N₁ : 9 * (Asub.sum fun α => Bsub.sum fun β =>
          if formL α.1 β.1 ≠ 0 ∧ formR α.2 β.2 ≠ 0 then (1 : ℚ) else 0) =
          Asub.sum fun α => Bsub.sum fun β =>
            if formL α.1 β.1 ≠ 0 ∧ formR α.2 β.2 ≠ 0 then (9 : ℚ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by split_ifs <;> ring
      rw [h9N₁, ← hConst4]
      have hSubAB : (Asub.sum fun α => Bsub.sum fun β =>
          (if formL α.1 β.1 ≠ 0 ∧ formR α.2 β.2 ≠ 0 then (9 : ℚ) else 0)) -
          Asub.sum (fun _ => Bsub.sum (fun _ => (4 : ℚ))) =
          Asub.sum fun α => Bsub.sum fun β =>
            ((EisensteinQ.ofRat (if formL α.1 β.1 ≠ 0 ∧ formR α.2 β.2 ≠ 0 then (9 : ℚ) else 0) -
              EisensteinQ.ofRat 4)).rePart := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [EisensteinQ.rePart]
      exact hSubAB.symm
    have hRHS_eq : (Asub.sum fun α => Bsub.sum fun β =>
        (EisensteinQ.ofRat (if formL α.1 β.1 ≠ 0 ∧ formR α.2 β.2 ≠ 0 then (9 : ℚ) else 0) -
          EisensteinQ.ofRat 4)) =
        (Finset.univ : Finset (Fin 8)).sum (fun i => EisensteinQ.ofRat (chspTerms i).2.2 * S_char i) := by
      have hSubst : ∀ (α β : (Fin r → Bool) × (Fin r → Bool)),
          (EisensteinQ.ofRat (if formL α.1 β.1 ≠ 0 ∧ formR α.2 β.2 ≠ 0 then (9 : ℚ) else 0) -
            EisensteinQ.ofRat 4) =
          (Finset.univ : Finset (Fin 8)).sum (fun i =>
            EisensteinQ.ofRat (chspTerms i).2.2 *
              chi3 ((chspTerms i).1 * formL α.1 β.1 + (chspTerms i).2.1 * formR α.2 β.2)) :=
        fun α β => hPoint (formL α.1 β.1) (formR α.2 β.2)
      calc
        Asub.sum (fun α => Bsub.sum (fun β => _))
            = Asub.sum (fun α => Bsub.sum (fun β => (Finset.univ : Finset (Fin 8)).sum (fun i =>
                EisensteinQ.ofRat (chspTerms i).2.2 *
                  chi3 ((chspTerms i).1 * formL α.1 β.1 + (chspTerms i).2.1 * formR α.2 β.2)))) := by
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => hSubst α β
        _ = Asub.sum (fun α => (Finset.univ : Finset (Fin 8)).sum (fun i =>
              Bsub.sum (fun β => EisensteinQ.ofRat (chspTerms i).2.2 *
                chi3 ((chspTerms i).1 * formL α.1 β.1 + (chspTerms i).2.1 * formR α.2 β.2)))) := by
              refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = (Finset.univ : Finset (Fin 8)).sum (fun i =>
              Asub.sum (fun α => Bsub.sum (fun β => EisensteinQ.ofRat (chspTerms i).2.2 *
                chi3 ((chspTerms i).1 * formL α.1 β.1 + (chspTerms i).2.1 * formR α.2 β.2)))) := Finset.sum_comm
        _ = (Finset.univ : Finset (Fin 8)).sum (fun i => EisensteinQ.ofRat (chspTerms i).2.2 * S_char i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [S_char]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum Bsub]
    rw [← hLHS_re, hRHS_eq]
  have hCharNz : ∀ i : Fin 8, (chspTerms i).1 ≠ 0 ∨ (chspTerms i).2.1 ≠ 0 := fun i => by
    fin_cases i <;> first | (left; decide) | (right; decide)
  have hCS8 := eisenstein_sq_normSq_sum_le (Finset.univ : Finset (Fin 8))
    (fun i => EisensteinQ.ofRat (chspTerms i).2.2 * S_char i)
  have hSBound : (Finset.univ : Finset (Fin 8)).sum
      (fun i => (EisensteinQ.ofRat (chspTerms i).2.2 * S_char i).normSq) ≤
      20 * ((12 : ℚ) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ)) := by
    have hPer : ∀ i : Fin 8, (EisensteinQ.ofRat (chspTerms i).2.2 * S_char i).normSq ≤
        (chspTerms i).2.2 ^ 2 * ((12 : ℚ) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ)) := by
      intro i
      rw [EisensteinQ.normSq_mul]
      have hRatSq : (EisensteinQ.ofRat (chspTerms i).2.2).normSq = (chspTerms i).2.2 ^ 2 := by
        simp [EisensteinQ.normSq, EisensteinQ.ofRat]
      rw [hRatSq]
      exact mul_le_mul_of_nonneg_left
        (lindsey_zmod3_two_block (chspTerms i).1 (chspTerms i).2.1 (hCharNz i) wL wR hwL hwR
          Asub Bsub fL gL fR gR)
        (sq_nonneg _)
    have hSumW : (Finset.univ : Finset (Fin 8)).sum (fun i => (chspTerms i).2.2 ^ 2) = 20 := by
      rw [Fin.sum_univ_eight]
      simp only [chspTerms]
      norm_num
    calc
      (Finset.univ : Finset (Fin 8)).sum _
          ≤ (Finset.univ : Finset (Fin 8)).sum
              (fun i => (chspTerms i).2.2 ^ 2 * ((12 : ℚ) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ))) :=
            Finset.sum_le_sum fun i _ => hPer i
      _ = ((Finset.univ : Finset (Fin 8)).sum (fun i => (chspTerms i).2.2 ^ 2)) *
            ((12 : ℚ) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ)) := (Finset.sum_mul _ _ _).symm
      _ = 20 * ((12 : ℚ) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ)) := by rw [hSumW]
  have hReSq := EisensteinQ.rePart_sq_le_normSq
    ((Finset.univ : Finset (Fin 8)).sum fun i => EisensteinQ.ofRat (chspTerms i).2.2 * S_char i)
  rw [← hDiffRe] at hReSq
  have h160 : (9 * N₁ - 4 * (Asub.card : ℚ) * (Bsub.card : ℚ)) ^ 2 ≤
      160 * ((12 : ℚ) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ)) := by
    have hC8 : ((Finset.univ : Finset (Fin 8)).card : ℚ) = 8 := by simp
    rw [hC8] at hCS8
    have hMul8 := mul_le_mul_of_nonneg_left hSBound (by norm_num : (0 : ℚ) ≤ 8)
    linarith
  have hDiv81 : (N₁ - (4 / 9 : ℚ) * (Asub.card : ℚ) * (Bsub.card : ℚ)) ^ 2 =
      (9 * N₁ - 4 * (Asub.card : ℚ) * (Bsub.card : ℚ)) ^ 2 / 81 := by ring
  rw [hDiv81]
  have hNonneg : 0 ≤ (12 : ℚ) ^ r * (Asub.card : ℚ) * (Bsub.card : ℚ) := by positivity
  nlinarith

/-! ## Section 3: Hyperplane Trimming, Identity-Pair Extraction, and Global Balance -/

/-- Axis-aligned hyperplane `H_{j, c}` of points in `Fin (s ^ (k + 1))` whose `j`-th grid
coordinate equals `c`. -/
def gridHyperplane {k s : Nat} (hs : 0 < s) (j : Fin (k + 1)) (c : Fin s) :
    Finset (Fin (s ^ (k + 1))) :=
  Finset.univ.filter fun v => (gridEquiv k s hs).symm v j = c

/-- Every hyperplane `H_{j, c}` in `[s]^{k+1}` contains exactly `s ^ k` grid points. -/
theorem gridHyperplane_card {k s : Nat} (hs : 0 < s) (j : Fin (k + 1)) (c : Fin s) :
    (gridHyperplane hs j c).card = s ^ k := by
  have hProd : (Finset.univ : Finset (Fin (s ^ (k + 1)))).card =
      (gridHyperplane hs j c ×ˢ (Finset.univ : Finset (Fin s))).card := by
    refine Finset.card_bij (fun v _ =>
        (gridEquiv k s hs (Function.update ((gridEquiv k s hs).symm v) j c),
          (gridEquiv k s hs).symm v j)) ?_ ?_ ?_
    · intro v _
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      simp only [gridHyperplane, Finset.mem_filter, Finset.mem_univ, true_and,
        (gridEquiv k s hs).symm_apply_apply, Function.update_self]
    · intro v1 _ v2 _ hEq
      have h1 := congrArg (gridEquiv k s hs).symm (Prod.mk.inj hEq).1
      have h2 := (Prod.mk.inj hEq).2
      rw [(gridEquiv k s hs).symm_apply_apply, (gridEquiv k s hs).symm_apply_apply] at h1
      have hGrid : (gridEquiv k s hs).symm v1 = (gridEquiv k s hs).symm v2 := by
        funext i
        by_cases hi : i = j
        · subst hi; exact h2
        · have hiEq := congrFun h1 i
          simpa [Function.update_of_ne hi] using hiEq
      exact (gridEquiv k s hs).symm.injective hGrid
    · rintro ⟨u, d⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hu, _⟩
      simp only [gridHyperplane, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      let g := Function.update ((gridEquiv k s hs).symm u) j d
      refine ⟨gridEquiv k s hs g, Finset.mem_univ _, ?_⟩
      ext <;> simp only [g, (gridEquiv k s hs).symm_apply_apply, Function.update_self]
      have hUpd : Function.update (Function.update ((gridEquiv k s hs).symm u) j d) j c =
          (gridEquiv k s hs).symm u := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [hu]
        · simp [Function.update_of_ne hi]
      rw [hUpd, (gridEquiv k s hs).apply_symm_apply]
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    at hProd
  conv at hProd => lhs; rw [Nat.pow_succ]
  exact (Nat.mul_right_cancel hs hProd.symm)

/-- Any two non-parallel hyperplanes `H_{j₁, c₁}` and `H_{j₂, c₂}` (`j₁ ≠ j₂`) intersect in at
most `s ^ (k - 1)` points (`1 ≤ k`). -/
theorem gridHyperplane_inter_le {k s : Nat} (hk : 1 ≤ k) (hs : 0 < s)
    {j₁ j₂ : Fin (k + 1)} (hNe : j₁ ≠ j₂) (c₁ c₂ : Fin s) :
    (gridHyperplane hs j₁ c₁ ∩ gridHyperplane hs j₂ c₂).card ≤ s ^ (k - 1) := by
  have hMul : ((gridHyperplane hs j₁ c₁ ∩ gridHyperplane hs j₂ c₂) ×ˢ
      (Finset.univ : Finset (Fin s))).card ≤ (gridHyperplane hs j₁ c₁).card := by
    refine Finset.card_le_card_of_injOn (fun p =>
        gridEquiv k s hs (Function.update ((gridEquiv k s hs).symm p.1) j₂ p.2)) ?_ ?_
    · rintro ⟨v, d⟩ hp
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp) with ⟨hv, _⟩
      have hv1 := (Finset.mem_inter.mp hv).1
      simp only [gridHyperplane, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv1 ⊢
      rw [(gridEquiv k s hs).symm_apply_apply, Function.update_of_ne hNe]
      exact hv1
    · rintro ⟨v1, d1⟩ hp1 ⟨v2, d2⟩ hp2 hEq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp1) with ⟨hv1, _⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp2) with ⟨hv2, _⟩
      have hv12 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv1).2).2
      have hv22 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv2).2).2
      have hUpd := congrArg (gridEquiv k s hs).symm hEq
      rw [(gridEquiv k s hs).symm_apply_apply, (gridEquiv k s hs).symm_apply_apply] at hUpd
      have hd : d1 = d2 := by
        have := congrFun hUpd j₂
        simpa [Function.update_self] using this
      have hv : v1 = v2 := by
        apply (gridEquiv k s hs).symm.injective
        funext i
        by_cases hi : i = j₂
        · subst hi; exact hv12.trans hv22.symm
        · have := congrFun hUpd i
          simpa [Function.update_of_ne hi] using this
      exact Prod.ext hv hd
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, gridHyperplane_card] at hMul
  have hkEq : s ^ k = s ^ (k - 1) * s := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
  rw [hkEq] at hMul
  exact Nat.le_of_mul_le_mul_right hMul hs

/-- Every grid point enumerated by `hyperplaneGridPoint hs j c r` lies in `gridHyperplane hs j c`. -/
theorem hyperplaneGridPoint_mem_gridHyperplane {k s : Nat} (hs : 0 < s) (j : Fin (k + 1))
    (c : Fin s) (r : Fin (s ^ k)) :
    hyperplaneGridPoint hs j c r ∈ gridHyperplane hs j c := by
  simp only [gridHyperplane, Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [hyperplaneGridPoint]
  rw [(gridEquiv k s hs).symm_apply_apply]
  simp [insertCoord]

/-- Enumerating `H_{j, c}` by `r : Fin (s ^ k)` via `hyperplaneGridPoint` is injective. -/
theorem hyperplaneGridPoint_inj {k s : Nat} (hs : 0 < s) (j : Fin (k + 1)) (c : Fin s) :
    Function.Injective (hyperplaneGridPoint hs j c) := by
  intro r1 r2 hEq
  have hScan : ∀ r : Fin (s ^ k),
      hyperplaneScanEquiv hs j ⟨c.val * s ^ k + r.val, by
        rw [Nat.pow_succ]; nlinarith [c.isLt, r.isLt]⟩ = hyperplaneGridPoint hs j c r := by
    intro r
    have hPos : 0 < s ^ k := Nat.pow_pos hs
    have hDiv : (c.val * s ^ k + r.val) / s ^ k = c.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    have hMod : (c.val * s ^ k + r.val) % s ^ k = r.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    change hyperplaneGridPoint hs j ⟨(c.val * s ^ k + r.val) / s ^ k, _⟩
      ⟨(c.val * s ^ k + r.val) % s ^ k, _⟩ = hyperplaneGridPoint hs j c r
    congr 1
    · ext; exact hDiv
    · ext; exact hMod
  have hPosEq := (hyperplaneScanEquiv hs j).injective
    ((hScan r1).trans (hEq.trans (hScan r2).symm))
  have hValEq : c.val * s ^ k + r1.val = c.val * s ^ k + r2.val := congrArg Fin.val hPosEq
  exact Fin.ext (Nat.add_left_cancel hValEq)

/-- The image of `Fin (s ^ k)` under `hyperplaneGridPoint hs j c` equals `gridHyperplane hs j c`. -/
theorem image_hyperplaneGridPoint_eq {k s : Nat} (hs : 0 < s) (j : Fin (k + 1)) (c : Fin s) :
    (Finset.univ : Finset (Fin (s ^ k))).image (hyperplaneGridPoint hs j c) =
      gridHyperplane hs j c := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact hyperplaneGridPoint_mem_gridHyperplane hs j c r
  · rw [Finset.card_image_of_injective _ (hyperplaneGridPoint_inj hs j c), Finset.card_univ,
      Fintype.card_fin, gridHyperplane_card hs j c]

/-- Expressing `hyperplaneSum` directly as the sum over `gridHyperplane hs j c`. -/
theorem hyperplaneSum_eq_gridHyperplane {q k s : Nat} (hs : 0 < s) (x : BoolInput (s ^ (k + 1)))
    (j : Fin (k + 1)) (c : Fin s) :
    hyperplaneSum q k s hs x j c =
      (gridHyperplane hs j c).sum (fun v => if x v then (1 : ZMod q) else 0) := by
  dsimp only [hyperplaneSum]
  rw [← image_hyperplaneGridPoint_eq hs j c,
    Finset.sum_image (fun r1 _ r2 _ h => hyperplaneGridPoint_inj hs j c h)]

/-- Step divisor `pairDivisor k = 96 * (k + 1) * 2 ^ k` governing greedy identity-pair count
`r = s / pairDivisor k`. -/
def pairDivisor (k : Nat) : Nat :=
  96 * (k + 1) * 2 ^ k

/-- System of `r` cross-coordinate identity pairs `(a_t, b_t, ax_t)` in `[s]^{k+1}` where
`(a_t, b_t)` agree at coordinate `ax_t` and differ pairwise on every other coordinate across
different indices `t₁ ≠ t₂` and within the same pair `j ≠ ax_t`. -/
structure IdentityPairSystem (k s r : Nat) (hs : 0 < s) where
  -- Left endpoint sequence `a : Fin r → Fin (s ^ (k + 1))`.
  a : Fin r → Fin (s ^ (k + 1))
  -- Right endpoint sequence `b : Fin r → Fin (s ^ (k + 1))`.
  b : Fin r → Fin (s ^ (k + 1))
  -- Shared hyperplane axis `ax : Fin r → Fin (k + 1)`.
  ax : Fin r → Fin (k + 1)
  -- Within pair `t`, `a t` and `b t` share coordinate `j` iff `j = ax t`.
  diag : ∀ t : Fin r, ∀ j : Fin (k + 1),
    ((gridEquiv k s hs).symm (a t) j = (gridEquiv k s hs).symm (b t) j) ↔ j = ax t
  -- Across distinct pairs `t₁ ≠ t₂`, endpoints differ in every grid coordinate `j`.
  offBlock : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ → ∀ j : Fin (k + 1),
    (gridEquiv k s hs).symm (a t₁) j ≠ (gridEquiv k s hs).symm (a t₂) j ∧
    (gridEquiv k s hs).symm (a t₁) j ≠ (gridEquiv k s hs).symm (b t₂) j ∧
    (gridEquiv k s hs).symm (b t₁) j ≠ (gridEquiv k s hs).symm (b t₂) j

/-- Injectivity of left endpoints `sys.a` in an `IdentityPairSystem`. -/
theorem IdentityPairSystem.a_inj {k s r : Nat} {hs : 0 < s} (sys : IdentityPairSystem k s r hs) :
    Function.Injective sys.a := by
  intro t1 t2 hEq
  by_contra hNe
  have hDiff := (sys.offBlock t1 t2 hNe 0).1
  rw [hEq] at hDiff
  exact hDiff rfl

/-- Injectivity of right endpoints `sys.b` in an `IdentityPairSystem`. -/
theorem IdentityPairSystem.b_inj {k s r : Nat} {hs : 0 < s} (sys : IdentityPairSystem k s r hs) :
    Function.Injective sys.b := by
  intro t1 t2 hEq
  by_contra hNe
  have hDiff := (sys.offBlock t1 t2 hNe 0).2.2
  rw [hEq] at hDiff
  exact hDiff rfl

/-- Disjointness `sys.a t₁ ≠ sys.b t₂` for all indices `t₁, t₂` whenever `1 ≤ k`. -/
theorem IdentityPairSystem.ab_ne {k s r : Nat} {hs : 0 < s} (hk : 1 ≤ k)
    (sys : IdentityPairSystem k s r hs) (t1 t2 : Fin r) :
    sys.a t1 ≠ sys.b t2 := by
  intro hEq
  by_cases ht : t1 = t2
  · subst ht
    have hk1 : 1 < k + 1 := Nat.succ_lt_succ hk
    let jOther : Fin (k + 1) := if (sys.ax t1).val = 0 then ⟨1, hk1⟩ else 0
    have hjNe : jOther ≠ sys.ax t1 := by
      dsimp only [jOther]
      split_ifs with h0
      · intro h
        have hV := congrArg Fin.val h
        change 1 = (sys.ax t1).val at hV
        omega
      · intro h; exact h0 (congrArg Fin.val h.symm)
    have hSame : (gridEquiv k s hs).symm (sys.a t1) jOther =
        (gridEquiv k s hs).symm (sys.b t1) jOther := by rw [hEq]
    exact hjNe ((sys.diag t1 jOther).mp hSame)
  · have hDiff := (sys.offBlock t1 t2 ht 0).2.1
    rw [hEq] at hDiff
    exact hDiff rfl

private theorem heavy_card_ge_31 {k s N c : Nat} (hk : 1 ≤ k) (hsMin : hoeffdingMinS k ≤ s)
    (hNGe : (2 ^ (k + 5) - 1) * s ^ (k + 1) / 2 ^ (k + 6) ≤ N)
    (hHeavy : 2 * N < c * (3 * 2 ^ k)) :
    31 * s ^ (k + 1) ≤ 96 * 2 ^ k * c := by
  have hMinPos : 0 < hoeffdingMinS k :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have hs : 0 < s := lt_of_lt_of_le hMinPos hsMin
  let n := s ^ (k + 1)
  let p2 := 2 ^ k
  have hp2 : 2 ≤ p2 := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa [p2] using this
  have hPow5 : 2 ^ (k + 5) = 32 * p2 := by
    dsimp only [p2]; rw [Nat.pow_add]; ring
  have hPow6 : 2 ^ (k + 6) = 64 * p2 := by
    dsimp only [p2]; rw [Nat.pow_add]; ring
  have hDivPos : 0 < 2 ^ (k + 6) := Nat.pow_pos (by decide)
  have hLt : (2 ^ (k + 5) - 1) * n < (N + 1) * 2 ^ (k + 6) := by
    exact (Nat.div_lt_iff_lt_mul hDivPos).mp (Nat.lt_succ_of_le hNGe)
  have hs64 : 64 * p2 ≤ n := by
    have hExp : k + 6 ≤ 3 * k + 15 := by omega
    have h2 : 64 * p2 = 2 ^ (k + 6) := hPow6.symm
    have h3 : 2 ^ (k + 6) ≤ 2 ^ (3 * k + 15) := Nat.pow_le_pow_right (by decide) hExp
    have h4 : 2 ^ (3 * k + 15) ≤ hoeffdingMinS k := by
      dsimp only [hoeffdingMinS]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have h5 : s ≤ n := by
      dsimp only [n]
      exact Nat.le_self_pow (by omega) s
    exact le_trans (le_trans (le_trans (by omega : 64 * p2 ≤ 2 ^ (k + 6)) h3) h4)
      (le_trans hsMin h5)
  have h31 : 31 * p2 + 1 ≤ 2 ^ (k + 5) - 1 := by omega
  have hMul31 : 31 * p2 * n + n ≤ (2 ^ (k + 5) - 1) * n := by nlinarith
  have hMul64 : (N + 1) * 2 ^ (k + 6) = 64 * p2 * N + 64 * p2 := by
    rw [hPow6]; ring
  have h31Le64 : 31 * p2 * n < 64 * p2 * N + p2 := by omega
  have hCancel : 31 * n ≤ 64 * N := by
    have hp2Pos : 0 < p2 := by omega
    nlinarith
  calc
    31 * s ^ (k + 1) ≤ 64 * N := hCancel
    _ ≤ 32 * (2 * N + 1) := by omega
    _ ≤ 32 * (c * (3 * 2 ^ k)) := Nat.mul_le_mul_left 32 hHeavy
    _ = 96 * 2 ^ k * c := by ring

private theorem trimmed_bound_le_s (k s : Nat) (hk : 1 ≤ k) (hsMin : hoeffdingMinS k ≤ s) :
    96 * 2 ^ k * (k + 1) * k ≤ s := by
  have hkLt : k < 2 ^ k := Nat.lt_two_pow_self
  have h1 : 96 * k ≤ 2 ^ (k + 7) := by
    have hPow : 2 ^ (k + 7) = 128 * 2 ^ k := by rw [Nat.pow_add]; ring
    rw [hPow]
    nlinarith
  have h2 : 96 * 2 ^ k * k ≤ 2 ^ (2 * k + 7) := by
    have hPow : 2 ^ (2 * k + 7) = 2 ^ k * 2 ^ (k + 7) := by
      rw [← Nat.pow_add, show k + (k + 7) = 2 * k + 7 by omega]
    calc
      96 * 2 ^ k * k = 2 ^ k * (96 * k) := by ring
      _ ≤ 2 ^ k * 2 ^ (k + 7) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (2 * k + 7) := hPow.symm
  have h3 : 2 ^ (2 * k + 7) ≤ 2 ^ (3 * k + 15) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : (k + 1) * (96 * 2 ^ k * k) ≤ hoeffdingMinS k := by
    dsimp only [hoeffdingMinS]
    exact Nat.mul_le_mul (by omega) (le_trans h2 h3)
  calc
    96 * 2 ^ k * (k + 1) * k = (k + 1) * (96 * 2 ^ k * k) := by ring
    _ ≤ hoeffdingMinS k := h4
    _ ≤ s := hsMin

private theorem comb_box_product_contra {k s h u w : Nat} (hh : 128 ≤ h) (hs : 0 < s)
    (S T : Fin (k + 1) → Finset (Fin s)) (hSum : ∀ j, (S j).card + (T j).card = s)
    (hA : 2 * h * u < (h + 2) * (combBox hs S).card)
    (hB : 2 * h * w < (h + 2) * (combBox hs T).card)
    (hu : 29 * s ^ (k + 1) ≤ 96 * 2 ^ k * u) (hw : 28 * s ^ (k + 1) ≤ 96 * 2 ^ k * w) :
    False := by
  have hProdST : 4 ^ (k + 1) * ((combBox hs S).card * (combBox hs T).card) ≤
      s ^ (2 * (k + 1)) := by
    rw [combBox_card, combBox_card, ← Finset.prod_mul_distrib]
    have hTerm : ∀ j : Fin (k + 1), 4 * ((S j).card * (T j).card) ≤ s ^ 2 := fun j => by
      have hInt : (4 : ℤ) * (((S j).card : ℤ) * ((T j).card : ℤ)) ≤ (s : ℤ) ^ 2 := by
        have hSumZ : ((S j).card : ℤ) + ((T j).card : ℤ) = (s : ℤ) := by exact_mod_cast hSum j
        nlinarith [sq_nonneg (((S j).card : ℤ) - ((T j).card : ℤ))]
      exact_mod_cast hInt
    have hProdLe : (Finset.univ : Finset (Fin (k + 1))).prod (fun j => 4 * ((S j).card * (T j).card)) ≤
        (Finset.univ : Finset (Fin (k + 1))).prod (fun _ => s ^ 2) :=
      Finset.prod_le_prod fun j _ => hTerm j
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.pow_mul] at hProdLe
    exact hProdLe
  have hLHS : 3248 * s ^ (2 * (k + 1)) ≤ 9216 * 4 ^ (k + 1) * (u * w) := by
    have h4k : 4 ^ k = (2 ^ k) ^ 2 := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, Nat.mul_comm 2 k, Nat.pow_mul]
    have hMulUW : 812 * s ^ (2 * (k + 1)) ≤ 9216 * 4 ^ k * (u * w) := by
      calc
        812 * s ^ (2 * (k + 1)) = (29 * s ^ (k + 1)) * (28 * s ^ (k + 1)) := by
          rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega, Nat.pow_add]; ring
        _ ≤ (96 * 2 ^ k * u) * (96 * 2 ^ k * w) := Nat.mul_le_mul hu hw
        _ = 9216 * (2 ^ k) ^ 2 * (u * w) := by ring
        _ = 9216 * 4 ^ k * (u * w) := by rw [h4k]
    have hPow4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ]; ring
    calc
      3248 * s ^ (2 * (k + 1)) = 4 * (812 * s ^ (2 * (k + 1))) := by ring
      _ ≤ 4 * (9216 * 4 ^ k * (u * w)) := Nat.mul_le_mul_left 4 hMulUW
      _ = 9216 * 4 ^ (k + 1) * (u * w) := by rw [hPow4]; ring
  have hRHS : 4 * h ^ 2 * (4 ^ (k + 1) * (u * w)) < (h + 2) ^ 2 * s ^ (2 * (k + 1)) := by
    have hMulLt : (2 * h * u) * (2 * h * w) <
        ((h + 2) * (combBox hs S).card) * ((h + 2) * (combBox hs T).card) :=
      Nat.mul_lt_mul'' hA hB
    calc
      4 * h ^ 2 * (4 ^ (k + 1) * (u * w)) = 4 ^ (k + 1) * ((2 * h * u) * (2 * h * w)) := by ring
      _ < 4 ^ (k + 1) * (((h + 2) * (combBox hs S).card) * ((h + 2) * (combBox hs T).card)) :=
          Nat.mul_lt_mul_of_pos_left hMulLt (Nat.pow_pos (by decide))
      _ = (h + 2) ^ 2 * (4 ^ (k + 1) * ((combBox hs S).card * (combBox hs T).card)) := by ring
      _ ≤ (h + 2) ^ 2 * s ^ (2 * (k + 1)) := Nat.mul_le_mul_left _ hProdST
  have hFinal : 12992 * h ^ 2 * s ^ (2 * (k + 1)) < 9216 * (h + 2) ^ 2 * s ^ (2 * (k + 1)) := by
    calc
      12992 * h ^ 2 * s ^ (2 * (k + 1)) = (4 * h ^ 2) * (3248 * s ^ (2 * (k + 1))) := by ring
      _ ≤ (4 * h ^ 2) * (9216 * 4 ^ (k + 1) * (u * w)) := Nat.mul_le_mul_left _ hLHS
      _ = 9216 * (4 * h ^ 2 * (4 ^ (k + 1) * (u * w))) := by ring
      _ < 9216 * ((h + 2) ^ 2 * s ^ (2 * (k + 1))) := Nat.mul_lt_mul_of_pos_left hRHS (by decide)
      _ = 9216 * (h + 2) ^ 2 * s ^ (2 * (k + 1)) := by ring
  have hsPosPow : 0 < s ^ (2 * (k + 1)) := Nat.pow_pos hs
  have hCoef : 12992 * h ^ 2 < 9216 * (h + 2) ^ 2 := Nat.lt_of_mul_lt_mul_right hFinal
  nlinarith

private theorem identity_pair_step {k s N m : Nat} (hk : 1 ≤ k) (hsMin : hoeffdingMinS k ≤ s)
    (hs : 0 < s) (bp : BoxBalancedPartition k s N hs)
    (U' W' : Finset (Fin (s ^ (k + 1)))) (hUsub : U' ⊆ bp.A) (hWsub : W' ⊆ bp.B)
    (hUHeavy : 2 * N < U'.card * (3 * 2 ^ k)) (hWHeavy : 2 * N < W'.card * (3 * 2 ^ k))
    (hm : m < s / pairDivisor k)
    (sysPrev : IdentityPairSystem k s m hs) :
    ∃ (aNew bNew : Fin (s ^ (k + 1))) (axNew : Fin (k + 1)),
      aNew ∈ U' ∧ bNew ∈ W' ∧
      (∀ j : Fin (k + 1),
        ((gridEquiv k s hs).symm aNew j = (gridEquiv k s hs).symm bNew j) ↔ j = axNew) ∧
      (∀ i : Fin m, ∀ j : Fin (k + 1),
        (gridEquiv k s hs).symm (sysPrev.a i) j ≠ (gridEquiv k s hs).symm aNew j ∧
        (gridEquiv k s hs).symm (sysPrev.a i) j ≠ (gridEquiv k s hs).symm bNew j ∧
        (gridEquiv k s hs).symm (sysPrev.b i) j ≠ (gridEquiv k s hs).symm aNew j ∧
        (gridEquiv k s hs).symm (sysPrev.b i) j ≠ (gridEquiv k s hs).symm bNew j) := by
  classical
  let bannedSet : Finset (Fin (s ^ (k + 1))) :=
    Finset.univ.biUnion fun i : Fin m =>
      (Finset.univ : Finset (Fin (k + 1))).biUnion fun j =>
        gridHyperplane hs j ((gridEquiv k s hs).symm (sysPrev.a i) j) ∪
          gridHyperplane hs j ((gridEquiv k s hs).symm (sysPrev.b i) j)
  have hBannedCard : bannedSet.card ≤ 2 * m * (k + 1) * s ^ k := by
    calc
      bannedSet.card ≤ Finset.univ.sum (fun i : Fin m =>
          ((Finset.univ : Finset (Fin (k + 1))).biUnion fun j =>
            gridHyperplane hs j ((gridEquiv k s hs).symm (sysPrev.a i) j) ∪
              gridHyperplane hs j ((gridEquiv k s hs).symm (sysPrev.b i) j)).card) :=
          Finset.card_biUnion_le
      _ ≤ Finset.univ.sum (fun i : Fin m => (Finset.univ : Finset (Fin (k + 1))).sum (fun j =>
            (gridHyperplane hs j ((gridEquiv k s hs).symm (sysPrev.a i) j) ∪
              gridHyperplane hs j ((gridEquiv k s hs).symm (sysPrev.b i) j)).card)) := by
          refine Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
      _ ≤ Finset.univ.sum (fun _ : Fin m =>
            (Finset.univ : Finset (Fin (k + 1))).sum (fun _ => 2 * s ^ k)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have h1 := Finset.card_union_le
            (gridHyperplane hs j ((gridEquiv k s hs).symm (sysPrev.a i) j))
            (gridHyperplane hs j ((gridEquiv k s hs).symm (sysPrev.b i) j))
          rw [gridHyperplane_card, gridHyperplane_card] at h1
          omega
      _ = 2 * m * (k + 1) * s ^ k := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
  have hBanBound : 96 * 2 ^ k * bannedSet.card ≤ 2 * s ^ (k + 1) := by
    have hmLe : m * pairDivisor k ≤ s := by
      have hm1 : m ≤ s / pairDivisor k := Nat.le_of_lt hm
      exact le_trans (Nat.mul_le_mul_right _ hm1) (Nat.div_mul_le_self s (pairDivisor k))
    calc
      96 * 2 ^ k * bannedSet.card ≤ 96 * 2 ^ k * (2 * m * (k + 1) * s ^ k) :=
        Nat.mul_le_mul_left _ hBannedCard
      _ = 2 * (m * pairDivisor k) * s ^ k := by dsimp only [pairDivisor]; ring
      _ ≤ 2 * s * s ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmLe)
      _ = 2 * s ^ (k + 1) := by rw [Nat.pow_succ']; ring
  let U1 := U' \ bannedSet
  let W1 := W' \ bannedSet
  have hU31 := heavy_card_ge_31 hk hsMin bp.hNGe hUHeavy
  have hW31 := heavy_card_ge_31 hk hsMin bp.hNGe hWHeavy
  have hU1_ge : 29 * s ^ (k + 1) ≤ 96 * 2 ^ k * U1.card := by
    have hDiff : U'.card ≤ U1.card + bannedSet.card := by
      have hSub : U' ⊆ U1 ∪ bannedSet := by
        intro v hv
        by_cases hb : v ∈ bannedSet
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
    have hMul := Nat.mul_le_mul_left (96 * 2 ^ k) hDiff
    rw [Nat.mul_add] at hMul
    linarith
  have hW1_ge : 29 * s ^ (k + 1) ≤ 96 * 2 ^ k * W1.card := by
    have hDiff : W'.card ≤ W1.card + bannedSet.card := by
      have hSub : W' ⊆ W1 ∪ bannedSet := by
        intro v hv
        by_cases hb : v ∈ bannedSet
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
    have hMul := Nat.mul_le_mul_left (96 * 2 ^ k) hDiff
    rw [Nat.mul_add] at hMul
    linarith
  let W2 := W1.filter fun w => ∀ j : Fin (k + 1),
    k * s ^ (k - 1) < (W1 ∩ gridHyperplane hs j ((gridEquiv k s hs).symm w j)).card
  have hTrimCard : (W1 \ W2).card ≤ (k + 1) * k * s ^ k := by
    let lightHPs := (Finset.univ : Finset (Fin (k + 1) × Fin s)).filter fun p =>
      (W1 ∩ gridHyperplane hs p.1 p.2).card ≤ k * s ^ (k - 1)
    have hSub : W1 \ W2 ⊆ lightHPs.biUnion (fun p => W1 ∩ gridHyperplane hs p.1 p.2) := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hw1, hwNot2⟩
      simp only [W2, Finset.mem_filter, hw1, true_and, not_forall, not_lt] at hwNot2
      rcases hwNot2 with ⟨j, hj⟩
      refine Finset.mem_biUnion.mpr ⟨(j, (gridEquiv k s hs).symm w j), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      · refine Finset.mem_inter.mpr ⟨hw1, ?_⟩
        simp [gridHyperplane]
    have hBi : (lightHPs.biUnion (fun p => W1 ∩ gridHyperplane hs p.1 p.2)).card ≤
        (k + 1) * k * s ^ k := by
      calc
        (lightHPs.biUnion (fun p => W1 ∩ gridHyperplane hs p.1 p.2)).card
            ≤ lightHPs.sum (fun p => (W1 ∩ gridHyperplane hs p.1 p.2).card) :=
              Finset.card_biUnion_le
        _ ≤ lightHPs.sum (fun _ => k * s ^ (k - 1)) :=
              Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
        _ = lightHPs.card * (k * s ^ (k - 1)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Finset.univ : Finset (Fin (k + 1) × Fin s)).card * (k * s ^ (k - 1)) :=
              Nat.mul_le_mul_right _ (Finset.card_le_univ _)
        _ = (k + 1) * s * (k * s ^ (k - 1)) := by
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        _ = (k + 1) * k * (s * s ^ (k - 1)) := by ring
        _ = (k + 1) * k * s ^ k := by
              conv_rhs => rhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ']
    exact le_trans (Finset.card_le_card hSub) hBi
  have hTrimBound : 96 * 2 ^ k * (W1 \ W2).card ≤ s ^ (k + 1) := by
    have hT := trimmed_bound_le_s k s hk hsMin
    calc
      96 * 2 ^ k * (W1 \ W2).card ≤ 96 * 2 ^ k * ((k + 1) * k * s ^ k) :=
        Nat.mul_le_mul_left _ hTrimCard
      _ = (96 * 2 ^ k * (k + 1) * k) * s ^ k := by ring
      _ ≤ s * s ^ k := Nat.mul_le_mul_right _ hT
      _ = s ^ (k + 1) := by rw [Nat.pow_succ']
  have hW2_ge : 28 * s ^ (k + 1) ≤ 96 * 2 ^ k * W2.card := by
    have hSplit : (W1 \ W2).card + W2.card = W1.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W1)
    have hMul := Nat.mul_le_mul_left (96 * 2 ^ k) (le_of_eq hSplit.symm)
    rw [Nat.mul_add] at hMul
    linarith
  have hHit : ∃ (j : Fin (k + 1)) (c : Fin s),
      (U1 ∩ gridHyperplane hs j c).Nonempty ∧ (W2 ∩ gridHyperplane hs j c).Nonempty := by
    by_contra hNoHit
    push Not at hNoHit
    let S : Fin (k + 1) → Finset (Fin s) := fun j =>
      Finset.univ.filter fun c => ∃ u ∈ U1, (gridEquiv k s hs).symm u j = c
    let T : Fin (k + 1) → Finset (Fin s) := fun j => Finset.univ \ S j
    have hU1Box : U1 ⊆ combBox hs S := by
      intro u hu
      simp only [combBox, Finset.mem_filter, Finset.mem_univ, true_and, S]
      intro j
      exact ⟨u, hu, rfl⟩
    have hW2Box : W2 ⊆ combBox hs T := by
      intro w hw
      simp only [combBox, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      dsimp only [T]
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hcS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hcS
      rcases hcS with ⟨u, hu, huEq⟩
      have huMem : u ∈ U1 ∩ gridHyperplane hs j ((gridEquiv k s hs).symm w j) :=
        Finset.mem_inter.mpr ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huEq⟩⟩
      have hwMem : w ∈ W2 ∩ gridHyperplane hs j ((gridEquiv k s hs).symm w j) :=
        Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact (Finset.eq_empty_iff_forall_notMem.mp
        (hNoHit j ((gridEquiv k s hs).symm w j) ⟨u, huMem⟩)) w hwMem
    have hLargeS : s ^ (k + 1) / 2 ^ (k + 2) ≤ (combBox hs S).card := by
      have hC := Finset.card_le_card hU1Box
      have hMul : 96 * 2 ^ k * (s ^ (k + 1) / 2 ^ (k + 2)) ≤ 24 * s ^ (k + 1) := by
        have h96 : 96 * 2 ^ k = 24 * 2 ^ (k + 2) := by rw [Nat.pow_add]; ring
        rw [h96, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 24 (Nat.mul_div_le _ _)
      have hPos96 : 0 < 96 * 2 ^ k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      have h29 : 24 * s ^ (k + 1) ≤ 96 * 2 ^ k * (combBox hs S).card :=
        calc 24 * s ^ (k + 1) ≤ 29 * s ^ (k + 1) := Nat.mul_le_mul_right _ (by decide)
          _ ≤ 96 * 2 ^ k * U1.card := hU1_ge
          _ ≤ 96 * 2 ^ k * (combBox hs S).card := Nat.mul_le_mul_left _ hC
      exact Nat.le_of_mul_le_mul_left (le_trans hMul h29) hPos96
    have hLargeT : s ^ (k + 1) / 2 ^ (k + 2) ≤ (combBox hs T).card := by
      have hC := Finset.card_le_card hW2Box
      have hMul : 96 * 2 ^ k * (s ^ (k + 1) / 2 ^ (k + 2)) ≤ 24 * s ^ (k + 1) := by
        have h96 : 96 * 2 ^ k = 24 * 2 ^ (k + 2) := by rw [Nat.pow_add]; ring
        rw [h96, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 24 (Nat.mul_div_le _ _)
      have hPos96 : 0 < 96 * 2 ^ k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      have h28 : 24 * s ^ (k + 1) ≤ 96 * 2 ^ k * (combBox hs T).card :=
        calc 24 * s ^ (k + 1) ≤ 28 * s ^ (k + 1) := Nat.mul_le_mul_right _ (by decide)
          _ ≤ 96 * 2 ^ k * W2.card := hW2_ge
          _ ≤ 96 * 2 ^ k * (combBox hs T).card := Nat.mul_le_mul_left _ hC
      exact Nat.le_of_mul_le_mul_left (le_trans hMul h28) hPos96
    have hBoxA := bp.hBoxA S hLargeS
    have hBoxB := bp.hBoxB T hLargeT
    have hU1Inter : U1.card ≤ (bp.A ∩ combBox hs S).card :=
      Finset.card_le_card (Finset.subset_inter (Finset.Subset.trans Finset.sdiff_subset hUsub) hU1Box)
    have hW2Inter : W2.card ≤ (bp.B ∩ combBox hs T).card :=
      Finset.card_le_card (Finset.subset_inter
        (Finset.Subset.trans (Finset.filter_subset _ _)
          (Finset.Subset.trans Finset.sdiff_subset hWsub)) hW2Box)
    let h := hoeffdingDenom k
    have hh128 : 128 ≤ h := by
      have h27 : 2 ^ 7 ≤ 2 ^ (k + 6) := Nat.pow_le_pow_right (by decide) (by omega)
      exact le_trans (by decide) h27
    have hA_lt : 2 * h * U1.card < (h + 2) * (combBox hs S).card := by
      have hCMul := Nat.mul_le_mul_left (2 * h) hU1Inter
      dsimp only [h] at hCMul ⊢
      omega
    have hB_lt : 2 * h * W2.card < (h + 2) * (combBox hs T).card := by
      have hCMul := Nat.mul_le_mul_left (2 * h) hW2Inter
      dsimp only [h] at hCMul ⊢
      omega
    have hSumST : ∀ j : Fin (k + 1), (S j).card + (T j).card = s := fun j => by
      have hU := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S j))
      rw [Finset.card_univ, Fintype.card_fin] at hU
      simpa [T, Nat.add_comm] using hU
    exact comb_box_product_contra hh128 hs S T hSumST hA_lt hB_lt hU1_ge hW2_ge
  rcases hHit with ⟨j, c, ⟨aNew, haMem⟩, ⟨b0, hb0Mem⟩⟩
  rcases Finset.mem_inter.mp haMem with ⟨haU1, haH⟩
  rcases Finset.mem_inter.mp hb0Mem with ⟨hb0W2, hb0H⟩
  have hHeavySlice : k * s ^ (k - 1) < (W1 ∩ gridHyperplane hs j c).card := by
    have hb0C : (gridEquiv k s hs).symm b0 j = c := (Finset.mem_filter.mp hb0H).2
    have hPred := (Finset.mem_filter.mp hb0W2).2 j
    rwa [hb0C] at hPred
  let badB : Finset (Fin (s ^ (k + 1))) := (Finset.univ.erase j).biUnion fun j' =>
    gridHyperplane hs j c ∩ gridHyperplane hs j' ((gridEquiv k s hs).symm aNew j')
  have hBadCard : badB.card ≤ k * s ^ (k - 1) := by
    calc
      badB.card ≤ (Finset.univ.erase j).sum (fun j' =>
          (gridHyperplane hs j c ∩ gridHyperplane hs j' ((gridEquiv k s hs).symm aNew j')).card) :=
          Finset.card_biUnion_le
      _ ≤ (Finset.univ.erase j).sum (fun _ => s ^ (k - 1)) := by
          refine Finset.sum_le_sum fun j' hj' => ?_
          have hjNe : j ≠ j' := (Finset.mem_erase.mp hj').1.symm
          exact gridHyperplane_inter_le hk hs hjNe c _
      _ = (Finset.univ.erase j).card * s ^ (k - 1) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ = k * s ^ (k - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          simp
  have hDiffNonempty : ((W1 ∩ gridHyperplane hs j c) \ badB).Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
    have := le_trans (Finset.card_le_card hEmp) hBadCard
    omega
  rcases hDiffNonempty with ⟨bNew, hbDiff⟩
  rcases Finset.mem_sdiff.mp hbDiff with ⟨hbW1H, hbNotBad⟩
  rcases Finset.mem_inter.mp hbW1H with ⟨hbW1, hbH⟩
  have haU' : aNew ∈ U' := (Finset.mem_sdiff.mp haU1).1
  have hbW' : bNew ∈ W' := (Finset.mem_sdiff.mp hbW1).1
  have haNotBan : aNew ∉ bannedSet := (Finset.mem_sdiff.mp haU1).2
  have hbNotBan : bNew ∉ bannedSet := (Finset.mem_sdiff.mp hbW1).2
  refine ⟨aNew, bNew, j, haU', hbW', ?_, ?_⟩
  · intro j'
    constructor
    · intro hEq
      by_contra hNe
      apply hbNotBad
      refine Finset.mem_biUnion.mpr ⟨j', Finset.mem_erase.mpr ⟨hNe, Finset.mem_univ _⟩, ?_⟩
      exact Finset.mem_inter.mpr ⟨hbH, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩⟩
    · intro hjEq
      rw [hjEq]
      have hA : (gridEquiv k s hs).symm aNew j = c := (Finset.mem_filter.mp haH).2
      have hB : (gridEquiv k s hs).symm bNew j = c := (Finset.mem_filter.mp hbH).2
      exact hA.trans hB.symm
  · intro i j'
    have hDisjA : ∀ p, (gridEquiv k s hs).symm (sysPrev.a i) j' = (gridEquiv k s hs).symm p j' →
        p ∈ bannedSet := by
      intro p hp
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j',
        Finset.mem_univ _, Finset.mem_union_left _ ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.symm⟩
    have hDisjB : ∀ p, (gridEquiv k s hs).symm (sysPrev.b i) j' = (gridEquiv k s hs).symm p j' →
        p ∈ bannedSet := by
      intro p hp
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j',
        Finset.mem_univ _, Finset.mem_union_right _ ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.symm⟩
    exact ⟨fun h => haNotBan (hDisjA _ h), fun h => hbNotBan (hDisjA _ h),
      fun h => haNotBan (hDisjB _ h), fun h => hbNotBan (hDisjB _ h)⟩

/-- **Lemma 13 (Greedy Identity-Matrix Pair Extraction)**: given any `BoxBalancedPartition`
`(A, B)` of `[s]^{k+1}` (`s ≥ hoeffdingMinS k`) and heavy subsets `U' ⊆ A`, `W' ⊆ B`
(`2 * N < card * 3 * 2^k`), there exists an `IdentityPairSystem` of `r = s / pairDivisor k`
pairs inside `U' × W'`. -/
theorem exists_identity_pair_system {k s N : Nat} (hk : 1 ≤ k) (hsMin : hoeffdingMinS k ≤ s)
    {hs : 0 < s} (bp : BoxBalancedPartition k s N hs)
    (U' W' : Finset (Fin (s ^ (k + 1)))) (hUsub : U' ⊆ bp.A) (hWsub : W' ⊆ bp.B)
    (hUHeavy : 2 * N < U'.card * (3 * 2 ^ k)) (hWHeavy : 2 * N < W'.card * (3 * 2 ^ k)) :
    ∃ sys : IdentityPairSystem k s (s / pairDivisor k) hs,
      (∀ t, sys.a t ∈ U') ∧ (∀ t, sys.b t ∈ W') := by
  have hBuild : ∀ m : Nat, m ≤ s / pairDivisor k →
      ∃ sys : IdentityPairSystem k s m hs, (∀ t, sys.a t ∈ U') ∧ (∀ t, sys.b t ∈ W') := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨⟨Fin.elim0, Fin.elim0, Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩,
          fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
    | succ m ih =>
        intro hm
        rcases ih (Nat.le_of_succ_le hm) with ⟨sysP, haP, hbP⟩
        rcases identity_pair_step hk hsMin hs bp U' W' hUsub hWsub hUHeavy hWHeavy hm sysP with
          ⟨aNew, bNew, axNew, haU, hbW, hDiagNew, hFree⟩
        let aNext : Fin (m + 1) → Fin (s ^ (k + 1)) := fun t =>
          if h : t.val < m then sysP.a ⟨t.val, h⟩ else aNew
        let bNext : Fin (m + 1) → Fin (s ^ (k + 1)) := fun t =>
          if h : t.val < m then sysP.b ⟨t.val, h⟩ else bNew
        let axNext : Fin (m + 1) → Fin (k + 1) := fun t =>
          if h : t.val < m then sysP.ax ⟨t.val, h⟩ else axNew
        refine ⟨⟨aNext, bNext, axNext, ?_, ?_⟩, ?_, ?_⟩
        · intro t j
          dsimp only [aNext, bNext, axNext]
          by_cases ht : t.val < m
          · simp only [ht, ↓reduceDIte]
            exact sysP.diag ⟨t.val, ht⟩ j
          · simp only [ht, ↓reduceDIte]
            exact hDiagNew j
        · intro t1 t2 hNe j
          dsimp only [aNext, bNext]
          by_cases h1 : t1.val < m <;> by_cases h2 : t2.val < m
          · simp only [h1, h2, ↓reduceDIte]
            have hFinNe : (⟨t1.val, h1⟩ : Fin m) ≠ ⟨t2.val, h2⟩ := by
              intro h; exact hNe (Fin.ext (congrArg (Fin.val : Fin m → Nat) h))
            exact sysP.offBlock ⟨t1.val, h1⟩ ⟨t2.val, h2⟩ hFinNe j
          · simp only [h1, h2, ↓reduceDIte]
            have hf := hFree ⟨t1.val, h1⟩ j
            exact ⟨hf.1, hf.2.1, hf.2.2.2⟩
          · simp only [h1, h2, ↓reduceDIte]
            have hf := hFree ⟨t2.val, h2⟩ j
            exact ⟨hf.1.symm, hf.2.2.1.symm, hf.2.2.2.symm⟩
          · exfalso
            have ht1 : t1.val = m := by omega
            have ht2 : t2.val = m := by omega
            exact hNe (Fin.ext (ht1.trans ht2.symm))
        · intro t
          dsimp only [aNext]
          split_ifs with h
          · exact haP ⟨t.val, h⟩
          · exact haU
        · intro t
          dsimp only [bNext]
          split_ifs with h
          · exact hbP ⟨t.val, h⟩
          · exact hbW
  exact hBuild (s / pairDivisor k) le_rfl

/-- Substitute Boolean bit vectors `(α, β)` at the endpoints `(sys.a t, sys.b t)` into a
base input `z₀ : BoolInput (s ^ (k + 1))`. -/
noncomputable def substPairs {k s r : Nat} {hs : 0 < s} (sys : IdentityPairSystem k s r hs)
    (z₀ : BoolInput (s ^ (k + 1))) (α β : Fin r → Bool) : BoolInput (s ^ (k + 1)) := fun v =>
  if hA : ∃ t : Fin r, sys.a t = v then α (Classical.choose hA)
  else if hB : ∃ t : Fin r, sys.b t = v then β (Classical.choose hB)
  else z₀ v

/-- Evaluating `substPairs` at `sys.a t` yields `α t`. -/
theorem substPairs_a {k s r : Nat} {hs : 0 < s} (sys : IdentityPairSystem k s r hs)
    (z₀ : BoolInput (s ^ (k + 1))) (α β : Fin r → Bool) (t : Fin r) :
    substPairs sys z₀ α β (sys.a t) = α t := by
  have hEx : ∃ t0 : Fin r, sys.a t0 = sys.a t := ⟨t, rfl⟩
  dsimp only [substPairs]
  simp only [hEx, ↓reduceDIte]
  rw [sys.a_inj (Classical.choose_spec hEx)]

/-- Evaluating `substPairs` at `sys.b t` yields `β t`. -/
theorem substPairs_b {k s r : Nat} {hs : 0 < s} (hk : 1 ≤ k) (sys : IdentityPairSystem k s r hs)
    (z₀ : BoolInput (s ^ (k + 1))) (α β : Fin r → Bool) (t : Fin r) :
    substPairs sys z₀ α β (sys.b t) = β t := by
  have hNotA : ¬ ∃ t0 : Fin r, sys.a t0 = sys.b t := fun ⟨t0, h⟩ => sys.ab_ne hk t0 t h
  have hExB : ∃ t0 : Fin r, sys.b t0 = sys.b t := ⟨t, rfl⟩
  dsimp only [substPairs]
  simp only [hNotA, hExB, ↓reduceDIte]
  rw [sys.b_inj (Classical.choose_spec hExB)]

/-- Evaluating `substPairs` at any coordinate outside `{sys.a t} ∪ {sys.b t}` returns `z₀ v`. -/
theorem substPairs_other {k s r : Nat} {hs : 0 < s} (sys : IdentityPairSystem k s r hs)
    (z₀ : BoolInput (s ^ (k + 1))) (α β : Fin r → Bool) {v : Fin (s ^ (k + 1))}
    (ha : ∀ t, sys.a t ≠ v) (hb : ∀ t, sys.b t ≠ v) :
    substPairs sys z₀ α β v = z₀ v := by
  have hNa : ¬ ∃ t : Fin r, sys.a t = v := fun ⟨t, h⟩ => ha t h
  have hNb : ¬ ∃ t : Fin r, sys.b t = v := fun ⟨t, h⟩ => hb t h
  dsimp only [substPairs]
  simp only [hNa, hNb, ↓reduceDIte]

/-- **Diagonal Hyperplanar Decomposition on an Identity-Pair System**: for any fixed base
vector `z₀`, `hspForm q k s hs (substPairs sys z₀ α β)` splits into `f α + g β + ∑ t, 2 * α_t * β_t`
in `ZMod q`. -/
theorem hspForm_substPairs_decomp {q k s r : Nat} (hk : 1 ≤ k) {hs : 0 < s}
    (sys : IdentityPairSystem k s r hs) (z₀ : BoolInput (s ^ (k + 1))) :
    ∃ f g : (Fin r → Bool) → ZMod q, ∀ α β : Fin r → Bool,
      hspForm q k s hs (substPairs sys z₀ α β) =
        f α + g β + Finset.univ.sum (fun t =>
          (2 : ZMod q) * (if α t then 1 else 0) * (if β t then 1 else 0)) := by
  classical
  let pairedHP : Fin r → Fin (k + 1) × Fin s := fun t =>
    (sys.ax t, (gridEquiv k s hs).symm (sys.a t) (sys.ax t))
  have hPairedInj : Function.Injective pairedHP := by
    intro t1 t2 hEq
    by_contra hNe
    have hAx : sys.ax t1 = sys.ax t2 := (Prod.mk.inj hEq).1
    have hC : (gridEquiv k s hs).symm (sys.a t1) (sys.ax t1) =
        (gridEquiv k s hs).symm (sys.a t2) (sys.ax t2) := (Prod.mk.inj hEq).2
    rw [← hAx] at hC
    exact (sys.offBlock t1 t2 hNe (sys.ax t1)).1 hC
  let PairHPs : Finset (Fin (k + 1) × Fin s) := Finset.univ.image pairedHP
  let OnlyAHPs : Finset (Fin (k + 1) × Fin s) :=
    (Finset.univ \ PairHPs).filter fun p => ∃ t, sys.a t ∈ gridHyperplane hs p.1 p.2
  let RestHPs : Finset (Fin (k + 1) × Fin s) :=
    (Finset.univ \ PairHPs).filter fun p => ¬ ∃ t, sys.a t ∈ gridHyperplane hs p.1 p.2
  have hPairDisj : ∀ t : Fin r,
      sys.a t ∈ gridHyperplane hs (pairedHP t).1 (pairedHP t).2 ∧
      sys.b t ∈ gridHyperplane hs (pairedHP t).1 (pairedHP t).2 ∧
      (∀ t' : Fin r, t' ≠ t →
        sys.a t' ∉ gridHyperplane hs (pairedHP t).1 (pairedHP t).2 ∧
        sys.b t' ∉ gridHyperplane hs (pairedHP t).1 (pairedHP t).2) := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · simp [gridHyperplane, pairedHP]
    · simp only [gridHyperplane, Finset.mem_filter, Finset.mem_univ, true_and, pairedHP]
      exact ((sys.diag t (sys.ax t)).mpr rfl).symm
    · intro t' hNe
      have hOff := sys.offBlock t' t hNe (sys.ax t)
      simp only [gridHyperplane, Finset.mem_filter, Finset.mem_univ, true_and, pairedHP]
      refine ⟨hOff.1, ?_⟩
      intro hb
      have hAt : (gridEquiv k s hs).symm (sys.b t) (sys.ax t) =
          (gridEquiv k s hs).symm (sys.a t) (sys.ax t) :=
        ((sys.diag t (sys.ax t)).mpr rfl).symm
      exact hOff.2.2 (hb.trans hAt.symm)
  have hNoBothOff : ∀ p ∈ Finset.univ \ PairHPs, ∀ t1 t2 : Fin r,
      sys.a t1 ∈ gridHyperplane hs p.1 p.2 → sys.b t2 ∈ gridHyperplane hs p.1 p.2 → False := by
    intro p hp t1 t2 ha hb
    have hSameT : t1 = t2 := by
      by_contra hNe
      have hOff := (sys.offBlock t1 t2 hNe p.1).2.1
      have haE := (Finset.mem_filter.mp ha).2
      have hbE := (Finset.mem_filter.mp hb).2
      exact hOff (haE.trans hbE.symm)
    subst hSameT
    have haE := (Finset.mem_filter.mp ha).2
    have hbE := (Finset.mem_filter.mp hb).2
    have hAx : p.1 = sys.ax t1 := (sys.diag t1 p.1).mp (haE.trans hbE.symm)
    have hpEq : p = pairedHP t1 :=
      Prod.ext hAx (by simp [pairedHP, ← hAx, haE])
    have hNotIn : p ∉ PairHPs := (Finset.mem_sdiff.mp hp).2
    exact hNotIn (Finset.mem_image.mpr ⟨t1, Finset.mem_univ _, hpEq.symm⟩)
  let pairConst : Fin r → ZMod q := fun t =>
    ((gridHyperplane hs (pairedHP t).1 (pairedHP t).2 \ {sys.a t, sys.b t}).sum
      fun v => if z₀ v then (1 : ZMod q) else 0)
  let f : (Fin r → Bool) → ZMod q := fun α =>
    OnlyAHPs.sum (fun p => (hyperplaneSum q k s hs (substPairs sys z₀ α (fun _ => false)) p.1 p.2) ^ 2) +
    Finset.univ.sum (fun t : Fin r =>
      (pairConst t) ^ 2 + 2 * pairConst t * (if α t then 1 else 0) +
        (if α t then (1 : ZMod q) else 0) ^ 2)
  let g : (Fin r → Bool) → ZMod q := fun β =>
    RestHPs.sum (fun p => (hyperplaneSum q k s hs (substPairs sys z₀ (fun _ => false) β) p.1 p.2) ^ 2) +
    Finset.univ.sum (fun t : Fin r =>
      2 * pairConst t * (if β t then 1 else 0) + (if β t then (1 : ZMod q) else 0) ^ 2)
  refine ⟨f, g, fun α β => ?_⟩
  have hFormProd : hspForm q k s hs (substPairs sys z₀ α β) =
      (Finset.univ : Finset (Fin (k + 1) × Fin s)).sum (fun p =>
        (hyperplaneSum q k s hs (substPairs sys z₀ α β) p.1 p.2) ^ 2) := by
    dsimp only [hspForm, hspDirectionSum]
    rw [Fintype.sum_prod_type]
  rw [hFormProd]
  have hSplit1 := Finset.sum_sdiff (Finset.subset_univ PairHPs)
    (f := fun p : Fin (k + 1) × Fin s =>
      (hyperplaneSum q k s hs (substPairs sys z₀ α β) p.1 p.2) ^ 2)
  have hSplit2 := Finset.sum_filter_add_sum_filter_not (Finset.univ \ PairHPs)
    (fun p : Fin (k + 1) × Fin s => ∃ t, sys.a t ∈ gridHyperplane hs p.1 p.2)
    (fun p => (hyperplaneSum q k s hs (substPairs sys z₀ α β) p.1 p.2) ^ 2)
  have hOnlyA : OnlyAHPs.sum (fun p =>
      (hyperplaneSum q k s hs (substPairs sys z₀ α β) p.1 p.2) ^ 2) =
      OnlyAHPs.sum (fun p =>
        (hyperplaneSum q k s hs (substPairs sys z₀ α (fun _ => false)) p.1 p.2) ^ 2) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    rw [hyperplaneSum_eq_gridHyperplane, hyperplaneSum_eq_gridHyperplane]
    refine Finset.sum_congr rfl fun v hv => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpSdiff, ⟨t1, ht1⟩⟩
    by_cases hBv : ∃ t2 : Fin r, sys.b t2 = v
    · exfalso
      rcases hBv with ⟨t2, rfl⟩
      exact hNoBothOff p hpSdiff t1 t2 ht1 hv
    · have hEqBool : substPairs sys z₀ α β v = substPairs sys z₀ α (fun _ => false) v := by
        dsimp only [substPairs]
        by_cases hA : ∃ t : Fin r, sys.a t = v
        · simp only [hA, ↓reduceDIte]
        · have hNotB : ¬ ∃ t : Fin r, sys.b t = v := hBv
          simp only [hA, hNotB, ↓reduceDIte]
      rw [hEqBool]
  have hRest : RestHPs.sum (fun p =>
      (hyperplaneSum q k s hs (substPairs sys z₀ α β) p.1 p.2) ^ 2) =
      RestHPs.sum (fun p =>
        (hyperplaneSum q k s hs (substPairs sys z₀ (fun _ => false) β) p.1 p.2) ^ 2) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    rw [hyperplaneSum_eq_gridHyperplane, hyperplaneSum_eq_gridHyperplane]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hNotA : ¬ ∃ t : Fin r, sys.a t = v := fun ⟨t, ht⟩ =>
      (Finset.mem_filter.mp hp).2 ⟨t, ht ▸ hv⟩
    have hEqBool : substPairs sys z₀ α β v = substPairs sys z₀ (fun _ => false) β v := by
      dsimp only [substPairs]
      simp only [hNotA, ↓reduceDIte]
    rw [hEqBool]
  have hPairs : PairHPs.sum (fun p =>
      (hyperplaneSum q k s hs (substPairs sys z₀ α β) p.1 p.2) ^ 2) =
      Finset.univ.sum (fun t : Fin r =>
        (pairConst t + (if α t then (1 : ZMod q) else 0) + (if β t then 1 else 0)) ^ 2) := by
    dsimp only [PairHPs]
    rw [Finset.sum_image (fun t1 _ t2 _ h => hPairedInj h)]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    rw [hyperplaneSum_eq_gridHyperplane]
    rcases hPairDisj t with ⟨haH, hbH, hNotOthers⟩
    let H := gridHyperplane hs (pairedHP t).1 (pairedHP t).2
    have hSub : ({sys.a t, sys.b t} : Finset (Fin (s ^ (k + 1)))) ⊆ H := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    have hSumSplit := Finset.sum_sdiff hSub
      (f := fun v => if substPairs sys z₀ α β v then (1 : ZMod q) else 0)
    have hPairSum : ({sys.a t, sys.b t} : Finset (Fin (s ^ (k + 1)))).sum
        (fun v => if substPairs sys z₀ α β v then (1 : ZMod q) else 0) =
        (if α t then (1 : ZMod q) else 0) + (if β t then 1 else 0) := by
      rw [Finset.sum_pair (sys.ab_ne hk t t), substPairs_a, substPairs_b hk]
    have hConstSum : (H \ {sys.a t, sys.b t}).sum
        (fun v => if substPairs sys z₀ α β v then (1 : ZMod q) else 0) = pairConst t := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rcases Finset.mem_sdiff.mp hv with ⟨hvH, hvNotAB⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvNotAB
      have haAll : ∀ t', sys.a t' ≠ v := by
        intro t' hEq
        by_cases ht' : t' = t
        · subst ht'; exact hvNotAB.1 hEq.symm
        · exact (hNotOthers t' ht').1 (hEq ▸ hvH)
      have hbAll : ∀ t', sys.b t' ≠ v := by
        intro t' hEq
        by_cases ht' : t' = t
        · subst ht'; exact hvNotAB.2 hEq.symm
        · exact (hNotOthers t' ht').2 (hEq ▸ hvH)
      rw [substPairs_other sys z₀ α β haAll hbAll]
    rw [← hSumSplit, hConstSum, hPairSum]
    ring
  have hAlg : Finset.univ.sum (fun t : Fin r =>
      (pairConst t + (if α t then (1 : ZMod q) else 0) + (if β t then 1 else 0)) ^ 2) =
      Finset.univ.sum (fun t : Fin r =>
        (pairConst t) ^ 2 + 2 * pairConst t * (if α t then 1 else 0) +
          (if α t then (1 : ZMod q) else 0) ^ 2) +
      Finset.univ.sum (fun t : Fin r =>
        2 * pairConst t * (if β t then 1 else 0) + (if β t then (1 : ZMod q) else 0) ^ 2) +
      Finset.univ.sum (fun t : Fin r =>
        (2 : ZMod q) * (if α t then 1 else 0) * (if β t then 1 else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [← hSplit1, ← hSplit2, hOnlyA, hRest, hPairs, hAlg]
  dsimp only [f, g]
  ring

/-- Canonical bijection splitting `BoolInput (s ^ (k + 1))` into fixed coordinates `C` outside
an `IdentityPairSystem` and Boolean endpoint assignments `(α, β) : (Fin r → Bool) × (Fin r → Bool)`. -/
noncomputable def substPairsEquiv {k s r : Nat} (hk : 1 ≤ k) {hs : 0 < s}
    (sys : IdentityPairSystem k s r hs) :
    ((↥(Finset.univ \ (Finset.univ.image sys.a ∪ Finset.univ.image sys.b)) → Bool) ×
      ((Fin r → Bool) × (Fin r → Bool))) ≃ BoolInput (s ^ (k + 1)) where
  toFun p :=
    let z₀ : BoolInput (s ^ (k + 1)) := fun v =>
      if h : v ∈ Finset.univ \ (Finset.univ.image sys.a ∪ Finset.univ.image sys.b) then
        p.1 ⟨v, h⟩
      else false
    substPairs sys z₀ p.2.1 p.2.2
  invFun x :=
    (fun v => x v.val, (fun t => x (sys.a t), fun t => x (sys.b t)))
  left_inv p := by
    rcases p with ⟨zC, α, β⟩
    let z₀ : BoolInput (s ^ (k + 1)) := fun v =>
      if h : v ∈ Finset.univ \ (Finset.univ.image sys.a ∪ Finset.univ.image sys.b) then zC ⟨v, h⟩ else false
    refine Prod.ext (funext fun v => ?_) (Prod.ext (funext fun v => ?_) (funext fun v => ?_))
    · have ha : ∀ t, sys.a t ≠ v.val := fun t h => by
        have hv := (Finset.mem_sdiff.mp v.2).2
        exact hv (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩))
      have hb : ∀ t, sys.b t ≠ v.val := fun t h => by
        have hv := (Finset.mem_sdiff.mp v.2).2
        exact hv (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩))
      change substPairs sys z₀ α β v.val = zC v
      rw [substPairs_other sys z₀ α β ha hb]
      dsimp only [z₀]
      exact dite_eq_left_of_eq_true (eq_true v.2)
    · change substPairs sys z₀ α β (sys.a v) = α v
      exact substPairs_a sys z₀ α β v
    · change substPairs sys z₀ α β (sys.b v) = β v
      exact substPairs_b hk sys z₀ α β v
  right_inv x := by
    funext v
    by_cases hv : v ∈ Finset.univ \ (Finset.univ.image sys.a ∪ Finset.univ.image sys.b)
    · have ha : ∀ t, sys.a t ≠ v := fun t h =>
        (Finset.mem_sdiff.mp hv).2
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩))
      have hb : ∀ t, sys.b t ≠ v := fun t h =>
        (Finset.mem_sdiff.mp hv).2
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩))
      change substPairs sys _ _ _ v = x v
      rw [substPairs_other sys _ _ _ ha hb]
      simp [hv]
    · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_image,
        true_and, not_not] at hv
      rcases hv with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact substPairs_a sys _ _ _ t
      · exact substPairs_b hk sys _ _ _ t

/-- Algebraic reduction `(3 / 4 : ℚ) ^ r ≤ 1 / (2 : ℚ) ^ (r / 3)` via `(4 / 3)^3 = 64 / 27 ≥ 2`. -/
theorem two_pow_div3_le_four_thirds_pow (r : Nat) :
    (2 : ℚ) ^ (r / 3) ≤ (4 / 3 : ℚ) ^ r := by
  have hBase : (2 : ℚ) ≤ (4 / 3 : ℚ) ^ 3 := by norm_num
  have h1 : (2 : ℚ) ^ (r / 3) ≤ ((4 / 3 : ℚ) ^ 3) ^ (r / 3) :=
    pow_le_pow_left₀ (by norm_num) hBase _
  have h2 : ((4 / 3 : ℚ) ^ 3) ^ (r / 3) = (4 / 3 : ℚ) ^ (3 * (r / 3)) := by rw [← pow_mul]
  have h3 : (4 / 3 : ℚ) ^ (3 * (r / 3)) ≤ (4 / 3 : ℚ) ^ r :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact le_trans h1 (le_trans (le_of_eq h2) h3)

/-- The complement of all `2 * r` endpoints of an `IdentityPairSystem` has exactly
`s ^ (k + 1) - 2 * r` coordinates. -/
theorem IdentityPairSystem.card_compl {k s r : Nat} {hs : 0 < s} (hk : 1 ≤ k)
    (sys : IdentityPairSystem k s r hs) :
    (Finset.univ \ (Finset.univ.image sys.a ∪ Finset.univ.image sys.b)).card + 2 * r =
      s ^ (k + 1) := by
  have hDisj : Disjoint (Finset.univ.image sys.a) (Finset.univ.image sys.b) := by
    rw [Finset.disjoint_left]
    intro v hva hvb
    rcases Finset.mem_image.mp hva with ⟨t1, _, rfl⟩
    rcases Finset.mem_image.mp hvb with ⟨t2, _, hEq⟩
    exact sys.ab_ne hk t1 t2 hEq.symm
  have hPCard : (Finset.univ.image sys.a ∪ Finset.univ.image sys.b).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injective _ sys.a_inj,
      Finset.card_image_of_injective _ sys.b_inj, Finset.card_univ, Fintype.card_fin]
    ring
  have hEq := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (Finset.univ.image sys.a ∪ Finset.univ.image sys.b))
  simpa [hPCard, Fintype.card_fin] using hEq

private theorem box_balanced_self_pairs {k s : Nat} (hk : 1 ≤ k) (hsMin : hoeffdingMinS k ≤ s)
    (hs : 0 < s) :
    ∃ sys : IdentityPairSystem k s (s / pairDivisor k) hs,
      (Finset.univ \ (Finset.univ.image sys.a ∪ Finset.univ.image sys.b)).card +
        2 * (s / pairDivisor k) = s ^ (k + 1) := by
  classical
  rcases exists_box_balanced_partition k s hk hsMin with ⟨N, ⟨bp⟩⟩
  have hNPos : 0 < N := by
    have hExp : 2 ^ (k + 6) ≤ (2 ^ (k + 5) - 1) * s ^ (k + 1) := by
      have hS1 : 2 ^ (k + 6) ≤ s ^ (k + 1) := by
        have h1 : 2 ^ (k + 6) ≤ hoeffdingMinS k := by
          dsimp only [hoeffdingMinS]
          exact le_trans (Nat.pow_le_pow_right (by decide) (by omega))
            (Nat.le_mul_of_pos_left _ (by omega))
        exact le_trans (le_trans h1 hsMin) (Nat.le_self_pow (by omega) s)
      have h31 : 1 ≤ 2 ^ (k + 5) - 1 := by
        have : 2 ^ 6 ≤ 2 ^ (k + 5) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hMul := Nat.mul_le_mul h31 hS1
      rw [one_mul] at hMul
      exact hMul
    exact lt_of_lt_of_le (Nat.div_pos hExp (Nat.pow_pos (by decide))) bp.hNGe
  have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 2 > 0) hk
  have hHeavyA : 2 * N < bp.A.card * (3 * 2 ^ k) := by rw [bp.hCardA]; nlinarith
  have hHeavyB : 2 * N < bp.B.card * (3 * 2 ^ k) := by rw [bp.hCardB]; nlinarith
  rcases exists_identity_pair_system (hs := hs) hk hsMin bp bp.A bp.B (Finset.Subset.refl _)
      (Finset.Subset.refl _) hHeavyA hHeavyB with ⟨sys, _, _⟩
  exact ⟨sys, sys.card_compl hk⟩

private theorem card_filter_equiv_prod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α × β ≃ γ) (P : γ → Bool) :
    (Finset.univ.filter fun x => P x = true).card =
      (Finset.univ : Finset α).sum (fun a =>
        (Finset.univ.filter fun b => P (e (a, b)) = true).card) := by
  have hBij : (Finset.univ.filter fun x => P x = true).card =
      ((Finset.univ : Finset (α × β)).filter fun p => P (e p) = true).card := by
    refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply] at hx ⊢
      exact hx
    · intro x1 _ x2 _ hEq; exact e.symm.injective hEq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply p⟩
      simpa [e.apply_symm_apply] using hp
  rw [hBij]
  have hL : ((Finset.univ : Finset (α × β)).filter fun p => P (e p) = true).card =
      (Finset.univ : Finset (α × β)).sum (fun p => if P (e p) = true then 1 else 0) := by
    rw [Finset.card_filter]
  rw [hL, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

private theorem hsp_fiber_bound {r : Nat} (hr : 24 ≤ r) (f g : (Fin r → Bool) → ZMod 3)
    (P : (Fin r → Bool) × (Fin r → Bool) → Bool)
    (hDecomp : ∀ α β : Fin r → Bool, P (α, β) = true ↔
      f α + g β + Finset.univ.sum (fun t =>
        (2 : ZMod 3) * (if α t then 1 else 0) * (if β t then 1 else 0)) = 0) :
    2 ^ (2 * r) ≤ 6 * ((Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).filter
      fun p => P p = true).card := by
  classical
  let U := (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool)))
  let N₀ : ℚ := ((U.filter fun p => P p = true).card : ℚ)
  let w : Fin r → ZMod 3 := fun _ => 2
  have hw : ∀ t, w t ≠ 0 := fun _ => by decide
  let S_char : ZMod 3 → EisensteinQ := fun c =>
    (Finset.univ : Finset (Fin r → Bool)).sum fun α =>
      (Finset.univ : Finset (Fin r → Bool)).sum fun β =>
        chi3 (c * (f α + g β + Finset.univ.sum fun t =>
          w t * (if α t then 1 else 0) * (if β t then 1 else 0)))
  have hIdSum : EisensteinQ.ofRat (3 * N₀) = EisensteinQ.ofRat ((4 : ℚ) ^ r) + S_char 1 + S_char 2 := by
    have hRatSum : ∀ {ι : Type} (s : Finset ι) (q : ι → ℚ),
        EisensteinQ.ofRat (s.sum q) = s.sum (fun x => EisensteinQ.ofRat (q x)) := by
      intro ι s q
      induction s using Finset.induction_on with
      | empty => exact EisensteinQ.ofRat_zero
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, EisensteinQ.ofRat_add, ih]
    have hLHS : EisensteinQ.ofRat (3 * N₀) =
        (Finset.univ : Finset (Fin r → Bool)).sum fun α =>
          (Finset.univ : Finset (Fin r → Bool)).sum fun β =>
            EisensteinQ.ofRat (if P (α, β) = true then (3 : ℚ) else 0) := by
      have h3N : 3 * N₀ = (Finset.univ : Finset (Fin r → Bool)).sum fun α =>
          (Finset.univ : Finset (Fin r → Bool)).sum fun β =>
            if P (α, β) = true then (3 : ℚ) else 0 := by
        dsimp only [N₀, U]
        rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by split_ifs <;> norm_num
      have hOuter := hRatSum (Finset.univ : Finset (Fin r → Bool)) fun α =>
        (Finset.univ : Finset (Fin r → Bool)).sum fun β =>
          if P (α, β) = true then (3 : ℚ) else 0
      rw [h3N, hOuter]
      refine Finset.sum_congr rfl fun α _ => hRatSum Finset.univ _
    have hInd : ∀ α β : Fin r → Bool,
        EisensteinQ.ofRat (if P (α, β) = true then (3 : ℚ) else 0) =
        (Finset.univ : Finset (ZMod 3)).sum fun c =>
          chi3 (c * (f α + g β + Finset.univ.sum fun t =>
            w t * (if α t then 1 else 0) * (if β t then 1 else 0))) := by
      intro α β
      have hChi := (chi3_zero_indicator (f α + g β + Finset.univ.sum fun t =>
        w t * (if α t then 1 else 0) * (if β t then 1 else 0))).symm
      by_cases hP : P (α, β) = true
      · have hZ := (hDecomp α β).mp hP
        change (f α + g β + Finset.univ.sum fun t =>
          w t * (if α t then 1 else 0) * (if β t then 1 else 0)) = 0 at hZ
        simp only [hP, ↓reduceIte, hZ] at hChi ⊢
        exact hChi
      · have hNZ : f α + g β + Finset.univ.sum (fun t =>
            w t * (if α t then 1 else 0) * (if β t then 1 else 0)) ≠ 0 := by
          intro hZ
          apply hP
          exact (hDecomp α β).mpr hZ
        simp only [hP, Bool.false_eq_true, ↓reduceIte, hNZ] at hChi ⊢
        exact (EisensteinQ.ofRat_zero.trans hChi).symm |>.symm
    rw [hLHS]
    simp_rw [hInd]
    have hWait : (Finset.univ : Finset (Fin r → Bool)).sum (fun α =>
        (Finset.univ : Finset (Fin r → Bool)).sum fun β =>
          (Finset.univ : Finset (ZMod 3)).sum fun c => chi3 (c * (f α + g β + Finset.univ.sum fun t =>
            w t * (if α t then 1 else 0) * (if β t then 1 else 0)))) =
        (Finset.univ : Finset (ZMod 3)).sum fun c => S_char c := by
      calc
        _ = (Finset.univ : Finset (Fin r → Bool)).sum (fun α =>
              (Finset.univ : Finset (ZMod 3)).sum fun c =>
                (Finset.univ : Finset (Fin r → Bool)).sum fun β =>
                  chi3 (c * (f α + g β + Finset.univ.sum fun t =>
                    w t * (if α t then 1 else 0) * (if β t then 1 else 0)))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = (Finset.univ : Finset (ZMod 3)).sum fun c => S_char c := by
              rw [Finset.sum_comm]
    rw [hWait, sum_zmod3]
    have h0 : S_char 0 = EisensteinQ.ofRat ((4 : ℚ) ^ r) := by
      dsimp only [S_char]
      have hOne : ∀ α β : Fin r → Bool, chi3 (0 * (f α + g β + Finset.univ.sum fun t =>
          w t * (if α t then 1 else 0) * (if β t then 1 else 0))) = 1 := fun _ _ => by simp [chi3]
      simp_rw [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_mul, ← EisensteinQ.ofRat_natCast]
      congr 1
      push_cast; rw [← mul_pow]; norm_num
    rw [h0]
  have hRe := congrArg EisensteinQ.rePart hIdSum
  rw [EisensteinQ.rePart_ofRat, EisensteinQ.rePart_add, EisensteinQ.rePart_add,
    EisensteinQ.rePart_ofRat] at hRe
  have hBoundC : ∀ c : ZMod 3, c ≠ 0 → (S_char c).rePart ^ 2 ≤ (12 : ℚ) ^ r := fun c hc => by
    have hL := lindsey_zmod3_single c hc w hw Finset.univ Finset.univ f g
    have hUCard : ((Finset.univ : Finset (Fin r → Bool)).card : ℚ) = (2 : ℚ) ^ r := by
      simp [Fintype.card_bool]
    rw [hUCard, show (2 : ℚ) ^ r * (2 : ℚ) ^ r * (3 : ℚ) ^ r = (12 : ℚ) ^ r by
      rw [← mul_pow, ← mul_pow]; norm_num] at hL
    exact le_trans (EisensteinQ.rePart_sq_le_normSq _) hL
  have hB1 := hBoundC 1 (by decide)
  have hB2 := hBoundC 2 (by decide)
  have hSumSq : ((S_char 1).rePart + (S_char 2).rePart) ^ 2 ≤ 4 * (12 : ℚ) ^ r := by
    nlinarith [sq_nonneg ((S_char 1).rePart - (S_char 2).rePart)]
  have hPowSmall : 4 * (12 : ℚ) ^ r ≤ ((1 / 2 : ℚ) * (4 : ℚ) ^ r) ^ 2 := by
    have h34 : (3 / 4 : ℚ) ^ r ≤ (1 / 16 : ℚ) := by
      have hStep : (3 / 4 : ℚ) ^ 3 ≤ (1 / 2 : ℚ) := by norm_num
      have hPow : (3 / 4 : ℚ) ^ r ≤ ((3 / 4 : ℚ) ^ 3) ^ (r / 3) := by
        have := pow_le_pow_of_le_one (by norm_num) (by norm_num : (3 / 4 : ℚ) ≤ 1)
          (show 3 * (r / 3) ≤ r by omega)
        rwa [pow_mul] at this
      have h8 : r / 3 ≥ 8 := by omega
      calc
        (3 / 4 : ℚ) ^ r ≤ ((3 / 4 : ℚ) ^ 3) ^ (r / 3) := hPow
        _ ≤ (1 / 2 : ℚ) ^ (r / 3) := pow_le_pow_left₀ (by positivity) hStep _
        _ ≤ (1 / 2 : ℚ) ^ 8 := pow_le_pow_of_le_one (by positivity) (by norm_num) h8
        _ ≤ 1 / 16 := by norm_num
    have h4Mul : ((1 / 2 : ℚ) * (4 : ℚ) ^ r) ^ 2 = (1 / 4 : ℚ) * (16 : ℚ) ^ r := by
      rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
    have h12 : (12 : ℚ) ^ r = (3 / 4 : ℚ) ^ r * (16 : ℚ) ^ r := by
      rw [← mul_pow]; norm_num
    rw [h4Mul, h12]
    have hPos16 : (0 : ℚ) ≤ (16 : ℚ) ^ r := by positivity
    nlinarith
  have hAbs : -((1 / 2 : ℚ) * (4 : ℚ) ^ r) ≤ (S_char 1).rePart + (S_char 2).rePart := by
    have hSq : ((S_char 1).rePart + (S_char 2).rePart) ^ 2 ≤ ((1 / 2 : ℚ) * (4 : ℚ) ^ r) ^ 2 :=
      le_trans hSumSq hPowSmall
    have hPosHalf : (0 : ℚ) ≤ (1 / 2 : ℚ) * (4 : ℚ) ^ r := by positivity
    nlinarith [sq_nonneg (((S_char 1).rePart + (S_char 2).rePart) + (1 / 2 : ℚ) * (4 : ℚ) ^ r)]
  have hNQ : (4 : ℚ) ^ r ≤ 6 * N₀ := by linarith
  have h4Eq : ((2 ^ (2 * r) : Nat) : ℚ) = (4 : ℚ) ^ r := by
    push_cast; rw [pow_mul]; norm_num
  rw [← h4Eq] at hNQ
  dsimp only [N₀, U] at hNQ
  exact_mod_cast hNQ

/-- Global acceptance lower bound for `HSP_3^{k+1}`: at least `1 / 6` of `[s]^{k+1}` inputs
satisfy `HSP 3 k s hs x = true` whenever `s ≥ hoeffdingMinS k` and `24 ≤ s / pairDivisor k`. -/
theorem hsp_global_accept_lower_bound {k s : Nat} (hk : 1 ≤ k) (hsMin : hoeffdingMinS k ≤ s)
    (hr : 24 ≤ s / pairDivisor k) (hs : 0 < s) :
    2 ^ (s ^ (k + 1)) ≤
      6 * (Finset.univ.filter fun x : BoolInput (s ^ (k + 1)) => HSP 3 k s hs x = true).card := by
  classical
  rcases box_balanced_self_pairs hk hsMin hs with ⟨sys, hCardSet⟩
  let r := s / pairDivisor k
  let e := substPairsEquiv hk sys
  let C_pairs := Finset.univ \ (Finset.univ.image sys.a ∪ Finset.univ.image sys.b)
  have hAccCount : (Finset.univ.filter fun x : BoolInput (s ^ (k + 1)) => HSP 3 k s hs x = true).card =
      (Finset.univ : Finset (↥C_pairs → Bool)).sum (fun zC =>
        ((Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).filter (fun p =>
          HSP 3 k s hs (e (zC, p)) = true)).card) :=
    card_filter_equiv_prod e (HSP 3 k s hs)
  have hFiberGe : ∀ zC : ↥C_pairs → Bool,
      2 ^ (2 * r) ≤ 6 * ((Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).filter
        fun p => HSP 3 k s hs (e (zC, p)) = true).card := by
    intro zC
    let z₀ : BoolInput (s ^ (k + 1)) := fun v => if h : v ∈ C_pairs then zC ⟨v, h⟩ else false
    rcases hspForm_substPairs_decomp (q := 3) hk sys z₀ with ⟨f, g, hDecomp⟩
    have hEquivP : ∀ α β : Fin r → Bool,
        (HSP 3 k s hs (e (zC, (α, β))) = true) ↔
        (f α + g β + Finset.univ.sum (fun t =>
          (2 : ZMod 3) * (if α t then 1 else 0) * (if β t then 1 else 0)) = 0) := by
      intro α β
      have hSub : e (zC, (α, β)) = substPairs sys z₀ α β := rfl
      simp only [HSP, decide_eq_true_eq, hSub]
      exact Iff.trans (by rw [hDecomp α β]) Iff.rfl
    exact hsp_fiber_bound hr f g (fun p => HSP 3 k s hs (e (zC, p))) hEquivP
  have hSumFib : (2 ^ C_pairs.card : Nat) * 2 ^ (2 * r) ≤
      6 * (Finset.univ.filter fun x : BoolInput (s ^ (k + 1)) => HSP 3 k s hs x = true).card := by
    rw [hAccCount, Finset.mul_sum]
    calc
      (2 ^ C_pairs.card : Nat) * 2 ^ (2 * r)
          = (Finset.univ : Finset (↥C_pairs → Bool)).sum (fun _ => 2 ^ (2 * r)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_coe, Nat.nsmul_eq_mul]
      _ ≤ (Finset.univ : Finset (↥C_pairs → Bool)).sum (fun zC =>
            6 * ((Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).filter
              fun p => HSP 3 k s hs (e (zC, p)) = true).card) :=
            Finset.sum_le_sum fun zC _ => hFiberGe zC
  rwa [← Nat.pow_add, hCardSet] at hSumFib

/-- Substitutes independent `(αL, βL)` and `(αR, βR)` pair assignments into left and right
`[s]^{k+1}` blocks of a `CHSP` input `z₀ : BoolInput (2 * s ^ (k + 1))`. -/
noncomputable def substPairsTwo {k s rL rR : Nat} {hs : 0 < s}
    (sysL : IdentityPairSystem k s rL hs) (sysR : IdentityPairSystem k s rR hs)
    (z₀ : BoolInput (2 * s ^ (k + 1))) (α : (Fin rL → Bool) × (Fin rR → Bool))
    (β : (Fin rL → Bool) × (Fin rR → Bool)) : BoolInput (2 * s ^ (k + 1)) := fun i =>
  if h : i.val < s ^ (k + 1) then
    substPairs sysL (chspLeft z₀) α.1 β.1 ⟨i.val, h⟩
  else
    substPairs sysR (chspRight z₀) α.2 β.2 ⟨i.val - s ^ (k + 1), by omega⟩

/-- Left block restriction of `substPairsTwo` equals `substPairs sysL (chspLeft z₀)`. -/
theorem chspLeft_substPairsTwo {k s rL rR : Nat} {hs : 0 < s}
    (sysL : IdentityPairSystem k s rL hs) (sysR : IdentityPairSystem k s rR hs)
    (z₀ : BoolInput (2 * s ^ (k + 1))) (α : (Fin rL → Bool) × (Fin rR → Bool))
    (β : (Fin rL → Bool) × (Fin rR → Bool)) :
    chspLeft (substPairsTwo sysL sysR z₀ α β) = substPairs sysL (chspLeft z₀) α.1 β.1 := by
  funext i
  dsimp only [chspLeft, substPairsTwo]
  simp [i.isLt]

/-- Right block restriction of `substPairsTwo` equals `substPairs sysR (chspRight z₀)`. -/
theorem chspRight_substPairsTwo {k s rL rR : Nat} {hs : 0 < s}
    (sysL : IdentityPairSystem k s rL hs) (sysR : IdentityPairSystem k s rR hs)
    (z₀ : BoolInput (2 * s ^ (k + 1))) (α : (Fin rL → Bool) × (Fin rR → Bool))
    (β : (Fin rL → Bool) × (Fin rR → Bool)) :
    chspRight (substPairsTwo sysL sysR z₀ α β) = substPairs sysR (chspRight z₀) α.2 β.2 := by
  funext i
  dsimp only [chspRight, substPairsTwo]
  have hNot : ¬ s ^ (k + 1) + i.val < s ^ (k + 1) := by omega
  simp only [hNot, ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem rat_sq_le_ninth_bound (c n : ℚ) (hn : 0 ≤ n)
    (h : (c - 4 / 9 * n) ^ 2 ≤ (1 / 9 * n) ^ 2) :
    n ≤ 3 * c ∧ c ≤ 5 / 9 * n := by
  refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (c - 4 / 9 * n + 1 / 9 * n),
    sq_nonneg (c - 4 / 9 * n - 1 / 9 * n)]

private theorem chsp_zmod3_34_small (r : Nat) (hr : 24 ≤ r) :
    2 * (3 / 4 : ℚ) ^ r ≤ (1 / 81 : ℚ) := by
  have hStep : (3 / 4 : ℚ) ^ 3 ≤ (1 / 2 : ℚ) := by norm_num
  have hPow : (3 / 4 : ℚ) ^ r ≤ ((3 / 4 : ℚ) ^ 3) ^ (r / 3) := by
    have := pow_le_pow_of_le_one (by norm_num) (by norm_num : (3 / 4 : ℚ) ≤ 1)
      (show 3 * (r / 3) ≤ r by omega)
    rwa [pow_mul] at this
  have h8 : 8 ≤ r / 3 := by omega
  have hLe256 : (3 / 4 : ℚ) ^ r ≤ 1 / 256 := by
    calc
      (3 / 4 : ℚ) ^ r ≤ ((3 / 4 : ℚ) ^ 3) ^ (r / 3) := hPow
      _ ≤ (1 / 2 : ℚ) ^ (r / 3) := pow_le_pow_left₀ (by positivity) hStep _
      _ ≤ (1 / 2 : ℚ) ^ 8 := pow_le_pow_of_le_one (by positivity) (by norm_num) h8
      _ = 1 / 256 := by norm_num
  linarith

/-- **Global Balance Theorem for `CHSP_3^{k+1}`**: whenever `s ≥ hoeffdingMinS k` and
`24 ≤ s / pairDivisor k`, `CHSP = true` holds on `(4/9 ± ε)` of the hypercube and both classes
`C₁, C₀` contain at least `1/3` of all `2^(2 * s^(k+1))` inputs. -/
theorem chsp_global_balance {k s : Nat} (hk : 1 ≤ k) (hsMin : hoeffdingMinS k ≤ s)
    (hr : 24 ≤ s / pairDivisor k) (hs : 0 < s) :
    let Nall := (Finset.univ : Finset (BoolInput (2 * s ^ (k + 1)))).card
    let C₁ := Finset.univ.filter fun x : BoolInput (2 * s ^ (k + 1)) => CHSP 3 k s hs x = true
    let C₀ := Finset.univ.filter fun x : BoolInput (2 * s ^ (k + 1)) => CHSP 3 k s hs x = false
    ((C₁.card : ℚ) - (4 / 9 : ℚ) * (Nall : ℚ)) ^ 2 ≤
      2 * (3 / 4 : ℚ) ^ (s / pairDivisor k) * (Nall : ℚ) ^ 2 ∧
    (Nall : ℚ) ≤ 3 * (C₁.card : ℚ) ∧
    (Nall : ℚ) ≤ 3 * (C₀.card : ℚ) := by
  classical
  intro Nall C₁ C₀
  rcases box_balanced_self_pairs hk hsMin hs with ⟨sys, hCardSet⟩
  let r := s / pairDivisor k
  let eL := substPairsEquiv hk sys
  let n1 := s ^ (k + 1)
  let C_pairs := Finset.univ \ (Finset.univ.image sys.a ∪ Finset.univ.image sys.b)
  let eTwo : ((↥C_pairs → Bool) × (↥C_pairs → Bool)) ×
      (((Fin r → Bool) × (Fin r → Bool)) × ((Fin r → Bool) × (Fin r → Bool))) ≃
      BoolInput (2 * s ^ (k + 1)) :=
    { toFun := fun p =>
        fun i => if h : i.val < n1 then eL (p.1.1, (p.2.1.1, p.2.2.1)) ⟨i.val, h⟩
          else eL (p.1.2, (p.2.1.2, p.2.2.2)) ⟨i.val - n1, by omega⟩
      invFun := fun x =>
        let pL := eL.symm (chspLeft x)
        let pR := eL.symm (chspRight x)
        ((pL.1, pR.1), ((pL.2.1, pR.2.1), (pL.2.2, pR.2.2)))
      left_inv := fun ⟨⟨zL, zR⟩, ⟨⟨αL, αR⟩, ⟨βL, βR⟩⟩⟩ => by
        have hCL : chspLeft (fun i => if h : i.val < n1 then
            eL (zL, (αL, βL)) ⟨i.val, h⟩ else eL (zR, (αR, βR)) ⟨i.val - n1, by omega⟩) =
            eL (zL, (αL, βL)) := by
          funext i; simp [chspLeft, n1, i.isLt]
        have hCR : chspRight (fun i => if h : i.val < n1 then
            eL (zL, (αL, βL)) ⟨i.val, h⟩ else eL (zR, (αR, βR)) ⟨i.val - n1, by omega⟩) =
            eL (zR, (αR, βR)) := by
          funext i
          have hNot : ¬ s ^ (k + 1) + i.val < n1 := by dsimp only [n1]; omega
          simp [chspRight, hNot, n1]
        dsimp only
        rw [hCL, hCR, eL.symm_apply_apply, eL.symm_apply_apply]
      right_inv := fun x => by
        funext i
        dsimp only
        by_cases h : i.val < n1
        · simp only [h, ↓reduceDIte, eL.apply_symm_apply, chspLeft]
        · simp only [h, ↓reduceDIte, eL.apply_symm_apply, chspRight]
          congr 1; ext; dsimp only [n1]; omega }
  have hCountC1 : (C₁.card : ℚ) =
      (Finset.univ : Finset ((↥C_pairs → Bool) × (↥C_pairs → Bool))).sum (fun z =>
        (((Finset.univ : Finset (((Fin r → Bool) × (Fin r → Bool)) ×
          ((Fin r → Bool) × (Fin r → Bool)))).filter
            (fun ab => CHSP 3 k s hs (eTwo (z, ab)) = true)).card : ℚ)) := by
    have hSigma := card_filter_equiv_prod eTwo (CHSP 3 k s hs)
    simpa [C₁] using congrArg (Nat.cast : Nat → ℚ) hSigma
  have hFiberBound : ∀ z : (↥C_pairs → Bool) × (↥C_pairs → Bool),
      let Nz : ℚ := (((Finset.univ : Finset (((Fin r → Bool) × (Fin r → Bool)) ×
        ((Fin r → Bool) × (Fin r → Bool)))).filter
          (fun ab => CHSP 3 k s hs (eTwo (z, ab)) = true)).card : ℚ)
      (Nz - (4 / 9 : ℚ) * (16 : ℚ) ^ r) ^ 2 ≤ 2 * (12 : ℚ) ^ r * (16 : ℚ) ^ r := by
    intro z Nz
    let z₀L : BoolInput n1 := fun v => if h : v ∈ C_pairs then z.1 ⟨v, h⟩ else false
    let z₀R : BoolInput n1 := fun v => if h : v ∈ C_pairs then z.2 ⟨v, h⟩ else false
    rcases hspForm_substPairs_decomp (q := 3) hk sys z₀L with ⟨fL, gL, hDL⟩
    rcases hspForm_substPairs_decomp (q := 3) hk sys z₀R with ⟨fR, gR, hDR⟩
    let w : Fin r → ZMod 3 := fun _ => 2
    have hw : ∀ t, w t ≠ 0 := fun _ => by decide
    have hFour := chsp_box_fourier_bound w w hw hw
      (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool)))
      (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))) fL gL fR gR
    have hNzEq : Nz = (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).sum (fun α =>
        (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).sum fun β =>
          if (fL α.1 + gL β.1 + Finset.univ.sum fun t =>
              w t * (if α.1 t then 1 else 0) * (if β.1 t then 1 else 0)) ≠ 0 ∧
            (fR α.2 + gR β.2 + Finset.univ.sum fun t =>
              w t * (if α.2 t then 1 else 0) * (if β.2 t then 1 else 0)) ≠ 0 then
            (1 : ℚ) else 0) := by
      dsimp only [Nz]
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      have hLeftEq : chspLeft (eTwo (z, (α, β))) = substPairs sys z₀L α.1 β.1 := by
        funext i
        dsimp only [chspLeft, eTwo, Equiv.coe_fn_mk]
        rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
        dsimp only [eL, substPairsEquiv, Equiv.coe_fn_mk, z₀L, C_pairs]
      have hRightEq : chspRight (eTwo (z, (α, β))) = substPairs sys z₀R α.2 β.2 := by
        funext i
        dsimp only [chspRight, eTwo, Equiv.coe_fn_mk]
        have hNot : ¬ s ^ (k + 1) + i.val < n1 := by dsimp only [n1]; omega
        rw [dite_eq_right_of_eq_false (eq_false hNot)]
        have hIdx : (⟨s ^ (k + 1) + i.val - n1, by dsimp only [n1]; omega⟩ : Fin n1) = i :=
          Fin.ext (by dsimp only [n1]; omega)
        rw [hIdx]
        dsimp only [eL, substPairsEquiv, Equiv.coe_fn_mk, z₀R, C_pairs]
      have hChspIff : CHSP 3 k s hs (eTwo (z, (α, β))) = true ↔
          (fL α.1 + gL β.1 + Finset.univ.sum fun t =>
            w t * (if α.1 t then 1 else 0) * (if β.1 t then 1 else 0)) ≠ 0 ∧
          (fR α.2 + gR β.2 + Finset.univ.sum fun t =>
            w t * (if α.2 t then 1 else 0) * (if β.2 t then 1 else 0)) ≠ 0 := by
        dsimp only [CHSP, HSP, w]
        rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_false_iff_not, hLeftEq, hRightEq, hDL α.1 β.1,
          hDR α.2 β.2]
      by_cases hC : CHSP 3 k s hs (eTwo (z, (α, β))) = true
      · simp only [hC, ↓reduceIte]
        split_ifs with hX
        · rfl
        · exact absurd (hChspIff.mp hC) hX
      · simp only [hC, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hX
        · exact absurd (hChspIff.mpr hX) hC
        · rfl
    have h4r : ((Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).card : ℚ) = (4 : ℚ) ^ r := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; rw [← mul_pow]; norm_num
    have h4Sq : (4 : ℚ) ^ r * (4 : ℚ) ^ r = (16 : ℚ) ^ r := by
      rw [← mul_pow]; norm_num
    dsimp only at hFour
    rw [h4r] at hFour
    have h4Mul : (4 / 9 : ℚ) * (4 : ℚ) ^ r * (4 : ℚ) ^ r = (4 / 9 : ℚ) * (16 : ℚ) ^ r := by
      rw [mul_assoc, h4Sq]
    have h12Mul : 2 * (12 : ℚ) ^ r * (4 : ℚ) ^ r * (4 : ℚ) ^ r = 2 * (12 : ℚ) ^ r * (16 : ℚ) ^ r := by
      rw [mul_assoc (2 * (12 : ℚ) ^ r), h4Sq]
    rw [h4Mul, h12Mul] at hFour
    exact hNzEq ▸ hFour
  let Zset := (Finset.univ : Finset ((↥C_pairs → Bool) × (↥C_pairs → Bool)))
  have hZCard : (Zset.card : ℚ) = (2 : ℚ) ^ (2 * C_pairs.card) := by
    dsimp only [Zset]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    push_cast
    rw [mul_comm 2 C_pairs.card, pow_mul]
    ring
  have hNallEq : (Nall : ℚ) = (Zset.card : ℚ) * (16 : ℚ) ^ r := by
    dsimp only [Nall]
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hZCard]
    push_cast
    have h16 : (16 : ℚ) ^ r = (2 : ℚ) ^ (4 * r) := by
      rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul]
    rw [h16, ← pow_add]
    congr 1
    have hSumR : C_pairs.card + 2 * r = s ^ (k + 1) := by simpa [C_pairs, r] using hCardSet
    omega
  let diffFib : ((↥C_pairs → Bool) × (↥C_pairs → Bool)) → ℚ := fun z =>
    (((Finset.univ : Finset (((Fin r → Bool) × (Fin r → Bool)) ×
      ((Fin r → Bool) × (Fin r → Bool)))).filter
        (fun ab => CHSP 3 k s hs (eTwo (z, ab)) = true)).card : ℚ) - (4 / 9 : ℚ) * (16 : ℚ) ^ r
  have hDiffEq : (C₁.card : ℚ) - (4 / 9 : ℚ) * (Nall : ℚ) = Zset.sum diffFib := by
    rw [hCountC1, hNallEq]
    dsimp only [diffFib]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hMainSq : ((C₁.card : ℚ) - (4 / 9 : ℚ) * (Nall : ℚ)) ^ 2 ≤
      2 * (3 / 4 : ℚ) ^ r * (Nall : ℚ) ^ 2 := by
    rw [hDiffEq]
    calc
      (Zset.sum diffFib) ^ 2 ≤ (Zset.card : ℚ) * Zset.sum (fun z => diffFib z ^ 2) :=
        rat_sum_sq_le Zset diffFib
      _ ≤ (Zset.card : ℚ) * Zset.sum (fun _ => 2 * (12 : ℚ) ^ r * (16 : ℚ) ^ r) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hFiberBound z)
            (Nat.cast_nonneg _)
      _ = 2 * (3 / 4 : ℚ) ^ r * ((Zset.card : ℚ) * (16 : ℚ) ^ r) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul,
            show (12 : ℚ) ^ r = (3 / 4 : ℚ) ^ r * (16 : ℚ) ^ r by rw [← mul_pow]; norm_num]
          ring
      _ = 2 * (3 / 4 : ℚ) ^ r * (Nall : ℚ) ^ 2 := by rw [← hNallEq]
  have h34_24 := chsp_zmod3_34_small r hr
  have hSq81 : ((C₁.card : ℚ) - (4 / 9 : ℚ) * (Nall : ℚ)) ^ 2 ≤ ((1 / 9 : ℚ) * (Nall : ℚ)) ^ 2 := by
    have h1 : 2 * (3 / 4 : ℚ) ^ r * (Nall : ℚ) ^ 2 ≤ (1 / 81 : ℚ) * (Nall : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right h34_24 (sq_nonneg _)
    have h2 : (1 / 81 : ℚ) * (Nall : ℚ) ^ 2 = ((1 / 9 : ℚ) * (Nall : ℚ)) ^ 2 := by ring
    exact le_trans hMainSq (h2 ▸ h1)
  have hNallPos : 0 ≤ (Nall : ℚ) := Nat.cast_nonneg _
  have hBounds := rat_sq_le_ninth_bound (C₁.card : ℚ) (Nall : ℚ) hNallPos hSq81
  have hPart : C₁.card + C₀.card = Nall := by
    have hAB := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BoolInput (2 * s ^ (k + 1))))) (fun x => CHSP 3 k s hs x = true)
    have hC0Eq : (Finset.univ.filter fun x : BoolInput (2 * s ^ (k + 1)) =>
        ¬ CHSP 3 k s hs x = true) = C₀ := by
      ext x; simp [C₀]
    rw [hC0Eq] at hAB
    exact hAB
  have hC0Ge : (Nall : ℚ) ≤ 3 * (C₀.card : ℚ) := by
    have hQ : (C₁.card : ℚ) + (C₀.card : ℚ) = (Nall : ℚ) := by exact_mod_cast hPart
    linarith [hBounds.2]
  exact ⟨hMainSq, hBounds.1, hC0Ge⟩

end PNP.Thathachar98
