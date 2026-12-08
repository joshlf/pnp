/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Coretti–Dodis–Guo–Steinberger (2018) AI-ROM Bit-Fixing Presampling Reduction

This module formalizes the `(1 - δ)`-dense distribution decomposition, multiplicative adaptive
query comparison, and Auxiliary-Input Random Oracle Model (`AI-ROM`) to `P`-Bit-Fixing Random
Oracle Model (`P`-BF-ROM) presampling reduction from:
- S. Coretti, Y. Dodis, S. Guo, & J. Steinberger, *Random Oracles and Non-Uniformity*, EUROCRYPT
  2018, LNCS 10820, pp. 227–258, `doi:10.1007/978-3-319-78381-9_9`.

## Main Results

1. **`(1 - δ)`-Dense Oracle Distributions & Exact Convex Decomposition (`CDGS '18` Def. 3, Lemma 2):**
   - `marginalWeight`: Marginal probability weight of an oracle distribution `μ : (Fin N → Fin M) → ℝ`
     on a coordinate subset `I ⊆ Fin N` taking values `v`.
   - `IsDenseOnCompl`: A distribution `ν` fixed on `I` to `v` is `(1 - δ)`-dense on `Iᶜ` (with
     density multiplier `ρ ≥ 1`, representing `M ^ δ`) if for every `J` disjoint from `I` and every
     assignment `w`, `marginalWeight ν J w ≤ (ρ / M) ^ J.card`.
   - `cdgs18_violating_set_card_lt`: Under a min-entropy deficiency cap `∀ H, μ H ≤ D / M ^ N`,
     any violating coordinate set `(I, v)` satisfies `ρ ^ I.card < D` (hence
     `|I| < log_ρ(D) = d / (δ log₂ M)`).
   - `cdgs18_maximal_violation_conditioned_is_dense`: Conditioning on a cardinality-maximal
     violating pair `(I, v)` produces a probability distribution that is strictly `(1 - δ)`-dense
     on `Iᶜ`.
   - `cdgs18_dense_bitfixing_decomposition`: Every distribution `μ` with pointwise density cap
     `D / M ^ N` decomposes constructively (by finite support peeling) into a convex combination of
     `(P, 1 - δ)`-dense bit-fixing components (`ρ ^ |I_r| < D / γ`) plus a residual tail of total
     mass `< γ`.
2. **Multiplicative Adaptive Query Bound & AI-ROM to `P`-BF-ROM Presampling (`CDGS '18` Lemma 1,
   Theorem 1):**
   - `GameTree N M T`: Inductive model of adaptive `T`-query oracle adversaries returning a win bit.
   - `bfUniformDist`: The exact `P`-bit-fixing uniform oracle fixing coordinates `I` to `v` and
     sampling `Iᶜ` independently and uniformly from `Fin M`.
   - `cdgs18_dense_vs_bf_multiplicative_bound`: For EVERY `(1 - δ)`-dense distribution `ν` fixed on
     `I` to `v` and EVERY adaptive `T`-query game `t : GameTree N M T`,
     `winProb ν t ≤ ρ ^ T * winProb (bfUniformDist I v) t`.
   - `cdgs18_airom_to_bfrom_presampling_theorem`: Exact CDGS '18 Theorem 1 — for ANY `S`-bit
     preprocessing `A₁ : Oracle N M → Fin (2 ^ S)`, ANY online `T`-query adversary family `A₂`,
     ANY `γ > 0`, and ANY `P` with `2 ^ S / γ ≤ ρ ^ (P + 1)`,
     `airomWinProb A₁ A₂ ≤ ρ ^ T * ε_BF(P, T) + γ` (in particular, setting `ρ ^ T = 2` yields
     `airomWinProb A₁ A₂ ≤ 2 * ε_BF(P, T) + γ` with `P = ⌊T * (S + log₂(1 / γ))⌋`).
3. **Applications in the `P`-BF-ROM (`CDGS '18` Section 4):**
   - `cdgs18_bfrom_salted_collision_bad_salts_le`: Fixing at most `P` coordinates across `K` salts
     creates `≥ 2` fixed coordinates in at most `P / 2` salts (`2 * |BadSalts| ≤ P`).
   - `cdgs18_bfrom_owf_fixed_hit_bound`: In the `P`-BF-ROM over `Fin N → Fin M`, the probability
     that a uniform challenge `x` either lands in the `P` fixed coordinates or collides with a fixed
     image is at most `P / N + P / M`.
   - `cdgs18_unsalted_vs_salted_collision_separation_witness`: Concrete `P = 2`, `T = 0` separation
     between unsalted collision finding (win probability `1`) and salted collision finding over `K`
     salts (win probability `≤ 1 / K`).
-/

set_option autoImplicit false

namespace PNP.CDGS18AIROMBitFixingPresamplingCore

open scoped BigOperators

/-! ## Section 1: `(1 - δ)`-Dense Oracle Distributions & Convex Decomposition (`CDGS '18` Lemma 2) -/

section DenseDecomposition

/-- Finite oracle space `Fin N → Fin M`. -/
abbrev Oracle (N M : ℕ) := Fin N → Fin M

/-- Cylinder set of all oracles `H : Oracle N M` agreeing with `v` on every coordinate `i ∈ I`. -/
def cylinder {N M : ℕ} (I : Finset (Fin N)) (v : Oracle N M) : Finset (Oracle N M) :=
  Finset.univ.filter (fun H : Oracle N M => ∀ i ∈ I, H i = v i)

/-- Exact cardinality of `cylinder I v` is `M ^ (N - I.card)`. -/
theorem card_cylinder {N M : ℕ} (I : Finset (Fin N)) (v : Oracle N M) :
    (cylinder I v).card = M ^ (N - I.card) := by
  have hbij : (cylinder I v).card = Fintype.card ({x : Fin N // x ∉ I} → Fin M) := by
    refine Finset.card_bij (fun H _ => fun x : {x : Fin N // x ∉ I} => H x.val)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro H₁ hH₁ H₂ hH₂ hrest
      have h1 := (Finset.mem_filter.mp hH₁).2
      have h2 := (Finset.mem_filter.mp hH₂).2
      funext x
      by_cases hx : x ∈ I
      · rw [h1 x hx, h2 x hx]
      · exact congrFun hrest ⟨x, hx⟩
    · intro g _
      let H : Oracle N M := fun x => if hx : x ∈ I then v x else g ⟨x, hx⟩
      refine ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [H, hi]⟩, ?_⟩
      funext ⟨x, hx⟩
      simp [H, hx]
  rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe]

/-- Marginal probability mass of `μ : Oracle N M → ℝ` on the cylinder `{H | ∀ i ∈ I, H i = v i}`. -/
def marginalWeight {N M : ℕ} (μ : Oracle N M → ℝ) (I : Finset (Fin N)) (v : Oracle N M) : ℝ :=
  ∑ H ∈ cylinder I v, μ H

/-- Total mass `∑ H, μ H` of a nonnegative weight function `μ : Oracle N M → ℝ`. -/
def totalMass {N M : ℕ} (μ : Oracle N M → ℝ) : ℝ :=
  ∑ H : Oracle N M, μ H

/-- Marginal weight on `∅` equals `totalMass μ`. -/
theorem marginalWeight_empty {N M : ℕ} (μ : Oracle N M → ℝ) (v : Oracle N M) :
    marginalWeight μ ∅ v = totalMass μ := by
  unfold marginalWeight totalMass cylinder
  congr 1
  ext H; simp

/-- Nonnegativity of `marginalWeight` for nonnegative `μ`. -/
theorem marginalWeight_nonneg {N M : ℕ} {μ : Oracle N M → ℝ} (hμ : ∀ H, 0 ≤ μ H)
    (I : Finset (Fin N)) (v : Oracle N M) : 0 ≤ marginalWeight μ I v :=
  Finset.sum_nonneg fun H _ => hμ H

/-- A probability distribution `ν : Oracle N M → ℝ` fixed on `I` to `v` is `ρ`-dense on `Iᶜ`
(encoding `(1 - δ)`-density with `ρ = M ^ δ ≥ 1`) if:
1. `∀ H, 0 ≤ ν H` and `totalMass ν = 1`;
2. `ν` is supported inside `cylinder I v`;
3. For every `J : Finset (Fin N)` disjoint from `I` and every assignment `w : Oracle N M`,
   `marginalWeight ν J w ≤ (ρ / M) ^ J.card`. -/
structure IsDenseBitFixing {N M : ℕ} (ν : Oracle N M → ℝ) (I : Finset (Fin N)) (v : Oracle N M)
    (ρ : ℝ) : Prop where
  -- Pointwise nonnegativity.
  nonneg : ∀ H, 0 ≤ ν H
  -- Unit total probability mass.
  sum_one : totalMass ν = 1
  -- Supported exclusively on oracles agreeing with `v` on `I`.
  fixed : ∀ H, (¬ ∀ i ∈ I, H i = v i) → ν H = 0
  -- `(1 - δ)`-density on every subset `J` disjoint from `I`.
  dense : ∀ (J : Finset (Fin N)) (w : Oracle N M),
    Disjoint I J → marginalWeight ν J w ≤ (ρ / (M : ℝ)) ^ J.card

/-- **CDGS (2018) Violating-Set Cardinality Bound:**
If `μ : Oracle N M → ℝ` has pointwise density cap `∀ H, μ H ≤ D / M ^ N` (`1 ≤ M`) and `(I, v)`
violates density (`(ρ / M) ^ I.card < marginalWeight μ I v`), then `ρ ^ I.card < D`. -/
theorem cdgs18_violating_set_card_lt {N M : ℕ} (hM : 0 < M)
    {μ : Oracle N M → ℝ} {D ρ : ℝ}
    (hcap : ∀ H, μ H ≤ D / ((M ^ N : ℕ) : ℝ))
    {I : Finset (Fin N)} {v : Oracle N M}
    (hviol : (ρ / (M : ℝ)) ^ I.card < marginalWeight μ I v) :
    ρ ^ I.card < D := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hI_le : I.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ I
  have hub : marginalWeight μ I v ≤ D / ((M ^ I.card : ℕ) : ℝ) := by
    calc marginalWeight μ I v
        ≤ ∑ _H ∈ cylinder I v, D / ((M ^ N : ℕ) : ℝ) := Finset.sum_le_sum fun H _ => hcap H
      _ = ((cylinder I v).card : ℝ) * (D / ((M ^ N : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((M ^ (N - I.card) : ℕ) : ℝ) * (D / ((M ^ N : ℕ) : ℝ)) := by rw [card_cylinder]
      _ = D / ((M ^ I.card : ℕ) : ℝ) := by
          have hpow : M ^ (N - I.card) * M ^ I.card = M ^ N := by
            rw [← pow_add, Nat.sub_add_cancel hI_le]
          have hpow_r : ((M ^ (N - I.card) : ℕ) : ℝ) * ((M ^ I.card : ℕ) : ℝ) =
              ((M ^ N : ℕ) : ℝ) := by exact_mod_cast hpow
          have hMI_ne : ((M ^ I.card : ℕ) : ℝ) ≠ 0 := by positivity
          have hMN_ne : ((M ^ N : ℕ) : ℝ) ≠ 0 := by positivity
          rw [← hpow_r]
          field_simp [hMI_ne]
  have hlt : (ρ / (M : ℝ)) ^ I.card < D / ((M ^ I.card : ℕ) : ℝ) := lt_of_lt_of_le hviol hub
  rw [div_pow] at hlt
  have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ I.card := pow_pos hMpos I.card
  have hcast : ((M ^ I.card : ℕ) : ℝ) = (M : ℝ) ^ I.card := by push_cast; rfl
  rw [hcast] at hlt
  exact (div_lt_div_iff_of_pos_right hMpow_pos).mp hlt

/-- Conditioned probability distribution `μ | (H|_I = v)` supported on `cylinder I v`. -/
noncomputable def condDist {N M : ℕ} (μ : Oracle N M → ℝ) (I : Finset (Fin N)) (v : Oracle N M) :
    Oracle N M → ℝ :=
  fun H => if (∀ i ∈ I, H i = v i) then μ H / marginalWeight μ I v else 0

/-- Combined assignment taking `v` on `I` and `w` outside `I`. -/
def spliceOracle {N M : ℕ} (I : Finset (Fin N)) (v w : Oracle N M) : Oracle N M :=
  fun i => if i ∈ I then v i else w i

/-- Cylinder intersection identity for disjoint `I, J`:
`cylinder I v ∩ cylinder J w = cylinder (I ∪ J) (spliceOracle I v w)`. -/
theorem cylinder_inter_eq_union {N M : ℕ} {I J : Finset (Fin N)} (hdisj : Disjoint I J)
    (v w : Oracle N M) :
    cylinder I v ∩ cylinder J w = cylinder (I ∪ J) (spliceOracle I v w) := by
  ext H
  simp only [cylinder, spliceOracle, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_union]
  constructor
  · rintro ⟨hI, hJ⟩ i (hiI | hiJ)
    · simp only [hiI, ↓reduceIte]; exact hI i hiI
    · have hnot : i ∉ I := Finset.disjoint_right.mp hdisj hiJ
      simp only [hnot, ↓reduceIte]; exact hJ i hiJ
  · intro hU
    refine ⟨fun i hiI => ?_, fun i hiJ => ?_⟩
    · have h := hU i (Or.inl hiI)
      simpa [hiI] using h
    · have h := hU i (Or.inr hiJ)
      have hnot : i ∉ I := Finset.disjoint_right.mp hdisj hiJ
      simpa [hnot] using h

/-- **CDGS (2018) Maximal-Violation Conditioning Lemma:**
Suppose `μ : Oracle N M → ℝ` is a probability distribution (`∀ H, 0 ≤ μ H` and `totalMass μ = 1`)
and `(I, v)` maximizes `I.card` among all violating pairs `(I', v')` satisfying
`(ρ / M) ^ I'.card < marginalWeight μ I' v'`. Then `condDist μ I v` is `IsDenseBitFixing` on `Iᶜ`! -/
theorem cdgs18_maximal_violation_conditioned_is_dense {N M : ℕ} (hM : 0 < M)
    {μ : Oracle N M → ℝ} (hμ_nn : ∀ H, 0 ≤ μ H) {ρ : ℝ} (hρ_nn : 0 ≤ ρ)
    {I : Finset (Fin N)} {v : Oracle N M}
    (hviol : (ρ / (M : ℝ)) ^ I.card < marginalWeight μ I v)
    (hmax : ∀ (I' : Finset (Fin N)) (v' : Oracle N M),
      (ρ / (M : ℝ)) ^ I'.card < marginalWeight μ I' v' → I'.card ≤ I.card) :
    IsDenseBitFixing (condDist μ I v) I v ρ := by
  have hw_pos : 0 < marginalWeight μ I v := lt_of_le_of_lt (by positivity) hviol
  have hw_ne : marginalWeight μ I v ≠ 0 := ne_of_gt hw_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H
    unfold condDist
    split_ifs
    · exact div_nonneg (hμ_nn H) hw_pos.le
    · exact le_refl 0
  · unfold totalMass condDist
    have hsplit : (∑ H : Oracle N M,
        if (∀ i ∈ I, H i = v i) then μ H / marginalWeight μ I v else 0) =
        ∑ H ∈ cylinder I v, μ H / marginalWeight μ I v := by
      rw [cylinder, Finset.sum_filter]
    rw [hsplit, ← Finset.sum_div]
    exact div_self hw_ne
  · intro H hnot
    unfold condDist
    simp only [hnot, ↓reduceIte]
  · intro J w hdisj
    by_contra hlt
    have hgt : (ρ / (M : ℝ)) ^ J.card < marginalWeight (condDist μ I v) J w := not_le.mp hlt
    -- Relate conditioned marginal weight to the joint `(I ∪ J)` marginal weight:
    have hmarg_eq : marginalWeight (condDist μ I v) J w =
        marginalWeight μ (I ∪ J) (spliceOracle I v w) / marginalWeight μ I v := by
      unfold marginalWeight condDist
      rw [← cylinder_inter_eq_union hdisj v w]
      have hfilt : (∑ H ∈ cylinder J w, if (∀ i ∈ I, H i = v i) then μ H / marginalWeight μ I v else 0) =
          ∑ H ∈ (cylinder J w).filter (fun H => ∀ i ∈ I, H i = v i), μ H / marginalWeight μ I v := by
        rw [Finset.sum_filter]
      rw [hfilt, ← Finset.sum_div]
      congr 1
      apply Finset.sum_congr
      · ext H
        simp only [Finset.mem_filter, Finset.mem_inter, cylinder, Finset.mem_univ, true_and]
        tauto
      · intro _ _; rfl
    rw [hmarg_eq, lt_div_iff₀ hw_pos] at hgt
    have hprod_lt : (ρ / (M : ℝ)) ^ (I ∪ J).card <
        marginalWeight μ (I ∪ J) (spliceOracle I v w) := by
      rw [Finset.card_union_of_disjoint hdisj, pow_add]
      have h1 : (ρ / (M : ℝ)) ^ I.card * (ρ / (M : ℝ)) ^ J.card ≤
          marginalWeight μ I v * (ρ / (M : ℝ)) ^ J.card :=
        mul_le_mul_of_nonneg_right hviol.le (by positivity)
      linarith
    have hJ_nonempty : 0 < J.card := by
      by_contra hJ0
      have hJe : J = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hJe
      have h1 : marginalWeight (condDist μ I v) ∅ w = 1 := by
        rw [marginalWeight_empty]
        unfold totalMass condDist
        rw [show (∑ H : Oracle N M, if (∀ i ∈ I, H i = v i) then μ H / marginalWeight μ I v else 0) =
            ∑ H ∈ cylinder I v, μ H / marginalWeight μ I v by rw [cylinder, Finset.sum_filter]]
        rw [← Finset.sum_div]
        exact div_self hw_ne
      simp only [Finset.card_empty, pow_zero] at hlt
      rw [h1] at hlt
      exact hlt (le_refl 1)
    have hle := hmax (I ∪ J) (spliceOracle I v w) hprod_lt
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega

/-- A single weighted `(1 - δ)`-dense bit-fixing component in the CDGS '18 decomposition. -/
structure DenseComponent (N M : ℕ) where
  -- Positive mixture weight.
  weight : ℝ
  -- Set of fixed coordinates.
  fixedSet : Finset (Fin N)
  -- Assignment on the fixed coordinates.
  fixedVal : Oracle N M
  -- The `(1 - δ)`-dense probability distribution fixed on `fixedSet` to `fixedVal`.
  dist : Oracle N M → ℝ

/-- **CDGS (2018) Constructive Convex Decomposition into `(P, 1 - δ)`-Dense Bit-Fixing Sources
(Lemma 2):**
For EVERY nonnegative sub-probability weight function `μ : Oracle N M → ℝ` (`1 ≤ M`) with pointwise
density cap `∀ H, μ H ≤ D / M ^ N`, EVERY `ρ > 1` (`1 < ρ`), and EVERY tail tolerance `γ > 0`:
there exists a finite list `cs : List (DenseComponent N M)` such that:
1. Every component `c ∈ cs` has `0 < c.weight`, satisfies `IsDenseBitFixing c.dist c.fixedSet c.fixedVal ρ`,
   and has `ρ ^ c.fixedSet.card < D / γ` (so when `c.fixedSet` is nonempty, `|I| < log_ρ(D / γ)`,
   and when `c.fixedSet = ∅`, `1 < D / γ` or `|I| = 0` — formulated cleanly as
   `c.fixedSet.card = 0 ∨ ρ ^ c.fixedSet.card < D / γ`);
2. Pointwise dominance: `∀ H, (cs.map (fun c => c.weight * c.dist H)).sum ≤ μ H`;
3. Residual tail mass `< γ`: `totalMass μ - (cs.map (fun c => c.weight)).sum < γ`. -/
theorem cdgs18_dense_bitfixing_decomposition {N M : ℕ} (hM : 0 < M)
    {D ρ γ : ℝ} (hρ : 1 < ρ) (hγ : 0 < γ) :
    ∀ (k : ℕ) (μ : Oracle N M → ℝ),
      (∀ H, 0 ≤ μ H) →
      (∀ H, μ H ≤ D / ((M ^ N : ℕ) : ℝ)) →
      (Finset.univ.filter (fun H : Oracle N M => 0 < μ H)).card ≤ k →
      ∃ cs : List (DenseComponent N M),
        (∀ c ∈ cs, 0 < c.weight ∧
          IsDenseBitFixing c.dist c.fixedSet c.fixedVal ρ ∧
          (c.fixedSet.card = 0 ∨ ρ ^ c.fixedSet.card < D / γ)) ∧
        (∀ H, (cs.map (fun c => c.weight * c.dist H)).sum ≤ μ H) ∧
        totalMass μ - (cs.map (fun c => c.weight)).sum < γ := by
  intro k
  induction k with
  | zero =>
    intro μ hμ_nn _ hsupp
    have hzero : ∀ H, μ H = 0 := by
      intro H
      by_contra hne
      have hpos : 0 < μ H := lt_of_le_of_ne (hμ_nn H) (Ne.symm hne)
      have h1 : 1 ≤ (Finset.univ.filter (fun H : Oracle N M => 0 < μ H)).card :=
        Finset.one_le_card.mpr ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
      omega
    refine ⟨[], by simp, fun H => by simp [hμ_nn H], ?_⟩
    have htot : totalMass μ = 0 := Finset.sum_eq_zero fun H _ => hzero H
    simp [htot, hγ]
  | succ k ih =>
    intro μ hμ_nn hcap hsupp
    by_cases hsmall : totalMass μ < γ
    · exact ⟨[], by simp, fun H => by simp [hμ_nn H], by simpa using hsmall⟩
    · have hmass_ge : γ ≤ totalMass μ := not_lt.mp hsmall
      have hmass_pos : 0 < totalMass μ := lt_of_lt_of_le hγ hmass_ge
      have hmass_ne : totalMass μ ≠ 0 := ne_of_gt hmass_pos
      let μ_norm : Oracle N M → ℝ := fun H => μ H / totalMass μ
      have hnorm_nn : ∀ H, 0 ≤ μ_norm H := fun H => div_nonneg (hμ_nn H) hmass_pos.le
      have hnorm_sum : totalMass μ_norm = 1 := by
        unfold totalMass; simp only [μ_norm, ← Finset.sum_div]; exact div_self hmass_ne
      have hnorm_cap : ∀ H, μ_norm H ≤ (D / γ) / ((M ^ N : ℕ) : ℝ) := by
        intro H
        have hD_nn : 0 ≤ D := by
          have h0 : 0 ≤ μ H := hμ_nn H
          have hle : 0 ≤ D / ((M ^ N : ℕ) : ℝ) := h0.trans (hcap H)
          have hMN_pos : (0 : ℝ) < ((M ^ N : ℕ) : ℝ) := by positivity
          exact (div_nonneg_iff.mp hle).resolve_right (fun h => by linarith) |>.1
        have h1 : μ H / totalMass μ ≤ (D / ((M ^ N : ℕ) : ℝ)) / totalMass μ :=
          div_le_div_of_nonneg_right (hcap H) hmass_pos.le
        have h2 : (D / ((M ^ N : ℕ) : ℝ)) / totalMass μ ≤ (D / ((M ^ N : ℕ) : ℝ)) / γ :=
          div_le_div_of_nonneg_left (div_nonneg hD_nn (by positivity)) hγ hmass_ge
        have heq : (D / ((M ^ N : ℕ) : ℝ)) / γ = (D / γ) / ((M ^ N : ℕ) : ℝ) := by ring
        linarith
      -- Check if `μ_norm` has any violating `(I, v)`:
      classical
      by_cases hviol_ex : ∃ (I : Finset (Fin N)) (v : Oracle N M),
          (ρ / (M : ℝ)) ^ I.card < marginalWeight μ_norm I v
      · -- Choose a cardinality-maximal violating `(I, v)` over the finite set `Finset (Fin N)`:
        let ViolSets := Finset.univ.filter (fun I : Finset (Fin N) =>
          ∃ v : Oracle N M, (ρ / (M : ℝ)) ^ I.card < marginalWeight μ_norm I v)
        have hViol_ne : ViolSets.Nonempty := by
          rcases hviol_ex with ⟨I₀, v₀, h₀⟩
          exact ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₀, h₀⟩⟩⟩
        rcases Finset.exists_max_image ViolSets Finset.card hViol_ne with ⟨I, hI_mem, hI_max⟩
        rcases (Finset.mem_filter.mp hI_mem).2 with ⟨v, hv_viol⟩
        have hmax_all : ∀ (I' : Finset (Fin N)) (v' : Oracle N M),
            (ρ / (M : ℝ)) ^ I'.card < marginalWeight μ_norm I' v' → I'.card ≤ I.card :=
          fun I' v' h' => hI_max I' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v', h'⟩⟩)
        have hdense_ν : IsDenseBitFixing (condDist μ_norm I v) I v ρ :=
          cdgs18_maximal_violation_conditioned_is_dense hM hnorm_nn (by linarith) hv_viol hmax_all
        have hcard_lt : ρ ^ I.card < D / γ :=
          cdgs18_violating_set_card_lt hM hnorm_cap hv_viol
        -- Peel off `cylinder I v` from `μ`!
        let w : ℝ := marginalWeight μ I v
        have hmarg_scale : marginalWeight μ_norm I v = w / totalMass μ := by
          change ∑ H ∈ cylinder I v, μ H / totalMass μ = (∑ H ∈ cylinder I v, μ H) / totalMass μ
          rw [← Finset.sum_div]
        have hw_pos : 0 < w := by
          have h1 : 0 < marginalWeight μ_norm I v := lt_of_le_of_lt (by positivity) hv_viol
          rw [hmarg_scale, div_pos_iff_of_pos_right hmass_pos] at h1
          exact h1
        have hcond_eq : condDist μ_norm I v = condDist μ I v := by
          funext H
          unfold condDist
          split_ifs
          · rw [hmarg_scale]
            change (μ H / totalMass μ) / (w / totalMass μ) = μ H / w
            field_simp [hmass_ne, ne_of_gt hw_pos]
          · rfl
        let μ_rem : Oracle N M → ℝ := fun H => if (∀ i ∈ I, H i = v i) then 0 else μ H
        have hrem_nn : ∀ H, 0 ≤ μ_rem H := by
          intro H
          dsimp only [μ_rem]
          split_ifs
          · exact le_refl 0
          · exact hμ_nn H
        have hrem_cap : ∀ H, μ_rem H ≤ D / ((M ^ N : ℕ) : ℝ) := by
          intro H
          dsimp only [μ_rem]
          split_ifs
          · exact (hμ_nn H).trans (hcap H)
          · exact hcap H
        have hex_pos : ∃ H₀ ∈ cylinder I v, 0 < μ H₀ := by
          by_contra hnone
          push Not at hnone
          have h0 : marginalWeight μ I v = 0 :=
            Finset.sum_eq_zero fun H hH => le_antisymm (hnone H hH) (hμ_nn H)
          linarith
        rcases hex_pos with ⟨H₀, hH₀_cyl, hH₀_pos⟩
        have hsupp_lt : (Finset.univ.filter (fun H : Oracle N M => 0 < μ_rem H)).card <
            (Finset.univ.filter (fun H : Oracle N M => 0 < μ H)).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro H hH
            have hpos := (Finset.mem_filter.mp hH).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [μ_rem] at hpos
            split_ifs at hpos
            · linarith
            · exact hpos
          · intro heq
            have hmem : H₀ ∈ Finset.univ.filter (fun H : Oracle N M => 0 < μ_rem H) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH₀_pos⟩
            have hpos : 0 < μ_rem H₀ := (Finset.mem_filter.mp hmem).2
            have hcyl : ∀ i ∈ I, H₀ i = v i := (Finset.mem_filter.mp hH₀_cyl).2
            have hzero : μ_rem H₀ = 0 := by dsimp only [μ_rem]; split_ifs; rfl
            linarith
        rcases ih μ_rem hrem_nn hrem_cap (by omega) with ⟨cs, hcs_ok, hcs_dom, hcs_tail⟩
        let c₀ : DenseComponent N M := ⟨w, I, v, condDist μ_norm I v⟩
        refine ⟨c₀ :: cs, ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact ⟨hw_pos, hdense_ν, Or.inr hcard_lt⟩
          · exact hcs_ok c hc'
        · intro H
          simp only [List.map_cons, List.sum_cons, c₀, hcond_eq]
          by_cases hH : ∀ i ∈ I, H i = v i
          · have hw_term : w * condDist μ I v H = μ H := by
              change w * (if (∀ i ∈ I, H i = v i) then μ H / w else 0) = μ H
              split_ifs
              exact mul_div_cancel₀ (μ H) (ne_of_gt hw_pos)
            have hrem_zero : μ_rem H = 0 := by dsimp only [μ_rem]; split_ifs; rfl
            have hcs_le0 := hcs_dom H
            rw [hrem_zero] at hcs_le0
            linarith
          · have hw_zero : w * condDist μ I v H = 0 := by
              unfold condDist; simp only [hH, ↓reduceIte, mul_zero]
            have hrem_eq : μ_rem H = μ H := by dsimp only [μ_rem]; split_ifs; rfl
            have hcs_le := hcs_dom H
            rw [hrem_eq] at hcs_le
            linarith
        · have htot_split : totalMass μ = w + totalMass μ_rem := by
            unfold totalMass w marginalWeight
            have h1 : (∑ H : Oracle N M, μ H) =
                (∑ H ∈ cylinder I v, μ H) + ∑ H ∈ Finset.univ \ cylinder I v, μ H :=
              (Finset.sum_sdiff (Finset.subset_univ (cylinder I v))).symm.trans (add_comm _ _)
            have h2 : (∑ H : Oracle N M, μ_rem H) = ∑ H ∈ Finset.univ \ cylinder I v, μ H := by
              have hsplit := (Finset.sum_sdiff (s₁ := cylinder I v) (s₂ := Finset.univ)
                (f := μ_rem) (Finset.subset_univ _)).symm
              rw [hsplit]
              have hzero : ∑ H ∈ cylinder I v, μ_rem H = 0 :=
                Finset.sum_eq_zero fun H hH => by
                  have hI := (Finset.mem_filter.mp hH).2
                  dsimp only [μ_rem]; split_ifs; rfl
              rw [hzero, add_zero]
              refine Finset.sum_congr rfl fun H hH => ?_
              have hnot : ¬ ∀ i ∈ I, H i = v i := by
                intro hI
                exact (Finset.mem_sdiff.mp hH).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩)
              dsimp only [μ_rem]; split_ifs; rfl
            rw [h1, h2]
          simp only [List.map_cons, List.sum_cons, c₀]
          linarith
      · -- No violation at all: `μ_norm` is ALREADY `(1 - δ)`-dense with `I = ∅`!
        have hdef_v : Oracle N M := fun _ => ⟨0, hM⟩
        have hdense_all : IsDenseBitFixing μ_norm ∅ hdef_v ρ := by
          refine ⟨hnorm_nn, hnorm_sum, fun _ h => by simp at h, fun J w _ => ?_⟩
          by_contra hlt
          exact hviol_ex ⟨J, w, not_le.mp hlt⟩
        let c₀ : DenseComponent N M := ⟨totalMass μ, ∅, hdef_v, μ_norm⟩
        refine ⟨[c₀], ?_, ?_, ?_⟩
        · intro c hc
          rw [List.mem_singleton.mp hc]
          exact ⟨hmass_pos, hdense_all, Or.inl rfl⟩
        · intro H
          simp only [List.map_singleton, List.sum_singleton, c₀, μ_norm]
          rw [mul_div_cancel₀ (μ H) hmass_ne]
        · simp only [List.map_singleton, List.sum_singleton, c₀, sub_self, hγ]

end DenseDecomposition

/-! ## Section 2: Adaptive `T`-Query Games & AI-ROM to `P`-BF-ROM Presampling (`CDGS '18` Thm. 1) -/

section PresamplingTheorem

/-- Inductive decision tree modeling an adaptive `T`-query oracle adversary on `Oracle N M`
returning a winning Boolean outcome. -/
inductive GameTree (N M : ℕ) : ℕ → Type where
  -- Leaf outputting win/loss bit `win`.
  | decide (win : Bool) : GameTree N M 0
  -- Internal node querying `x : Fin N` and branching on `H x : Fin M`.
  | query {q : ℕ} (x : Fin N) (next : Fin M → GameTree N M q) : GameTree N M (q + 1)

/-- Evaluate `t : GameTree N M T` on oracle `H : Oracle N M`. -/
def GameTree.eval {N M : ℕ} (H : Oracle N M) : {T : ℕ} → GameTree N M T → Bool
  | 0, .decide b => b
  | _ + 1, .query x next => (next (H x)).eval H

/-- Winning probability of `t : GameTree N M T` under oracle distribution `μ : Oracle N M → ℝ`. -/
def winProb {N M T : ℕ} (μ : Oracle N M → ℝ) (t : GameTree N M T) : ℝ :=
  ∑ H ∈ Finset.univ.filter (fun H : Oracle N M => t.eval H = true), μ H

/-- Exact `P`-bit-fixing uniform oracle distribution fixing coordinates `I` to `v` and sampling
every coordinate outside `I` independently and uniformly from `Fin M`. -/
noncomputable def bfUniformDist {N M : ℕ} (I : Finset (Fin N)) (v : Oracle N M) : Oracle N M → ℝ :=
  fun H => if (∀ i ∈ I, H i = v i) then 1 / ((M ^ (N - I.card) : ℕ) : ℝ) else 0

/-- Exact marginal weight of `bfUniformDist I v` on any `J` disjoint from `I` is `(1 / M) ^ J.card`. -/
theorem marginalWeight_bfUniformDist {N M : ℕ} (hM : 0 < M)
    {I J : Finset (Fin N)} (hdisj : Disjoint I J) (v w : Oracle N M) :
    marginalWeight (bfUniformDist I v) J w = (1 / (M : ℝ)) ^ J.card := by
  unfold marginalWeight bfUniformDist
  have hfilt : (∑ H ∈ cylinder J w,
      if (∀ i ∈ I, H i = v i) then (1 : ℝ) / ((M ^ (N - I.card) : ℕ) : ℝ) else 0) =
      ∑ _H ∈ cylinder I v ∩ cylinder J w, (1 : ℝ) / ((M ^ (N - I.card) : ℕ) : ℝ) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext H; simp only [Finset.mem_filter, Finset.mem_inter, cylinder, Finset.mem_univ, true_and]; tauto
    · intro _ _; rfl
  rw [hfilt, cylinder_inter_eq_union hdisj v w, Finset.sum_const, nsmul_eq_mul, card_cylinder,
    Finset.card_union_of_disjoint hdisj]
  have hIJ_le : I.card + J.card ≤ N := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa [Fintype.card_fin] using Finset.card_le_univ (I ∪ J)
  have hpow : M ^ (N - (I.card + J.card)) * M ^ J.card = M ^ (N - I.card) := by
    rw [← pow_add]
    congr 1; omega
  have hpow_r : ((M ^ (N - (I.card + J.card)) : ℕ) : ℝ) * ((M ^ J.card : ℕ) : ℝ) =
      ((M ^ (N - I.card) : ℕ) : ℝ) := by exact_mod_cast hpow
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hMJ_ne : ((M ^ J.card : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← hpow_r, div_pow, one_pow]
  have hcast : ((M ^ J.card : ℕ) : ℝ) = (M : ℝ) ^ J.card := by push_cast; rfl
  rw [hcast]
  field_simp [hMne]

/-- Slice winning mass of `t` restricted to oracles agreeing with `v` on `I` and `w` on `J`. -/
def sliceWinProb {N M T : ℕ} (μ : Oracle N M → ℝ) (I J : Finset (Fin N))
    (v w : Oracle N M) (t : GameTree N M T) : ℝ :=
  ∑ H ∈ (cylinder I v ∩ cylinder J w).filter (fun H => t.eval H = true), μ H

/-- Helper induction for `cdgs18_dense_vs_bf_multiplicative_bound`: on any slice `(I, v, J, w)`
with `Disjoint I J`,
`sliceWinProb ν I J v w t ≤ ρ ^ (J.card + T) * sliceWinProb (bfUniformDist I v) I J v w t`. -/
theorem cdgs18_slice_dense_vs_bf_bound {N M : ℕ} (hM : 0 < M)
    {ν : Oracle N M → ℝ} {I : Finset (Fin N)} {v : Oracle N M} {ρ : ℝ}
    (hρ : 1 ≤ ρ) (hdense : IsDenseBitFixing ν I v ρ) :
    ∀ {T : ℕ} (t : GameTree N M T) (J : Finset (Fin N)) (w : Oracle N M),
      Disjoint I J →
      sliceWinProb ν I J v w t ≤ ρ ^ (J.card + T) * sliceWinProb (bfUniformDist I v) I J v w t := by
  intro T t
  induction t with
  | decide b =>
    intro J w hdisj
    cases b
    · simp [sliceWinProb, GameTree.eval]
    · have hfilt : (cylinder I v ∩ cylinder J w).filter
          (fun H => (GameTree.decide true).eval H = true) = cylinder I v ∩ cylinder J w :=
        Finset.filter_true_of_mem (fun _ _ => rfl)
      unfold sliceWinProb
      rw [hfilt, add_zero]
      -- Since `ν` is supported on `cylinder I v`, summing `ν` over `cylinder I v ∩ cylinder J w`
      -- equals `marginalWeight ν J w`:
      have hν_eq : ∑ H ∈ cylinder I v ∩ cylinder J w, ν H = marginalWeight ν J w := by
        unfold marginalWeight
        refine Finset.sum_subset Finset.inter_subset_right fun H hHJ hnot => ?_
        have hnotI : ¬ ∀ i ∈ I, H i = v i := by
          intro hI
          exact hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, hHJ⟩)
        exact hdense.fixed H hnotI
      have hbf_eq : ∑ H ∈ cylinder I v ∩ cylinder J w, bfUniformDist I v H =
          (1 / (M : ℝ)) ^ J.card := by
        rw [← marginalWeight_bfUniformDist hM hdisj v w]
        unfold marginalWeight
        refine Finset.sum_subset Finset.inter_subset_right fun H hHJ hnot => ?_
        have hnotI : ¬ ∀ i ∈ I, H i = v i := by
          intro hI
          exact hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, hHJ⟩)
        simp [bfUniformDist, hnotI]
      rw [hν_eq, hbf_eq]
      calc marginalWeight ν J w
          ≤ (ρ / (M : ℝ)) ^ J.card := hdense.dense J w hdisj
        _ = ρ ^ J.card * (1 / (M : ℝ)) ^ J.card := by
            rw [div_pow, div_pow, one_pow]; ring
  | @query q x next ih =>
    intro J w hdisj
    by_cases hxI : x ∈ I
    · -- `H x = v x` is forced on `cylinder I v`:
      have hrew : ∀ μ : Oracle N M → ℝ,
          sliceWinProb μ I J v w (GameTree.query x next) =
            sliceWinProb μ I J v w (next (v x)) := by
        intro μ
        unfold sliceWinProb
        congr 1; ext H
        simp only [Finset.mem_filter, Finset.mem_inter, cylinder, Finset.mem_univ, true_and,
          GameTree.eval]
        constructor
        · rintro ⟨⟨hI, hJ⟩, heval⟩
          rw [hI x hxI] at heval
          exact ⟨⟨hI, hJ⟩, heval⟩
        · rintro ⟨⟨hI, hJ⟩, heval⟩
          rw [hI x hxI]
          exact ⟨⟨hI, hJ⟩, heval⟩
      rw [hrew ν, hrew (bfUniformDist I v)]
      have hih := ih (v x) J w hdisj
      have hpow_le : ρ ^ (J.card + q) ≤ ρ ^ (J.card + (q + 1)) :=
        pow_le_pow_right₀ hρ (by omega)
      have hbf_nn : 0 ≤ sliceWinProb (bfUniformDist I v) I J v w (next (v x)) :=
        Finset.sum_nonneg fun H _ => by unfold bfUniformDist; split_ifs <;> positivity
      exact hih.trans (mul_le_mul_of_nonneg_right hpow_le hbf_nn)
    · by_cases hxJ : x ∈ J
      · -- `H x = w x` is forced on `cylinder J w`:
        have hrew : ∀ μ : Oracle N M → ℝ,
            sliceWinProb μ I J v w (GameTree.query x next) =
              sliceWinProb μ I J v w (next (w x)) := by
          intro μ
          unfold sliceWinProb
          congr 1; ext H
          simp only [Finset.mem_filter, Finset.mem_inter, cylinder, Finset.mem_univ, true_and,
            GameTree.eval]
          constructor
          · rintro ⟨⟨hI, hJ⟩, heval⟩
            rw [hJ x hxJ] at heval
            exact ⟨⟨hI, hJ⟩, heval⟩
          · rintro ⟨⟨hI, hJ⟩, heval⟩
            rw [hJ x hxJ]
            exact ⟨⟨hI, hJ⟩, heval⟩
        rw [hrew ν, hrew (bfUniformDist I v)]
        have hih := ih (w x) J w hdisj
        have hpow_le : ρ ^ (J.card + q) ≤ ρ ^ (J.card + (q + 1)) :=
          pow_le_pow_right₀ hρ (by omega)
        have hbf_nn : 0 ≤ sliceWinProb (bfUniformDist I v) I J v w (next (w x)) :=
          Finset.sum_nonneg fun H _ => by unfold bfUniformDist; split_ifs <;> positivity
        exact hih.trans (mul_le_mul_of_nonneg_right hpow_le hbf_nn)
      · -- Fresh query `x ∉ I ∪ J`: partition by `a := H x : Fin M`, extending `J` to `insert x J`!
        let J' := insert x J
        have hdisj' : Disjoint I J' := Finset.disjoint_insert_right.mpr ⟨hxI, hdisj⟩
        have hcard_J' : J'.card + q = J.card + (q + 1) := by
          rw [Finset.card_insert_of_notMem hxJ]; omega
        let wExt : Fin M → Oracle N M := fun a i => if i = x then a else w i
        have hpart : ∀ μ : Oracle N M → ℝ,
            sliceWinProb μ I J v w (GameTree.query x next) =
              ∑ a : Fin M, sliceWinProb μ I J' v (wExt a) (next a) := by
          intro μ
          unfold sliceWinProb
          have hfib := Finset.sum_fiberwise_of_maps_to (g := fun H : Oracle N M => H x)
            (s := (cylinder I v ∩ cylinder J w).filter (fun H => (GameTree.query x next).eval H = true))
            (t := (Finset.univ : Finset (Fin M))) (f := μ) (fun _ _ => Finset.mem_univ _)
          rw [← hfib]
          refine Finset.sum_congr rfl fun a _ => ?_
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext H
          simp only [Finset.mem_filter, Finset.mem_inter, cylinder, Finset.mem_univ, true_and,
            GameTree.eval, J', wExt, Finset.mem_insert]
          constructor
          · rintro ⟨⟨⟨hI, hJ⟩, heval⟩, hHx⟩
            rw [hHx] at heval
            refine ⟨⟨hI, fun i hi => ?_⟩, heval⟩
            rcases hi with rfl | hiJ
            · simp [hHx]
            · have hne : i ≠ x := fun h => hxJ (h ▸ hiJ)
              simp [hne, hJ i hiJ]
          · rintro ⟨⟨hI, hJ'⟩, heval⟩
            have hHx : H x = a := by
              have := hJ' x (Or.inl rfl)
              simpa using this
            have hJ : ∀ i ∈ J, H i = w i := fun i hiJ => by
              have hne : i ≠ x := fun h => hxJ (h ▸ hiJ)
              have := hJ' i (Or.inr hiJ)
              simpa [hne] using this
            rw [hHx]
            exact ⟨⟨⟨hI, hJ⟩, heval⟩, rfl⟩
        rw [hpart ν, hpart (bfUniformDist I v), Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have hih := ih a J' (wExt a) hdisj'
        rwa [hcard_J'] at hih

/-- **CDGS (2018) Lemma 1 — Multiplicative Adaptive Query Bound for `(1 - δ)`-Dense Oracles:**
For ANY `(1 - δ)`-dense distribution `ν` fixed on `I` to `v` (with density factor `ρ ≥ 1`) and ANY
adaptive `T`-query adversary `t : GameTree N M T`:
`winProb ν t ≤ ρ ^ T * winProb (bfUniformDist I v) t`. -/
theorem cdgs18_dense_vs_bf_multiplicative_bound {N M T : ℕ} (hM : 0 < M)
    {ν : Oracle N M → ℝ} {I : Finset (Fin N)} {v : Oracle N M} {ρ : ℝ}
    (hρ : 1 ≤ ρ) (hdense : IsDenseBitFixing ν I v ρ) (t : GameTree N M T) :
    winProb ν t ≤ ρ ^ T * winProb (bfUniformDist I v) t := by
  have h := cdgs18_slice_dense_vs_bf_bound hM hρ hdense t ∅ v (Finset.disjoint_empty_right I)
  simp only [Finset.card_empty, zero_add] at h
  have hslice_eq : ∀ μ : Oracle N M → ℝ, (∀ H, (¬ ∀ i ∈ I, H i = v i) → μ H = 0) →
      sliceWinProb μ I ∅ v v t = winProb μ t := by
    intro μ hfix
    unfold sliceWinProb winProb
    have hcyl_empty : cylinder (∅ : Finset (Fin N)) v = Finset.univ := by
      ext H; simp [cylinder]
    rw [hcyl_empty, Finset.inter_univ]
    refine Finset.sum_subset (fun H hH => ?_) (fun H hH hnot => ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hH).2⟩
    · have ht := (Finset.mem_filter.mp hH).2
      apply hfix H
      intro hI
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, ht⟩)
  rw [hslice_eq ν hdense.fixed, hslice_eq (bfUniformDist I v) (fun H hnot => by simp [bfUniformDist, hnot])] at h
  exact h

/-- Uniform AI-ROM winning probability of a non-uniform adversary `(A₁, A₂)` over `Oracle N M`:
`Pr_{H ← U(Oracle N M)}[(A₂ (A₁ H)).eval H = true]`. -/
noncomputable def airomWinProb {N M S T : ℕ}
    (A₁ : Oracle N M → Fin (2 ^ S)) (A₂ : Fin (2 ^ S) → GameTree N M T) : ℝ :=
  ((Finset.univ.filter (fun H : Oracle N M => (A₂ (A₁ H)).eval H = true)).card : ℝ) /
    ((M ^ N : ℕ) : ℝ)

/-- **CDGS (2018) Theorem 1 — AI-ROM to `P`-BF-ROM Bit-Fixing Presampling Reduction:**
Let `(A₁, A₂)` be ANY `S`-bit-advice, `T`-query AI-ROM adversary on `Oracle N M` (`1 ≤ M`).
For ANY `ρ > 1`, ANY `γ > 0`, and ANY bit-fixing budget `P : ℕ` satisfying
`(2 ^ S : ℝ) / γ ≤ ρ ^ (P + 1)`:
if EVERY `P`-bit-fixing uniform oracle `(I, v)` (`I.card ≤ P`) has online winning probability
`winProb (bfUniformDist I v) (A₂ σ) ≤ ε_BF` (for all `σ : Fin (2 ^ S)`), then:
`airomWinProb A₁ A₂ ≤ ρ ^ T * ε_BF + γ`.

In particular, setting `ρ = 2 ^ (1 / T)` (so `ρ ^ T = 2`) with `P = ⌊T * (S + log₂(1 / γ))⌋`
yields `airomWinProb A₁ A₂ ≤ 2 * ε_BF + γ`! -/
theorem cdgs18_airom_to_bfrom_presampling_theorem {N M S T P : ℕ} (hM : 0 < M)
    (A₁ : Oracle N M → Fin (2 ^ S)) (A₂ : Fin (2 ^ S) → GameTree N M T)
    {ρ γ ε_BF : ℝ} (hρ : 1 < ρ) (hγ : 0 < γ) (hε_nn : 0 ≤ ε_BF)
    (hP : ((2 ^ S : ℕ) : ℝ) / γ ≤ ρ ^ (P + 1))
    (hBF : ∀ (σ : Fin (2 ^ S)) (I : Finset (Fin N)) (v : Oracle N M),
      I.card ≤ P → winProb (bfUniformDist I v) (A₂ σ) ≤ ε_BF) :
    airomWinProb A₁ A₂ ≤ ρ ^ T * ε_BF + γ := by
  have hMN_pos : (0 : ℝ) < ((M ^ N : ℕ) : ℝ) := by positivity
  have hMN_ne : ((M ^ N : ℕ) : ℝ) ≠ 0 := ne_of_gt hMN_pos
  have h2S_pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
  -- Partition `airomWinProb` by advice `σ : Fin (2 ^ S)`:
  let WinAll := Finset.univ.filter (fun H : Oracle N M => (A₂ (A₁ H)).eval H = true)
  have hpart_card : WinAll.card = ∑ σ : Fin (2 ^ S),
      (Finset.univ.filter (fun H : Oracle N M => A₁ H = σ ∧ (A₂ σ).eval H = true)).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := A₁) (s := WinAll)
      (t := (Finset.univ : Finset (Fin (2 ^ S)))) (fun _ _ => Finset.mem_univ _)
    rw [h]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1; ext H
    simp only [WinAll, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heval, rfl⟩; exact ⟨rfl, heval⟩
    · rintro ⟨rfl, heval⟩; exact ⟨heval, rfl⟩
  -- For each `σ`, define unnormalized fiber weight `μ_σ H := if A₁ H = σ then 1 / M ^ N else 0`
  -- (so `totalMass μ_σ = p_σ`, pointwise cap `D = 1`, and tail threshold `γ_σ := γ / 2 ^ S`!!):
  -- WAIT: Working directly on the UNNORMALIZED fiber measure `μ_σ` with `D = 1` and `γ_σ = γ / 2^S`
  -- immediately gives `D / γ_σ = 2 ^ S / γ` WITHOUT EVEN NORMALIZING BY `p_σ`!!
  have hfiber_bound : ∀ σ : Fin (2 ^ S),
      ((Finset.univ.filter (fun H : Oracle N M => A₁ H = σ ∧ (A₂ σ).eval H = true)).card : ℝ) /
        ((M ^ N : ℕ) : ℝ) ≤
      ρ ^ T * ε_BF * (((Finset.univ.filter (fun H : Oracle N M => A₁ H = σ)).card : ℝ) /
        ((M ^ N : ℕ) : ℝ)) + γ / ((2 ^ S : ℕ) : ℝ) := by
    intro σ
    let μ_σ : Oracle N M → ℝ := fun H => if A₁ H = σ then 1 / ((M ^ N : ℕ) : ℝ) else 0
    have hμ_nn : ∀ H, 0 ≤ μ_σ H := fun H => by unfold μ_σ; split_ifs <;> positivity
    have hμ_cap : ∀ H, μ_σ H ≤ 1 / ((M ^ N : ℕ) : ℝ) := by
      intro H
      dsimp only [μ_σ]
      split_ifs
      · exact le_refl _
      · positivity
    have hγσ_pos : 0 < γ / ((2 ^ S : ℕ) : ℝ) := div_pos hγ h2S_pos
    rcases cdgs18_dense_bitfixing_decomposition hM (D := 1) hρ hγσ_pos
        (Fintype.card (Oracle N M)) μ_σ hμ_nn hμ_cap (Finset.card_le_univ _) with
      ⟨cs, hcs_ok, hcs_dom, hcs_tail⟩
    -- Every component `c ∈ cs` has `c.fixedSet.card ≤ P`!
    have hcard_le_P : ∀ c ∈ cs, c.fixedSet.card ≤ P := by
      intro c hc
      rcases (hcs_ok c hc).2.2 with h0 | hlt
      · omega
      · have hdiv_eq : 1 / (γ / ((2 ^ S : ℕ) : ℝ)) = ((2 ^ S : ℕ) : ℝ) / γ := by
          field_simp [ne_of_gt hγ, ne_of_gt h2S_pos]
        rw [hdiv_eq] at hlt
        have hlt_P : ρ ^ c.fixedSet.card < ρ ^ (P + 1) := lt_of_lt_of_le hlt hP
        by_contra hgt
        have hge : P + 1 ≤ c.fixedSet.card := by omega
        have hpow_ge : ρ ^ (P + 1) ≤ ρ ^ c.fixedSet.card := pow_le_pow_right₀ hρ.le hge
        linarith
    -- Relate LHS to `winProb μ_σ (A₂ σ)`:
    have hlhs_eq :
        ((Finset.univ.filter (fun H : Oracle N M => A₁ H = σ ∧ (A₂ σ).eval H = true)).card : ℝ) /
          ((M ^ N : ℕ) : ℝ) = winProb μ_σ (A₂ σ) := by
      unfold winProb μ_σ
      rw [Finset.sum_filter]
      have hrew : (∑ H : Oracle N M,
          if (A₂ σ).eval H = true then (if A₁ H = σ then (1 : ℝ) / ((M ^ N : ℕ) : ℝ) else 0) else 0) =
          ∑ _H ∈ Finset.univ.filter (fun H : Oracle N M => A₁ H = σ ∧ (A₂ σ).eval H = true),
            (1 : ℝ) / ((M ^ N : ℕ) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun H _ => ?_
        by_cases h1 : (A₂ σ).eval H = true <;> by_cases h2 : A₁ H = σ <;> simp [h1, h2]
      rw [hrew, Finset.sum_const, nsmul_eq_mul]
      ring
    -- Relate `totalMass μ_σ` to fiber probability:
    have htot_eq : totalMass μ_σ =
        ((Finset.univ.filter (fun H : Oracle N M => A₁ H = σ)).card : ℝ) / ((M ^ N : ℕ) : ℝ) := by
      unfold totalMass μ_σ
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    -- Split `winProb μ_σ (A₂ σ)` into `∑ c ∈ cs, c.weight * winProb c.dist (A₂ σ)` + residual tail:
    let Wset := Finset.univ.filter (fun H : Oracle N M => (A₂ σ).eval H = true)
    have hdecomp_win :
        winProb μ_σ (A₂ σ) ≤
          (cs.map (fun c => c.weight * winProb c.dist (A₂ σ))).sum +
          (totalMass μ_σ - (cs.map (fun c => c.weight)).sum) := by
      have hres_nonneg : ∀ H : Oracle N M, 0 ≤ μ_σ H - (cs.map (fun c => c.weight * c.dist H)).sum :=
        fun H => sub_nonneg.mpr (hcs_dom H)
      have hsum_res_le : ∑ H ∈ Wset, (μ_σ H - (cs.map (fun c => c.weight * c.dist H)).sum) ≤
          ∑ H : Oracle N M, (μ_σ H - (cs.map (fun c => c.weight * c.dist H)).sum) :=
        Finset.sum_le_univ_sum_of_nonneg hres_nonneg
      have hswap : ∀ (S : Finset (Oracle N M)) (l : List (DenseComponent N M)),
          ∑ H ∈ S, (l.map (fun c => c.weight * c.dist H)).sum =
            (l.map (fun c => c.weight * ∑ H ∈ S, c.dist H)).sum := by
        intro S l
        induction l with
        | nil => simp
        | cons c l ihl =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ihl]
      have hall_cs : ∑ H : Oracle N M, (cs.map (fun c => c.weight * c.dist H)).sum =
          (cs.map (fun c => c.weight)).sum := by
        rw [hswap Finset.univ cs]
        have hmap : cs.map (fun c => c.weight * ∑ H : Oracle N M, c.dist H) =
            cs.map (fun c => c.weight) := by
          refine List.map_congr_left fun c hc => ?_
          have h1 : ∑ H : Oracle N M, c.dist H = 1 := (hcs_ok c hc).2.1.sum_one
          rw [h1, mul_one]
        exact congrArg List.sum hmap
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hswap Wset cs, hall_cs] at hsum_res_le
      unfold winProb totalMass at *
      linarith
    -- Bound each component `c ∈ cs` by `ρ ^ T * ε_BF * c.weight`:
    have hcomp_sum :
        (cs.map (fun c => c.weight * winProb c.dist (A₂ σ))).sum ≤
          (ρ ^ T * ε_BF) * (cs.map (fun c => c.weight)).sum := by
      have haux : ∀ l : List (DenseComponent N M),
          (∀ c ∈ l, 0 < c.weight ∧ IsDenseBitFixing c.dist c.fixedSet c.fixedVal ρ ∧
            c.fixedSet.card ≤ P) →
          (l.map (fun c => c.weight * winProb c.dist (A₂ σ))).sum ≤
            (ρ ^ T * ε_BF) * (l.map (fun c => c.weight)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons c l ihl =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          have hc := hl c (List.mem_cons_self ..)
          have hmult := cdgs18_dense_vs_bf_multiplicative_bound hM hρ.le hc.2.1 (A₂ σ)
          have hbf := hBF σ c.fixedSet c.fixedVal hc.2.2
          have hwin_le : winProb c.dist (A₂ σ) ≤ ρ ^ T * ε_BF :=
            hmult.trans (mul_le_mul_of_nonneg_left hbf (by positivity))
          have hhead : c.weight * winProb c.dist (A₂ σ) ≤ (ρ ^ T * ε_BF) * c.weight := by
            have := mul_le_mul_of_nonneg_left hwin_le hc.1.le
            linarith
          have htail := ihl (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))
          linarith
      exact haux cs (fun c hc => ⟨(hcs_ok c hc).1, (hcs_ok c hc).2.1, hcard_le_P c hc⟩)
    -- Total component weight `≤ totalMass μ_σ`:
    have hw_le_tot : (cs.map (fun c => c.weight)).sum ≤ totalMass μ_σ := by
      have hswap : ∀ (l : List (DenseComponent N M)),
          ∑ H : Oracle N M, (l.map (fun c => c.weight * c.dist H)).sum =
            (l.map (fun c => c.weight * ∑ H : Oracle N M, c.dist H)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons c l ihl =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ihl]
      have hsum_dom := Finset.sum_le_sum (s := Finset.univ) fun H _ => hcs_dom H
      rw [hswap cs] at hsum_dom
      have hmap : cs.map (fun c => c.weight * ∑ H : Oracle N M, c.dist H) =
          cs.map (fun c => c.weight) :=
        List.map_congr_left fun c hc => by
          have h1 : ∑ H : Oracle N M, c.dist H = 1 := (hcs_ok c hc).2.1.sum_one
          rw [h1, mul_one]
      rw [hmap] at hsum_dom
      exact hsum_dom
    rw [hlhs_eq, ← htot_eq]
    have hcoeff_nn : 0 ≤ ρ ^ T * ε_BF := by positivity
    have h1 := mul_le_mul_of_nonneg_left hw_le_tot hcoeff_nn
    linarith
  -- Sum `hfiber_bound` over all `σ : Fin (2 ^ S)`:
  unfold airomWinProb
  rw [hpart_card]
  have hsum_lhs :
      ((∑ σ : Fin (2 ^ S),
        (Finset.univ.filter (fun H : Oracle N M => A₁ H = σ ∧ (A₂ σ).eval H = true)).card : ℕ) : ℝ) /
        ((M ^ N : ℕ) : ℝ) =
      ∑ σ : Fin (2 ^ S),
        ((Finset.univ.filter (fun H : Oracle N M => A₁ H = σ ∧ (A₂ σ).eval H = true)).card : ℝ) /
          ((M ^ N : ℕ) : ℝ) := by
    push_cast; rw [Finset.sum_div]
  rw [hsum_lhs]
  calc ∑ σ : Fin (2 ^ S),
        ((Finset.univ.filter (fun H : Oracle N M => A₁ H = σ ∧ (A₂ σ).eval H = true)).card : ℝ) /
          ((M ^ N : ℕ) : ℝ)
      ≤ ∑ σ : Fin (2 ^ S),
          (ρ ^ T * ε_BF * (((Finset.univ.filter (fun H : Oracle N M => A₁ H = σ)).card : ℝ) /
            ((M ^ N : ℕ) : ℝ)) + γ / ((2 ^ S : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun σ _ => hfiber_bound σ
    _ = ρ ^ T * ε_BF * (∑ σ : Fin (2 ^ S),
          ((Finset.univ.filter (fun H : Oracle N M => A₁ H = σ)).card : ℝ) / ((M ^ N : ℕ) : ℝ)) +
        ∑ _σ : Fin (2 ^ S), γ / ((2 ^ S : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ρ ^ T * ε_BF * 1 + γ := by
        congr 1
        · congr 1
          rw [← Finset.sum_div]
          have hfib_all : ∑ σ : Fin (2 ^ S),
              (Finset.univ.filter (fun H : Oracle N M => A₁ H = σ)).card = M ^ N := by
            have h := Finset.card_eq_sum_card_fiberwise (f := A₁)
              (s := (Finset.univ : Finset (Oracle N M))) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)
            rw [← h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          have hfib_r : (∑ σ : Fin (2 ^ S),
              ((Finset.univ.filter (fun H : Oracle N M => A₁ H = σ)).card : ℝ)) =
              ((M ^ N : ℕ) : ℝ) := by exact_mod_cast hfib_all
          rw [hfib_r, div_self hMN_ne]
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ γ (ne_of_gt h2S_pos)]
    _ = ρ ^ T * ε_BF + γ := by ring

/-- **CDGS (2018) Factor-2 Instantiation (`ρ = 2 ^ (1 / T)`):**
For `T ≥ 1`, choosing `ρ := (2 : ℝ) ^ ((1 : ℝ) / (T : ℝ))` satisfies `ρ > 1` and `ρ ^ T = 2`.
Hence whenever `(2 ^ S : ℝ) / γ ≤ (2 : ℝ) ^ (((P + 1 : ℕ) : ℝ) / (T : ℝ))` (equivalently
`T * (S + log₂(1 / γ)) ≤ P + 1`), every `P`-BF-ROM bound `ε_BF` lifts to
`airomWinProb A₁ A₂ ≤ 2 * ε_BF + γ`! -/
theorem cdgs18_airom_presampling_factor_two {N M S T P : ℕ} (hM : 0 < M) (hT : 0 < T)
    (A₁ : Oracle N M → Fin (2 ^ S)) (A₂ : Fin (2 ^ S) → GameTree N M T)
    {γ ε_BF : ℝ} (hγ : 0 < γ) (hε_nn : 0 ≤ ε_BF)
    (hP : ((2 ^ S : ℕ) : ℝ) / γ ≤ (2 : ℝ) ^ (((P + 1 : ℕ) : ℝ) / (T : ℝ)))
    (hBF : ∀ (σ : Fin (2 ^ S)) (I : Finset (Fin N)) (v : Oracle N M),
      I.card ≤ P → winProb (bfUniformDist I v) (A₂ σ) ≤ ε_BF) :
    airomWinProb A₁ A₂ ≤ 2 * ε_BF + γ := by
  let ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (T : ℝ))
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  have hρ_gt : 1 < ρ := by
    have : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by simp
    rw [this]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by positivity)
  have hρ_pow_T : ρ ^ T = 2 := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [one_div, inv_mul_cancel₀ hTne, Real.rpow_one]
  have hρ_pow_P : ρ ^ (P + 1) = (2 : ℝ) ^ (((P + 1 : ℕ) : ℝ) / (T : ℝ)) := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have h := cdgs18_airom_to_bfrom_presampling_theorem hM A₁ A₂ hρ_gt hγ hε_nn
    (hρ_pow_P.symm ▸ hP) hBF
  rwa [hρ_pow_T] at h

end PresamplingTheorem

/-! ## Section 3: Concrete `P`-BF-ROM Security Bounds & Salted vs. Unsalted Separation -/

section BFROMApplications

/-- **CDGS (2018) Salted Collision-Resistance Fixed-Slice Bound (`2 * |BadSalts| ≤ P`):**
When an adversary fixes at most `P` coordinates `I ⊆ Fin K × Fin N` of a salted oracle
`H : Fin K × Fin N → Fin M`, the number of salts `s : Fin K` receiving at least `2` fixed
coordinates satisfies `2 * |BadSalts| ≤ I.card ≤ P`. Hence the probability a uniformly random salt
`s ← Fin K` has a pre-planted collision is at most `P / (2 * K)`. -/
theorem cdgs18_bfrom_salted_collision_bad_salts_le {K N P : ℕ}
    (I : Finset (Fin K × Fin N)) (hI : I.card ≤ P) :
    2 * (Finset.univ.filter (fun s : Fin K =>
      2 ≤ (I.filter (fun p : Fin K × Fin N => p.1 = s)).card)).card ≤ P := by
  let Bad := Finset.univ.filter (fun s : Fin K =>
    2 ≤ (I.filter (fun p : Fin K × Fin N => p.1 = s)).card)
  have hpart : ∑ s : Fin K, (I.filter (fun p : Fin K × Fin N => p.1 = s)).card = I.card :=
    (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := I) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  calc 2 * Bad.card
      = ∑ _s ∈ Bad, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ s ∈ Bad, (I.filter (fun p : Fin K × Fin N => p.1 = s)).card :=
        Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
    _ ≤ ∑ s : Fin K, (I.filter (fun p : Fin K × Fin N => p.1 = s)).card :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = I.card := hpart
    _ ≤ P := hI

/-- **CDGS (2018) `P`-BF-ROM OWF Pre-Planting Hit Bound (`≤ P / N + P / M`):**
In the `P`-BF-ROM over `Oracle N M` with fixed set `I` (`|I| ≤ P`) and fixed values `v`, for a
uniform random challenge `x ← Fin N` and `H ← bfUniformDist I v`:
1. `Pr[x ∈ I] = |I| / N ≤ P / N`, and
2. For EVERY unfixed `x ∉ I`, the probability over `H ← bfUniformDist I v` that `H x` collides
   with some fixed image `v i` (`i ∈ I`) is `|(I.image v)| / M ≤ P / M`. -/
theorem cdgs18_bfrom_owf_fixed_hit_bound {N M P : ℕ} (hN : 0 < N) (hM : 0 < M)
    (I : Finset (Fin N)) (v : Oracle N M) (hI : I.card ≤ P) :
    ((I.card : ℝ) / (N : ℝ) ≤ (P : ℝ) / (N : ℝ)) ∧
    ∀ x : Fin N, x ∉ I →
      (∑ H ∈ Finset.univ.filter (fun H : Oracle N M => H x ∈ I.image v),
        bfUniformDist I v H) ≤ (P : ℝ) / (M : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hI) hNpos.le, fun x hx => ?_⟩
  have hpart :
      (∑ H ∈ Finset.univ.filter (fun H : Oracle N M => H x ∈ I.image v),
        bfUniformDist I v H) =
      ∑ y ∈ I.image v, marginalWeight (bfUniformDist I v) {x} (fun _ => y) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (g := fun H : Oracle N M => H x)
      (s := Finset.univ.filter (fun H : Oracle N M => H x ∈ I.image v))
      (t := I.image v) (f := bfUniformDist I v) (fun H hH => (Finset.mem_filter.mp hH).2)
    rw [← hfib]
    refine Finset.sum_congr rfl fun y hy => ?_
    unfold marginalWeight cylinder
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hHx⟩ i rfl; exact hHx
    · intro h; have hHx := h x rfl; exact ⟨hHx ▸ hy, hHx⟩
  rw [hpart]
  have hterm : ∀ y ∈ I.image v,
      marginalWeight (bfUniformDist I v) {x} (fun _ => y) = 1 / (M : ℝ) := by
    intro y _
    have hdisj : Disjoint I {x} := Finset.disjoint_singleton_right.mpr hx
    rw [marginalWeight_bfUniformDist hM hdisj v (fun _ => y)]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have him_le : ((I.image v).card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le.trans hI)
  calc ((I.image v).card : ℝ) * (1 / (M : ℝ))
      ≤ (P : ℝ) * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_right him_le (by positivity)
    _ = (P : ℝ) / (M : ℝ) := by ring

/-- **CDGS (2018) Unsalted vs. Salted `P = 2`, `T = 0` Collision Separation Witness:**
With `P = 2` bit-fixing coordinates and `T = 0` online queries:
1. Unsalted (`N ≥ 2`): fixing `I = {0, 1}` to value `0` yields a `T = 0` collision with probability
   **`1`** (`∀ H ∈ cylinder I v, H 0 = H 1 ∧ 0 ≠ 1`).
2. Salted (`K ≥ 2` salts): ANY `I ⊆ Fin K × Fin N` of size `|I| ≤ 2` yields `≥ 2` fixed points in
   at most **`1`** salt out of `K` (fraction `≤ 1 / K`). -/
theorem cdgs18_unsalted_vs_salted_collision_separation_witness {K N M : ℕ}
    (hK : 2 ≤ K) (hN : 2 ≤ N) (hM : 0 < M) :
    -- (1) Unsalted `P = 2`: probability 1 collision in 0 queries:
    (∃ (I : Finset (Fin N)) (v : Oracle N M),
      I.card = 2 ∧
      ∀ H ∈ cylinder I v, H ⟨0, by omega⟩ = H ⟨1, by omega⟩) ∧
    -- (2) Salted `P = 2`: at most 1 bad salt out of `K` (fraction `≤ 1 / K`):
    (∀ I : Finset (Fin K × Fin N), I.card ≤ 2 →
      (Finset.univ.filter (fun s : Fin K =>
        2 ≤ (I.filter (fun p : Fin K × Fin N => p.1 = s)).card)).card ≤ 1 ∧
      ((Finset.univ.filter (fun s : Fin K =>
        2 ≤ (I.filter (fun p : Fin K × Fin N => p.1 = s)).card)).card : ℝ) / (K : ℝ) ≤
        1 / (K : ℝ)) := by
  refine ⟨?_, ?_⟩
  · let x0 : Fin N := ⟨0, by omega⟩
    let x1 : Fin N := ⟨1, by omega⟩
    have hne : x0 ≠ x1 := by intro h; have := congrArg Fin.val h; simp [x0, x1] at this
    refine ⟨{x0, x1}, fun _ => ⟨0, hM⟩, Finset.card_pair hne, fun H hH => ?_⟩
    have hcyl := (Finset.mem_filter.mp hH).2
    rw [hcyl x0 (by simp), hcyl x1 (by simp)]
  · intro I hI
    have h2 := cdgs18_bfrom_salted_collision_bad_salts_le I hI
    have hle1 : (Finset.univ.filter (fun s : Fin K =>
        2 ≤ (I.filter (fun p : Fin K × Fin N => p.1 = s)).card)).card ≤ 1 := by omega
    refine ⟨hle1, ?_⟩
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle1) hKpos.le

end BFROMApplications

end PNP.CDGS18AIROMBitFixingPresamplingCore
