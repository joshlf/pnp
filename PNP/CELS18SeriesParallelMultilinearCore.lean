/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ConstDepthMultilinearCircuitCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Series-Parallel Multilinear Polynomials, Relative Rank, and Turán Independence (`CELS '18` Core)

This module builds the algebraic, combinatorial, and finite-probability foundations for the
near-optimal superconstant depth-hierarchy theorem for small-depth syntactically multilinear
arithmetic circuits of Suryajith Chillara, Christian Engels, Nutan Limaye, and Srikanth Srinivasan,
*"A Near-Optimal Depth-Hierarchy Theorem for Small-Depth Multilinear Circuits"*, *Proc. 59th IEEE
Symposium on Foundations of Computer Science (FOCS 2018)*, `https://doi.org/10.1109/focs.2018.00092`
(OA `arXiv:1804.02520`).

## Contents

1. **Relative Rank `relrk` & Disjoint-Block Properties (`Section 1`, `CELS '18` Proposition 2):**
   - Defines both the exact rational squared relative rank `relrkSq Y Z P : ℚ` and the real
     relative rank `relrk Y Z P : ℝ := rank(partMatrix Y Z P) / √(2^(|Y| + |Z|))`.
   - Proves `relrk ≤ 1`, odd-cardinality deficiency `(|Y| + |Z|) % 2 = 1 → relrk ≤ 1 / √2`,
     subadditivity `relrk (P + Q) ≤ relrk P + relrk Q`, exact disjoint-block multiplicativity
     `relrk (P * Q) = relrk P * relrk Q`, linear-form upper bound `relrk L ≤ 2 / √(2^(|Y| + |Z|))`,
     and exact negative-control checks for odd and balanced linear forms.
2. **Series-Parallel Hard Polynomials `P^{(Δ)}` & Contiguous Segment Hierarchy (`Section 2`,
   `CELS '18` §3.1, Propositions 10–11):**
   - Encodes the `n_Δ = 8 * (2 * m) ^ Δ` variables of `X^{(Δ)}` as contiguous index blocks in
     `Fin (celsNumVars m Δ)`, with explicit clone, segment, half-segment, and sub-segment
     embeddings (`celsCloneEmb`, `celsSegEmb`, `celsHalfEmb`).
   - Defines `celsPoly F m Δ` inductively (`P^{(0)} = (x_0 x_1 + x_2 x_3)(x_4 x_5 + x_6 x_7)` and
     `P^{(Δ+1)} = ∏_{i < m} (P^{(Δ)}(X_{i,0}) + P^{(Δ)}(X_{i,1}))`) over every commutative
     semiring `F`, proves multilinearity, and constructs the explicit `O(n_Δ)`-size syntactic
     multilinear `(ΠΣ)^Δ Π` circuit (`celsPoly_linear_size_circuit`, Proposition 11(3)).
3. **Inductive Multilinear Restrictions `ρ^{(Δ)}` & Full-Rank Lemma (`Section 3`, `CELS '18`
   §3.2–3.3, Lemma 12):**
   - Models multilinear variable restrictions `VarRestr n` assigning each variable to `0`, `1`,
     `keepY`, or `keepZ` (preserving injectivity on surviving variables and `DependsOnlyOn`).
   - Formalizes the recursive random restriction family `CELSRestrSample m Δ` implementing
     Sampling Algorithm `A` (`E_1`, `E_2`, `E_3` with exact `1/3` probabilities and uniform
     `X_{i,0} × X_{i,1}` path-edge selection) and proves **Lemma 12**: over every field `F` and
     for every sample `ω`, `celsPoly F m Δ` restricted by `ω` attains exact full relative rank
     `relrk = 1` (`rank = 2 ^ |Ỹ|` with `|Ỹ| = |Z̃|`).
4. **Self-Contained Finite Probability, Chernoff Bounds, XOR Unbias, & Turán Independent Sets
   (`Section 4`, `CELS '18` Theorem 5, Propositions 6–8, & Footnote 16):**
   - Proves multiplicative lower- and upper-tail Chernoff bounds on arbitrary finite weighted
     probability spaces via `Real.add_one_le_exp` (`chernoff_lower_tail`, `chernoff_upper_tail`).
   - Proves Proposition 6 (`prob_sum_le_of_point_bound`), Proposition 7 (`bias_add_two_unbias`),
     and Proposition 8 (`unbias_xor_indep_ge`).
   - Proves the self-contained **Turán greedy independent-set theorem** (`turan_greedy_indep_set`
     and `read16_conflict_indep_set`: `|I*| * 120001 ≥ t` whenever `t > M / 500` and each of `M`
     segments contains at most `16` disjoint blocks), completely replacing any paywalled read-`k`
     Chernoff dependency in the base case of `CELS '18` Theorem 16.
-/

namespace PNP.CELS18SeriesParallelMultilinearCore

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.PartialDerivMatrixRankBounds
open PNP.ConstDepthMultilinearCircuitCore

/-! ## Section 1: Relative Rank `relrk` & Disjoint-Block Properties (`CELS '18` Prop. 2) -/

/-- Exact rational squared relative rank of `P` with respect to disjoint variable sets `(Y, Z)`:
`relrkSq Y Z P = (rank (partMatrix Y Z P))² / 2^(|Y| + |Z|)`. -/
noncomputable def relrkSq {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F) : ℚ :=
  ((partMatrix Y Z P).rank : ℚ) ^ 2 / (2 : ℚ) ^ (Y.card + Z.card)

/-- Real relative rank `relrk Y Z P = rank(partMatrix Y Z P) / √(2^(|Y| + |Z|))`. -/
noncomputable def relrk {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F) : ℝ :=
  ((partMatrix Y Z P).rank : ℝ) / Real.sqrt ((2 : ℝ) ^ (Y.card + Z.card))

/-- `relrk` is always nonnegative. -/
theorem relrk_nonneg {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    0 ≤ relrk Y Z P :=
  div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- `relrkSq` is always nonnegative. -/
theorem relrkSq_nonneg {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    0 ≤ relrkSq Y Z P :=
  div_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)

/-- Exact identity `(relrk Y Z P)^2 = (relrkSq Y Z P : ℝ)`. -/
theorem relrk_sq_eq_relrkSq {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    (relrk Y Z P) ^ 2 = (relrkSq Y Z P : ℝ) := by
  unfold relrk relrkSq
  rw [div_pow, Real.sq_sqrt (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  push_cast
  rfl

/-- Elementary integer ceiling: `2 * min a b ≤ a + b`. -/
private theorem two_mul_min_le_add (a b : Nat) : 2 * min a b ≤ a + b := by
  omega

/-- Odd-sum strict deficiency: if `(a + b) % 2 = 1`, then `2 * min a b + 1 ≤ a + b`. -/
private theorem two_mul_min_add_one_le_of_odd {a b : Nat} (hodd : (a + b) % 2 = 1) :
    2 * min a b + 1 ≤ a + b := by
  omega

/-- **Relative-rank ceiling (`CELS '18` Proposition 2(1a)):** `relrkSq Y Z P ≤ 1`. -/
theorem relrkSq_le_one {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    relrkSq Y Z P ≤ 1 := by
  unfold relrkSq
  have hden : (0 : ℚ) < (2 : ℚ) ^ (Y.card + Z.card) := pow_pos (by norm_num) _
  rw [div_le_one hden]
  have hrk : (partMatrix Y Z P).rank ≤ 2 ^ min Y.card Z.card :=
    partMatrix_rank_le_two_pow_min Y Z P
  have hsq : (partMatrix Y Z P).rank ^ 2 ≤ 2 ^ (Y.card + Z.card) := by
    calc (partMatrix Y Z P).rank ^ 2
        ≤ (2 ^ min Y.card Z.card) ^ 2 := Nat.pow_le_pow_left hrk 2
      _ = 2 ^ (min Y.card Z.card * 2) := (Nat.pow_mul 2 _ 2).symm
      _ ≤ 2 ^ (Y.card + Z.card) := Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast hsq

/-- **Real relative-rank ceiling (`CELS '18` Proposition 2(1a)):** `relrk Y Z P ≤ 1`. -/
theorem relrk_le_one {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    relrk Y Z P ≤ 1 := by
  have hsq : (relrk Y Z P) ^ 2 ≤ 1 ^ 2 := by
    rw [relrk_sq_eq_relrkSq, one_pow]
    exact_mod_cast relrkSq_le_one Y Z P
  nlinarith [relrk_nonneg Y Z P]

/-- **Odd-cardinality relative-rank deficiency (`CELS '18` Proposition 2(1b)):**
whenever `|Y| + |Z|` is odd, `relrkSq Y Z P ≤ 1 / 2`. -/
theorem relrkSq_odd_le_half {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F)
    (hodd : (Y.card + Z.card) % 2 = 1) :
    relrkSq Y Z P ≤ 1 / 2 := by
  unfold relrkSq
  have hden : (0 : ℚ) < (2 : ℚ) ^ (Y.card + Z.card) := pow_pos (by norm_num) _
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 2)]
  have hrk : (partMatrix Y Z P).rank ≤ 2 ^ min Y.card Z.card :=
    partMatrix_rank_le_two_pow_min Y Z P
  have hnat : (partMatrix Y Z P).rank ^ 2 * 2 ≤ 2 ^ (Y.card + Z.card) := by
    calc (partMatrix Y Z P).rank ^ 2 * 2
        ≤ (2 ^ min Y.card Z.card) ^ 2 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left hrk 2)
      _ = 2 ^ (min Y.card Z.card * 2 + 1) := by rw [← Nat.pow_mul, pow_succ]
      _ ≤ 2 ^ (Y.card + Z.card) :=
          Nat.pow_le_pow_right (by omega) (by have := two_mul_min_add_one_le_of_odd hodd; omega)
  have hq : ((partMatrix Y Z P).rank : ℚ) ^ 2 * 2 ≤ (2 : ℚ) ^ (Y.card + Z.card) := by
    exact_mod_cast hnat
  linarith

/-- Real form of odd-cardinality deficiency: `(|Y| + |Z|) % 2 = 1 → relrk Y Z P ≤ 1 / √2`. -/
theorem relrk_odd_le_inv_sqrt_two {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F)
    (hodd : (Y.card + Z.card) % 2 = 1) :
    relrk Y Z P ≤ 1 / Real.sqrt 2 := by
  have hsq : (relrk Y Z P) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
    rw [relrk_sq_eq_relrkSq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hq : relrkSq Y Z P ≤ (1 : ℚ) / 2 := relrkSq_odd_le_half Y Z P hodd
    have hr : (relrkSq Y Z P : ℝ) ≤ ((1 : ℚ) / 2 : ℚ) := by exact_mod_cast hq
    simpa using hr
  have hpos : 0 ≤ 1 / Real.sqrt 2 := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  nlinarith [relrk_nonneg Y Z P]

/-- **Subadditivity of relative rank (`CELS '18` Proposition 2(2)):**
`relrk Y Z (P + Q) ≤ relrk Y Z P + relrk Y Z Q`. -/
theorem relrk_add_le {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (P Q : MvPolynomial (Fin n) F) :
    relrk Y Z (P + Q) ≤ relrk Y Z P + relrk Y Z Q := by
  unfold relrk
  rw [← add_div]
  have hden : 0 ≤ Real.sqrt ((2 : ℝ) ^ (Y.card + Z.card)) := Real.sqrt_nonneg _
  refine div_le_div_of_nonneg_right ?_ hden
  exact_mod_cast partMatrix_rank_add_le Y Z P Q

/-- Finite-list subadditivity of relative rank:
`relrk Y Z ps.sum ≤ (ps.map (relrk Y Z)).sum`. -/
theorem relrk_list_sum_le {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (ps : List (MvPolynomial (Fin n) F)) :
    relrk Y Z ps.sum ≤ (ps.map (relrk Y Z)).sum := by
  unfold relrk
  have hsum : (ps.map fun P => ((partMatrix Y Z P).rank : ℝ) /
      Real.sqrt ((2 : ℝ) ^ (Y.card + Z.card))).sum =
      ((ps.map fun P => (partMatrix Y Z P).rank).sum : ℝ) /
        Real.sqrt ((2 : ℝ) ^ (Y.card + Z.card)) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast partMatrix_rank_list_sum_le Y Z ps

/-- Exact support-restriction invariance for `relrkSq`. -/
theorem relrkSq_eq_inter {n : Nat} {F : Type} [Field F]
    (Y Z V : Finset (Fin n)) (P : MvPolynomial (Fin n) F)
    (hYV : Y ⊆ V) (hZV : Z ⊆ V) :
    relrkSq Y Z P = relrkSq (Y ∩ V) (Z ∩ V) P := by
  rw [Finset.inter_eq_left.mpr hYV, Finset.inter_eq_left.mpr hZV]

/-- **Exact disjoint-block multiplicativity of squared relative rank (`CELS '18` Prop. 2(3)):**
if `P` depends only on `V₁`, `Q` depends only on `V₂`, `V₁` and `V₂` are disjoint, and
`Y ∪ Z ⊆ V₁ ∪ V₂`, then
`relrkSq Y Z (P * Q) = relrkSq (Y ∩ V₁) (Z ∩ V₁) P * relrkSq (Y ∩ V₂) (Z ∩ V₂) Q`. -/
theorem relrkSq_mul_eq {n : Nat} {F : Type} [Field F]
    (Y Z V₁ V₂ : Finset (Fin n)) (P Q : MvPolynomial (Fin n) F)
    (hP : DependsOnlyOn P V₁) (hQ : DependsOnlyOn Q V₂) (hdisj : Disjoint V₁ V₂)
    (hYcov : Y ⊆ V₁ ∪ V₂) (hZcov : Z ⊆ V₁ ∪ V₂) :
    relrkSq Y Z (P * Q) =
      relrkSq (Y ∩ V₁) (Z ∩ V₁) P * relrkSq (Y ∩ V₂) (Z ∩ V₂) Q := by
  unfold relrkSq
  rw [partMatrix_mul_rank_eq Y Z V₁ V₂ P Q hP hQ hdisj,
    partMatrix_rank_eq_inter Y Z V₁ P hP,
    partMatrix_rank_eq_inter Y Z V₂ Q hQ]
  have hYsplit : Y = (Y ∩ V₁) ∪ (Y ∩ V₂) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hYcov]
  have hZsplit : Z = (Z ∩ V₁) ∪ (Z ∩ V₂) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hZcov]
  have hdY : Disjoint (Y ∩ V₁) (Y ∩ V₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hdZ : Disjoint (Z ∩ V₁) (Z ∩ V₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hYcard : Y.card = (Y ∩ V₁).card + (Y ∩ V₂).card := by
    conv_lhs => rw [hYsplit]
    exact Finset.card_union_of_disjoint hdY
  have hZcard : Z.card = (Z ∩ V₁).card + (Z ∩ V₂).card := by
    conv_lhs => rw [hZsplit]
    exact Finset.card_union_of_disjoint hdZ
  have hexp : Y.card + Z.card =
      ((Y ∩ V₁).card + (Z ∩ V₁).card) + ((Y ∩ V₂).card + (Z ∩ V₂).card) := by omega
  rw [hexp, pow_add, Nat.cast_mul, mul_pow, div_mul_div_comm]

/-- **Exact disjoint-block multiplicativity of real relative rank (`CELS '18` Prop. 2(3)):**
`relrk Y Z (P * Q) = relrk (Y ∩ V₁) (Z ∩ V₁) P * relrk (Y ∩ V₂) (Z ∩ V₂) Q`. -/
theorem relrk_mul_eq {n : Nat} {F : Type} [Field F]
    (Y Z V₁ V₂ : Finset (Fin n)) (P Q : MvPolynomial (Fin n) F)
    (hP : DependsOnlyOn P V₁) (hQ : DependsOnlyOn Q V₂) (hdisj : Disjoint V₁ V₂)
    (hYcov : Y ⊆ V₁ ∪ V₂) (hZcov : Z ⊆ V₁ ∪ V₂) :
    relrk Y Z (P * Q) =
      relrk (Y ∩ V₁) (Z ∩ V₁) P * relrk (Y ∩ V₂) (Z ∩ V₂) Q := by
  have hsq : (relrk Y Z (P * Q)) ^ 2 =
      (relrk (Y ∩ V₁) (Z ∩ V₁) P * relrk (Y ∩ V₂) (Z ∩ V₂) Q) ^ 2 := by
    rw [mul_pow, relrk_sq_eq_relrkSq, relrk_sq_eq_relrkSq, relrk_sq_eq_relrkSq,
      ← Rat.cast_mul, relrkSq_mul_eq Y Z V₁ V₂ P Q hP hQ hdisj hYcov hZcov]
  have h1 := relrk_nonneg Y Z (P * Q)
  have h2 := mul_nonneg (relrk_nonneg (Y ∩ V₁) (Z ∩ V₁) P) (relrk_nonneg (Y ∩ V₂) (Z ∩ V₂) Q)
  nlinarith

private theorem mem_foldr_union_iff {α : Type*} [DecidableEq α]
    (xs : List (Finset α)) (a : α) :
    a ∈ xs.foldr (· ∪ ·) ∅ ↔ ∃ V ∈ xs, a ∈ V := by
  induction xs with
  | nil => simp
  | cons V Vs ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
      constructor
      · rintro (hV | ⟨W, hW, ha⟩)
        · exact ⟨V, Or.inl rfl, hV⟩
        · exact ⟨W, Or.inr hW, ha⟩
      · rintro ⟨W, rfl | hW, ha⟩
        · exact Or.inl ha
        · exact Or.inr ⟨W, hW, ha⟩

/-- List-product multiplicativity of real relative rank over pairwise disjoint blocks partitioning
`Y ∪ Z`. -/
theorem relrk_list_prod_eq {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) :
    ∀ (ps : List (Finset (Fin n) × MvPolynomial (Fin n) F)),
      (ps.map Prod.fst).Pairwise Disjoint →
      (∀ p ∈ ps, DependsOnlyOn p.2 p.1) →
      Y ⊆ (ps.map Prod.fst).foldr (· ∪ ·) ∅ →
      Z ⊆ (ps.map Prod.fst).foldr (· ∪ ·) ∅ →
      relrk Y Z (ps.map Prod.snd).prod =
        (ps.map fun p => relrk (Y ∩ p.1) (Z ∩ p.1) p.2).prod
  | [], _, _, hY, hZ => by
      simp only [List.map_nil, List.foldr_nil, Finset.subset_empty] at hY hZ
      subst hY; subst hZ
      have hr : (partMatrix (∅ : Finset (Fin n)) ∅ (1 : MvPolynomial (Fin n) F)).rank = 1 := by
        have h1 : partMatrix (∅ : Finset (Fin n)) ∅ (1 : MvPolynomial (Fin n) F) =
            (1 : Matrix ↥((∅ : Finset (Fin n)).powerset) ↥((∅ : Finset (Fin n)).powerset) F) := by
          ext S T
          have hS : S.1 = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp S.2)
          have hT : T.1 = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp T.2)
          have hST : S = T := Subtype.ext (hS.trans hT.symm)
          subst hST
          simp only [partMatrix, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, hS,
            Finset.union_idempotent, subsetMono_empty, MvPolynomial.coeff_one, ↓reduceIte]
        rw [h1, Matrix.rank_one, Fintype.card_coe, Finset.card_powerset, Finset.card_empty, pow_zero]
      simp only [List.map_nil, List.prod_nil, relrk, hr, Finset.card_empty, add_zero, pow_zero,
        Real.sqrt_one, Nat.cast_one, div_one]
  | p :: tl, hpd, hdep, hY, hZ => by
      obtain ⟨hp_disj, htl_pd⟩ := List.pairwise_cons.mp hpd
      let U := (tl.map Prod.fst).foldr (· ∪ ·) ∅
      have hdisjU : Disjoint p.1 U := by
        rw [Finset.disjoint_right]
        intro x hxU hx1
        obtain ⟨V, hV, hxV⟩ := (mem_foldr_union_iff (tl.map Prod.fst) x).mp hxU
        exact Finset.disjoint_left.mp (hp_disj V hV) hx1 hxV
      have hdep_tl : DependsOnlyOn (tl.map Prod.snd).prod U := by
        have hgo : ∀ (qs : List (Finset (Fin n) × MvPolynomial (Fin n) F)),
            (∀ q ∈ qs, DependsOnlyOn q.2 q.1) →
            DependsOnlyOn (qs.map Prod.snd).prod ((qs.map Prod.fst).foldr (· ∪ ·) ∅) := by
          intro qs
          induction qs with
          | nil =>
              intro _; simp only [List.map_nil, List.prod_nil, List.foldr_nil]
              simpa using dependsOnlyOn_C (R := F) (n := n) 1 ∅
          | cons q qs ih =>
              intro hq
              simp only [List.map_cons, List.prod_cons, List.foldr_cons]
              exact dependsOnlyOn_mul (hq q List.mem_cons_self)
                (ih fun r hr => hq r (List.mem_cons_of_mem _ hr))
        exact hgo tl (fun q hq => hdep q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.prod_cons]
      rw [relrk_mul_eq Y Z p.1 U p.2 (tl.map Prod.snd).prod
        (hdep p List.mem_cons_self) hdep_tl hdisjU hY hZ]
      have hih := relrk_list_prod_eq (Y ∩ U) (Z ∩ U) tl htl_pd
        (fun q hq => hdep q (List.mem_cons_of_mem _ hq))
        Finset.inter_subset_right Finset.inter_subset_right
      rw [hih]
      congr 1
      have hmap : tl.map (fun q => relrk (Y ∩ U ∩ q.1) (Z ∩ U ∩ q.1) q.2) =
          tl.map (fun q => relrk (Y ∩ q.1) (Z ∩ q.1) q.2) := by
        refine List.map_congr_left fun q hq => ?_
        have hqU : q.1 ⊆ U := fun x hx =>
          (mem_foldr_union_iff (tl.map Prod.fst) x).mpr
            ⟨q.1, List.mem_map.mpr ⟨q, hq, rfl⟩, hx⟩
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hqU,
          Finset.inter_assoc, Finset.inter_eq_right.mpr hqU]
      rw [hmap]

/-- Bridge from `L.totalDegree ≤ 1` to `IsLinearPoly L`. -/
theorem isLinearPoly_of_totalDegree_le_one {n : Nat} {R : Type} [CommSemiring R]
    {L : MvPolynomial (Fin n) R} (hL : L.totalDegree ≤ 1) : IsLinearPoly L := by
  intro ν hν
  exact (Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hν).trans hL

/-- Linear-form relative rank upper bound (`CELS '18` §5.1):
for every degree-`≤ 1` polynomial `L` and disjoint `(Y, Z)`,
`relrkSq Y Z L ≤ 4 / 2 ^ (|Y| + |Z|)`. -/
theorem relrkSq_linear_le {n : Nat} {F : Type} [Field F]
    {Y Z : Finset (Fin n)} (hdisj : Disjoint Y Z)
    {L : MvPolynomial (Fin n) F} (hL : IsLinearPoly L) :
    relrkSq Y Z L ≤ 4 / (2 : ℚ) ^ (Y.card + Z.card) := by
  unfold relrkSq
  have hden : (0 : ℚ) ≤ (2 : ℚ) ^ (Y.card + Z.card) := pow_nonneg (by norm_num) _
  refine div_le_div_of_nonneg_right ?_ hden
  have hrk : (partMatrix Y Z L).rank ≤ 2 := partMatrix_rank_linear_le_two hdisj hL
  have hnat : (partMatrix Y Z L).rank ^ 2 ≤ 4 := by
    calc (partMatrix Y Z L).rank ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left hrk 2
      _ = 4 := by norm_num
  exact_mod_cast hnat

/-- Real linear-form relative-rank bound: `relrk Y Z L ≤ 2 / √(2^(|Y| + |Z|))`. -/
theorem relrk_linear_le {n : Nat} {F : Type} [Field F]
    {Y Z : Finset (Fin n)} (hdisj : Disjoint Y Z)
    {L : MvPolynomial (Fin n) F} (hL : IsLinearPoly L) :
    relrk Y Z L ≤ 2 / Real.sqrt ((2 : ℝ) ^ (Y.card + Z.card)) := by
  unfold relrk
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast partMatrix_rank_linear_le_two hdisj hL

/-- Full rank (`|Y| = |Z|` and `rank = 2 ^ |Y|`) implies `relrkSq = 1` and `relrk = 1`. -/
theorem relrk_eq_one_of_full_rank {n : Nat} {F : Type} [Field F]
    {Y Z : Finset (Fin n)} (hcard : Y.card = Z.card)
    {P : MvPolynomial (Fin n) F} (hrank : (partMatrix Y Z P).rank = 2 ^ Y.card) :
    relrkSq Y Z P = 1 ∧ relrk Y Z P = 1 := by
  have hsq : relrkSq Y Z P = 1 := by
    unfold relrkSq
    rw [hrank, hcard]
    have hpow : ((2 ^ Z.card : Nat) : ℚ) ^ 2 = (2 : ℚ) ^ (Z.card + Z.card) := by
      push_cast; rw [← pow_mul, mul_two]
    rw [hpow, div_self (pow_ne_zero _ (by norm_num))]
  refine ⟨hsq, ?_⟩
  have h1 : (relrk Y Z P) ^ 2 = 1 := by
    rw [relrk_sq_eq_relrkSq, hsq]; norm_num
  have hnn := relrk_nonneg Y Z P
  nlinarith

/-- Negative control 1 (odd total cardinality `|Y| = 2, |Z| = 1`): every linear form has
`relrkSq ≤ 1 / 2` (`rank ≤ 2 < 2 ^ (3 / 2)`). -/
theorem negctrl_odd_linear_relrkSq_le_half {n : Nat} {F : Type} [Field F]
    {Y Z : Finset (Fin n)} (hdisj : Disjoint Y Z)
    (hY : Y.card = 2) (hZ : Z.card = 1)
    {L : MvPolynomial (Fin n) F} (hL : IsLinearPoly L) :
    relrkSq Y Z L ≤ 1 / 2 := by
  have h := relrkSq_linear_le hdisj hL
  rw [hY, hZ] at h
  norm_num at h ⊢
  exact h

/-- Negative control 2 (balanced `|Y| = |Z| = 2`): every linear form has `relrk ≤ 1 / 2`
(`relrkSq ≤ 1 / 4`). -/
theorem negctrl_balanced_linear_relrk_le_half {n : Nat} {F : Type} [Field F]
    {Y Z : Finset (Fin n)} (hdisj : Disjoint Y Z)
    (hY : Y.card = 2) (hZ : Z.card = 2)
    {L : MvPolynomial (Fin n) F} (hL : IsLinearPoly L) :
    relrkSq Y Z L ≤ 1 / 4 ∧ relrk Y Z L ≤ 1 / 2 := by
  have hsq : relrkSq Y Z L ≤ 1 / 4 := by
    have h := relrkSq_linear_le hdisj hL
    rw [hY, hZ] at h
    norm_num at h ⊢
    exact h
  refine ⟨hsq, ?_⟩
  have hr : (relrk Y Z L) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [relrk_sq_eq_relrkSq]
    have hq : (relrkSq Y Z L : ℝ) ≤ ((1 : ℚ) / 4 : ℚ) := by exact_mod_cast hsq
    norm_num at hq ⊢
    linarith
  nlinarith [relrk_nonneg Y Z L]

/-! ## Section 2: Series-Parallel Polynomials `P^{(Δ)}` & Segment Hierarchy (`CELS '18` §3.1) -/

/-- Number of variables `n_Δ = 8 · (2m)^Δ` in the `CELS '18` series-parallel polynomial `P^{(Δ)}`. -/
def celsNumVars (m Δ : Nat) : Nat :=
  8 * (2 * m) ^ Δ

/-- Base variable count: `celsNumVars m 0 = 8`. -/
@[simp] theorem celsNumVars_zero (m : Nat) : celsNumVars m 0 = 8 := by
  simp [celsNumVars]

/-- Recursive variable count: `celsNumVars m (Δ + 1) = 2 * m * celsNumVars m Δ`. -/
theorem celsNumVars_succ (m Δ : Nat) :
    celsNumVars m (Δ + 1) = 2 * m * celsNumVars m Δ := by
  unfold celsNumVars
  rw [pow_succ]
  ring

/-- Factorization of `celsNumVars m Δ'` into `(2m)^(Δ' - Δ)` clones of `celsNumVars m Δ`. -/
theorem celsNumVars_clone_mul (m : Nat) {Δ Δ' : Nat} (h : Δ ≤ Δ') :
    celsNumVars m Δ' = (2 * m) ^ (Δ' - Δ) * celsNumVars m Δ := by
  unfold celsNumVars
  calc 8 * (2 * m) ^ Δ'
      = 8 * (2 * m) ^ ((Δ' - Δ) + Δ) := by rw [Nat.sub_add_cancel h]
    _ = 8 * ((2 * m) ^ (Δ' - Δ) * (2 * m) ^ Δ) := by rw [pow_add]
    _ = (2 * m) ^ (Δ' - Δ) * (8 * (2 * m) ^ Δ) := by ring

/-- Variable count of one `X^{(Δ+1)}`-segment is `2 * celsNumVars m Δ`. -/
def celsSegSize (m Δ : Nat) : Nat :=
  2 * celsNumVars m Δ

/-- Positivity of `celsNumVars m Δ` whenever `1 ≤ m`. -/
theorem celsNumVars_pos {m : Nat} (hm : 1 ≤ m) (Δ : Nat) : 0 < celsNumVars m Δ := by
  unfold celsNumVars
  exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

/-- Half-segment embedding `X^{(Δ)} ↪ X^{(Δ+1)}` placing copy `(i, b)` (`i < m, b < 2`)
at contiguous offset `(2 * i + b) * n_Δ`. -/
def celsHalfEmb (m Δ : Nat) (i : Fin m) (b : Fin 2) :
    Fin (celsNumVars m Δ) ↪ Fin (celsNumVars m (Δ + 1)) where
  toFun x :=
    ⟨(2 * i.val + b.val) * celsNumVars m Δ + x.val, by
      rw [celsNumVars_succ]
      have hidx : 2 * i.val + b.val + 1 ≤ 2 * m := by omega
      have hmul : (2 * i.val + b.val + 1) * celsNumVars m Δ ≤ 2 * m * celsNumVars m Δ :=
        Nat.mul_le_mul_right _ hidx
      rw [Nat.add_mul, one_mul] at hmul
      omega⟩
  inj' x₁ x₂ h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

/-- Disjointness of `celsHalfEmb` images for distinct `(i, b)` pairs. -/
theorem celsHalfEmb_disjoint {m Δ : Nat} {i₁ i₂ : Fin m} {b₁ b₂ : Fin 2}
    (hne : (i₁, b₁) ≠ (i₂, b₂)) :
    Disjoint (Finset.univ.image (celsHalfEmb m Δ i₁ b₁))
      (Finset.univ.image (celsHalfEmb m Δ i₂ b₂)) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hy₁
  obtain ⟨x₂, _, hEq⟩ := Finset.mem_image.mp hy₂
  have hv : (2 * i₂.val + b₂.val) * celsNumVars m Δ + x₂.val =
      (2 * i₁.val + b₁.val) * celsNumVars m Δ + x₁.val := congrArg Fin.val hEq
  have hx₁ : x₁.val < celsNumVars m Δ := x₁.isLt
  have hx₂ : x₂.val < celsNumVars m Δ := x₂.isLt
  have hidx_ne : 2 * i₁.val + b₁.val ≠ 2 * i₂.val + b₂.val := by
    intro h
    have hi : i₁ = i₂ := Fin.ext (by omega)
    have hb : b₁ = b₂ := Fin.ext (by omega)
    exact hne (by rw [hi, hb])
  rcases Nat.lt_or_gt.mp hidx_ne with h1 | h2
  · have hstep : (2 * i₁.val + b₁.val + 1) * celsNumVars m Δ ≤
        (2 * i₂.val + b₂.val) * celsNumVars m Δ := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, one_mul] at hstep
    omega
  · have hstep : (2 * i₂.val + b₂.val + 1) * celsNumVars m Δ ≤
        (2 * i₁.val + b₁.val) * celsNumVars m Δ := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at hstep
    omega

/-- Clone embedding `X^{(Δ)} ↪ X^{(Δ')}` for `Δ ≤ Δ'` and clone index `ω : Fin ((2 * m)^(Δ' - Δ))`. -/
def celsCloneEmb (m : Nat) {Δ Δ' : Nat} (h : Δ ≤ Δ') (ω : Fin ((2 * m) ^ (Δ' - Δ))) :
    Fin (celsNumVars m Δ) ↪ Fin (celsNumVars m Δ') where
  toFun x :=
    ⟨ω.val * celsNumVars m Δ + x.val, by
      rw [celsNumVars_clone_mul m h]
      have hmul : (ω.val + 1) * celsNumVars m Δ ≤ (2 * m) ^ (Δ' - Δ) * celsNumVars m Δ :=
        Nat.mul_le_mul_right _ ω.isLt
      rw [Nat.add_mul, one_mul] at hmul
      omega⟩
  inj' x₁ x₂ hx := by
    apply Fin.ext
    have hv := congrArg Fin.val hx
    dsimp only at hv
    omega

/-- Distinct clones in `X^{(Δ')}` have disjoint variable sets. -/
theorem celsCloneEmb_disjoint {m Δ Δ' : Nat} (h : Δ ≤ Δ')
    {ω₁ ω₂ : Fin ((2 * m) ^ (Δ' - Δ))} (hne : ω₁ ≠ ω₂) :
    Disjoint (Finset.univ.image (celsCloneEmb m h ω₁))
      (Finset.univ.image (celsCloneEmb m h ω₂)) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hy₁
  obtain ⟨x₂, _, hEq⟩ := Finset.mem_image.mp hy₂
  have hv : ω₂.val * celsNumVars m Δ + x₂.val = ω₁.val * celsNumVars m Δ + x₁.val :=
    congrArg Fin.val hEq
  have hx₁ : x₁.val < celsNumVars m Δ := x₁.isLt
  have hx₂ : x₂.val < celsNumVars m Δ := x₂.isLt
  have hne' : ω₁.val ≠ ω₂.val := fun hval => hne (Fin.ext hval)
  rcases Nat.lt_or_gt.mp hne' with h1 | h2
  · have hstep : (ω₁.val + 1) * celsNumVars m Δ ≤ ω₂.val * celsNumVars m Δ :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, one_mul] at hstep
    omega
  · have hstep : (ω₂.val + 1) * celsNumVars m Δ ≤ ω₁.val * celsNumVars m Δ :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at hstep
    omega

/-- The `CELS '18` series-parallel hard polynomial `P^{(Δ)}(X^{(Δ)})` over any commutative
semiring `F` (`CELS '18` §3.1, Proposition 11):
- `P^{(0)} = (X_0 X_1 + X_2 X_3)(X_4 X_5 + X_6 X_7)`;
- `P^{(Δ+1)} = ∏_{i < m} (P^{(Δ)}(X_{i,0}) + P^{(Δ)}(X_{i,1}))`. -/
noncomputable def celsPoly (F : Type) [CommSemiring F] (m : Nat) :
    (Δ : Nat) → MvPolynomial (Fin (celsNumVars m Δ)) F
  | 0 =>
      (MvPolynomial.X ⟨0, by simp⟩ * MvPolynomial.X ⟨1, by simp⟩ +
       MvPolynomial.X ⟨2, by simp⟩ * MvPolynomial.X ⟨3, by simp⟩) *
      (MvPolynomial.X ⟨4, by simp⟩ * MvPolynomial.X ⟨5, by simp⟩ +
       MvPolynomial.X ⟨6, by simp⟩ * MvPolynomial.X ⟨7, by simp⟩)
  | Δ + 1 =>
      ∏ i : Fin m,
        (MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ) +
         MvPolynomial.rename (celsHalfEmb m Δ i 1) (celsPoly F m Δ))

/-- Helper predicate: every monomial in `P.support` has individual degree at most `1`. -/
def IsMultilinearPoly {n : Nat} {R : Type} [CommSemiring R] (P : MvPolynomial (Fin n) R) : Prop :=
  ∀ μ ∈ P.support, ∀ v : Fin n, μ v ≤ 1

/-- Single variable `X i` is multilinear. -/
theorem isMultilinearPoly_X {n : Nat} {R : Type} [CommSemiring R] (i : Fin n) :
    IsMultilinearPoly (MvPolynomial.X i : MvPolynomial (Fin n) R) := by
  intro μ hμ v
  have hc := MvPolynomial.mem_support_iff.mp hμ
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hc
  split_ifs at hc with h
  · subst h
    simp only [Finsupp.single_apply]
    split_ifs <;> omega
  · exact absurd rfl hc

/-- Addition preserves `IsMultilinearPoly`. -/
theorem isMultilinearPoly_add {n : Nat} {R : Type} [CommSemiring R]
    {P Q : MvPolynomial (Fin n) R} (hP : IsMultilinearPoly P) (hQ : IsMultilinearPoly Q) :
    IsMultilinearPoly (P + Q) := by
  intro μ hμ v
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
  · exact hP μ h1 v
  · exact hQ μ h2 v

/-- Product of multilinear polynomials on disjoint variable sets is multilinear. -/
theorem isMultilinearPoly_mul_disjoint {n : Nat} {R : Type} [CommSemiring R]
    {P Q : MvPolynomial (Fin n) R} {V W : Finset (Fin n)}
    (hPV : DependsOnlyOn P V) (hQW : DependsOnlyOn Q W) (hdisj : Disjoint V W)
    (hP : IsMultilinearPoly P) (hQ : IsMultilinearPoly Q) :
    IsMultilinearPoly (P * Q) := by
  intro μ hμ v
  have hc := MvPolynomial.mem_support_iff.mp hμ
  rw [MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨μ₁, μ₂⟩, hmem, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h1 : μ₁ ∈ P.support := MvPolynomial.mem_support_iff.mpr (fun h0 => hprod (by simp [h0]))
  have h2 : μ₂ ∈ Q.support := MvPolynomial.mem_support_iff.mpr (fun h0 => hprod (by simp [h0]))
  have hsum : μ₁ + μ₂ = μ := Finset.mem_antidiagonal.mp hmem
  rw [← hsum, Finsupp.add_apply]
  have hle1 := hP μ₁ h1 v
  have hle2 := hQ μ₂ h2 v
  by_cases h10 : μ₁ v = 0
  · omega
  · have hv1 := hPV μ₁ h1 v h10
    have hv2 : μ₂ v = 0 := by
      by_contra h20
      exact Finset.disjoint_left.mp hdisj hv1 (hQW μ₂ h2 v h20)
    omega

/-- Injective variable renaming preserves `DependsOnlyOn` (onto image) and `IsMultilinearPoly`. -/
theorem rename_dependsOnlyOn_and_multilinear {a b : Nat} {R : Type} [CommSemiring R]
    (e : Fin a ↪ Fin b) {P : MvPolynomial (Fin a) R} (hP : IsMultilinearPoly P) :
    DependsOnlyOn (MvPolynomial.rename e P) (Finset.univ.image e) ∧
    IsMultilinearPoly (MvPolynomial.rename e P) := by
  classical
  have hsupp : ∀ μ ∈ (MvPolynomial.rename e P).support,
      ∃ ν ∈ P.support, Finsupp.mapDomain e ν = μ := by
    intro μ hμ
    rw [MvPolynomial.support_rename_of_injective e.injective] at hμ
    exact Finset.mem_image.mp hμ
  refine ⟨?_, ?_⟩
  · intro μ hμ v hv
    obtain ⟨ν, hν, rfl⟩ := hsupp μ hμ
    by_contra hnot
    apply hv
    refine Finsupp.mapDomain_of_notMem_range (f := (e : Fin a → Fin b)) (x := ν) (a := v) ?_
    rintro ⟨x, rfl⟩
    exact hnot (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
  · intro μ hμ v
    obtain ⟨ν, hν, rfl⟩ := hsupp μ hμ
    by_cases hv : v ∈ Set.range (e : Fin a → Fin b)
    · obtain ⟨x, rfl⟩ := hv
      have hval : (Finsupp.mapDomain (e : Fin a → Fin b) ν) (e x) = ν x := by
        rw [Finsupp.mapDomain]
        simp [Finsupp.sum_apply, Finsupp.single_apply, e.injective.eq_iff]
        exact fun h => h.symm
      rw [hval]
      exact hP ν hν x
    · rw [Finsupp.mapDomain_of_notMem_range (f := (e : Fin a → Fin b)) (x := ν) (a := v) hv]; omega

/-- Every monomial in `celsPoly F m Δ` is multilinear (individual variable degree `≤ 1`). -/
theorem celsPoly_multilinear (F : Type) [CommSemiring F] (m : Nat) :
    ∀ Δ : Nat, IsMultilinearPoly (celsPoly F m Δ) := by
  intro Δ
  induction Δ with
  | zero =>
      let x0 : Fin (celsNumVars m 0) := ⟨0, by simp⟩
      let x1 : Fin (celsNumVars m 0) := ⟨1, by simp⟩
      let x2 : Fin (celsNumVars m 0) := ⟨2, by simp⟩
      let x3 : Fin (celsNumVars m 0) := ⟨3, by simp⟩
      let x4 : Fin (celsNumVars m 0) := ⟨4, by simp⟩
      let x5 : Fin (celsNumVars m 0) := ⟨5, by simp⟩
      let x6 : Fin (celsNumVars m 0) := ⟨6, by simp⟩
      let x7 : Fin (celsNumVars m 0) := ⟨7, by simp⟩
      have hpair : ∀ (a b : Fin (celsNumVars m 0)), a ≠ b →
          DependsOnlyOn (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial _ F) ({a} ∪ {b}) ∧
          IsMultilinearPoly (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial _ F) := by
        intro a b hab
        have hd : Disjoint ({a} : Finset _) {b} := Finset.disjoint_singleton.mpr hab
        exact ⟨dependsOnlyOn_mul (dependsOnlyOn_X (R := F) (Finset.mem_singleton_self a))
            (dependsOnlyOn_X (R := F) (Finset.mem_singleton_self b)),
          isMultilinearPoly_mul_disjoint
            (dependsOnlyOn_X (R := F) (Finset.mem_singleton_self a))
            (dependsOnlyOn_X (R := F) (Finset.mem_singleton_self b))
            hd (isMultilinearPoly_X a) (isMultilinearPoly_X b)⟩
      obtain ⟨hd01, hm01⟩ := hpair x0 x1 (by simp [x0, x1, Fin.ext_iff])
      obtain ⟨hd23, hm23⟩ := hpair x2 x3 (by simp [x2, x3, Fin.ext_iff])
      obtain ⟨hd45, hm45⟩ := hpair x4 x5 (by simp [x4, x5, Fin.ext_iff])
      obtain ⟨hd67, hm67⟩ := hpair x6 x7 (by simp [x6, x7, Fin.ext_iff])
      have hLdep : DependsOnlyOn
          (MvPolynomial.X x0 * MvPolynomial.X x1 + MvPolynomial.X x2 * MvPolynomial.X x3 :
            MvPolynomial _ F) (({x0} ∪ {x1}) ∪ ({x2} ∪ {x3})) :=
        dependsOnlyOn_add (dependsOnlyOn_mono Finset.subset_union_left hd01)
          (dependsOnlyOn_mono Finset.subset_union_right hd23)
      have hRdep : DependsOnlyOn
          (MvPolynomial.X x4 * MvPolynomial.X x5 + MvPolynomial.X x6 * MvPolynomial.X x7 :
            MvPolynomial _ F) (({x4} ∪ {x5}) ∪ ({x6} ∪ {x7})) :=
        dependsOnlyOn_add (dependsOnlyOn_mono Finset.subset_union_left hd45)
          (dependsOnlyOn_mono Finset.subset_union_right hd67)
      have hdLR : Disjoint ((({x0} ∪ {x1}) ∪ ({x2} ∪ {x3})) : Finset _)
          ((({x4} ∪ {x5}) ∪ ({x6} ∪ {x7})) : Finset _) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_union, Finset.mem_singleton] at ha hb
        rcases ha with (rfl | rfl) | (rfl | rfl) <;>
          rcases hb with (h | h) | (h | h) <;>
          have := congrArg Fin.val h <;> simp [x0, x1, x2, x3, x4, x5, x6, x7] at this
      exact isMultilinearPoly_mul_disjoint hLdep hRdep hdLR
        (isMultilinearPoly_add hm01 hm23) (isMultilinearPoly_add hm45 hm67)
  | succ Δ ih =>
      have hfactor : ∀ i : Fin m,
          let Fi := MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ) +
                    MvPolynomial.rename (celsHalfEmb m Δ i 1) (celsPoly F m Δ)
          DependsOnlyOn Fi (Finset.univ.image (celsHalfEmb m Δ i 0) ∪
              Finset.univ.image (celsHalfEmb m Δ i 1)) ∧
          IsMultilinearPoly Fi := by
        intro i
        obtain ⟨hd0, hm0⟩ := rename_dependsOnlyOn_and_multilinear (celsHalfEmb m Δ i 0) ih
        obtain ⟨hd1, hm1⟩ := rename_dependsOnlyOn_and_multilinear (celsHalfEmb m Δ i 1) ih
        exact ⟨dependsOnlyOn_add (dependsOnlyOn_mono Finset.subset_union_left hd0)
          (dependsOnlyOn_mono Finset.subset_union_right hd1),
          isMultilinearPoly_add hm0 hm1⟩
      have hprod_ml : ∀ (S : Finset (Fin m)),
          DependsOnlyOn (∏ i ∈ S, (MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ) +
            MvPolynomial.rename (celsHalfEmb m Δ i 1) (celsPoly F m Δ)))
            (S.biUnion fun i => Finset.univ.image (celsHalfEmb m Δ i 0) ∪
              Finset.univ.image (celsHalfEmb m Δ i 1)) ∧
          IsMultilinearPoly (∏ i ∈ S, (MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ) +
            MvPolynomial.rename (celsHalfEmb m Δ i 1) (celsPoly F m Δ))) := by
        intro S
        induction S using Finset.induction with
        | empty =>
            refine ⟨by simpa using dependsOnlyOn_C (R := F) 1 ∅, ?_⟩
            intro μ hμ v
            simp only [Finset.prod_empty] at hμ
            have hc := MvPolynomial.mem_support_iff.mp hμ
            rw [MvPolynomial.coeff_one] at hc
            split_ifs at hc with h0
            · subst h0; simp
            · exact absurd rfl hc
        | insert a S ha ihS =>
            rw [Finset.prod_insert ha, Finset.biUnion_insert]
            obtain ⟨hda, hma⟩ := hfactor a
            obtain ⟨hdS, hmS⟩ := ihS
            have hdisj : Disjoint
                (Finset.univ.image (celsHalfEmb m Δ a 0) ∪ Finset.univ.image (celsHalfEmb m Δ a 1))
                (S.biUnion fun i => Finset.univ.image (celsHalfEmb m Δ i 0) ∪
                  Finset.univ.image (celsHalfEmb m Δ i 1)) := by
              rw [Finset.disjoint_biUnion_right]
              intro i hi
              have hne : a ≠ i := fun h => ha (h ▸ hi)
              exact Finset.disjoint_union_left.mpr
                ⟨Finset.disjoint_union_right.mpr
                  ⟨celsHalfEmb_disjoint (by simp [hne]), celsHalfEmb_disjoint (by simp [hne])⟩,
                 Finset.disjoint_union_right.mpr
                  ⟨celsHalfEmb_disjoint (by simp [hne]), celsHalfEmb_disjoint (by simp [hne])⟩⟩
            exact ⟨dependsOnlyOn_mul hda hdS, isMultilinearPoly_mul_disjoint hda hdS hdisj hma hmS⟩
      exact (hprod_ml Finset.univ).2

/-! ### Explicit `O(n_Δ)`-Size `(ΠΣ)^Δ Π` Upper-Bound Circuit (`CELS '18` Proposition 11(3)) -/

/-- Auxiliary evaluation lemma: renaming variables commutes with `MultilinAC0Circuit.evalGate`
when an embedded subcircuit occupies indices `[base, base + N)`. -/
private theorem evalGate_embedded_copy {F : Type} [CommSemiring F] {a b : Nat}
    (C : MultilinAC0Circuit F a) (D : MultilinAC0Circuit F b)
    (e : Fin a ↪ Fin b) (emb : Fin C.numGates → Fin D.numGates)
    (hgate : ∀ g : Fin C.numGates,
      D.gates (emb g) = match C.gates g with
        | .const c => .const c
        | .var i => .var (e i)
        | .sum ts => .sum (ts.map fun p => (p.1, emb p.2))
        | .prod c fs => .prod c (fs.map emb)) :
    ∀ k : Nat, ∀ g : Fin C.numGates, C.depth g ≤ k →
      D.evalGate (emb g) = MvPolynomial.rename e (C.evalGate g) := by
  intro k
  induction k with
  | zero =>
      intro g hdg
      have h0 : C.depth g = 0 := Nat.eq_zero_of_le_zero hdg
      cases hg : C.gates g with
      | const c =>
          have hDg := hgate g; rw [hg] at hDg
          rw [D.evalGate_const hDg, C.evalGate_const hg, MvPolynomial.rename_C]
      | var i =>
          have hDg := hgate g; rw [hg] at hDg
          rw [D.evalGate_var hDg, C.evalGate_var hg, MvPolynomial.rename_X]
      | sum ts =>
          have hDg := hgate g; rw [hg] at hDg
          have hts : ts = [] := by
            cases ts with
            | nil => rfl
            | cons p _ =>
                have hv := C.valid g; rw [hg] at hv
                have hlt := (hv p List.mem_cons_self).1; omega
          subst hts
          rw [D.evalGate_sum hDg, C.evalGate_sum hg]; simp
      | prod c fs =>
          have hDg := hgate g; rw [hg] at hDg
          have hfs : fs = [] := by
            cases fs with
            | nil => rfl
            | cons u _ =>
                have hv := C.valid g; rw [hg] at hv
                have hlt := (hv.2.2 u List.mem_cons_self).1; omega
          subst hfs
          rw [D.evalGate_prod hDg, C.evalGate_prod hg]; simp
  | succ k ih =>
      intro g hdg
      cases hg : C.gates g with
      | const c =>
          have hDg := hgate g; rw [hg] at hDg
          rw [D.evalGate_const hDg, C.evalGate_const hg, MvPolynomial.rename_C]
      | var i =>
          have hDg := hgate g; rw [hg] at hDg
          rw [D.evalGate_var hDg, C.evalGate_var hg, MvPolynomial.rename_X]
      | sum ts =>
          have hDg := hgate g; rw [hg] at hDg
          rw [D.evalGate_sum hDg, C.evalGate_sum hg, map_list_sum, List.map_map, List.map_map]
          congr 1
          refine List.map_congr_left fun p hp => ?_
          have hv := C.valid g; rw [hg] at hv
          have hlt := (hv p hp).1
          simp only [Function.comp_apply, map_mul, MvPolynomial.rename_C]
          rw [ih p.2 (by omega)]
      | prod c fs =>
          have hDg := hgate g; rw [hg] at hDg
          rw [D.evalGate_prod hDg, C.evalGate_prod hg, map_mul, MvPolynomial.rename_C,
            map_list_prod, List.map_map, List.map_map]
          congr 2
          refine List.map_congr_left fun u hu => ?_
          have hv := C.valid g; rw [hg] at hv
          have hlt := (hv.2.2 u hu).1
          simp only [Function.comp_apply]
          rw [ih u (by omega)]

/-- Canonical base variable index `Fin (celsNumVars m 0)` from `k < 8`. -/
private def celsVar0 (m : Nat) (k : Nat) (hk : k < 8) : Fin (celsNumVars m 0) :=
  ⟨k, by rw [celsNumVars_zero]; exact hk⟩

/-- Base `ΣΠ` syntactically multilinear circuit computing `celsPoly F m 0` (`P^{(0)}`) with
`prodDepth = 1`, `depth = 2`, and size `33 ≤ 6 * celsNumVars m 0`. -/
def celsBaseCirc0 (F : Type) [CommSemiring F] (m : Nat) :
    MultilinAC0Circuit F (celsNumVars m 0) where
  numGates := 13
  gates g :=
    if h : g.val < 8 then .var (celsVar0 m g.val h)
    else if g.val = 8 then
      .prod 1 [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩]
    else if g.val = 9 then
      .prod 1 [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩]
    else if g.val = 10 then
      .prod 1 [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩]
    else if g.val = 11 then
      .prod 1 [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩]
    else
      .sum [(1, ⟨8, by omega⟩), (1, ⟨9, by omega⟩), (1, ⟨10, by omega⟩), (1, ⟨11, by omega⟩)]
  output := ⟨12, by omega⟩
  vars g :=
    if h : g.val < 8 then {celsVar0 m g.val h}
    else if g.val = 8 then
      {celsVar0 m 0 (by omega), celsVar0 m 1 (by omega),
       celsVar0 m 4 (by omega), celsVar0 m 5 (by omega)}
    else if g.val = 9 then
      {celsVar0 m 0 (by omega), celsVar0 m 1 (by omega),
       celsVar0 m 6 (by omega), celsVar0 m 7 (by omega)}
    else if g.val = 10 then
      {celsVar0 m 2 (by omega), celsVar0 m 3 (by omega),
       celsVar0 m 4 (by omega), celsVar0 m 5 (by omega)}
    else if g.val = 11 then
      {celsVar0 m 2 (by omega), celsVar0 m 3 (by omega),
       celsVar0 m 6 (by omega), celsVar0 m 7 (by omega)}
    else Finset.univ
  depth g := if g.val < 8 then 0 else if g.val < 12 then 1 else 2
  prodDepth g := if g.val < 8 then 0 else 1
  valid g := by
    fin_cases g
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · refine ⟨by decide, ?_, ?_⟩
      · simp [celsVar0, Fin.ext_iff]
      · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> simp
    · refine ⟨by decide, ?_, ?_⟩
      · simp [celsVar0, Fin.ext_iff]
      · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> simp
    · refine ⟨by decide, ?_, ?_⟩
      · simp [celsVar0, Fin.ext_iff]
      · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> simp
    · refine ⟨by decide, ?_, ?_⟩
      · simp [celsVar0, Fin.ext_iff]
      · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> simp
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [AC0Gate.isSum]

/-- Specification of `celsBaseCirc0`: evaluates to `celsPoly F m 0`, has `prodDepth = 1`,
`depth = 2`, and size `33 ≤ 6 * celsNumVars m 0`. -/
theorem celsBaseCirc0_spec (F : Type) [CommSemiring F] (m : Nat) :
    (celsBaseCirc0 F m).eval = celsPoly F m 0 ∧
    (celsBaseCirc0 F m).prodDepth (celsBaseCirc0 F m).output = 1 ∧
    (celsBaseCirc0 F m).depth (celsBaseCirc0 F m).output = 2 ∧
    (celsBaseCirc0 F m).size = 33 := by
  have hv : ∀ (k : Nat) (hk : k < 8),
      (celsBaseCirc0 F m).evalGate ⟨k, by change k < 13; omega⟩ =
        MvPolynomial.X (celsVar0 m k hk) := by
    intro k hk
    apply (celsBaseCirc0 F m).evalGate_var
    simp [celsBaseCirc0, hk]
  have hp8 : (celsBaseCirc0 F m).evalGate ⟨8, by change 8 < 13; omega⟩ =
      MvPolynomial.X (celsVar0 m 0 (by omega)) * MvPolynomial.X (celsVar0 m 1 (by omega)) *
      MvPolynomial.X (celsVar0 m 4 (by omega)) * MvPolynomial.X (celsVar0 m 5 (by omega)) := by
    have hg : (celsBaseCirc0 F m).gates ⟨8, by change 8 < 13; omega⟩ =
        .prod 1 [⟨0, by change 0 < 13; omega⟩, ⟨1, by change 1 < 13; omega⟩,
          ⟨4, by change 4 < 13; omega⟩, ⟨5, by change 5 < 13; omega⟩] := rfl
    rw [(celsBaseCirc0 F m).evalGate_prod hg]
    simp [hv 0 (by omega), hv 1 (by omega), hv 4 (by omega), hv 5 (by omega), mul_assoc]
  have hp9 : (celsBaseCirc0 F m).evalGate ⟨9, by change 9 < 13; omega⟩ =
      MvPolynomial.X (celsVar0 m 0 (by omega)) * MvPolynomial.X (celsVar0 m 1 (by omega)) *
      MvPolynomial.X (celsVar0 m 6 (by omega)) * MvPolynomial.X (celsVar0 m 7 (by omega)) := by
    have hg : (celsBaseCirc0 F m).gates ⟨9, by change 9 < 13; omega⟩ =
        .prod 1 [⟨0, by change 0 < 13; omega⟩, ⟨1, by change 1 < 13; omega⟩,
          ⟨6, by change 6 < 13; omega⟩, ⟨7, by change 7 < 13; omega⟩] := rfl
    rw [(celsBaseCirc0 F m).evalGate_prod hg]
    simp [hv 0 (by omega), hv 1 (by omega), hv 6 (by omega), hv 7 (by omega), mul_assoc]
  have hp10 : (celsBaseCirc0 F m).evalGate ⟨10, by change 10 < 13; omega⟩ =
      MvPolynomial.X (celsVar0 m 2 (by omega)) * MvPolynomial.X (celsVar0 m 3 (by omega)) *
      MvPolynomial.X (celsVar0 m 4 (by omega)) * MvPolynomial.X (celsVar0 m 5 (by omega)) := by
    have hg : (celsBaseCirc0 F m).gates ⟨10, by change 10 < 13; omega⟩ =
        .prod 1 [⟨2, by change 2 < 13; omega⟩, ⟨3, by change 3 < 13; omega⟩,
          ⟨4, by change 4 < 13; omega⟩, ⟨5, by change 5 < 13; omega⟩] := rfl
    rw [(celsBaseCirc0 F m).evalGate_prod hg]
    simp [hv 2 (by omega), hv 3 (by omega), hv 4 (by omega), hv 5 (by omega), mul_assoc]
  have hp11 : (celsBaseCirc0 F m).evalGate ⟨11, by change 11 < 13; omega⟩ =
      MvPolynomial.X (celsVar0 m 2 (by omega)) * MvPolynomial.X (celsVar0 m 3 (by omega)) *
      MvPolynomial.X (celsVar0 m 6 (by omega)) * MvPolynomial.X (celsVar0 m 7 (by omega)) := by
    have hg : (celsBaseCirc0 F m).gates ⟨11, by change 11 < 13; omega⟩ =
        .prod 1 [⟨2, by change 2 < 13; omega⟩, ⟨3, by change 3 < 13; omega⟩,
          ⟨6, by change 6 < 13; omega⟩, ⟨7, by change 7 < 13; omega⟩] := rfl
    rw [(celsBaseCirc0 F m).evalGate_prod hg]
    simp [hv 2 (by omega), hv 3 (by omega), hv 6 (by omega), hv 7 (by omega), mul_assoc]
  refine ⟨?_, rfl, rfl, ?_⟩
  · unfold MultilinAC0Circuit.eval
    have hg : (celsBaseCirc0 F m).gates (celsBaseCirc0 F m).output =
        .sum [(1, ⟨8, by change 8 < 13; omega⟩), (1, ⟨9, by change 9 < 13; omega⟩),
          (1, ⟨10, by change 10 < 13; omega⟩), (1, ⟨11, by change 11 < 13; omega⟩)] := rfl
    rw [(celsBaseCirc0 F m).evalGate_sum hg]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul,
      hp8, hp9, hp10, hp11, celsPoly, celsVar0]
    ring
  · unfold MultilinAC0Circuit.size
    change ∑ g : Fin 13, (1 + ((celsBaseCirc0 F m).gates g).fanIn) = 33
    simp [Fin.sum_univ_succ, celsBaseCirc0, AC0Gate.fanIn]

/-- First-half index `a1 ∈ {0, 2}` for monomial `t ∈ Fin 4` of `P^{(0)}`. -/
private def cels0A1 (t : Nat) : Nat := if t < 2 then 0 else 2

/-- Second-half index `a2 ∈ {4, 6}` for monomial `t ∈ Fin 4` of `P^{(0)}`. -/
private def cels0A2 (t : Nat) : Nat := if t % 2 = 0 then 4 else 6

private theorem cels0A_bounds (t : Nat) :
    cels0A1 t + 1 < 4 ∧ 4 ≤ cels0A2 t ∧ cels0A2 t + 1 < 8 := by
  unfold cels0A1 cels0A2; split_ifs <;> omega

/-- Segment-local gate index `seg * 25 + r` in `Fin (25 * m + 1)`. -/
private def cels1Idx {m : Nat} (seg : Fin m) (r : Nat) (hr : r < 25) : Fin (25 * m + 1) :=
  ⟨seg.val * 25 + r, by omega⟩

/-- Gate specification inside segment `seg` at local index `r : Fin 25` for `celsBaseCirc1`. -/
private def cels1SegGate (F : Type) [CommSemiring F] {m : Nat} (seg : Fin m) (r : Fin 25) :
    AC0Gate F (celsNumVars m 1) (25 * m + 1) :=
  if hr16 : r.val < 16 then
    .var (celsHalfEmb m 0 seg ⟨r.val / 8, by omega⟩ (celsVar0 m (r.val % 8) (by omega)))
  else if hr24 : r.val < 24 then
    let b : Nat := (r.val - 16) / 4
    let t : Nat := (r.val - 16) % 4
    let a1 := cels0A1 t
    let a2 := cels0A2 t
    have hb : b < 2 := by omega
    have ha := cels0A_bounds t
    .prod 1
      [cels1Idx seg (b * 8 + a1) (by omega),
       cels1Idx seg (b * 8 + (a1 + 1)) (by omega),
       cels1Idx seg (b * 8 + a2) (by omega),
       cels1Idx seg (b * 8 + (a2 + 1)) (by omega)]
  else
    .sum (List.ofFn fun k : Fin 8 => (1, cels1Idx seg (16 + k.val) (by omega)))

/-- Syntactic variable set inside segment `seg` at local index `r : Fin 25` for `celsBaseCirc1`. -/
private def cels1SegVars {m : Nat} (seg : Fin m) (r : Fin 25) : Finset (Fin (celsNumVars m 1)) :=
  if hr16 : r.val < 16 then
    {celsHalfEmb m 0 seg ⟨r.val / 8, by omega⟩ (celsVar0 m (r.val % 8) (by omega))}
  else if hr24 : r.val < 24 then
    let b : Fin 2 := ⟨(r.val - 16) / 4, by omega⟩
    let t : Nat := (r.val - 16) % 4
    let a1 := cels0A1 t
    let a2 := cels0A2 t
    have ha := cels0A_bounds t
    {celsHalfEmb m 0 seg b (celsVar0 m a1 (by omega)),
     celsHalfEmb m 0 seg b (celsVar0 m (a1 + 1) (by omega)),
     celsHalfEmb m 0 seg b (celsVar0 m a2 (by omega)),
     celsHalfEmb m 0 seg b (celsVar0 m (a2 + 1) (by omega))}
  else
    Finset.univ.image (celsHalfEmb m 0 seg 0) ∪ Finset.univ.image (celsHalfEmb m 0 seg 1)

private theorem cels1Idx_div_mod {m : Nat} (seg : Fin m) (r : Nat) (hr : r < 25) :
    (cels1Idx seg r hr).val < 25 * m ∧
    (cels1Idx seg r hr).val / 25 = seg.val ∧
    (cels1Idx seg r hr).val % 25 = r := by
  dsimp only [cels1Idx]
  refine ⟨by omega, ?_, ?_⟩
  · have : seg.val * 25 + r = r + 25 * seg.val := by ring
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  · have : seg.val * 25 + r = r + 25 * seg.val := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Base `ΠΣΠ` syntactically multilinear circuit computing `celsPoly F m 1` (`P^{(1)}`) with
output `.prod` gate, `prodDepth = 2`, `depth = 3`, and size `66 * m + 1`. -/
def celsBaseCirc1 (F : Type) [CommSemiring F] (m : Nat) :
    MultilinAC0Circuit F (celsNumVars m 1) where
  numGates := 25 * m + 1
  gates g :=
    if h : g.val < 25 * m then
      cels1SegGate F ⟨g.val / 25, by omega⟩ ⟨g.val % 25, by omega⟩
    else
      .prod 1 (List.ofFn fun i : Fin m => cels1Idx i 24 (by omega))
  output := ⟨25 * m, by omega⟩
  vars g :=
    if h : g.val < 25 * m then
      cels1SegVars ⟨g.val / 25, by omega⟩ ⟨g.val % 25, by omega⟩
    else
      Finset.univ
  depth g :=
    if g.val < 25 * m then
      if g.val % 25 < 16 then 0 else if g.val % 25 < 24 then 1 else 2
    else 3
  prodDepth g :=
    if g.val < 25 * m then
      if g.val % 25 < 16 then 0 else 1
    else 2
  valid g := by
    have hvar_at : ∀ (seg : Fin m) (b : Fin 2) (off : Nat) (hoff : off < 8),
        let u := cels1Idx seg (b.val * 8 + off) (by omega)
        (if h : u.val < 25 * m then
          cels1SegVars ⟨u.val / 25, by omega⟩ ⟨u.val % 25, by omega⟩
         else Finset.univ) = {celsHalfEmb m 0 seg b (celsVar0 m off hoff)} := by
      intro seg b off hoff
      obtain ⟨h1, h2, h3⟩ := cels1Idx_div_mod seg (b.val * 8 + off) (by omega)
      simp only [h1, ↓reduceDIte]
      have hs : (⟨(cels1Idx seg (b.val * 8 + off) (by omega)).val / 25, by omega⟩ : Fin m) = seg :=
        Fin.ext h2
      have hr : (⟨(cels1Idx seg (b.val * 8 + off) (by omega)).val % 25, by omega⟩ : Fin 25) =
          ⟨b.val * 8 + off, by omega⟩ := Fin.ext h3
      rw [hs, hr]
      unfold cels1SegVars
      have hlt16 : b.val * 8 + off < 16 := by omega
      have hd8 : (⟨(b.val * 8 + off) / 8, by omega⟩ : Fin 2) = b := Fin.ext (by dsimp only; omega)
      have hm8 : (b.val * 8 + off) % 8 = off := by omega
      simp only [hlt16, ↓reduceDIte, hd8, hm8]
    by_cases h : g.val < 25 * m
    · simp only [h, ↓reduceDIte]
      set seg : Fin m := ⟨g.val / 25, by omega⟩
      set r : Fin 25 := ⟨g.val % 25, by omega⟩
      by_cases hr16 : r.val < 16
      · simp only [cels1SegGate, cels1SegVars, hr16, ↓reduceDIte]
      · by_cases hr24 : r.val < 24
        · have hgate_eq : cels1SegGate F seg r =
              let b : Nat := (r.val - 16) / 4
              let t : Nat := (r.val - 16) % 4
              .prod 1
                [cels1Idx seg (b * 8 + cels0A1 t) (by have := cels0A_bounds t; omega),
                 cels1Idx seg (b * 8 + (cels0A1 t + 1)) (by have := cels0A_bounds t; omega),
                 cels1Idx seg (b * 8 + cels0A2 t) (by have := cels0A_bounds t; omega),
                 cels1Idx seg (b * 8 + (cels0A2 t + 1)) (by have := cels0A_bounds t; omega)] := by
            unfold cels1SegGate; simp only [hr16, hr24, ↓reduceDIte]
          have hvars_eq : cels1SegVars seg r =
              let b : Fin 2 := ⟨(r.val - 16) / 4, by omega⟩
              let t : Nat := (r.val - 16) % 4
              {celsHalfEmb m 0 seg b (celsVar0 m (cels0A1 t) (by have := cels0A_bounds t; omega)),
               celsHalfEmb m 0 seg b (celsVar0 m (cels0A1 t + 1) (by have := cels0A_bounds t; omega)),
               celsHalfEmb m 0 seg b (celsVar0 m (cels0A2 t) (by have := cels0A_bounds t; omega)),
               celsHalfEmb m 0 seg b (celsVar0 m (cels0A2 t + 1) (by have := cels0A_bounds t; omega))} := by
            unfold cels1SegVars; simp only [hr16, hr24, ↓reduceDIte]
          rw [hgate_eq]
          dsimp only
          set b : Fin 2 := ⟨(r.val - 16) / 4, by omega⟩
          set t : Nat := (r.val - 16) % 4
          set a1 := cels0A1 t
          set a2 := cels0A2 t
          have ha := cels0A_bounds t
          have hgr16 : ¬ (g.val % 25 < 16) := hr16
          have hgr24 : g.val % 25 < 24 := hr24
          have hdisj : ∀ (x y : Nat) (hx : x < 8) (hy : y < 8), x ≠ y →
              Disjoint ({celsHalfEmb m 0 seg b (celsVar0 m x hx)} : Finset _)
                {celsHalfEmb m 0 seg b (celsVar0 m y hy)} := by
            intro x y hx hy hxy
            rw [Finset.disjoint_singleton]
            intro hEq
            exact hxy (congrArg Fin.val ((celsHalfEmb m 0 seg b).injective hEq))
          refine ⟨by simp [hgr16], ?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
              List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil,
              IsEmpty.forall_iff, and_true, forall_const]
            rw [hvar_at seg b a1 (by omega), hvar_at seg b (a1 + 1) (by omega),
              hvar_at seg b a2 (by omega), hvar_at seg b (a2 + 1) (by omega)]
            exact ⟨⟨hdisj a1 (a1 + 1) (by omega) (by omega) (by omega),
                hdisj a1 a2 (by omega) (by omega) (by omega),
                hdisj a1 (a2 + 1) (by omega) (by omega) (by omega)⟩,
              ⟨hdisj (a1 + 1) a2 (by omega) (by omega) (by omega),
                hdisj (a1 + 1) (a2 + 1) (by omega) (by omega) (by omega)⟩,
              hdisj a2 (a2 + 1) (by omega) (by omega) (by omega)⟩
          · intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            have hstep : ∀ (off : Nat) (hoff : off < 8),
                let w := cels1Idx seg (b.val * 8 + off) (by omega)
                (if w.val < 25 * m then if w.val % 25 < 16 then 0 else if w.val % 25 < 24 then 1 else 2 else 3) <
                  (if g.val % 25 < 16 then 0 else if g.val % 25 < 24 then 1 else 2) ∧
                (if w.val < 25 * m then if w.val % 25 < 16 then 0 else 1 else 2) + 1 ≤
                  (if g.val % 25 < 16 then 0 else 1) := by
              intro off hoff
              obtain ⟨h1, _, h3⟩ := cels1Idx_div_mod seg (b.val * 8 + off) (by omega)
              have hlt16 : b.val * 8 + off < 16 := by omega
              simp [h1, h3, hlt16, hgr16, hgr24]
            rcases hu with rfl | rfl | rfl | rfl
            · exact ⟨(hstep a1 (by omega)).1, (hstep a1 (by omega)).2, by
                have hv := hvar_at seg b a1 (by omega); dsimp only [b, t, a1] at hv; rw [hv, hvars_eq]; simp [b]⟩
            · exact ⟨(hstep (a1 + 1) (by omega)).1, (hstep (a1 + 1) (by omega)).2, by
                have hv := hvar_at seg b (a1 + 1) (by omega); dsimp only [b, t, a1] at hv; rw [hv, hvars_eq]; simp [b]⟩
            · exact ⟨(hstep a2 (by omega)).1, (hstep a2 (by omega)).2, by
                have hv := hvar_at seg b a2 (by omega); dsimp only [b, t, a2] at hv; rw [hv, hvars_eq]; simp [b]⟩
            · exact ⟨(hstep (a2 + 1) (by omega)).1, (hstep (a2 + 1) (by omega)).2, by
                have hv := hvar_at seg b (a2 + 1) (by omega); dsimp only [b, t, a2] at hv; rw [hv, hvars_eq]; simp [b]⟩
        · have hgate_eq : cels1SegGate F seg r =
              .sum (List.ofFn fun k : Fin 8 => (1, cels1Idx seg (16 + k.val) (by omega))) := by
            unfold cels1SegGate; simp only [hr16, hr24, ↓reduceDIte]
          have hvars_eq : cels1SegVars seg r =
              Finset.univ.image (celsHalfEmb m 0 seg 0) ∪ Finset.univ.image (celsHalfEmb m 0 seg 1) := by
            unfold cels1SegVars; simp only [hr16, hr24, ↓reduceDIte]
          rw [hgate_eq]
          dsimp only
          intro p hp
          obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
          obtain ⟨h1, h2, h3⟩ := cels1Idx_div_mod seg (16 + k.val) (by omega)
          have hgr16 : ¬ (g.val % 25 < 16) := hr16
          have hgr24 : ¬ (g.val % 25 < 24) := hr24
          have hk16 : ¬ (16 + k.val < 16) := by omega
          have hk24 : 16 + k.val < 24 := by omega
          have hs : (⟨(cels1Idx seg (16 + k.val) (by omega)).val / 25, by omega⟩ : Fin m) = seg :=
            Fin.ext h2
          have hr' : (⟨(cels1Idx seg (16 + k.val) (by omega)).val % 25, by omega⟩ : Fin 25) =
              ⟨16 + k.val, by omega⟩ := Fin.ext h3
          refine ⟨by simp [h1, h3, hgr16, hgr24, hk16, hk24],
            by simp [h1, h3, hgr16, hk16], ?_, ?_⟩
          · rw [hvars_eq]
            simp only [h1, ↓reduceDIte]
            rw [hs, hr']
            unfold cels1SegVars
            simp only [hk16, hk24, ↓reduceDIte]
            have hsub : ∀ (b : Fin 2) (x : Fin (celsNumVars m 0)),
                celsHalfEmb m 0 seg b x ∈ Finset.univ.image (celsHalfEmb m 0 seg 0) ∪
                  Finset.univ.image (celsHalfEmb m 0 seg 1) := by
              intro b x
              fin_cases b
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl <;> exact hsub _ _
          · simp only [h1, ↓reduceDIte]
            rw [hs, hr']
            unfold cels1SegGate
            simp only [hk16, hk24, ↓reduceDIte, AC0Gate.isSum]
    · simp only [h, ↓reduceDIte]
      refine ⟨by simp, ?_, ?_⟩
      · rw [List.map_ofFn, List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [List.length_ofFn] at ha hb
        simp only [List.getElem_ofFn, Function.comp_apply]
        obtain ⟨h1a, h2a, h3a⟩ := cels1Idx_div_mod ⟨a, ha⟩ 24 (by omega)
        obtain ⟨h1b, h2b, h3b⟩ := cels1Idx_div_mod ⟨b, hb⟩ 24 (by omega)
        have hsa : (⟨(cels1Idx ⟨a, ha⟩ 24 (by omega)).val / 25, by omega⟩ : Fin m) = ⟨a, ha⟩ :=
          Fin.ext h2a
        have hsb : (⟨(cels1Idx ⟨b, hb⟩ 24 (by omega)).val / 25, by omega⟩ : Fin m) = ⟨b, hb⟩ :=
          Fin.ext h2b
        have hra : (⟨(cels1Idx ⟨a, ha⟩ 24 (by omega)).val % 25, by omega⟩ : Fin 25) = ⟨24, by omega⟩ :=
          Fin.ext h3a
        have hrb : (⟨(cels1Idx ⟨b, hb⟩ 24 (by omega)).val % 25, by omega⟩ : Fin 25) = ⟨24, by omega⟩ :=
          Fin.ext h3b
        simp only [h1a, h1b, ↓reduceDIte]
        rw [hsa, hsb, hra, hrb]
        simp only [cels1SegVars, show ¬ (24 < 16) by omega, show ¬ (24 < 24) by omega, ↓reduceDIte]
        have hne : (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ := fun hEq => by
          have hv := congrArg Fin.val hEq; dsimp only at hv; omega
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr
            ⟨celsHalfEmb_disjoint (by simp [hne]), celsHalfEmb_disjoint (by simp [hne])⟩,
           Finset.disjoint_union_right.mpr
            ⟨celsHalfEmb_disjoint (by simp [hne]), celsHalfEmb_disjoint (by simp [hne])⟩⟩
      · intro u hu
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
        obtain ⟨h1, _, h3⟩ := cels1Idx_div_mod i 24 (by omega)
        refine ⟨by simp [h1, h3], by simp [h1, h3], Finset.subset_univ _⟩

/-- Specification of `celsBaseCirc1`: computes `celsPoly F m 1`, has `.prod` output gate,
`prodDepth = 2`, `depth = 3`, and size `66 * m + 1`. -/
theorem celsBaseCirc1_spec (F : Type) [CommSemiring F] (m : Nat) :
    (celsBaseCirc1 F m).eval = celsPoly F m 1 ∧
    ((celsBaseCirc1 F m).gates (celsBaseCirc1 F m).output).isSum = false ∧
    (celsBaseCirc1 F m).prodDepth (celsBaseCirc1 F m).output = 2 ∧
    (celsBaseCirc1 F m).depth (celsBaseCirc1 F m).output = 3 ∧
    (celsBaseCirc1 F m).size = 66 * m + 1 := by
  have hgate_at : ∀ (i : Fin m) (r : Fin 25),
      (celsBaseCirc1 F m).gates (cels1Idx i r.val r.isLt) = cels1SegGate F i r := by
    intro i r
    obtain ⟨h1, h2, h3⟩ := cels1Idx_div_mod i r.val r.isLt
    have hi : (⟨(cels1Idx i r.val r.isLt).val / 25, by omega⟩ : Fin m) = i := Fin.ext h2
    have hr : (⟨(cels1Idx i r.val r.isLt).val % 25, by omega⟩ : Fin 25) = r := Fin.ext h3
    simp only [celsBaseCirc1, h1, ↓reduceDIte, hi, hr]
  have hvar : ∀ (i : Fin m) (b : Fin 2) (off : Nat) (hoff : off < 8),
      (celsBaseCirc1 F m).evalGate (cels1Idx i (b.val * 8 + off) (by omega)) =
        MvPolynomial.X (celsHalfEmb m 0 i b (celsVar0 m off hoff)) := by
    intro i b off hoff
    apply (celsBaseCirc1 F m).evalGate_var
    rw [hgate_at i ⟨b.val * 8 + off, by omega⟩]
    unfold cels1SegGate
    have hlt16 : b.val * 8 + off < 16 := by omega
    have hd8 : (⟨(b.val * 8 + off) / 8, by omega⟩ : Fin 2) = b := Fin.ext (by dsimp only; omega)
    have hm8 : (b.val * 8 + off) % 8 = off := by omega
    simp only [hlt16, ↓reduceDIte, hd8, hm8]
    rfl
  have hprod : ∀ (i : Fin m) (b : Fin 2) (t : Fin 4),
      let a1 := cels0A1 t.val
      let a2 := cels0A2 t.val
      have ha := cels0A_bounds t.val
      (celsBaseCirc1 F m).evalGate (cels1Idx i (16 + (b.val * 4 + t.val)) (by omega)) =
        MvPolynomial.X (celsHalfEmb m 0 i b (celsVar0 m a1 (by omega))) *
        MvPolynomial.X (celsHalfEmb m 0 i b (celsVar0 m (a1 + 1) (by omega))) *
        MvPolynomial.X (celsHalfEmb m 0 i b (celsVar0 m a2 (by omega))) *
        MvPolynomial.X (celsHalfEmb m 0 i b (celsVar0 m (a2 + 1) (by omega))) := by
    intro i b t
    have ha := cels0A_bounds t.val
    have hg : (celsBaseCirc1 F m).gates (cels1Idx i (16 + (b.val * 4 + t.val)) (by omega)) =
        .prod 1
          [cels1Idx i (b.val * 8 + cels0A1 t.val) (by omega),
           cels1Idx i (b.val * 8 + (cels0A1 t.val + 1)) (by omega),
           cels1Idx i (b.val * 8 + cels0A2 t.val) (by omega),
           cels1Idx i (b.val * 8 + (cels0A2 t.val + 1)) (by omega)] := by
      rw [hgate_at i ⟨16 + (b.val * 4 + t.val), by omega⟩]
      unfold cels1SegGate
      have hn16 : ¬ (16 + (b.val * 4 + t.val) < 16) := by omega
      have hlt24 : 16 + (b.val * 4 + t.val) < 24 := by omega
      have hd4 : (16 + (b.val * 4 + t.val) - 16) / 4 = b.val := by omega
      have hm4 : (16 + (b.val * 4 + t.val) - 16) % 4 = t.val := by omega
      simp only [hn16, hlt24, ↓reduceDIte, hd4, hm4]
      rfl
    rw [(celsBaseCirc1 F m).evalGate_prod hg]
    change MvPolynomial.C 1 *
        ((celsBaseCirc1 F m).evalGate (cels1Idx i (b.val * 8 + cels0A1 t.val) (by omega)) *
        ((celsBaseCirc1 F m).evalGate (cels1Idx i (b.val * 8 + (cels0A1 t.val + 1)) (by omega)) *
        ((celsBaseCirc1 F m).evalGate (cels1Idx i (b.val * 8 + cels0A2 t.val) (by omega)) *
        ((celsBaseCirc1 F m).evalGate (cels1Idx i (b.val * 8 + (cels0A2 t.val + 1)) (by omega)) * 1)))) = _
    rw [hvar i b (cels0A1 t.val) (by omega), hvar i b (cels0A1 t.val + 1) (by omega),
      hvar i b (cels0A2 t.val) (by omega), hvar i b (cels0A2 t.val + 1) (by omega)]
    simp only [map_one, one_mul, mul_one]
    ring
  have hsum : ∀ i : Fin m,
      (celsBaseCirc1 F m).evalGate (cels1Idx i 24 (by omega)) =
        MvPolynomial.rename (celsHalfEmb m 0 i 0) (celsPoly F m 0) +
        MvPolynomial.rename (celsHalfEmb m 0 i 1) (celsPoly F m 0) := by
    intro i
    have hg : (celsBaseCirc1 F m).gates (cels1Idx i 24 (by omega)) =
        .sum (List.ofFn fun k : Fin 8 => (1, cels1Idx i (16 + k.val) (by omega))) := by
      rw [hgate_at i ⟨24, by omega⟩]
      unfold cels1SegGate
      have h1 : ¬ (24 < 16) := by omega
      have h2 : ¬ (24 < 24) := by omega
      simp only [h1, h2, ↓reduceDIte]
      rfl
    rw [(celsBaseCirc1 F m).evalGate_sum hg, List.map_ofFn, List.sum_ofFn, Fin.sum_univ_eight]
    simp only [Function.comp_apply, map_one, one_mul]
    have h0 := hprod i 0 ⟨0, by omega⟩; have h1' := hprod i 0 ⟨1, by omega⟩
    have h2' := hprod i 0 ⟨2, by omega⟩; have h3' := hprod i 0 ⟨3, by omega⟩
    have h4 := hprod i 1 ⟨0, by omega⟩; have h5 := hprod i 1 ⟨1, by omega⟩
    have h6 := hprod i 1 ⟨2, by omega⟩; have h7 := hprod i 1 ⟨3, by omega⟩
    have hcast : ∀ (k : Fin 8) (b : Fin 2) (t : Fin 4), k.val = b.val * 4 + t.val →
        cels1Idx i (16 + k.val) (by omega) = cels1Idx i (16 + (b.val * 4 + t.val)) (by omega) := by
      intro k b t hk; apply Fin.ext; dsimp only [cels1Idx]; omega
    rw [hcast 0 0 ⟨0, by omega⟩ rfl, hcast 1 0 ⟨1, by omega⟩ rfl,
      hcast 2 0 ⟨2, by omega⟩ rfl, hcast 3 0 ⟨3, by omega⟩ rfl,
      hcast 4 1 ⟨0, by omega⟩ rfl, hcast 5 1 ⟨1, by omega⟩ rfl,
      hcast 6 1 ⟨2, by omega⟩ rfl, hcast 7 1 ⟨3, by omega⟩ rfl,
      h0, h1', h2', h3', h4, h5, h6, h7]
    simp only [cels0A1, cels0A2, Nat.reduceLT, Nat.reduceMod, Nat.reduceEqDiff,
      ↓reduceIte, Nat.reduceAdd, celsPoly, celsVar0, map_mul, map_add, MvPolynomial.rename_X]
    ring
  refine ⟨?_, by simp [celsBaseCirc1, AC0Gate.isSum], by simp [celsBaseCirc1],
    by simp [celsBaseCirc1], ?_⟩
  · unfold MultilinAC0Circuit.eval
    let gOut : Fin m → Fin (celsBaseCirc1 F m).numGates := fun i => cels1Idx i 24 (by omega)
    have hg : (celsBaseCirc1 F m).gates (celsBaseCirc1 F m).output =
        .prod 1 (List.ofFn gOut) := by
      simp [celsBaseCirc1, gOut]
    rw [(celsBaseCirc1 F m).evalGate_prod hg, List.map_ofFn, map_one, one_mul, List.prod_ofFn]
    unfold celsPoly
    refine Finset.prod_congr rfl fun i _ => hsum i
  · unfold MultilinAC0Circuit.size
    change ∑ g : Fin (25 * m + 1), (1 + ((celsBaseCirc1 F m).gates g).fanIn) = 66 * m + 1
    rw [Fin.sum_univ_castSucc]
    have hlast : 1 + ((celsBaseCirc1 F m).gates (Fin.last (25 * m))).fanIn = 1 + m := by
      simp [celsBaseCirc1, AC0Gate.fanIn]
    rw [hlast]
    have hblocks : ∑ x : Fin (25 * m),
        (1 + ((celsBaseCirc1 F m).gates x.castSucc).fanIn) = 65 * m := by
      let e : Fin m × Fin 25 ≃ Fin (25 * m) :=
        { toFun := fun p => ⟨p.1.val * 25 + p.2.val, by omega⟩
          invFun := fun x => (⟨x.val / 25, by omega⟩, ⟨x.val % 25, by omega⟩)
          left_inv := fun ⟨i, r⟩ => by
            obtain ⟨_, h2, h3⟩ := cels1Idx_div_mod i r.val r.isLt
            exact Prod.ext (Fin.ext h2) (Fin.ext h3)
          right_inv := fun x => Fin.ext (by
            change (x.val / 25) * 25 + x.val % 25 = x.val; omega) }
      rw [← e.sum_comp, Fintype.sum_prod_type]
      have hsegSum : ∀ i : Fin m,
          ∑ r : Fin 25, (1 + ((celsBaseCirc1 F m).gates (e (i, r)).castSucc).fanIn) = 65 := by
        intro i
        have hterm : ∀ r : Fin 25,
            1 + ((celsBaseCirc1 F m).gates (e (i, r)).castSucc).fanIn =
              if r.val < 16 then 1 else if r.val < 24 then 5 else 9 := by
          intro r
          have hfin : (e (i, r)).castSucc = cels1Idx i r.val r.isLt := rfl
          rw [hfin, hgate_at i r]
          unfold cels1SegGate
          by_cases hr16 : r.val < 16
          · simp only [hr16, ↓reduceDIte, ↓reduceIte, AC0Gate.fanIn]
          · by_cases hr24 : r.val < 24
            · simp only [hr16, hr24, ↓reduceDIte, ↓reduceIte, AC0Gate.fanIn]
              rfl
            · simp only [hr16, hr24, ↓reduceDIte, ↓reduceIte, AC0Gate.fanIn]
              rfl
        simp_rw [hterm]
        decide
      simp_rw [hsegSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hblocks]; ring

private lemma celsStepCopyBounds {m N : Nat} (hNpos : 0 < N) (k : Nat) (hk : k < 2 * m) (u : Fin N) :
    k * N + u.val < 2 * m * N ∧ (k * N + u.val) / N = k ∧ (k * N + u.val) % N = u.val := by
  have hmul : (k + 1) * N ≤ 2 * m * N := Nat.mul_le_mul_right N hk
  rw [Nat.add_mul, one_mul] at hmul
  refine ⟨by omega, ?_, ?_⟩
  · have : k * N + u.val = u.val + N * k := by ring
    rw [this, Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt u.isLt, zero_add]
  · have : k * N + u.val = u.val + N * k := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]

private def celsStepGates {F : Type} [CommSemiring F] {m Δ : Nat}
    (C : MultilinAC0Circuit F (celsNumVars m Δ))
    (g : Fin (2 * m * C.numGates + m + 1)) :
    AC0Gate F (celsNumVars m (Δ + 1)) (2 * m * C.numGates + m + 1) :=
  have hNpos : 0 < C.numGates := Fin.pos C.output
  if h1 : g.val < 2 * m * C.numGates then
    let k : Nat := g.val / C.numGates
    have hk : k < 2 * m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h1 (Nat.mul_comm _ _))
    let i : Fin m := ⟨k / 2, by omega⟩
    let b : Fin 2 := ⟨k % 2, by omega⟩
    let r : Fin C.numGates := ⟨g.val % C.numGates, Nat.mod_lt _ hNpos⟩
    match C.gates r with
    | .const c => .const c
    | .var v => .var (celsHalfEmb m Δ i b v)
    | .sum ts => .sum (ts.map fun p => (p.1, ⟨k * C.numGates + p.2.val, by
        have hlt := (celsStepCopyBounds hNpos k hk p.2).1; omega⟩))
    | .prod c fs => .prod c (fs.map fun u => ⟨k * C.numGates + u.val, by
        have hlt := (celsStepCopyBounds hNpos k hk u).1; omega⟩)
  else if h2 : g.val < 2 * m * C.numGates + m then
    .sum [(1, ⟨(2 * (g.val - 2 * m * C.numGates)) * C.numGates + C.output.val, by
            have hlt := (celsStepCopyBounds (m := m) hNpos (2 * (g.val - 2 * m * C.numGates))
              (by omega) C.output).1; omega⟩),
          (1, ⟨(2 * (g.val - 2 * m * C.numGates) + 1) * C.numGates + C.output.val, by
            have hlt := (celsStepCopyBounds (m := m) hNpos (2 * (g.val - 2 * m * C.numGates) + 1)
              (by omega) C.output).1; omega⟩)]
  else
    .prod 1 (List.ofFn fun i : Fin m => ⟨2 * m * C.numGates + i.val, by omega⟩)

private def celsStepVars {F : Type} [CommSemiring F] {m Δ : Nat}
    (C : MultilinAC0Circuit F (celsNumVars m Δ))
    (g : Fin (2 * m * C.numGates + m + 1)) :
    Finset (Fin (celsNumVars m (Δ + 1))) :=
  have hNpos : 0 < C.numGates := Fin.pos C.output
  if h1 : g.val < 2 * m * C.numGates then
    let k : Nat := g.val / C.numGates
    have hk : k < 2 * m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h1 (Nat.mul_comm _ _))
    let i : Fin m := ⟨k / 2, by omega⟩
    let b : Fin 2 := ⟨k % 2, by omega⟩
    let r : Fin C.numGates := ⟨g.val % C.numGates, Nat.mod_lt _ hNpos⟩
    (C.vars r).image (celsHalfEmb m Δ i b)
  else if h2 : g.val < 2 * m * C.numGates + m then
    let i : Fin m := ⟨g.val - 2 * m * C.numGates, by omega⟩
    Finset.univ.image (celsHalfEmb m Δ i 0) ∪ Finset.univ.image (celsHalfEmb m Δ i 1)
  else
    Finset.univ

private def celsStepDepth {F : Type} [CommSemiring F] {m Δ : Nat}
    (C : MultilinAC0Circuit F (celsNumVars m Δ))
    (g : Fin (2 * m * C.numGates + m + 1)) : Nat :=
  have hNpos : 0 < C.numGates := Fin.pos C.output
  if g.val < 2 * m * C.numGates then C.depth ⟨g.val % C.numGates, Nat.mod_lt _ hNpos⟩
  else if g.val < 2 * m * C.numGates + m then C.depth C.output + 1
  else C.depth C.output + 2

private def celsStepProdDepth {F : Type} [CommSemiring F] {m Δ : Nat}
    (C : MultilinAC0Circuit F (celsNumVars m Δ))
    (g : Fin (2 * m * C.numGates + m + 1)) : Nat :=
  have hNpos : 0 < C.numGates := Fin.pos C.output
  if g.val < 2 * m * C.numGates then C.prodDepth ⟨g.val % C.numGates, Nat.mod_lt _ hNpos⟩
  else if g.val < 2 * m * C.numGates + m then C.prodDepth C.output
  else C.prodDepth C.output + 1

private lemma celsStep_copy_eval {F : Type} [CommSemiring F] {m Δ : Nat}
    (C : MultilinAC0Circuit F (celsNumVars m Δ))
    (k : Nat) (hk : k < 2 * m) (u : Fin C.numGates) :
    let g : Fin (2 * m * C.numGates + m + 1) :=
      ⟨k * C.numGates + u.val, by
        have := (celsStepCopyBounds (Fin.pos C.output) k hk u).1; omega⟩
    celsStepDepth C g = C.depth u ∧
    celsStepProdDepth C g = C.prodDepth u ∧
    celsStepVars C g = (C.vars u).image (celsHalfEmb m Δ ⟨k / 2, by omega⟩ ⟨k % 2, by omega⟩) ∧
    (celsStepGates C g).isSum = (C.gates u).isSum := by
  have hNpos : 0 < C.numGates := Fin.pos C.output
  obtain ⟨hc1, hc2, hc3⟩ := celsStepCopyBounds hNpos k hk u
  have hfin : (⟨(k * C.numGates + u.val) % C.numGates, Nat.mod_lt _ hNpos⟩ : Fin C.numGates) = u :=
    Fin.ext hc3
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold celsStepDepth; simp only [hc1, ↓reduceIte, hfin]
  · unfold celsStepProdDepth; simp only [hc1, ↓reduceIte, hfin]
  · unfold celsStepVars; simp only [hc1, ↓reduceDIte, hc2, hfin]
  · unfold celsStepGates; simp only [hc1, ↓reduceDIte, hc2, hfin]
    cases C.gates u <;> rfl

private lemma celsStepValid_copy {F : Type} [CommSemiring F] {m Δ : Nat}
    (C : MultilinAC0Circuit F (celsNumVars m Δ))
    (g : Fin (2 * m * C.numGates + m + 1)) (h1 : g.val < 2 * m * C.numGates) :
    match celsStepGates C g with
    | .const _ => celsStepVars C g = ∅
    | .var v => celsStepVars C g = {v}
    | .sum ts => ∀ p ∈ ts, celsStepDepth C p.2 < celsStepDepth C g ∧
        celsStepProdDepth C p.2 ≤ celsStepProdDepth C g ∧
        celsStepVars C p.2 ⊆ celsStepVars C g ∧ (celsStepGates C p.2).isSum = false
    | .prod _ fs => 1 ≤ celsStepProdDepth C g ∧
        (fs.map (celsStepVars C)).Pairwise Disjoint ∧
        ∀ u ∈ fs, celsStepDepth C u < celsStepDepth C g ∧
          celsStepProdDepth C u + 1 ≤ celsStepProdDepth C g ∧
          celsStepVars C u ⊆ celsStepVars C g := by
  have hNpos : 0 < C.numGates := Fin.pos C.output
  let k : Nat := g.val / C.numGates
  have hk : k < 2 * m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h1 (Nat.mul_comm _ _))
  let r : Fin C.numGates := ⟨g.val % C.numGates, Nat.mod_lt _ hNpos⟩
  have hg_eq : g = ⟨k * C.numGates + r.val, by
      have := (celsStepCopyBounds hNpos k hk r).1; omega⟩ :=
    Fin.ext (by dsimp only [k, r]; have := Nat.div_add_mod g.val C.numGates; linarith)
  have hdg : celsStepDepth C g = C.depth r := by
    rw [hg_eq]; exact (celsStep_copy_eval C k hk r).1
  have hpdg : celsStepProdDepth C g = C.prodDepth r := by
    rw [hg_eq]; exact (celsStep_copy_eval C k hk r).2.1
  have hvg : celsStepVars C g =
      (C.vars r).image (celsHalfEmb m Δ ⟨k / 2, by omega⟩ ⟨k % 2, by omega⟩) := by
    unfold celsStepVars; simp only [h1, ↓reduceDIte]; rfl
  have hvr := C.valid r
  have hg_gate : celsStepGates C g = match C.gates r with
      | .const c => .const c
      | .var v => .var (celsHalfEmb m Δ ⟨k / 2, by omega⟩ ⟨k % 2, by omega⟩ v)
      | .sum ts => .sum (ts.map fun p => (p.1, ⟨k * C.numGates + p.2.val, by
          have hlt := (celsStepCopyBounds hNpos k hk p.2).1; omega⟩))
      | .prod c fs => .prod c (fs.map fun u => ⟨k * C.numGates + u.val, by
          have hlt := (celsStepCopyBounds hNpos k hk u).1; omega⟩) := by
    unfold celsStepGates; simp only [h1, ↓reduceDIte]; rfl
  rw [hg_gate]
  cases hgr : C.gates r with
  | const c =>
      rw [hgr] at hvr
      rw [hvg, hvr]; rfl
  | var v =>
      rw [hgr] at hvr
      rw [hvg, hvr]; simp
  | sum ts =>
      rw [hgr] at hvr
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hq_val := hvr q hq
      obtain ⟨hcd, hcpd, hcv, hcs⟩ := celsStep_copy_eval C k hk q.2
      exact ⟨by rw [hcd, hdg]; exact hq_val.1,
             by rw [hcpd, hpdg]; exact hq_val.2.1,
             by rw [hcv, hvg]; exact Finset.image_subset_image hq_val.2.2.1,
             by rw [hcs]; exact hq_val.2.2.2⟩
  | prod c fs =>
      rw [hgr] at hvr
      refine ⟨by rw [hpdg]; exact hvr.1, ?_, ?_⟩
      · rw [List.map_map, List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [List.length_map] at ha hb
        simp only [List.getElem_map, Function.comp_apply]
        rw [(celsStep_copy_eval C k hk fs[a]).2.2.1, (celsStep_copy_eval C k hk fs[b]).2.2.1]
        have hpw := List.pairwise_iff_getElem.mp hvr.2.1 a b (by simp [ha]) (by simp [hb]) hab
        simp only [List.getElem_map] at hpw
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨u2, hu2, heq⟩ := Finset.mem_image.mp hx2
        have hu_eq : u2 = u1 :=
          (celsHalfEmb m Δ ⟨k / 2, by omega⟩ ⟨k % 2, by omega⟩).injective heq
        exact Finset.disjoint_left.mp hpw hu1 (hu_eq ▸ hu2)
      · intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        have hv_val := hvr.2.2 v hv
        obtain ⟨hcd, hcpd, hcv, _⟩ := celsStep_copy_eval C k hk v
        exact ⟨by rw [hcd, hdg]; exact hv_val.1,
               by rw [hcpd, hpdg]; exact hv_val.2.1,
               by rw [hcv, hvg]; exact Finset.image_subset_image hv_val.2.2⟩

/-- Inductive `(ΠΣ)` layer step for `celsPoly`: given a `MultilinAC0Circuit F (celsNumVars m Δ)`
whose output gate is NOT a `.sum` gate, produces a circuit for `celsPoly F m (Δ + 1)` with
output `.prod` gate, `prodDepth + 1`, `depth + 2`, and size `2 * m * C.size + 4 * m + 1`. -/
def celsStepCirc {F : Type} [CommSemiring F] {m Δ : Nat}
    (C : MultilinAC0Circuit F (celsNumVars m Δ))
    (hnotSum : (C.gates C.output).isSum = false) :
    MultilinAC0Circuit F (celsNumVars m (Δ + 1)) :=
  { numGates := 2 * m * C.numGates + m + 1
    gates := celsStepGates C
    output := ⟨2 * m * C.numGates + m, by omega⟩
    vars := celsStepVars C
    depth := celsStepDepth C
    prodDepth := celsStepProdDepth C
    valid := by
      intro g
      by_cases h1 : g.val < 2 * m * C.numGates
      · have hv := celsStepValid_copy C g h1
        cases hcg : celsStepGates C g <;> rw [hcg] at hv <;> exact hv
      · by_cases h2 : g.val < 2 * m * C.numGates + m
        · have hgate : celsStepGates C g =
              .sum [(1, ⟨(2 * (g.val - 2 * m * C.numGates)) * C.numGates + C.output.val, by
                      have := (celsStepCopyBounds (m := m) (Fin.pos C.output)
                        (2 * (g.val - 2 * m * C.numGates)) (by omega) C.output).1; omega⟩),
                    (1, ⟨(2 * (g.val - 2 * m * C.numGates) + 1) * C.numGates + C.output.val, by
                      have := (celsStepCopyBounds (m := m) (Fin.pos C.output)
                        (2 * (g.val - 2 * m * C.numGates) + 1) (by omega) C.output).1; omega⟩)] := by
            unfold celsStepGates; simp only [h1, h2, ↓reduceDIte]
          have hdg : celsStepDepth C g = C.depth C.output + 1 := by
            unfold celsStepDepth; simp only [h1, h2, ↓reduceIte]
          have hpdg : celsStepProdDepth C g = C.prodDepth C.output := by
            unfold celsStepProdDepth; simp only [h1, h2, ↓reduceIte]
          let i : Fin m := ⟨g.val - 2 * m * C.numGates, by omega⟩
          have hvg : celsStepVars C g =
              Finset.univ.image (celsHalfEmb m Δ i 0) ∪
              Finset.univ.image (celsHalfEmb m Δ i 1) := by
            unfold celsStepVars; simp only [h1, h2, ↓reduceDIte]; rfl
          rw [hgate]
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · obtain ⟨hcd, hcpd, hcv, hcs⟩ :=
              celsStep_copy_eval C (2 * i.val) (by omega) C.output
            have hd2 : (⟨(2 * i.val) / 2, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
            have hm2 : (⟨(2 * i.val) % 2, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp only; omega)
            rw [hd2, hm2] at hcv
            refine ⟨by rw [hcd, hdg]; omega, by rw [hcpd, hpdg], ?_, by rw [hcs, hnotSum]⟩
            rw [hcv, hvg]
            exact (Finset.image_subset_image (Finset.subset_univ _)).trans Finset.subset_union_left
          · obtain ⟨hcd, hcpd, hcv, hcs⟩ :=
              celsStep_copy_eval C (2 * i.val + 1) (by omega) C.output
            have hd2 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin m) = i :=
              Fin.ext (by dsimp only; omega)
            have hm2 : (⟨(2 * i.val + 1) % 2, by omega⟩ : Fin 2) = 1 :=
              Fin.ext (by dsimp only; omega)
            rw [hd2, hm2] at hcv
            refine ⟨by rw [hcd, hdg]; omega, by rw [hcpd, hpdg], ?_, by rw [hcs, hnotSum]⟩
            rw [hcv, hvg]
            exact (Finset.image_subset_image (Finset.subset_univ _)).trans Finset.subset_union_right
        · have hgate : celsStepGates C g =
              .prod 1 (List.ofFn fun i : Fin m => ⟨2 * m * C.numGates + i.val, by omega⟩) := by
            unfold celsStepGates; simp only [h1, h2, ↓reduceDIte]
          have hdg : celsStepDepth C g = C.depth C.output + 2 := by
            unfold celsStepDepth; simp only [h1, h2, ↓reduceIte]
          have hpdg : celsStepProdDepth C g = C.prodDepth C.output + 1 := by
            unfold celsStepProdDepth; simp only [h1, h2, ↓reduceIte]
          have hvg : celsStepVars C g = Finset.univ := by
            unfold celsStepVars; simp only [h1, h2, ↓reduceDIte]
          rw [hgate]
          refine ⟨by rw [hpdg]; omega, ?_, ?_⟩
          · rw [List.map_ofFn, List.pairwise_iff_getElem]
            intro a b ha hb hab
            simp only [List.length_ofFn] at ha hb
            simp only [List.getElem_ofFn, Function.comp_apply]
            have ha1 : ¬ (2 * m * C.numGates + a < 2 * m * C.numGates) := by omega
            have hb1 : ¬ (2 * m * C.numGates + b < 2 * m * C.numGates) := by omega
            have ha2 : 2 * m * C.numGates + a < 2 * m * C.numGates + m := by omega
            have hb2 : 2 * m * C.numGates + b < 2 * m * C.numGates + m := by omega
            unfold celsStepVars
            simp only [ha1, hb1, ha2, hb2, ↓reduceDIte, Nat.add_sub_cancel_left]
            have hne : (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ := fun hEq => by
              have hv := congrArg Fin.val hEq; dsimp only at hv; omega
            exact Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_right.mpr
                ⟨celsHalfEmb_disjoint (by simp [hne]), celsHalfEmb_disjoint (by simp [hne])⟩,
               Finset.disjoint_union_right.mpr
                ⟨celsHalfEmb_disjoint (by simp [hne]), celsHalfEmb_disjoint (by simp [hne])⟩⟩
          · intro u hu
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
            have h1u : ¬ (2 * m * C.numGates + i.val < 2 * m * C.numGates) := by omega
            have h2u : 2 * m * C.numGates + i.val < 2 * m * C.numGates + m := by omega
            have hdu : celsStepDepth C ⟨2 * m * C.numGates + i.val, by omega⟩ =
                C.depth C.output + 1 := by
              unfold celsStepDepth; simp only [h1u, h2u, ↓reduceIte]
            have hpdu : celsStepProdDepth C ⟨2 * m * C.numGates + i.val, by omega⟩ =
                C.prodDepth C.output := by
              unfold celsStepProdDepth; simp only [h1u, h2u, ↓reduceIte]
            exact ⟨by rw [hdu, hdg]; omega, by rw [hpdu, hpdg], by rw [hvg]; exact Finset.subset_univ _⟩ }

/-- Specification of `celsStepCirc`: preserves polynomial recursion, output is `.prod`,
`prodDepth` increases by `1`, `depth` increases by `2`, and size satisfies
`(celsStepCirc C hnotSum).size = 2 * m * C.size + 4 * m + 1`. -/
theorem celsStepCirc_spec {F : Type} [CommSemiring F] {m Δ : Nat}
    (C : MultilinAC0Circuit F (celsNumVars m Δ))
    (hnotSum : (C.gates C.output).isSum = false) :
    (celsStepCirc C hnotSum).eval =
      ∏ i : Fin m,
        (MvPolynomial.rename (celsHalfEmb m Δ i 0) C.eval +
         MvPolynomial.rename (celsHalfEmb m Δ i 1) C.eval) ∧
    ((celsStepCirc C hnotSum).gates (celsStepCirc C hnotSum).output).isSum = false ∧
    (celsStepCirc C hnotSum).prodDepth (celsStepCirc C hnotSum).output =
      C.prodDepth C.output + 1 ∧
    (celsStepCirc C hnotSum).depth (celsStepCirc C hnotSum).output =
      C.depth C.output + 2 ∧
    (celsStepCirc C hnotSum).size = 2 * m * C.size + 4 * m + 1 := by
  have hNpos : 0 < C.numGates := Fin.pos C.output
  let D := celsStepCirc C hnotSum
  have hDN : D.numGates = 2 * m * C.numGates + m + 1 := rfl
  have hcopyEval : ∀ (i : Fin m) (b : Fin 2),
      D.evalGate ⟨(2 * i.val + b.val) * C.numGates + C.output.val, by
        have hk : 2 * i.val + b.val < 2 * m := by omega
        have hlt := (celsStepCopyBounds hNpos (2 * i.val + b.val) hk C.output).1; omega⟩ =
        MvPolynomial.rename (celsHalfEmb m Δ i b) C.eval := by
    intro i b
    have hk : 2 * i.val + b.val < 2 * m := by omega
    let emb : Fin C.numGates → Fin D.numGates := fun u =>
      ⟨(2 * i.val + b.val) * C.numGates + u.val, by
        have hlt := (celsStepCopyBounds hNpos (2 * i.val + b.val) hk u).1; omega⟩
    refine evalGate_embedded_copy C D (celsHalfEmb m Δ i b) emb ?_
      (C.depth C.output) C.output (Nat.le_refl _)
    · intro u
      obtain ⟨hc1, hc2, hc3⟩ := celsStepCopyBounds hNpos (2 * i.val + b.val) hk u
      have hfin : (⟨((2 * i.val + b.val) * C.numGates + u.val) % C.numGates,
          Nat.mod_lt _ hNpos⟩ : Fin C.numGates) = u := Fin.ext hc3
      have hd2 : (2 * i.val + b.val) / 2 = i.val := by omega
      have hm2 : (2 * i.val + b.val) % 2 = b.val := by omega
      dsimp only [D, celsStepCirc, emb]
      unfold celsStepGates
      simp only [hc1, ↓reduceDIte, hc2, hfin, hd2, hm2]
      cases C.gates u <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold MultilinAC0Circuit.eval
    have hgo : D.gates D.output =
        .prod 1 (List.ofFn fun i : Fin m => ⟨2 * m * C.numGates + i.val, by omega⟩) := by
      simp [D, celsStepCirc, celsStepGates]
    rw [D.evalGate_prod hgo]
    simp only [List.map_ofFn, Function.comp_apply, map_one, one_mul, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hgi : D.gates ⟨2 * m * C.numGates + i.val, by omega⟩ =
        .sum [(1, ⟨(2 * i.val) * C.numGates + C.output.val, by
            have hlt := (celsStepCopyBounds (m := m) hNpos (2 * i.val) (by omega) C.output).1; omega⟩),
          (1, ⟨(2 * i.val + 1) * C.numGates + C.output.val, by
            have hlt := (celsStepCopyBounds (m := m) hNpos (2 * i.val + 1) (by omega) C.output).1; omega⟩)] := by
      have h1 : ¬ (2 * m * C.numGates + i.val < 2 * m * C.numGates) := by omega
      have h2 : 2 * m * C.numGates + i.val < 2 * m * C.numGates + m := by omega
      simp [D, celsStepCirc, celsStepGates, h1, h2]
    rw [D.evalGate_sum hgi]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul]
    have e0 := hcopyEval i 0
    have e1 := hcopyEval i 1
    simp only [Fin.val_zero, add_zero, Fin.val_one] at e0 e1
    rw [e0, e1]; rfl
  · simp [celsStepCirc, celsStepGates, AC0Gate.isSum]
  · simp [celsStepCirc, celsStepProdDepth]
  · simp [celsStepCirc, celsStepDepth]
  · unfold MultilinAC0Circuit.size
    change ∑ g : Fin (2 * m * C.numGates + m + 1), (1 + (D.gates g).fanIn) =
      2 * m * C.size + 4 * m + 1
    rw [Fin.sum_univ_castSucc]
    have hlast : 1 + (D.gates (Fin.last (2 * m * C.numGates + m))).fanIn = 1 + m := by
      simp [D, celsStepCirc, celsStepGates, AC0Gate.fanIn]
    rw [hlast]
    let eAll : Fin (2 * m * C.numGates) ⊕ Fin m ≃ Fin (2 * m * C.numGates + m) := finSumFinEquiv
    rw [← eAll.sum_comp, Fintype.sum_sum_type]
    have hmid : ∑ i : Fin m, (1 + (D.gates (eAll (Sum.inr i)).castSucc).fanIn) = 3 * m := by
      have hterm : ∀ i : Fin m, 1 + (D.gates (eAll (Sum.inr i)).castSucc).fanIn = 3 := by
        intro i
        have h1 : ¬ (2 * m * C.numGates + i.val < 2 * m * C.numGates) := by omega
        have h2 : 2 * m * C.numGates + i.val < 2 * m * C.numGates + m := by omega
        have heq : (eAll (Sum.inr i)).castSucc = ⟨2 * m * C.numGates + i.val, by omega⟩ := by
          apply Fin.ext
          change (finSumFinEquiv (Sum.inr i)).val = 2 * m * C.numGates + i.val
          rw [finSumFinEquiv_apply_right, Fin.val_natAdd]
        rw [heq]
        dsimp only [D, celsStepCirc]
        unfold celsStepGates
        simp only [h1, h2, ↓reduceDIte, AC0Gate.fanIn, List.length_cons, List.length_nil]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hcopies : ∑ x : Fin (2 * m * C.numGates),
        (1 + (D.gates (eAll (Sum.inl x)).castSucc).fanIn) = 2 * m * C.size := by
      let eC : Fin (2 * m) × Fin C.numGates ≃ Fin (2 * m * C.numGates) :=
        { toFun := fun p => ⟨p.1.val * C.numGates + p.2.val,
            (celsStepCopyBounds hNpos p.1.val p.1.isLt p.2).1⟩
          invFun := fun x =>
            (⟨x.val / C.numGates, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm _ _))⟩,
             ⟨x.val % C.numGates, Nat.mod_lt _ hNpos⟩)
          left_inv := fun ⟨k, u⟩ => by
            obtain ⟨_, h2, h3⟩ := celsStepCopyBounds hNpos k.val k.isLt u
            exact Prod.ext (Fin.ext h2) (Fin.ext h3)
          right_inv := fun x => Fin.ext (by
            change (x.val / C.numGates) * C.numGates + x.val % C.numGates = x.val
            have := Nat.div_add_mod x.val C.numGates
            linarith) }
      rw [← eC.sum_comp, Fintype.sum_prod_type]
      have hinner : ∀ k : Fin (2 * m),
          ∑ u : Fin C.numGates, (1 + (D.gates (eAll (Sum.inl (eC (k, u)))).castSucc).fanIn) =
            C.size := by
        intro k
        unfold MultilinAC0Circuit.size
        refine Finset.sum_congr rfl fun u _ => ?_
        obtain ⟨hc1, _, hc3⟩ := celsStepCopyBounds hNpos k.val k.isLt u
        have hfin : (⟨(k.val * C.numGates + u.val) % C.numGates,
            Nat.mod_lt _ hNpos⟩ : Fin C.numGates) = u := Fin.ext hc3
        have heq : (eAll (Sum.inl (eC (k, u)))).castSucc =
            ⟨k.val * C.numGates + u.val, by omega⟩ := by
          apply Fin.ext
          change (eAll (Sum.inl (eC (k, u)))).val = k.val * C.numGates + u.val
          rw [show eAll (Sum.inl (eC (k, u))) = Fin.castAdd m (eC (k, u)) from
            finSumFinEquiv_apply_left _, Fin.val_castAdd]
          rfl
        rw [heq]
        dsimp only [D, celsStepCirc]
        unfold celsStepGates
        simp only [hc1, ↓reduceDIte, hfin]
        cases C.gates u <;> simp [AC0Gate.fanIn]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hcopies, hmid]
    ring

/-- **Linear-Size `(ΠΣ)^Δ Π` Upper-Bound Circuit (`CELS '18` Proposition 11(3)):**
for every commutative semiring `F`, every `m ≥ 1`, and every `Δ ≥ 1`, `celsPoly F m Δ` is
computed by a syntactically multilinear `MultilinAC0Circuit F (celsNumVars m Δ)` with `.prod`
output gate, exact product depth `Δ + 1`, exact alternating depth `2 * Δ + 1`, and linear size
`C.size ≤ 6 * celsNumVars m Δ` (in fact `C.size + 5 ≤ 6 * celsNumVars m Δ`). -/
theorem celsPoly_linear_size_circuit (F : Type) [CommSemiring F] {m : Nat} (hm : 1 ≤ m) :
    ∀ Δ : Nat, 1 ≤ Δ →
      ∃ C : MultilinAC0Circuit F (celsNumVars m Δ),
        C.eval = celsPoly F m Δ ∧
        (C.gates C.output).isSum = false ∧
        C.prodDepth C.output = Δ + 1 ∧
        C.depth C.output = 2 * Δ + 1 ∧
        C.size + 5 ≤ 6 * celsNumVars m Δ := by
  intro Δ hΔ
  induction Δ with
  | zero => omega
  | succ Δ ih =>
      cases Δ with
      | zero =>
          refine ⟨celsBaseCirc1 F m, ?_⟩
          obtain ⟨he, hns, hpd, hd, hsz⟩ := celsBaseCirc1_spec F m
          refine ⟨he, hns, hpd, hd, ?_⟩
          rw [hsz, celsNumVars, pow_one]
          omega
      | succ Δ' =>
          obtain ⟨C, he, hns, hpd, hd, hsz⟩ := ih (by omega)
          refine ⟨celsStepCirc C hns, ?_⟩
          obtain ⟨he', hns', hpd', hd', hsz'⟩ := celsStepCirc_spec C hns
          refine ⟨?_, hns', by omega, by omega, ?_⟩
          · rw [he', he]; rfl
          · have hnum : celsNumVars m (Δ' + 1 + 1) = 2 * m * celsNumVars m (Δ' + 1) :=
              celsNumVars_succ m (Δ' + 1)
            rw [hsz', hnum]
            have hmul : 2 * m * (C.size + 5) ≤ 2 * m * (6 * celsNumVars m (Δ' + 1)) :=
              Nat.mul_le_mul_left (2 * m) hsz
            have h1 : 2 * m * (C.size + 5) = 2 * m * C.size + 10 * m := by ring
            have h2 : 2 * m * (6 * celsNumVars m (Δ' + 1)) = 6 * (2 * m * celsNumVars m (Δ' + 1)) := by ring
            omega

/-! ## Section 3: Multilinear Restrictions `ρ^{(Δ)}` & Full-Rank Lemma (`CELS '18` Lemma 12) -/

/-- Variable assignment values for an injective multilinear restriction:
each variable is set to `0`, `1`, kept as a `Y`-variable, or kept as a `Z`-variable. -/
inductive VarAssign
  | zero
  | one
  | keepY
  | keepZ
  deriving DecidableEq

/-- A multilinear variable restriction on `Fin n` partitioning kept variables into disjoint
sets `ySet` and `zSet` while setting all remaining variables to `0` or `1`. -/
abbrev VarRestr (n : Nat) := Fin n → VarAssign

/-- The surviving `Y`-variable set of restriction `ρ`. -/
def VarRestr.ySet {n : Nat} (ρ : VarRestr n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ρ i = .keepY

/-- The surviving `Z`-variable set of restriction `ρ`. -/
def VarRestr.zSet {n : Nat} (ρ : VarRestr n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ρ i = .keepZ

/-- `ySet` and `zSet` are always disjoint. -/
theorem VarRestr.disjoint_yz {n : Nat} (ρ : VarRestr n) : Disjoint ρ.ySet ρ.zSet := by
  rw [Finset.disjoint_left]
  intro i hy hz
  have h1 := (Finset.mem_filter.mp hy).2
  have h2 := (Finset.mem_filter.mp hz).2
  rw [h1] at h2
  cases h2

/-- Algebra homomorphism applying `ρ : VarRestr n` to `MvPolynomial (Fin n) R`. -/
noncomputable def VarRestr.apply {n : Nat} {R : Type} [CommSemiring R] (ρ : VarRestr n) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun i => match ρ i with
    | .zero => 0
    | .one => 1
    | .keepY => MvPolynomial.X i
    | .keepZ => MvPolynomial.X i

/-- `VarRestr.apply` preserves `DependsOnlyOn`: if `P` depends only on `V`, then `ρ.apply P`
depends only on `V`. -/
theorem VarRestr.apply_dependsOnlyOn {n : Nat} {R : Type} [CommSemiring R]
    (ρ : VarRestr n) {P : MvPolynomial (Fin n) R} {V : Finset (Fin n)}
    (hP : DependsOnlyOn P V) :
    DependsOnlyOn (ρ.apply P) V := by
  classical
  have hX : ∀ i ∈ V, DependsOnlyOn (ρ.apply (MvPolynomial.X i : MvPolynomial (Fin n) R)) V := by
    intro i hi
    unfold VarRestr.apply
    rw [MvPolynomial.aeval_X]
    cases ρ i
    · exact dependsOnlyOn_zero V
    · simpa using dependsOnlyOn_C (R := R) 1 V
    · exact dependsOnlyOn_X hi
    · exact dependsOnlyOn_X hi
  -- Expand `P` as a sum of monomials in its support.
  have hsum : P = ∑ μ ∈ P.support, MvPolynomial.monomial μ (P.coeff μ) := MvPolynomial.as_sum P
  rw [hsum, map_sum]
  have hfin : ∀ (S : Finset (Fin n →₀ Nat)),
      (∀ μ ∈ S, ∀ i : Fin n, μ i ≠ 0 → i ∈ V) →
      DependsOnlyOn (∑ μ ∈ S, ρ.apply (MvPolynomial.monomial μ (P.coeff μ))) V := by
    intro S hS
    induction S using Finset.induction with
    | empty => simpa using dependsOnlyOn_zero (R := R) V
    | insert μ S hμ ih =>
        rw [Finset.sum_insert hμ]
        refine dependsOnlyOn_add ?_ (ih fun ν hν => hS ν (Finset.mem_insert_of_mem hν))
        have hmon : MvPolynomial.monomial μ (P.coeff μ) =
            MvPolynomial.C (P.coeff μ) * ∏ i ∈ μ.support, (MvPolynomial.X i) ^ (μ i) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod]
        have hC : ρ.apply (MvPolynomial.C (P.coeff μ)) = MvPolynomial.C (P.coeff μ) := by
          unfold VarRestr.apply; exact MvPolynomial.aeval_C _ _
        rw [hmon, map_mul, hC]
        have hprod : ∀ (T : Finset (Fin n)), (∀ i ∈ T, i ∈ V) →
            DependsOnlyOn (ρ.apply (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (μ i))) V := by
          intro T hT
          induction T using Finset.induction with
          | empty =>
              simp only [Finset.prod_empty, map_one]
              simpa using dependsOnlyOn_C (R := R) 1 V
          | insert a T ha ihT =>
              rw [Finset.prod_insert ha, map_mul, map_pow]
              have hpow : ∀ k : Nat,
                  DependsOnlyOn (ρ.apply (MvPolynomial.X a : MvPolynomial (Fin n) R) ^ k) V := by
                intro k
                induction k with
                | zero => simpa using dependsOnlyOn_C (R := R) 1 V
                | succ k ihk =>
                    rw [pow_succ]
                    simpa [Finset.union_idempotent] using
                      dependsOnlyOn_mul ihk (hX a (hT a (Finset.mem_insert_self a T)))
              simpa [Finset.union_idempotent] using
                dependsOnlyOn_mul (hpow (μ a)) (ihT fun j hj => hT j (Finset.mem_insert_of_mem hj))
        simpa [Finset.union_idempotent] using
          dependsOnlyOn_mul (dependsOnlyOn_C (P.coeff μ) V)
            (hprod μ.support fun i hi => hS μ (Finset.mem_insert_self μ S) i
              (Finsupp.mem_support_iff.mp hi))
  exact hfin P.support hP

/-- Applying an all-zero restriction vanishes on `celsPoly F m Δ` for every `m ≥ 1` and `Δ`. -/
theorem celsPoly_aeval_zero (F : Type) [CommSemiring F] {m : Nat} (hm : 1 ≤ m) :
    ∀ Δ : Nat, MvPolynomial.aeval (fun _ : Fin (celsNumVars m Δ) => (0 : MvPolynomial (Fin (celsNumVars m Δ)) F))
      (celsPoly F m Δ) = 0 := by
  intro Δ
  induction Δ with
  | zero =>
      simp [celsPoly]
  | succ Δ ih =>
      unfold celsPoly
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) ?_
      rw [map_add, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
      have h0 : MvPolynomial.aeval
          (fun _ : Fin (celsNumVars m Δ) => (0 : MvPolynomial (Fin (celsNumVars m (Δ + 1))) F))
          (celsPoly F m Δ) = 0 := by
        have hcomp : MvPolynomial.aeval
            (fun _ : Fin (celsNumVars m Δ) => (0 : MvPolynomial (Fin (celsNumVars m (Δ + 1))) F)) =
            (MvPolynomial.aeval (fun _ : Fin (celsNumVars m Δ) =>
              (0 : MvPolynomial (Fin (celsNumVars m (Δ + 1))) F))).comp
              (MvPolynomial.aeval (fun _ : Fin (celsNumVars m Δ) =>
                (0 : MvPolynomial (Fin (celsNumVars m Δ)) F))) := by
          ext i; simp
        rw [hcomp, AlgHom.comp_apply, ih, map_zero]
      simp [Function.comp_def, h0]

/-- Canonical source-to-sink path `celsPathSet m Δ e` in the series-parallel ABP `G^{(Δ)}`
containing variable `e` (`CELS '18` Proposition 10). -/
def celsPathSet (m : Nat) (hm : 1 ≤ m) :
    (Δ : Nat) → Fin (celsNumVars m Δ) → Finset (Fin (celsNumVars m Δ))
  | 0, e =>
      if e.val < 2 then {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨4, by simp⟩, ⟨5, by simp⟩}
      else if e.val < 4 then {⟨2, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩, ⟨5, by simp⟩}
      else if e.val < 6 then {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨4, by simp⟩, ⟨5, by simp⟩}
      else {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨6, by simp⟩, ⟨7, by simp⟩}
  | Δ + 1, e =>
      let nΔ := celsNumVars m Δ
      have hnΔ : 0 < nΔ := celsNumVars_pos hm Δ
      let k : Nat := e.val / nΔ
      let i₀ : Fin m := ⟨k / 2, by
        have hlt : e.val < 2 * m * nΔ := by rw [← celsNumVars_succ]; exact e.isLt
        have hk : k < 2 * m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
        omega⟩
      let b₀ : Fin 2 := ⟨k % 2, by omega⟩
      let x₀ : Fin nΔ := ⟨e.val % nΔ, Nat.mod_lt _ hnΔ⟩
      Finset.univ.biUnion fun i : Fin m =>
        if i = i₀ then (celsPathSet m hm Δ x₀).image (celsHalfEmb m Δ i b₀)
        else (celsPathSet m hm Δ ⟨0, hnΔ⟩).image (celsHalfEmb m Δ i 0)

/-- Every variable `e` belongs to its canonical source-to-sink path `celsPathSet m hm Δ e`. -/
theorem mem_celsPathSet (m : Nat) (hm : 1 ≤ m) :
    ∀ (Δ : Nat) (e : Fin (celsNumVars m Δ)), e ∈ celsPathSet m hm Δ e := by
  intro Δ
  induction Δ with
  | zero =>
      intro e
      have he : e.val < 8 := by simpa [celsNumVars] using e.isLt
      unfold celsPathSet
      interval_cases hv : e.val <;>
        simp [Fin.ext_iff, hv]
  | succ Δ ih =>
      intro e
      let nΔ := celsNumVars m Δ
      have hnΔ : 0 < nΔ := celsNumVars_pos hm Δ
      let k : Nat := e.val / nΔ
      have hk : k < 2 * m := by
        have hlt : e.val < 2 * m * nΔ := by rw [← celsNumVars_succ]; exact e.isLt
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
      let i₀ : Fin m := ⟨k / 2, by omega⟩
      let b₀ : Fin 2 := ⟨k % 2, by omega⟩
      let x₀ : Fin nΔ := ⟨e.val % nΔ, Nat.mod_lt _ hnΔ⟩
      have hpath_eq : celsPathSet m hm (Δ + 1) e =
          Finset.univ.biUnion fun j : Fin m =>
            if j = i₀ then (celsPathSet m hm Δ x₀).image (celsHalfEmb m Δ j b₀)
            else (celsPathSet m hm Δ ⟨0, hnΔ⟩).image (celsHalfEmb m Δ j 0) := rfl
      rw [hpath_eq, Finset.mem_biUnion]
      refine ⟨i₀, Finset.mem_univ _, ?_⟩
      simp only [↓reduceIte, Finset.mem_image]
      refine ⟨x₀, ih x₀, ?_⟩
      apply Fin.ext
      change (2 * (e.val / nΔ / 2) + e.val / nΔ % 2) * nΔ + e.val % nΔ = e.val
      have h1 : 2 * (e.val / nΔ / 2) + e.val / nΔ % 2 = e.val / nΔ := Nat.div_add_mod (e.val / nΔ) 2
      rw [h1]
      have h2 := Nat.div_add_mod e.val nΔ
      linarith

/-- **Path-Isolation Identity (`CELS '18` Proposition 10 & Algorithm `A` Option `E_3`):**
setting `e ↦ val`, all other edges on `celsPathSet m hm Δ e` to `1`, and all off-path edges
to `0` evaluates `celsPoly F m Δ` to exactly `val`. -/
theorem celsPoly_eval_path_isolation {F : Type} [CommSemiring F] {m : Nat} (hm : 1 ≤ m) :
    ∀ (Δ : Nat) (e : Fin (celsNumVars m Δ)) (R : Type) [CommSemiring R] [Algebra F R]
      (val : R),
      MvPolynomial.aeval
        (fun v : Fin (celsNumVars m Δ) =>
          if v = e then val else if v ∈ celsPathSet m hm Δ e then 1 else 0)
        (celsPoly F m Δ) = val := by
  intro Δ
  induction Δ with
  | zero =>
      intro e R _ _ val
      have he : e.val < 8 := by simpa [celsNumVars] using e.isLt
      unfold celsPoly celsPathSet
      interval_cases hv : e.val <;>
        simp [Fin.ext_iff, hv]
  | succ Δ ih =>
      intro e R _ _ val
      let nΔ := celsNumVars m Δ
      have hnΔ : 0 < nΔ := celsNumVars_pos hm Δ
      let k : Nat := e.val / nΔ
      have hk : k < 2 * m := by
        have hlt : e.val < 2 * m * nΔ := by rw [← celsNumVars_succ]; exact e.isLt
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
      let i₀ : Fin m := ⟨k / 2, by omega⟩
      let b₀ : Fin 2 := ⟨k % 2, by omega⟩
      let x₀ : Fin nΔ := ⟨e.val % nΔ, Nat.mod_lt _ hnΔ⟩
      have he_eq : celsHalfEmb m Δ i₀ b₀ x₀ = e := by
        apply Fin.ext
        change (2 * (e.val / nΔ / 2) + e.val / nΔ % 2) * nΔ + e.val % nΔ = e.val
        have h1 : 2 * (e.val / nΔ / 2) + e.val / nΔ % 2 = e.val / nΔ := Nat.div_add_mod (e.val / nΔ) 2
        rw [h1]
        have h2 := Nat.div_add_mod e.val nΔ
        linarith
      let φ : Fin (celsNumVars m (Δ + 1)) → R := fun v =>
        if v = e then val else if v ∈ celsPathSet m hm (Δ + 1) e then 1 else 0
      change MvPolynomial.aeval φ (celsPoly F m (Δ + 1)) = val
      unfold celsPoly
      rw [map_prod]
      have hzero_half : ∀ (i : Fin m) (b : Fin 2),
          (i = i₀ → b ≠ b₀) → (i ≠ i₀ → b ≠ 0) →
          MvPolynomial.aeval φ (MvPolynomial.rename (celsHalfEmb m Δ i b) (celsPoly F m Δ)) = 0 := by
        intro i b h1 h2
        rw [MvPolynomial.aeval_rename]
        have hφ0 : (φ ∘ celsHalfEmb m Δ i b) = fun _ => (0 : R) := by
          funext x
          simp only [Function.comp_apply, φ]
          have hne_e : celsHalfEmb m Δ i b x ≠ e := by
            intro hEq
            rw [← he_eq] at hEq
            have hne_pair : (i, b) ≠ (i₀, b₀) := by
              intro hp
              have hi : i = i₀ := congrArg Prod.fst hp
              have hb : b = b₀ := congrArg Prod.snd hp
              exact h1 hi hb
            exact Finset.disjoint_left.mp (celsHalfEmb_disjoint hne_pair)
              (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
              (Finset.mem_image.mpr ⟨x₀, Finset.mem_univ _, hEq.symm⟩)
          have hnot_path : celsHalfEmb m Δ i b x ∉ celsPathSet m hm (Δ + 1) e := by
            have hpath_eq : celsPathSet m hm (Δ + 1) e =
                Finset.univ.biUnion fun j : Fin m =>
                  if j = i₀ then (celsPathSet m hm Δ x₀).image (celsHalfEmb m Δ j b₀)
                  else (celsPathSet m hm Δ ⟨0, hnΔ⟩).image (celsHalfEmb m Δ j 0) := rfl
            rw [hpath_eq, Finset.mem_biUnion]
            rintro ⟨j, _, hj⟩
            by_cases hji : j = i₀
            · simp only [hji, ↓reduceIte, Finset.mem_image] at hj
              obtain ⟨y, _, hy⟩ := hj
              have hne_pair : (i, b) ≠ (i₀, b₀) := by
                intro hp
                exact h1 (congrArg Prod.fst hp) (congrArg Prod.snd hp)
              exact Finset.disjoint_left.mp (celsHalfEmb_disjoint hne_pair)
                (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
                (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)
            · simp only [hji, ↓reduceIte, Finset.mem_image] at hj
              obtain ⟨y, _, hy⟩ := hj
              have hne_pair : (i, b) ≠ (j, 0) := by
                intro hp
                have hij : i = j := congrArg Prod.fst hp
                have hb0 : b = 0 := congrArg Prod.snd hp
                exact h2 (hij ▸ hji) hb0
              exact Finset.disjoint_left.mp (celsHalfEmb_disjoint hne_pair)
                (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
                (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)
          simp [hne_e, hnot_path]
        rw [hφ0]
        have hcomp : MvPolynomial.aeval (fun _ : Fin (celsNumVars m Δ) => (0 : R)) =
            (MvPolynomial.aeval (fun _ : Fin (celsNumVars m Δ) => (0 : R))).comp
              (MvPolynomial.aeval (fun _ : Fin (celsNumVars m Δ) =>
                (0 : MvPolynomial (Fin (celsNumVars m Δ)) F))) := by
          ext x; simp
        rw [hcomp, AlgHom.comp_apply, celsPoly_aeval_zero F hm Δ, map_zero]
      have hseg_eq : ∀ i : Fin m,
          MvPolynomial.aeval φ
            (MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ) +
             MvPolynomial.rename (celsHalfEmb m Δ i 1) (celsPoly F m Δ)) =
          if i = i₀ then val else 1 := by
        intro i
        rw [map_add]
        by_cases hi : i = i₀
        · subst hi
          have hact : MvPolynomial.aeval φ
              (MvPolynomial.rename (celsHalfEmb m Δ i₀ b₀) (celsPoly F m Δ)) = val := by
            rw [MvPolynomial.aeval_rename]
            have hφ_eq : (φ ∘ celsHalfEmb m Δ i₀ b₀) = fun x =>
                if x = x₀ then val else if x ∈ celsPathSet m hm Δ x₀ then 1 else 0 := by
              funext x
              simp only [Function.comp_apply, φ]
              have h1 : celsHalfEmb m Δ i₀ b₀ x = e ↔ x = x₀ := by
                rw [← he_eq]; exact (celsHalfEmb m Δ i₀ b₀).injective.eq_iff
              have h2 : celsHalfEmb m Δ i₀ b₀ x ∈ celsPathSet m hm (Δ + 1) e ↔
                  x ∈ celsPathSet m hm Δ x₀ := by
                have hpath_eq : celsPathSet m hm (Δ + 1) e =
                    Finset.univ.biUnion fun j : Fin m =>
                      if j = i₀ then (celsPathSet m hm Δ x₀).image (celsHalfEmb m Δ j b₀)
                      else (celsPathSet m hm Δ ⟨0, hnΔ⟩).image (celsHalfEmb m Δ j 0) := rfl
                rw [hpath_eq, Finset.mem_biUnion]
                constructor
                · rintro ⟨j, _, hj⟩
                  by_cases hji : j = i₀
                  · simp only [hji, ↓reduceIte, Finset.mem_image] at hj
                    obtain ⟨y, hy, hEq⟩ := hj
                    exact (celsHalfEmb m Δ i₀ b₀).injective hEq ▸ hy
                  · simp only [hji, ↓reduceIte, Finset.mem_image] at hj
                    obtain ⟨y, _, hEq⟩ := hj
                    exfalso
                    exact Finset.disjoint_left.mp
                      (celsHalfEmb_disjoint (show (i₀, b₀) ≠ (j, 0) from fun hp => hji (congrArg Prod.fst hp).symm))
                      (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
                      (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hEq⟩)
                · intro hx
                  refine ⟨i₀, Finset.mem_univ _, ?_⟩
                  simp only [↓reduceIte, Finset.mem_image]
                  exact ⟨x, hx, rfl⟩
              simp [h1, h2]
            rw [hφ_eq]
            exact ih x₀ R val
          by_cases hb0 : b₀ = 0
          · rw [hb0] at hact
            have hother := hzero_half i₀ 1 (fun _ => by rw [hb0]; decide) (fun h => absurd rfl h)
            simp [hact, hother]
          · have hb1 : b₀ = 1 := by
              apply Fin.ext
              have : b₀.val ≠ 0 := fun h0 => hb0 (Fin.ext h0)
              omega
            rw [hb1] at hact
            have hother := hzero_half i₀ 0 (fun _ => by rw [hb1]; decide) (fun h => absurd rfl h)
            simp [hact, hother]
        · have hother := hzero_half i 1 (fun h => absurd h hi) (fun _ => by decide)
          have hact : MvPolynomial.aeval φ
              (MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ)) = 1 := by
            rw [MvPolynomial.aeval_rename]
            have hφ_eq : (φ ∘ celsHalfEmb m Δ i 0) = fun x =>
                if x = ⟨0, hnΔ⟩ then (1 : R)
                else if x ∈ celsPathSet m hm Δ ⟨0, hnΔ⟩ then 1 else 0 := by
              funext x
              simp only [Function.comp_apply, φ]
              have hne_e : celsHalfEmb m Δ i 0 x ≠ e := by
                rw [← he_eq]
                intro hEq
                exact Finset.disjoint_left.mp
                  (celsHalfEmb_disjoint (show (i, 0) ≠ (i₀, b₀) from fun hp => hi (congrArg Prod.fst hp)))
                  (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
                  (Finset.mem_image.mpr ⟨x₀, Finset.mem_univ _, hEq.symm⟩)
              have hmem : celsHalfEmb m Δ i 0 x ∈ celsPathSet m hm (Δ + 1) e ↔
                  x ∈ celsPathSet m hm Δ ⟨0, hnΔ⟩ := by
                have hpath_eq : celsPathSet m hm (Δ + 1) e =
                    Finset.univ.biUnion fun j : Fin m =>
                      if j = i₀ then (celsPathSet m hm Δ x₀).image (celsHalfEmb m Δ j b₀)
                      else (celsPathSet m hm Δ ⟨0, hnΔ⟩).image (celsHalfEmb m Δ j 0) := rfl
                rw [hpath_eq, Finset.mem_biUnion]
                constructor
                · rintro ⟨j, _, hj⟩
                  by_cases hji : j = i₀
                  · simp only [hji, ↓reduceIte, Finset.mem_image] at hj
                    obtain ⟨y, _, hEq⟩ := hj
                    exfalso
                    exact Finset.disjoint_left.mp
                      (celsHalfEmb_disjoint (show (i, 0) ≠ (i₀, b₀) from fun hp => hi (congrArg Prod.fst hp)))
                      (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
                      (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hEq⟩)
                  · simp only [hji, ↓reduceIte, Finset.mem_image] at hj
                    obtain ⟨y, hy, hEq⟩ := hj
                    by_cases hij : i = j
                    · subst hij
                      exact (celsHalfEmb m Δ i 0).injective hEq ▸ hy
                    · exfalso
                      exact Finset.disjoint_left.mp
                        (celsHalfEmb_disjoint (show (i, 0) ≠ (j, 0) from fun hp => hij (congrArg Prod.fst hp)))
                        (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
                        (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hEq⟩)
                · intro hx
                  refine ⟨i, Finset.mem_univ _, ?_⟩
                  simp only [hi, ↓reduceIte, Finset.mem_image]
                  exact ⟨x, hx, rfl⟩
              simp only [hne_e, ↓reduceIte, hmem]
              by_cases hx0 : x = ⟨0, hnΔ⟩
              · subst hx0; simp [mem_celsPathSet m hm Δ ⟨0, hnΔ⟩]
              · simp [hx0]
            rw [hφ_eq]
            exact ih ⟨0, hnΔ⟩ R 1
          simp [hi, hact, hother]
      simp_rw [hseg_eq]
      simp

/-- Sample space for the `CELS '18` inductive random multilinear restriction `ρ^{(Δ)}`
(Sampling Algorithm `A`, §3.2):
- `Δ = 0`: deterministic `Unit`;
- `Δ + 1`: independent choice per segment `i : Fin m` among `E_1` (`inl`), `E_2` (`inr ∘ inl`),
  and `E_3` (`inr ∘ inr` picking `(x_1, x_2) ∈ X^{(Δ)} × X^{(Δ)}`). -/
def CELSRestrSample (m : Nat) : Nat → Type
  | 0 => Unit
  | Δ + 1 =>
      Fin m → (CELSRestrSample m Δ ⊕ CELSRestrSample m Δ ⊕
        (Fin (celsNumVars m Δ) × Fin (celsNumVars m Δ)))

-- Finite-type instance for `CELSRestrSample m Δ`.
noncomputable instance celsRestrSampleFintype (m : Nat) :
    ∀ Δ : Nat, Fintype (CELSRestrSample m Δ)
  | 0 => inferInstanceAs (Fintype Unit)
  | Δ + 1 => by
      letI := celsRestrSampleFintype m Δ
      exact inferInstanceAs (Fintype (Fin m → (CELSRestrSample m Δ ⊕ CELSRestrSample m Δ ⊕
        (Fin (celsNumVars m Δ) × Fin (celsNumVars m Δ)))))

/-- Exact probability weight of a sample `ω : CELSRestrSample m Δ` matching Sampling Algorithm `A`:
`E_1`, `E_2`, and `E_3` each occur with probability `1 / 3`, and within `E_3` the pair `(x₁, x₂)`
is uniform over `X^{(Δ)} × X^{(Δ)}`. -/
noncomputable def celsSampleProb (m : Nat) : (Δ : Nat) → CELSRestrSample m Δ → ℝ
  | 0, _ => 1
  | Δ + 1, ω =>
      ∏ i : Fin m, match ω i with
        | Sum.inl ω₁ => (1 / 3 : ℝ) * celsSampleProb m Δ ω₁
        | Sum.inr (Sum.inl ω₂) => (1 / 3 : ℝ) * celsSampleProb m Δ ω₂
        | Sum.inr (Sum.inr _) => (1 / 3 : ℝ) / ((celsNumVars m Δ : ℝ) ^ 2)

/-- Every sample weight is nonnegative. -/
theorem celsSampleProb_nonneg (m : Nat) :
    ∀ (Δ : Nat) (ω : CELSRestrSample m Δ), 0 ≤ celsSampleProb m Δ ω
  | 0, _ => by simp [celsSampleProb]
  | Δ + 1, ω => by
      unfold celsSampleProb
      refine Finset.prod_nonneg fun i _ => ?_
      cases h : ω i with
      | inl ω₁ => exact mul_nonneg (by norm_num) (celsSampleProb_nonneg m Δ ω₁)
      | inr r =>
          cases r with
          | inl ω₂ => exact mul_nonneg (by norm_num) (celsSampleProb_nonneg m Δ ω₂)
          | inr _ => exact div_nonneg (by norm_num) (sq_nonneg _)

/-- Total probability mass of `celsSampleProb m Δ` equals `1` for every `m ≥ 1` and `Δ`. -/
theorem celsSampleProb_sum_one {m : Nat} (hm : 1 ≤ m) :
    ∀ Δ : Nat, ∑ ω : CELSRestrSample m Δ, celsSampleProb m Δ ω = 1
  | 0 => by
      change ∑ _ : Unit, (1 : ℝ) = 1
      simp
  | Δ + 1 => by
      have ih := celsSampleProb_sum_one hm Δ
      have hn0 : (celsNumVars m Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (celsNumVars_pos hm Δ))
      let w : (CELSRestrSample m Δ ⊕ CELSRestrSample m Δ ⊕
          (Fin (celsNumVars m Δ) × Fin (celsNumVars m Δ))) → ℝ := fun s =>
        match s with
        | Sum.inl ω₁ => (1 / 3 : ℝ) * celsSampleProb m Δ ω₁
        | Sum.inr (Sum.inl ω₂) => (1 / 3 : ℝ) * celsSampleProb m Δ ω₂
        | Sum.inr (Sum.inr _) => (1 / 3 : ℝ) / ((celsNumVars m Δ : ℝ) ^ 2)
      have hw : ∑ s, w s = 1 := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [w, ← Finset.mul_sum, ih, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        have hsq : ((celsNumVars m Δ : ℝ) * (celsNumVars m Δ : ℝ)) *
            ((1 / 3 : ℝ) / ((celsNumVars m Δ : ℝ) ^ 2)) = 1 / 3 := by
          field_simp [hn0]
        rw [hsq]
        norm_num
      change ∑ ω : Fin m → _, ∏ i : Fin m, w (ω i) = 1
      rw [← Fintype.prod_sum (fun _ s => w s)]
      simp [hw]

/-- Realize a sample `ω : CELSRestrSample m Δ` as a concrete multilinear restriction
`VarRestr (celsNumVars m Δ)` (`CELS '18` §3.2). -/
def celsSampleToRestr (m : Nat) (hm : 1 ≤ m) :
    (Δ : Nat) → CELSRestrSample m Δ → VarRestr (celsNumVars m Δ)
  | 0, _, v =>
      if v.val = 0 then .keepY
      else if v.val = 2 then .keepZ
      else if v.val = 4 then .keepY
      else if v.val = 6 then .keepZ
      else .one
  | Δ + 1, ω, v =>
      let nΔ := celsNumVars m Δ
      have hnΔ : 0 < nΔ := celsNumVars_pos hm Δ
      let k : Nat := v.val / nΔ
      let i : Fin m := ⟨k / 2, by
        have hlt : v.val < 2 * m * nΔ := by rw [← celsNumVars_succ]; exact v.isLt
        have hk : k < 2 * m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
        omega⟩
      let b : Fin 2 := ⟨k % 2, by omega⟩
      let x : Fin nΔ := ⟨v.val % nΔ, Nat.mod_lt _ hnΔ⟩
      (fun (ii : Fin m) (bb : Fin 2) (xx : Fin nΔ) =>
        match ω ii with
        | Sum.inl ω₁ =>
            if bb.val = 0 then celsSampleToRestr m hm Δ ω₁ xx else .zero
        | Sum.inr (Sum.inl ω₂) =>
            if bb.val = 1 then celsSampleToRestr m hm Δ ω₂ xx else .zero
        | Sum.inr (Sum.inr (x₁, x₂)) =>
            if bb.val = 0 then
              if xx = x₁ then .keepY else if xx ∈ celsPathSet m hm Δ x₁ then .one else .zero
            else
              if xx = x₂ then .keepZ else if xx ∈ celsPathSet m hm Δ x₂ then .one else .zero) i b x

/-- Exact evaluation of `celsSampleToRestr` on any half-segment coordinate `celsHalfEmb m Δ i b x`. -/
theorem celsSampleToRestr_halfEmb (m : Nat) (hm : 1 ≤ m) (Δ : Nat)
    (ω : CELSRestrSample m (Δ + 1)) (i : Fin m) (b : Fin 2) (x : Fin (celsNumVars m Δ)) :
    celsSampleToRestr m hm (Δ + 1) ω (celsHalfEmb m Δ i b x) =
      match ω i with
      | Sum.inl ω₁ => if b.val = 0 then celsSampleToRestr m hm Δ ω₁ x else .zero
      | Sum.inr (Sum.inl ω₂) => if b.val = 1 then celsSampleToRestr m hm Δ ω₂ x else .zero
      | Sum.inr (Sum.inr (x₁, x₂)) =>
          if b.val = 0 then
            if x = x₁ then .keepY else if x ∈ celsPathSet m hm Δ x₁ then .one else .zero
          else
            if x = x₂ then .keepZ else if x ∈ celsPathSet m hm Δ x₂ then .one else .zero := by
  have hnΔ : 0 < celsNumVars m Δ := celsNumVars_pos hm Δ
  have hdiv : ((celsHalfEmb m Δ i b x).val) / celsNumVars m Δ = 2 * i.val + b.val := by
    change ((2 * i.val + b.val) * celsNumVars m Δ + x.val) / celsNumVars m Δ = 2 * i.val + b.val
    have h1 : (2 * i.val + b.val) * celsNumVars m Δ + x.val =
        x.val + celsNumVars m Δ * (2 * i.val + b.val) := by ring
    rw [h1, Nat.add_mul_div_left _ _ hnΔ, Nat.div_eq_of_lt x.isLt, zero_add]
  have hmod : ((celsHalfEmb m Δ i b x).val) % celsNumVars m Δ = x.val := by
    change ((2 * i.val + b.val) * celsNumVars m Δ + x.val) % celsNumVars m Δ = x.val
    have h1 : (2 * i.val + b.val) * celsNumVars m Δ + x.val =
        x.val + celsNumVars m Δ * (2 * i.val + b.val) := by ring
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
  let f : Fin m → Fin 2 → Fin (celsNumVars m Δ) → VarAssign := fun ii bb xx =>
    match ω ii with
    | Sum.inl ω₁ => if bb.val = 0 then celsSampleToRestr m hm Δ ω₁ xx else .zero
    | Sum.inr (Sum.inl ω₂) => if bb.val = 1 then celsSampleToRestr m hm Δ ω₂ xx else .zero
    | Sum.inr (Sum.inr (x₁, x₂)) =>
        if bb.val = 0 then
          if xx = x₁ then .keepY else if xx ∈ celsPathSet m hm Δ x₁ then .one else .zero
        else
          if xx = x₂ then .keepZ else if xx ∈ celsPathSet m hm Δ x₂ then .one else .zero
  change f ⟨(celsHalfEmb m Δ i b x).val / celsNumVars m Δ / 2, _⟩
      ⟨(celsHalfEmb m Δ i b x).val / celsNumVars m Δ % 2, _⟩
      ⟨(celsHalfEmb m Δ i b x).val % celsNumVars m Δ, _⟩ = f i b x
  congr 1
  · apply Fin.ext; dsimp only; rw [hdiv]; omega
  · apply Fin.ext; dsimp only; rw [hdiv]; omega
  · apply Fin.ext; exact hmod

/-- Helper: `partMatrix` rank is preserved under injective variable renaming `e : Fin a ↪ Fin b`. -/
theorem partMatrix_rename_rank_eq {a b : Nat} {F : Type} [Field F]
    (e : Fin a ↪ Fin b) (Y Z : Finset (Fin a)) (P : MvPolynomial (Fin a) F) :
    (partMatrix (Y.image e) (Z.image e) (MvPolynomial.rename e P)).rank =
      (partMatrix Y Z P).rank := by
  classical
  let eY : ↥(Y.powerset) ≃ ↥((Y.image e).powerset) :=
    { toFun := fun S => ⟨S.1.image e, Finset.mem_powerset.mpr
        (Finset.image_subset_image (Finset.mem_powerset.mp S.2))⟩
      invFun := fun S' => ⟨Y.filter (fun x => e x ∈ S'.1), Finset.mem_powerset.mpr
        (Finset.filter_subset _ _)⟩
      left_inv := fun S => by
        apply Subtype.ext; ext x
        simp only [Finset.mem_filter, Finset.mem_image, e.injective.eq_iff, exists_eq_right]
        exact ⟨fun h => h.2, fun hx => ⟨Finset.mem_powerset.mp S.2 hx, hx⟩⟩
      right_inv := fun S' => by
        apply Subtype.ext; ext y
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hmem⟩, rfl⟩; exact hmem
        · intro hy
          have hyY := Finset.mem_powerset.mp S'.2 hy
          obtain ⟨x, hxY, rfl⟩ := Finset.mem_image.mp hyY
          exact ⟨x, ⟨hxY, hy⟩, rfl⟩ }
  let eZ : ↥(Z.powerset) ≃ ↥((Z.image e).powerset) :=
    { toFun := fun T => ⟨T.1.image e, Finset.mem_powerset.mpr
        (Finset.image_subset_image (Finset.mem_powerset.mp T.2))⟩
      invFun := fun T' => ⟨Z.filter (fun x => e x ∈ T'.1), Finset.mem_powerset.mpr
        (Finset.filter_subset _ _)⟩
      left_inv := fun T => by
        apply Subtype.ext; ext x
        simp only [Finset.mem_filter, Finset.mem_image, e.injective.eq_iff, exists_eq_right]
        exact ⟨fun h => h.2, fun hx => ⟨Finset.mem_powerset.mp T.2 hx, hx⟩⟩
      right_inv := fun T' => by
        apply Subtype.ext; ext y
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hmem⟩, rfl⟩; exact hmem
        · intro hy
          have hyZ := Finset.mem_powerset.mp T'.2 hy
          obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp hyZ
          exact ⟨x, ⟨hxZ, hy⟩, rfl⟩ }
  have hsub : (partMatrix (Y.image e) (Z.image e) (MvPolynomial.rename e P)).submatrix eY eZ =
      partMatrix Y Z P := by
    ext S T
    simp only [Matrix.submatrix_apply, partMatrix, Matrix.of_apply, eY, eZ, Equiv.coe_fn_mk]
    have hunion : S.1.image e ∪ T.1.image e = (S.1 ∪ T.1).image e := (Finset.image_union _ _).symm
    rw [hunion]
    have hmono : subsetMono ((S.1 ∪ T.1).image e) = Finsupp.mapDomain e (subsetMono (S.1 ∪ T.1)) := by
      unfold subsetMono
      rw [Finset.sum_image (fun x _ y _ h => e.injective h), Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finsupp.mapDomain_single]
    rw [hmono, MvPolynomial.coeff_rename_mapDomain e e.injective]
  have h1 := Matrix.rank_submatrix_le (partMatrix (Y.image e) (Z.image e) (MvPolynomial.rename e P))
    eY eZ
  rw [hsub] at h1
  have hsub2 : (partMatrix Y Z P).submatrix eY.symm eZ.symm =
      partMatrix (Y.image e) (Z.image e) (MvPolynomial.rename e P) := by
    rw [← hsub, Matrix.submatrix_submatrix]
    ext S' T'; simp
  have h2 := Matrix.rank_submatrix_le (partMatrix Y Z P) eY.symm eZ.symm
  rw [hsub2] at h2
  exact le_antisymm h2 h1

/-- **`CELS '18` Lemma 12 (Probability-`1` Full Relative Rank of `P^{(Δ)}|_{ρ^{(Δ)}}`):**
over **every field `F`**, for every `m ≥ 1`, every `Δ : Nat`, and every sample
`ω : CELSRestrSample m Δ`, the restricted polynomial `P^{(Δ)}|_{ρ}` has balanced surviving sets
`|Ỹ| = |Z̃|` and exact full rank `rank(partMatrix Ỹ Z̃ (P^{(Δ)}|_{ρ})) = 2 ^ |Ỹ|` (so
`relrk = 1` and `relrkSq = 1` with probability `1`). -/
theorem celsPoly_restr_full_rank (F : Type) [Field F] {m : Nat} (hm : 1 ≤ m) :
    ∀ (Δ : Nat) (ω : CELSRestrSample m Δ),
      let ρ := celsSampleToRestr m hm Δ ω
      ρ.ySet.card = ρ.zSet.card ∧
      (partMatrix ρ.ySet ρ.zSet (ρ.apply (celsPoly F m Δ))).rank = 2 ^ ρ.ySet.card ∧
      relrk ρ.ySet ρ.zSet (ρ.apply (celsPoly F m Δ)) = 1 := by
  intro Δ
  induction Δ with
  | zero =>
      intro ω
      let ρ := celsSampleToRestr m hm 0 ω
      have hY : ρ.ySet = {⟨0, by simp⟩, ⟨4, by simp⟩} := by
        ext v
        have hv : v.val < 8 := by simpa [celsNumVars] using v.isLt
        rw [VarRestr.ySet, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, ρ, celsSampleToRestr, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        interval_cases h : v.val <;> simp
      have hZ : ρ.zSet = {⟨2, by simp⟩, ⟨6, by simp⟩} := by
        ext v
        have hv : v.val < 8 := by simpa [celsNumVars] using v.isLt
        rw [VarRestr.zSet, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, ρ, celsSampleToRestr, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        interval_cases h : v.val <;> simp
      have hcard : ρ.ySet.card = 2 ∧ ρ.zSet.card = 2 := by
        rw [hY, hZ]
        refine ⟨Finset.card_pair (fun h => by have := congrArg Fin.val h; simp at this),
          Finset.card_pair (fun h => by have := congrArg Fin.val h; simp at this)⟩
      have heval : ρ.apply (celsPoly F m 0) =
          sumPairProdPoly
            (fun k : Fin 2 => if k.val = 0 then ⟨0, by simp⟩ else ⟨4, by simp⟩)
            (fun k : Fin 2 => if k.val = 0 then ⟨2, by simp⟩ else ⟨6, by simp⟩) := by
        unfold celsPoly sumPairProdPoly VarRestr.apply
        simp [Fin.prod_univ_two, ρ, celsSampleToRestr]
      have hrank : (partMatrix ρ.ySet ρ.zSet (ρ.apply (celsPoly F m 0))).rank = 2 ^ 2 := by
        rw [heval]
        refine sumPairProd_partMatrix_rank_eq ρ.disjoint_yz ?_ ?_ ?_ ?_
        · intro a b h
          fin_cases a <;> fin_cases b <;>
            first | rfl | (exfalso; have hv := congrArg Fin.val h; simp at hv)
        · intro a b h
          fin_cases a <;> fin_cases b <;>
            first | rfl | (exfalso; have hv := congrArg Fin.val h; simp at hv)
        · rw [hY]; ext x; simp [Fin.exists_fin_two, eq_comm]
        · rw [hZ]; ext x; simp [Fin.exists_fin_two, eq_comm]
      have hce : ρ.ySet.card = ρ.zSet.card := by omega
      have hrk : (partMatrix ρ.ySet ρ.zSet (ρ.apply (celsPoly F m 0))).rank = 2 ^ ρ.ySet.card := by
        rw [hcard.1]; exact hrank
      exact ⟨hce, hrk, (relrk_eq_one_of_full_rank hce hrk).2⟩
  | succ Δ ih =>
      intro ω
      let ρ := celsSampleToRestr m hm (Δ + 1) ω
      let nΔ := celsNumVars m Δ
      have hnΔ : 0 < nΔ := celsNumVars_pos hm Δ
      let segV : Fin m → Finset (Fin (celsNumVars m (Δ + 1))) := fun i =>
        Finset.univ.image (celsHalfEmb m Δ i 0) ∪ Finset.univ.image (celsHalfEmb m Δ i 1)
      have hseg : ∀ i : Fin m,
          let Qi := ρ.apply
            (MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ) +
             MvPolynomial.rename (celsHalfEmb m Δ i 1) (celsPoly F m Δ))
          DependsOnlyOn Qi (segV i) ∧
          (ρ.ySet ∩ segV i).card = (ρ.zSet ∩ segV i).card ∧
          relrk (ρ.ySet ∩ segV i) (ρ.zSet ∩ segV i) Qi = 1 := by
        intro i
        have hdep : DependsOnlyOn (ρ.apply
            (MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ) +
             MvPolynomial.rename (celsHalfEmb m Δ i 1) (celsPoly F m Δ))) (segV i) := by
          refine ρ.apply_dependsOnlyOn ?_
          have h0 := (rename_dependsOnlyOn_and_multilinear (celsHalfEmb m Δ i 0)
            (celsPoly_multilinear F m Δ)).1
          have h1 := (rename_dependsOnlyOn_and_multilinear (celsHalfEmb m Δ i 1)
            (celsPoly_multilinear F m Δ)).1
          exact dependsOnlyOn_add (dependsOnlyOn_mono Finset.subset_union_left h0)
            (dependsOnlyOn_mono Finset.subset_union_right h1)
        refine ⟨hdep, ?_⟩
        have hhalf : ∀ (b : Fin 2) (ω' : CELSRestrSample m Δ),
            (∀ x, ρ (celsHalfEmb m Δ i b x) = celsSampleToRestr m hm Δ ω' x) →
            (∀ x, ρ (celsHalfEmb m Δ i (1 - b) x) = .zero) →
            (ρ.ySet ∩ segV i).card = (ρ.zSet ∩ segV i).card ∧
            relrk (ρ.ySet ∩ segV i) (ρ.zSet ∩ segV i)
              (ρ.apply (MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ) +
                MvPolynomial.rename (celsHalfEmb m Δ i 1) (celsPoly F m Δ))) = 1 := by
          intro b ω' hkeep hkill
          set ρ' := celsSampleToRestr m hm Δ ω'
          have hseg_b : segV i = Finset.univ.image (celsHalfEmb m Δ i b) ∪
              Finset.univ.image (celsHalfEmb m Δ i (1 - b)) := by
            fin_cases b
            · rfl
            · exact Finset.union_comm _ _
          have hYi : ρ.ySet ∩ segV i = ρ'.ySet.image (celsHalfEmb m Δ i b) := by
            rw [hseg_b]; ext v
            simp only [Finset.mem_inter, VarRestr.ySet, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨hρv, ⟨x, rfl⟩ | ⟨x, rfl⟩⟩
              · exact ⟨x, (hkeep x) ▸ hρv, rfl⟩
              · rw [hkill x] at hρv; cases hρv
            · rintro ⟨x, hx, rfl⟩; exact ⟨(hkeep x).symm ▸ hx, Or.inl ⟨x, rfl⟩⟩
          have hZi : ρ.zSet ∩ segV i = ρ'.zSet.image (celsHalfEmb m Δ i b) := by
            rw [hseg_b]; ext v
            simp only [Finset.mem_inter, VarRestr.zSet, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨hρv, ⟨x, rfl⟩ | ⟨x, rfl⟩⟩
              · exact ⟨x, (hkeep x) ▸ hρv, rfl⟩
              · rw [hkill x] at hρv; cases hρv
            · rintro ⟨x, hx, rfl⟩; exact ⟨(hkeep x).symm ▸ hx, Or.inl ⟨x, rfl⟩⟩
          have hkill_poly : ρ.apply (MvPolynomial.rename (celsHalfEmb m Δ i (1 - b)) (celsPoly F m Δ)) = 0 := by
            unfold VarRestr.apply; rw [MvPolynomial.aeval_rename]
            have hφ0 : ((fun v => match ρ v with
                | .zero => 0 | .one => 1 | .keepY => MvPolynomial.X v | .keepZ => MvPolynomial.X v) ∘
                celsHalfEmb m Δ i (1 - b)) =
                fun _ => (0 : MvPolynomial (Fin (celsNumVars m (Δ + 1))) F) := by
              funext x; simp [hkill x]
            rw [hφ0]
            have hcomp : MvPolynomial.aeval
                (fun _ : Fin nΔ => (0 : MvPolynomial (Fin (celsNumVars m (Δ + 1))) F)) =
                (MvPolynomial.aeval
                  (fun _ : Fin nΔ => (0 : MvPolynomial (Fin (celsNumVars m (Δ + 1))) F))).comp
                  (MvPolynomial.aeval (fun _ : Fin nΔ => (0 : MvPolynomial (Fin nΔ) F))) := by
              ext x; simp
            rw [hcomp, AlgHom.comp_apply, celsPoly_aeval_zero F hm Δ, map_zero]
          have hkeep_poly : ρ.apply (MvPolynomial.rename (celsHalfEmb m Δ i b) (celsPoly F m Δ)) =
              MvPolynomial.rename (celsHalfEmb m Δ i b) (ρ'.apply (celsPoly F m Δ)) := by
            unfold VarRestr.apply; rw [MvPolynomial.aeval_rename]
            have hcomp : (MvPolynomial.rename (R := F) (celsHalfEmb m Δ i b)).comp
                (MvPolynomial.aeval fun x => match ρ' x with
                  | .zero => 0 | .one => 1 | .keepY => MvPolynomial.X x | .keepZ => MvPolynomial.X x) =
                MvPolynomial.aeval ((fun v => match ρ v with
                  | .zero => 0 | .one => 1 | .keepY => MvPolynomial.X v | .keepZ => MvPolynomial.X v) ∘
                  celsHalfEmb m Δ i b) := by
              ext x
              simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Function.comp_apply, hkeep x]
              cases ρ' x <;> simp
            exact (AlgHom.congr_fun hcomp (celsPoly F m Δ)).symm
          have hQeq : ρ.apply
              (MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ) +
               MvPolynomial.rename (celsHalfEmb m Δ i 1) (celsPoly F m Δ)) =
              MvPolynomial.rename (celsHalfEmb m Δ i b) (ρ'.apply (celsPoly F m Δ)) := by
            rw [map_add]
            fin_cases b
            · simp only [Fin.isValue, Fin.zero_eta, sub_zero] at hkeep_poly hkill_poly
              rw [hkeep_poly, hkill_poly, add_zero]; rfl
            · simp only [Fin.isValue, Fin.mk_one, sub_self] at hkeep_poly hkill_poly
              rw [hkill_poly, hkeep_poly, zero_add]; rfl
          obtain ⟨hce, hrk, _⟩ := ih ω'
          rw [hYi, hZi, hQeq, Finset.card_image_of_injective _ (celsHalfEmb m Δ i b).injective,
            Finset.card_image_of_injective _ (celsHalfEmb m Δ i b).injective]
          refine ⟨hce, ?_⟩
          have hrk' : (partMatrix (ρ'.ySet.image (celsHalfEmb m Δ i b))
              (ρ'.zSet.image (celsHalfEmb m Δ i b))
              (MvPolynomial.rename (celsHalfEmb m Δ i b) (ρ'.apply (celsPoly F m Δ)))).rank =
              2 ^ (ρ'.ySet.image (celsHalfEmb m Δ i b)).card := by
            rw [partMatrix_rename_rank_eq, Finset.card_image_of_injective _ (celsHalfEmb m Δ i b).injective]
            exact hrk
          exact (relrk_eq_one_of_full_rank (by
            rw [Finset.card_image_of_injective _ (celsHalfEmb m Δ i b).injective,
              Finset.card_image_of_injective _ (celsHalfEmb m Δ i b).injective]; exact hce) hrk').2
        cases hωi : ω i with
        | inl ω₁ =>
            exact hhalf 0 ω₁ (fun x => by simp [ρ, celsSampleToRestr_halfEmb, hωi])
              (fun x => by simp [ρ, celsSampleToRestr_halfEmb, hωi])
        | inr r =>
            cases r with
            | inl ω₂ =>
                exact hhalf 1 ω₂ (fun x => by simp [ρ, celsSampleToRestr_halfEmb, hωi])
                  (fun x => by simp [ρ, celsSampleToRestr_halfEmb, hωi])
            | inr p =>
                rcases p with ⟨x₁, x₂⟩
                let yv := celsHalfEmb m Δ i 0 x₁
                let zv := celsHalfEmb m Δ i 1 x₂
                have hρ0 : ∀ x, ρ (celsHalfEmb m Δ i 0 x) =
                    if x = x₁ then .keepY else if x ∈ celsPathSet m hm Δ x₁ then .one else .zero :=
                  fun x => by simp [ρ, celsSampleToRestr_halfEmb, hωi]
                have hρ1 : ∀ x, ρ (celsHalfEmb m Δ i 1 x) =
                    if x = x₂ then .keepZ else if x ∈ celsPathSet m hm Δ x₂ then .one else .zero :=
                  fun x => by simp [ρ, celsSampleToRestr_halfEmb, hωi]
                have hYi : ρ.ySet ∩ segV i = {yv} := by
                  ext v
                  simp only [Finset.mem_inter, VarRestr.ySet, Finset.mem_filter, Finset.mem_univ,
                    true_and, segV, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hρv, ⟨x, rfl⟩ | ⟨x, rfl⟩⟩
                    · rw [hρ0 x] at hρv
                      by_cases hx : x = x₁
                      · subst hx; rfl
                      · simp only [hx, ↓reduceIte] at hρv; split_ifs at hρv
                    · rw [hρ1 x] at hρv; split_ifs at hρv
                  · rintro rfl
                    exact ⟨by simp [yv, hρ0 x₁], Or.inl ⟨x₁, rfl⟩⟩
                have hZi : ρ.zSet ∩ segV i = {zv} := by
                  ext v
                  simp only [Finset.mem_inter, VarRestr.zSet, Finset.mem_filter, Finset.mem_univ,
                    true_and, segV, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hρv, ⟨x, rfl⟩ | ⟨x, rfl⟩⟩
                    · rw [hρ0 x] at hρv; split_ifs at hρv
                    · rw [hρ1 x] at hρv
                      by_cases hx : x = x₂
                      · subst hx; rfl
                      · simp only [hx, ↓reduceIte] at hρv; split_ifs at hρv
                  · rintro rfl
                    exact ⟨by simp [zv, hρ1 x₂], Or.inr ⟨x₂, rfl⟩⟩
                have hQeq : ρ.apply
                    (MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ) +
                     MvPolynomial.rename (celsHalfEmb m Δ i 1) (celsPoly F m Δ)) =
                    MvPolynomial.X yv + MvPolynomial.X zv := by
                  rw [map_add]
                  have h0 : ρ.apply (MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ)) =
                      MvPolynomial.X yv := by
                    unfold VarRestr.apply
                    rw [MvPolynomial.aeval_rename]
                    have hφ : ((fun v => match ρ v with
                        | .zero => (0 : MvPolynomial (Fin (celsNumVars m (Δ + 1))) F)
                        | .one => 1 | .keepY => MvPolynomial.X v | .keepZ => MvPolynomial.X v) ∘
                        celsHalfEmb m Δ i 0) =
                        fun x => if x = x₁ then MvPolynomial.X yv
                          else if x ∈ celsPathSet m hm Δ x₁ then 1 else 0 := by
                      funext x
                      simp only [Function.comp_apply, hρ0 x]
                      by_cases hx : x = x₁
                      · subst hx; simp [yv]
                      · simp only [hx, ↓reduceIte]; split_ifs <;> rfl
                    rw [hφ]
                    exact celsPoly_eval_path_isolation hm Δ x₁ _ (MvPolynomial.X yv)
                  have h1 : ρ.apply (MvPolynomial.rename (celsHalfEmb m Δ i 1) (celsPoly F m Δ)) =
                      MvPolynomial.X zv := by
                    unfold VarRestr.apply
                    rw [MvPolynomial.aeval_rename]
                    have hφ : ((fun v => match ρ v with
                        | .zero => (0 : MvPolynomial (Fin (celsNumVars m (Δ + 1))) F)
                        | .one => 1 | .keepY => MvPolynomial.X v | .keepZ => MvPolynomial.X v) ∘
                        celsHalfEmb m Δ i 1) =
                        fun x => if x = x₂ then MvPolynomial.X zv
                          else if x ∈ celsPathSet m hm Δ x₂ then 1 else 0 := by
                      funext x
                      simp only [Function.comp_apply, hρ1 x]
                      by_cases hx : x = x₂
                      · subst hx; simp [zv]
                      · simp only [hx, ↓reduceIte]; split_ifs <;> rfl
                    rw [hφ]
                    exact celsPoly_eval_path_isolation hm Δ x₂ _ (MvPolynomial.X zv)
                  rw [h0, h1]
                rw [hYi, hZi, hQeq]
                refine ⟨by simp, ?_⟩
                have hdisj : Disjoint ({yv} : Finset _) {zv} := by
                  rw [Finset.disjoint_singleton]
                  intro hEq
                  have hpair_ne : (i, (0 : Fin 2)) ≠ (i, 1) := fun hp => by
                    have := congrArg Prod.snd hp; simp at this
                  exact Finset.disjoint_left.mp (celsHalfEmb_disjoint hpair_ne)
                    (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, rfl⟩)
                    (Finset.mem_image.mpr ⟨x₂, Finset.mem_univ _, hEq.symm⟩)
                have hrk : (partMatrix {yv} {zv}
                    (MvPolynomial.X yv + MvPolynomial.X zv : MvPolynomial _ F)).rank = 2 ^ 1 := by
                  have hsp : (MvPolynomial.X yv + MvPolynomial.X zv : MvPolynomial _ F) =
                      sumPairProdPoly (fun _ : Fin 1 => yv) (fun _ : Fin 1 => zv) := by
                    simp [sumPairProdPoly]
                  rw [hsp]
                  exact sumPairProd_partMatrix_rank_eq hdisj (fun a b _ => Subsingleton.elim a b)
                    (fun a b _ => Subsingleton.elim a b) (by simp) (by simp)
                exact (relrk_eq_one_of_full_rank (by simp) (by simpa using hrk)).2
      -- Combine all `m` disjoint segments via `relrk_list_prod_eq`.
      have hcov : ∀ v : Fin (celsNumVars m (Δ + 1)), ∃ i : Fin m, v ∈ segV i := by
        intro v
        have hlt : v.val < 2 * m * nΔ := by rw [← celsNumVars_succ]; exact v.isLt
        have hk : v.val / nΔ < 2 * m := Nat.div_lt_of_lt_mul (by linarith)
        let i : Fin m := ⟨v.val / nΔ / 2, by omega⟩
        let b : Fin 2 := ⟨v.val / nΔ % 2, by omega⟩
        let x : Fin nΔ := ⟨v.val % nΔ, Nat.mod_lt _ hnΔ⟩
        have hveq : celsHalfEmb m Δ i b x = v := by
          apply Fin.ext
          change (2 * (v.val / nΔ / 2) + v.val / nΔ % 2) * nΔ + v.val % nΔ = v.val
          have h1 : 2 * (v.val / nΔ / 2) + v.val / nΔ % 2 = v.val / nΔ :=
            Nat.div_add_mod (v.val / nΔ) 2
          rw [h1]
          have h2 := Nat.div_add_mod v.val nΔ
          linarith
        refine ⟨i, ?_⟩
        by_cases hb : b = 0
        · rw [hb] at hveq
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hveq⟩)
        · have hb1 : b = 1 := by
            apply Fin.ext
            have : b.val ≠ 0 := fun h0 => hb (Fin.ext h0)
            omega
          rw [hb1] at hveq
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hveq⟩)
      have hdisj_seg : ∀ {i j : Fin m}, i ≠ j → Disjoint (segV i) (segV j) := by
        intro i j hij
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr
            ⟨celsHalfEmb_disjoint (by simp [hij]), celsHalfEmb_disjoint (by simp [hij])⟩,
           Finset.disjoint_union_right.mpr
            ⟨celsHalfEmb_disjoint (by simp [hij]), celsHalfEmb_disjoint (by simp [hij])⟩⟩
      have hcard_eq : ρ.ySet.card = ρ.zSet.card := by
        have hpart : ∀ (S : Finset (Fin (celsNumVars m (Δ + 1)))),
            S.card = ∑ i : Fin m, (S ∩ segV i).card := by
          intro S
          rw [← Finset.card_biUnion (fun i _ j _ hij =>
            (hdisj_seg hij).mono Finset.inter_subset_right Finset.inter_subset_right)]
          congr 1; ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
          exact ⟨fun hv => let ⟨i, hi⟩ := hcov v; ⟨i, hv, hi⟩, fun ⟨_, hv, _⟩ => hv⟩
        rw [hpart ρ.ySet, hpart ρ.zSet]
        exact Finset.sum_congr rfl fun i _ => (hseg i).2.1
      let ps : List (Finset (Fin (celsNumVars m (Δ + 1))) ×
          MvPolynomial (Fin (celsNumVars m (Δ + 1))) F) :=
        List.ofFn fun i : Fin m =>
          (segV i, ρ.apply
            (MvPolynomial.rename (celsHalfEmb m Δ i 0) (celsPoly F m Δ) +
             MvPolynomial.rename (celsHalfEmb m Δ i 1) (celsPoly F m Δ)))
      have hprod_eq : ρ.apply (celsPoly F m (Δ + 1)) = (ps.map Prod.snd).prod := by
        unfold celsPoly
        rw [map_prod]
        simp [ps, List.map_ofFn, Function.comp_def, List.prod_ofFn]
      have hrel1 : relrk ρ.ySet ρ.zSet (ρ.apply (celsPoly F m (Δ + 1))) = 1 := by
        rw [hprod_eq, relrk_list_prod_eq ρ.ySet ρ.zSet ps]
        · simp only [ps, List.map_ofFn, Function.comp_def, List.prod_ofFn]
          exact Finset.prod_eq_one fun i _ => (hseg i).2.2
        · simp only [ps, List.map_ofFn, Function.comp_def]
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [List.length_ofFn] at ha hb
          simp only [List.getElem_ofFn]
          exact hdisj_seg (fun hEq => by have h := congrArg Fin.val hEq; dsimp only at h; omega)
        · intro p hp
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
          exact (hseg i).1
        · intro v _
          obtain ⟨i, hi⟩ := hcov v
          exact (mem_foldr_union_iff (ps.map Prod.fst) v).mpr
            ⟨segV i, by simp [ps, List.map_ofFn], hi⟩
        · intro v _
          obtain ⟨i, hi⟩ := hcov v
          exact (mem_foldr_union_iff (ps.map Prod.fst) v).mpr
            ⟨segV i, by simp [ps, List.map_ofFn], hi⟩
      have hrank : (partMatrix ρ.ySet ρ.zSet (ρ.apply (celsPoly F m (Δ + 1)))).rank =
          2 ^ ρ.ySet.card := by
        have hsq := relrk_sq_eq_relrkSq ρ.ySet ρ.zSet (ρ.apply (celsPoly F m (Δ + 1)))
        rw [hrel1, one_pow] at hsq
        have hq : relrkSq ρ.ySet ρ.zSet (ρ.apply (celsPoly F m (Δ + 1))) = 1 := by
          exact_mod_cast hsq.symm
        unfold relrkSq at hq
        have hden : (2 : ℚ) ^ (ρ.ySet.card + ρ.zSet.card) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [div_eq_iff hden, one_mul, ← hcard_eq] at hq
        have hnat : (partMatrix ρ.ySet ρ.zSet (ρ.apply (celsPoly F m (Δ + 1)))).rank ^ 2 =
            (2 ^ ρ.ySet.card) ^ 2 := by
          have hpow : (2 : ℚ) ^ (ρ.ySet.card + ρ.ySet.card) = ((2 ^ ρ.ySet.card : Nat) : ℚ) ^ 2 := by
            push_cast; rw [← pow_mul, mul_two]
          rw [hpow] at hq
          exact_mod_cast hq
        exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hnat
      exact ⟨hcard_eq, hrank, hrel1⟩

/-!
## Section 4. Finite Probability, Chernoff Bounds, XOR Unbias, and Turán Independent Sets

This section provides the self-contained probabilistic and combinatorial infrastructure for
Chillara–Engels–Limaye–Srinivasan (FOCS 2018) and Chillara–Limaye–Srinivasan (SIAM J. Comput. 2019):

1. Finite weighted probability spaces `FinProbSpace Ω`, product spaces `FinProbSpace.pi`,
   Markov's inequality, union bounds, and `celsProbSpace`.
2. **Chernoff bounds** (`CELS '18` Theorem 5; Dubhashi–Panconesi Theorem 1.1): lower tail
   `exp(-ε² μ / 2)`, upper tail `exp(-ε² μ / 3)` (`0 ≤ ε ≤ 1`), and large tail `exp(-t log 2)`.
3. **Conjunction-to-sum tail reduction** (`CELS '18` Proposition 6) and **Boolean XOR unbias**
   (`CELS '18` Propositions 7–8).
4. **Turán greedy independent-set theorem** (`turan_greedy_indep_set`) and its read-16 segment
   conflict specialization (`read16_conflict_indep_set`, `|I*| * 120001 ≥ t`, `CELS '18` Footnote 16).
-/

/-- A finite weighted probability space on a `Fintype Ω`. -/
structure FinProbSpace (Ω : Type) [Fintype Ω] where
  -- Point mass of each outcome `ω : Ω`.
  prob : Ω → ℝ
  -- Every point mass is nonnegative.
  nonneg : ∀ ω : Ω, 0 ≤ prob ω
  -- Total probability mass equals `1`.
  sum_one : ∑ ω : Ω, prob ω = 1

/-- Probability of a decidable event `E` in a finite weighted probability space `P`. -/
def FinProbSpace.probOfEvent {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω)
    (E : Ω → Prop) [DecidablePred E] : ℝ :=
  ∑ ω ∈ Finset.univ.filter E, P.prob ω

/-- Expectation of a real-valued random variable `f : Ω → ℝ` under `P`. -/
def FinProbSpace.expect {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, P.prob ω * f ω

/-- Every event has nonnegative probability. -/
theorem FinProbSpace.probOfEvent_nonneg {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω)
    (E : Ω → Prop) [DecidablePred E] : 0 ≤ P.probOfEvent E :=
  Finset.sum_nonneg fun ω _ => P.nonneg ω

/-- Every event has probability at most `1`. -/
theorem FinProbSpace.probOfEvent_le_one {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω)
    (E : Ω → Prop) [DecidablePred E] : P.probOfEvent E ≤ 1 := by
  unfold FinProbSpace.probOfEvent
  calc
    ∑ ω ∈ Finset.univ.filter E, P.prob ω
        ≤ ∑ ω : Ω, P.prob ω := Finset.sum_le_univ_sum_of_nonneg P.nonneg
    _ = 1 := P.sum_one

/-- Monotonicity of event probability with respect to implication. -/
theorem FinProbSpace.probOfEvent_mono {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω)
    {E₁ E₂ : Ω → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h : ∀ ω, E₁ ω → E₂ ω) :
    P.probOfEvent E₁ ≤ P.probOfEvent E₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ω (Finset.mem_filter.mp hω).2⟩)
    (fun ω _ _ => P.nonneg ω)

/-- Complement law: `Pr[E] + Pr[¬ E] = 1`. -/
theorem FinProbSpace.probOfEvent_add_compl {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω)
    (E : Ω → Prop) [DecidablePred E] :
    P.probOfEvent E + P.probOfEvent (fun ω => ¬ E ω) = 1 := by
  unfold FinProbSpace.probOfEvent
  rw [Finset.sum_filter_add_sum_filter_not Finset.univ E P.prob, P.sum_one]

/-- Finite union bound over an index `Finset`. -/
theorem FinProbSpace.probOfEvent_biUnion_le {Ω ι : Type} [Fintype Ω] (P : FinProbSpace Ω)
    (s : Finset ι) (E : ι → Ω → Prop) [∀ i, DecidablePred (E i)]
    [DecidablePred (fun ω => ∃ i ∈ s, E i ω)] :
    P.probOfEvent (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, P.probOfEvent (E i) := by
  classical
  have hbi : ∀ t : Finset ι,
      ∑ ω ∈ t.biUnion (fun i => Finset.univ.filter (E i)), P.prob ω ≤
        ∑ i ∈ t, P.probOfEvent (E i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hunion :
            ∑ ω ∈ Finset.univ.filter (E a) ∪ t.biUnion (fun i => Finset.univ.filter (E i)),
              P.prob ω ≤
            P.probOfEvent (E a) +
              ∑ ω ∈ t.biUnion (fun i => Finset.univ.filter (E i)), P.prob ω := by
          have h := Finset.sum_union_inter
            (s₁ := Finset.univ.filter (E a))
            (s₂ := t.biUnion (fun i => Finset.univ.filter (E i))) (f := P.prob)
          have hinter : 0 ≤ ∑ ω ∈ Finset.univ.filter (E a) ∩
              t.biUnion (fun i => Finset.univ.filter (E i)), P.prob ω :=
            Finset.sum_nonneg fun ω _ => P.nonneg ω
          unfold FinProbSpace.probOfEvent; linarith
        linarith
  have hsub : Finset.univ.filter (fun ω => ∃ i ∈ s, E i ω) ⊆
      s.biUnion (fun i => Finset.univ.filter (E i)) := by
    intro ω hω
    obtain ⟨i, hi, hE⟩ := (Finset.mem_filter.mp hω).2
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => P.nonneg ω) (hbi s)

/-- Binary union bound: `Pr[E₁ ∨ E₂] ≤ Pr[E₁] + Pr[E₂]`. -/
theorem FinProbSpace.probOfEvent_or_le {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω)
    (E₁ E₂ : Ω → Prop) [DecidablePred E₁] [DecidablePred E₂] :
    P.probOfEvent (fun ω => E₁ ω ∨ E₂ ω) ≤ P.probOfEvent E₁ + P.probOfEvent E₂ := by
  classical
  have h := P.probOfEvent_biUnion_le (Finset.univ : Finset (Fin 2))
    (fun i ω => if i = 0 then E₁ ω else E₂ ω)
  rw [Fin.sum_univ_two] at h
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h
  refine le_trans (P.probOfEvent_mono fun ω hω => ?_) h
  rcases hω with h1 | h2
  · exact ⟨0, Finset.mem_univ _, by simp [h1]⟩
  · exact ⟨1, Finset.mem_univ _, by simp [h2]⟩

/-- Expectation of a sum of random variables equals the sum of their expectations. -/
theorem FinProbSpace.expect_sum {Ω ι : Type} [Fintype Ω] (P : FinProbSpace Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) :
    P.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, P.expect (f i) := by
  unfold FinProbSpace.expect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-- Markov's inequality for nonnegative random variables on `FinProbSpace Ω`. -/
theorem FinProbSpace.markov_le {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω)
    {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (t : ℝ) :
    t * P.probOfEvent (fun ω => t ≤ f ω) ≤ P.expect f := by
  unfold FinProbSpace.probOfEvent FinProbSpace.expect
  rw [Finset.mul_sum]
  calc
    ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), t * P.prob ω
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), P.prob ω * f ω := by
          refine Finset.sum_le_sum fun ω hω => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (P.nonneg ω)
    _ ≤ ∑ ω : Ω, P.prob ω * f ω :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (P.nonneg ω) (hf ω)

/-- Product of independent finite probability spaces. -/
def FinProbSpace.pi {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProbSpace (α i)) : FinProbSpace (∀ i, α i) where
  prob ω := ∏ i : ι, (P i).prob (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => (P i).nonneg (ω i)
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (P i).sum_one

/-- Expectation of a product of coordinate-wise functions factors across `FinProbSpace.pi`. -/
theorem FinProbSpace.pi_expect_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProbSpace (α i)) (f : ∀ i, α i → ℝ) :
    (FinProbSpace.pi P).expect (fun ω => ∏ i : ι, f i (ω i)) =
      ∏ i : ι, (P i).expect (f i) := by
  unfold FinProbSpace.expect FinProbSpace.pi
  dsimp only
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (P i).prob x * f i x)).symm

/-- Marginal expectation of a single-coordinate function under `FinProbSpace.pi`. -/
theorem FinProbSpace.pi_expect_coord {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProbSpace (α i)) (i₀ : ι) (g : α i₀ → ℝ) :
    (FinProbSpace.pi P).expect (fun ω => g (ω i₀)) = (P i₀).expect g := by
  let f : ∀ i, α i → ℝ := fun i x => if h : i = i₀ then g (h ▸ x) else 1
  have hprod : ∀ ω : ∀ i, α i, (∏ i : ι, f i (ω i)) = g (ω i₀) := fun ω => by
    rw [Finset.prod_eq_single i₀]
    · simp [f]
    · intro i _ hi; simp [f, hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  simp_rw [← hprod]
  rw [FinProbSpace.pi_expect_prod, Finset.prod_eq_single i₀]
  · simp [f]
  · intro i _ hi
    unfold FinProbSpace.expect; simp only [f, hi, ↓reduceDIte, mul_one]; exact (P i).sum_one
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Uniform finite probability space on a nonempty finite type. -/
noncomputable def FinProbSpace.uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : FinProbSpace Ω where
  prob _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The CELS recursive random restriction distribution packaged as a `FinProbSpace`. -/
noncomputable def celsProbSpace {m : Nat} (hm : 1 ≤ m) (Δ : Nat) :
    FinProbSpace (CELSRestrSample m Δ) where
  prob := celsSampleProb m Δ
  nonneg := celsSampleProb_nonneg m Δ
  sum_one := celsSampleProb_sum_one hm Δ

private lemma finset_prod_le_prod_nonneg {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
      have hgt : 0 ≤ ∏ i ∈ t, g i := Finset.prod_nonneg fun i hi =>
        le_trans (hf i (Finset.mem_insert_of_mem hi)) (hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans hfa (hfg a (Finset.mem_insert_self _ _)))

/-- Exponential MGF upper bound for sums of independent `{0, 1}`-valued random variables:
`E[exp(t * ∑ W_i)] ≤ exp((exp(t) - 1) * μ)`. -/
theorem indep_bool_mgf_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProbSpace (α i)) (W : ∀ i, α i → Bool) (t : ℝ) :
    let S : (∀ i, α i) → ℝ := fun ω => ∑ i : ι, if W i (ω i) then (1 : ℝ) else 0
    let μ : ℝ := ∑ i : ι, (P i).probOfEvent (fun x => W i x = true)
    (FinProbSpace.pi P).expect (fun ω => Real.exp (t * S ω)) ≤
      Real.exp ((Real.exp t - 1) * μ) := by
  intro S μ
  have hexp : ∀ ω : ∀ i, α i,
      Real.exp (t * S ω) = ∏ i : ι, Real.exp (t * if W i (ω i) then (1 : ℝ) else 0) := fun ω => by
    dsimp only [S]; rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hexp]
  rw [FinProbSpace.pi_expect_prod P (fun i x => Real.exp (t * if W i x then (1 : ℝ) else 0))]
  have hfac : ∀ i : ι,
      (P i).expect (fun x => Real.exp (t * if W i x then (1 : ℝ) else 0)) ≤
        Real.exp ((Real.exp t - 1) * (P i).probOfEvent (fun x => W i x = true)) := by
    intro i
    have hsplit : (P i).expect (fun x => Real.exp (t * if W i x then (1 : ℝ) else 0)) =
        1 + (Real.exp t - 1) * (P i).probOfEvent (fun x => W i x = true) := by
      unfold FinProbSpace.expect FinProbSpace.probOfEvent
      have hterm : ∀ x : α i,
          (P i).prob x * Real.exp (t * if W i x then (1 : ℝ) else 0) =
            (P i).prob x + (Real.exp t - 1) * (if W i x = true then (P i).prob x else 0) :=
        fun x => by cases W i x with | false => simp | true => simp; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, (P i).sum_one, Finset.sum_filter]
    rw [hsplit, add_comm]
    exact Real.add_one_le_exp _
  calc
    ∏ i : ι, (P i).expect (fun x => Real.exp (t * if W i x then (1 : ℝ) else 0))
        ≤ ∏ i : ι, Real.exp ((Real.exp t - 1) * (P i).probOfEvent (fun x => W i x = true)) :=
          finset_prod_le_prod_nonneg Finset.univ _ _
            (fun i _ => Finset.sum_nonneg fun x _ => mul_nonneg ((P i).nonneg x) (Real.exp_nonneg _))
            (fun i _ => hfac i)
    _ = Real.exp ((Real.exp t - 1) * μ) := by rw [← Real.exp_sum, ← Finset.mul_sum]

/-- **Chernoff Lower Tail (`CELS '18` Theorem 5(1)):**
for independent `{0, 1}`-valued random variables `W_i` with mean `μ = ∑ Pr[W_i = 1]` and
any `ε ≥ 0`, `Pr[∑ W_i ≤ (1 - ε) μ] ≤ exp(-(ε² / 2) μ)`. -/
theorem chernoff_lower_tail {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProbSpace (α i)) (W : ∀ i, α i → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    let S : (∀ i, α i) → ℝ := fun ω => ∑ i : ι, if W i (ω i) then (1 : ℝ) else 0
    let μ : ℝ := ∑ i : ι, (P i).probOfEvent (fun x => W i x = true)
    (FinProbSpace.pi P).probOfEvent (fun ω => S ω ≤ (1 - ε) * μ) ≤
      Real.exp (-(ε ^ 2 / 2) * μ) := by
  intro S μ
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => (P i).probOfEvent_nonneg _
  have hmarkov := (FinProbSpace.pi P).markov_le
    (f := fun ω => Real.exp (-ε * S ω)) (fun _ => Real.exp_nonneg _)
    (Real.exp (-ε * ((1 - ε) * μ)))
  have hmono : (FinProbSpace.pi P).probOfEvent (fun ω => S ω ≤ (1 - ε) * μ) ≤
      (FinProbSpace.pi P).probOfEvent
        (fun ω => Real.exp (-ε * ((1 - ε) * μ)) ≤ Real.exp (-ε * S ω)) :=
    (FinProbSpace.pi P).probOfEvent_mono fun ω hω => Real.exp_le_exp.mpr (by nlinarith)
  have hprod_le : Real.exp (-ε * ((1 - ε) * μ)) *
      (FinProbSpace.pi P).probOfEvent (fun ω => S ω ≤ (1 - ε) * μ) ≤
        Real.exp ((Real.exp (-ε) - 1) * μ) :=
    le_trans (mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _))
      (le_trans hmarkov (indep_bool_mgf_le P W (-ε)))
  have hdiv : (FinProbSpace.pi P).probOfEvent (fun ω => S ω ≤ (1 - ε) * μ) ≤
      Real.exp ((Real.exp (-ε) - 1) * μ - (-ε * ((1 - ε) * μ))) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hprod_le
  refine le_trans hdiv (Real.exp_le_exp.mpr ?_)
  have hsum3 : 1 + ε + ε ^ 2 / 2 ≤ Real.exp ε := by
    have h := Real.sum_le_exp_of_nonneg hε 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at h
    linarith
  have hquad : Real.exp (-ε) ≤ 1 - ε + ε ^ 2 / 2 := by
    rw [Real.exp_neg]
    have hpos : 0 < 1 + ε + ε ^ 2 / 2 := by nlinarith
    have hinv : (Real.exp ε)⁻¹ ≤ (1 + ε + ε ^ 2 / 2)⁻¹ := inv_anti₀ hpos hsum3
    refine le_trans hinv ?_
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith [sq_nonneg (ε ^ 2)]
  nlinarith

/-- **Chernoff Upper Tail (`CELS '18` Theorem 5(1)):**
for independent `{0, 1}`-valued random variables `W_i` with mean `μ = ∑ Pr[W_i = 1]` and
any `0 ≤ ε ≤ 1`, `Pr[(1 + ε) μ ≤ ∑ W_i] ≤ exp(-(ε² / 3) μ)`. -/
theorem chernoff_upper_tail {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProbSpace (α i)) (W : ∀ i, α i → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let S : (∀ i, α i) → ℝ := fun ω => ∑ i : ι, if W i (ω i) then (1 : ℝ) else 0
    let μ : ℝ := ∑ i : ι, (P i).probOfEvent (fun x => W i x = true)
    (FinProbSpace.pi P).probOfEvent (fun ω => (1 + ε) * μ ≤ S ω) ≤
      Real.exp (-(ε ^ 2 / 3) * μ) := by
  intro S μ
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => (P i).probOfEvent_nonneg _
  let t : ℝ := 2 * ε / 3
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; dsimp only [t]; linarith
  have hmarkov := (FinProbSpace.pi P).markov_le
    (f := fun ω => Real.exp (t * S ω)) (fun _ => Real.exp_nonneg _)
    (Real.exp (t * ((1 + ε) * μ)))
  have hmono : (FinProbSpace.pi P).probOfEvent (fun ω => (1 + ε) * μ ≤ S ω) ≤
      (FinProbSpace.pi P).probOfEvent
        (fun ω => Real.exp (t * ((1 + ε) * μ)) ≤ Real.exp (t * S ω)) :=
    (FinProbSpace.pi P).probOfEvent_mono fun ω hω =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht0)
  have hprod_le : Real.exp (t * ((1 + ε) * μ)) *
      (FinProbSpace.pi P).probOfEvent (fun ω => (1 + ε) * μ ≤ S ω) ≤
        Real.exp ((Real.exp t - 1) * μ) :=
    le_trans (mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _))
      (le_trans hmarkov (indep_bool_mgf_le P W t))
  have hdiv : (FinProbSpace.pi P).probOfEvent (fun ω => (1 + ε) * μ ≤ S ω) ≤
      Real.exp ((Real.exp t - 1) * μ - t * ((1 + ε) * μ)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hprod_le
  refine le_trans hdiv (Real.exp_le_exp.mpr ?_)
  have hbd := Real.exp_bound ht1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat, abs_of_nonneg ht0] at hbd
  have hexp_le : Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 * ((3 + 1 : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) := by
    have := (abs_sub_le_iff.mp hbd).1
    linarith
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac3] at hexp_le
  have hineq : Real.exp t - 1 - t * (1 + ε) ≤ -(ε ^ 2 / 3) := by
    dsimp only [t] at hexp_le ⊢
    nlinarith [sq_nonneg ε]
  have hmul : (Real.exp t - 1 - t * (1 + ε)) * μ ≤ -(ε ^ 2 / 3) * μ :=
    mul_le_mul_of_nonneg_right hineq hμ
  linarith

/-- **Chernoff Large Upper Tail (`CELS '18` Theorem 5(2)):**
for independent `{0, 1}`-valued random variables `W_i` with mean `μ = ∑ Pr[W_i = 1]` and
any `t > 0` satisfying `2 * Real.exp 1 * μ ≤ t`, `Pr[t ≤ ∑ W_i] ≤ exp(-t * log 2)`. -/
theorem chernoff_large_upper_tail {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProbSpace (α i)) (W : ∀ i, α i → Bool)
    {t : ℝ} (ht : 0 < t)
    (h2e : 2 * Real.exp 1 * (∑ i : ι, (P i).probOfEvent (fun x => W i x = true)) ≤ t) :
    let S : (∀ i, α i) → ℝ := fun ω => ∑ i : ι, if W i (ω i) then (1 : ℝ) else 0
    (FinProbSpace.pi P).probOfEvent (fun ω => t ≤ S ω) ≤ Real.exp (-t * Real.log 2) := by
  intro S
  set μ : ℝ := ∑ i : ι, (P i).probOfEvent (fun x => W i x = true)
  have hμ_nonneg : 0 ≤ μ := Finset.sum_nonneg fun i _ => (P i).probOfEvent_nonneg _
  by_cases hμ0 : μ = 0
  · have hzero : (FinProbSpace.pi P).probOfEvent (fun ω => t ≤ S ω) = 0 := by
      unfold FinProbSpace.probOfEvent
      refine Finset.sum_eq_zero fun ω hω => ?_
      have htS : t ≤ S ω := (Finset.mem_filter.mp hω).2
      have hex : ∃ i : ι, W i (ω i) = true := by
        by_contra hall; push Not at hall
        have hS0 : S ω = 0 := Finset.sum_eq_zero fun i _ => by
          cases hW : W i (ω i) with | false => simp | true => exact absurd hW (hall i)
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      have hpi0 : (P i₀).probOfEvent (fun x => W i₀ x = true) = 0 :=
        le_antisymm (by
          have := Finset.single_le_sum
            (f := fun i => (P i).probOfEvent (fun x => W i x = true))
            (fun i _ => (P i).probOfEvent_nonneg _) (Finset.mem_univ i₀)
          linarith) ((P i₀).probOfEvent_nonneg _)
      have hpt0 : (P i₀).prob (ω i₀) = 0 := le_antisymm (by
        have hmem : ω i₀ ∈ Finset.univ.filter (fun x => W i₀ x = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
        have := Finset.single_le_sum (f := (P i₀).prob) (fun x _ => (P i₀).nonneg x) hmem
        unfold FinProbSpace.probOfEvent at hpi0; linarith) ((P i₀).nonneg _)
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) hpt0
    rw [hzero]; exact Real.exp_nonneg _
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ0)
    let lam : ℝ := Real.log (t / μ)
    have hratio : 2 * Real.exp 1 ≤ t / μ := (le_div_iff₀ hμ_pos).mpr h2e
    have hlam_nonneg : 0 ≤ lam :=
      Real.log_nonneg (le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hratio)
    have hmarkov := (FinProbSpace.pi P).markov_le
      (f := fun ω => Real.exp (lam * S ω)) (fun _ => Real.exp_nonneg _) (Real.exp (lam * t))
    have hmono : (FinProbSpace.pi P).probOfEvent (fun ω => t ≤ S ω) ≤
        (FinProbSpace.pi P).probOfEvent
          (fun ω => Real.exp (lam * t) ≤ Real.exp (lam * S ω)) :=
      (FinProbSpace.pi P).probOfEvent_mono fun ω hω =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam_nonneg)
    have hprod_le : Real.exp (lam * t) * (FinProbSpace.pi P).probOfEvent (fun ω => t ≤ S ω) ≤
        Real.exp (t - μ) := by
      refine le_trans (mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _))
        (le_trans hmarkov (le_trans (indep_bool_mgf_le P W lam) ?_))
      rw [Real.exp_log (div_pos ht hμ_pos)]
      have heq : (t / μ - 1) * μ = t - μ := by field_simp [ne_of_gt hμ_pos]
      rw [heq]
    have hdiv : (FinProbSpace.pi P).probOfEvent (fun ω => t ≤ S ω) ≤
        Real.exp (t - μ - lam * t) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hprod_le
    refine le_trans hdiv (Real.exp_le_exp.mpr ?_)
    have hlog_ge : Real.log 2 + 1 ≤ lam := by
      have h := Real.log_le_log (mul_pos (by norm_num) (Real.exp_pos 1)) hratio
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at h; exact h
    nlinarith

/-- Cardinality bound on Boolean vectors of Hamming weight at most `r`:
`|{β ∈ {0,1}^n : wt(β) ≤ r}| ≤ (n + 1)^r`. -/
theorem card_boolVec_weight_le (n r : Nat) :
    (Finset.univ.filter fun β : Fin n → Bool =>
      (Finset.univ.filter fun i => β i = true).card ≤ r).card ≤ (n + 1) ^ r := by
  induction r with
  | zero =>
      have hsub : (Finset.univ.filter fun β : Fin n → Bool =>
          (Finset.univ.filter fun i => β i = true).card ≤ 0) ⊆ {fun _ => false} := by
        intro β hβ; rw [Finset.mem_singleton]; funext i
        have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hβ).2)
        cases hbi : β i with
        | false => rfl
        | true =>
            have : i ∈ Finset.univ.filter fun j => β j = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩
            rw [h0] at this; exact absurd this (Finset.notMem_empty _)
      exact le_trans (Finset.card_le_card hsub) (by simp)
  | succ r ih =>
      let Sprev : Finset (Fin n → Bool) :=
        Finset.univ.filter fun β => (Finset.univ.filter fun i => β i = true).card ≤ r
      let step : Option (Fin n) × (Fin n → Bool) → (Fin n → Bool) := fun p =>
        match p.1 with | none => p.2 | some i => Function.update p.2 i true
      have hsub : (Finset.univ.filter fun β : Fin n → Bool =>
          (Finset.univ.filter fun i => β i = true).card ≤ r + 1) ⊆
          ((Finset.univ : Finset (Option (Fin n))) ×ˢ Sprev).image step := by
        intro β hβ
        have hc := (Finset.mem_filter.mp hβ).2
        by_cases hle : (Finset.univ.filter fun i => β i = true).card ≤ r
        · exact Finset.mem_image.mpr ⟨(none, β), Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩, rfl⟩
        · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i => β i = true).card)
          let β' : Fin n → Bool := Function.update β i₀ false
          have hcard' : (Finset.univ.filter fun i => β' i = true).card ≤ r := by
            have heq : (Finset.univ.filter fun i => β' i = true) =
                (Finset.univ.filter fun i => β i = true).erase i₀ := by
              ext j; by_cases hj : j = i₀ <;> simp [β', hj]
            rw [heq, Finset.card_erase_of_mem hi₀]; omega
          refine Finset.mem_image.mpr ⟨(some i₀, β'), Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard'⟩⟩, ?_⟩
          funext j; by_cases hj : j = i₀
          · subst hj; simp [step, β', (Finset.mem_filter.mp hi₀).2]
          · simp [step, β', hj]
      calc
        (Finset.univ.filter fun β : Fin n → Bool =>
            (Finset.univ.filter fun i => β i = true).card ≤ r + 1).card
            ≤ (((Finset.univ : Finset (Option (Fin n))) ×ˢ Sprev).image step).card :=
              Finset.card_le_card hsub
        _ ≤ ((Finset.univ : Finset (Option (Fin n))) ×ˢ Sprev).card := Finset.card_image_le
        _ = (n + 1) * Sprev.card := by simp [Finset.card_product]
        _ ≤ (n + 1) * (n + 1) ^ r := Nat.mul_le_mul_left (n + 1) ih
        _ = (n + 1) ^ (r + 1) := by rw [pow_succ']

/-- **Conjunction-to-Sum Tail Reduction (`CELS '18` Proposition 6):**
if every bit pattern `β : Fin n → Bool` satisfies `Pr[W = β] ≤ p`, then
`Pr[∑ W_i ≤ r] ≤ (n + 1)^r * p`. -/
theorem prob_sum_le_of_point_bound {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω)
    {n r : Nat} (W : Fin n → Ω → Bool) {p : ℝ} (hp : 0 ≤ p)
    (hpt : ∀ β : Fin n → Bool, P.probOfEvent (fun ω => ∀ i, W i ω = β i) ≤ p) :
    P.probOfEvent (fun ω => (Finset.univ.filter fun i => W i ω = true).card ≤ r) ≤
      ((n + 1) ^ r : ℝ) * p := by
  let B : Finset (Fin n → Bool) :=
    Finset.univ.filter fun β => (Finset.univ.filter fun i => β i = true).card ≤ r
  calc
    P.probOfEvent (fun ω => (Finset.univ.filter fun i => W i ω = true).card ≤ r)
        ≤ P.probOfEvent (fun ω => ∃ β ∈ B, ∀ i, W i ω = β i) :=
          P.probOfEvent_mono fun ω hω =>
            ⟨fun i => W i ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩, fun _ => rfl⟩
    _ ≤ ∑ β ∈ B, P.probOfEvent (fun ω => ∀ i, W i ω = β i) := P.probOfEvent_biUnion_le B _
    _ ≤ ∑ _β ∈ B, p := Finset.sum_le_sum fun β _ => hpt β
    _ = (B.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n + 1) ^ r : ℝ) * p := mul_le_mul_of_nonneg_right (by exact_mod_cast card_boolVec_weight_le n r) hp

/-- Unbias of a Boolean random variable: `min(Pr[W = false], Pr[W = true])`. -/
def boolUnbias {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω) (W : Ω → Bool) : ℝ :=
  min (P.probOfEvent (fun ω => W ω = false)) (P.probOfEvent (fun ω => W ω = true))

/-- Bias of a Boolean random variable: `|Pr[W = false] - Pr[W = true]|`. -/
def boolBias {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω) (W : Ω → Bool) : ℝ :=
  |P.probOfEvent (fun ω => W ω = false) - P.probOfEvent (fun ω => W ω = true)|

/-- **`CELS '18` Proposition 7:** `Bias(W) + 2 · Unbias(W) = 1`. -/
theorem bias_add_two_unbias {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω) (W : Ω → Bool) :
    boolBias P W + 2 * boolUnbias P W = 1 := by
  unfold boolBias boolUnbias
  have hsum : P.probOfEvent (fun ω => W ω = false) + P.probOfEvent (fun ω => W ω = true) = 1 := by
    have hc := P.probOfEvent_add_compl (fun ω => W ω = false)
    have hcompl : P.probOfEvent (fun ω => ¬ (W ω = false)) = P.probOfEvent (fun ω => W ω = true) := by
      unfold FinProbSpace.probOfEvent; congr 1; ext ω; simp
    linarith
  rcases le_total (P.probOfEvent (fun ω => W ω = false)) (P.probOfEvent (fun ω => W ω = true)) with
    hle | hge
  · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right hge, abs_of_nonneg (by linarith)]; linarith

/-- Signed expectation identity: `E[(-1)^W] = Pr[W = false] - Pr[W = true]`. -/
theorem expect_neg_one_pow_bool {Ω : Type} [Fintype Ω] (P : FinProbSpace Ω) (W : Ω → Bool) :
    P.expect (fun ω => if W ω then (-1 : ℝ) else 1) =
      P.probOfEvent (fun ω => W ω = false) - P.probOfEvent (fun ω => W ω = true) := by
  unfold FinProbSpace.expect FinProbSpace.probOfEvent
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => W ω = false)]
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω => W ω = false),
      P.prob ω * (if W ω then (-1 : ℝ) else 1) =
      ∑ ω ∈ Finset.univ.filter (fun ω => W ω = false), P.prob ω :=
    Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]; simp
  have h2 : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ W ω = false),
      P.prob ω * (if W ω then (-1 : ℝ) else 1) =
      -(∑ ω ∈ Finset.univ.filter (fun ω => W ω = true), P.prob ω) := by
    have hfilt : Finset.univ.filter (fun ω => ¬ W ω = false) =
        Finset.univ.filter (fun ω => W ω = true) := by ext ω; simp
    rw [hfilt, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]; simp
  rw [h1, h2]; ring

/-- **`CELS '18` Proposition 8 (XOR Unbias Accumulation):**
for independent Boolean random variables `W_i` and their parity `xorW ω`,
`Unbias(xorW) ≥ min((1/2) * ∑ Unbias(W_i), 1/10)`. -/
theorem unbias_xor_indep_ge {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProbSpace (α i)) (W : ∀ i, α i → Bool) :
    let xorW : (∀ i, α i) → Bool := fun ω =>
      decide ((Finset.univ.filter fun i => W i (ω i) = true).card % 2 = 1)
    min ((1 / 2 : ℝ) * ∑ i : ι, boolUnbias (P i) (W i)) (1 / 10) ≤
      boolUnbias (FinProbSpace.pi P) xorW := by
  intro xorW
  have hsign : ∀ ω : ∀ i, α i,
      (if xorW ω then (-1 : ℝ) else 1) = ∏ i : ι, (if W i (ω i) then (-1 : ℝ) else 1) := by
    intro ω
    have hprod : ∏ i : ι, (if W i (ω i) then (-1 : ℝ) else 1) =
        (-1 : ℝ) ^ (Finset.univ.filter fun i => W i (ω i) = true).card := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => W i (ω i) = true)]
      have hp1 : ∏ i ∈ Finset.univ.filter (fun i => W i (ω i) = true),
          (if W i (ω i) then (-1 : ℝ) else 1) =
          (-1 : ℝ) ^ (Finset.univ.filter fun i => W i (ω i) = true).card := by
        calc
          ∏ i ∈ Finset.univ.filter (fun i => W i (ω i) = true),
              (if W i (ω i) then (-1 : ℝ) else 1)
              = ∏ _i ∈ Finset.univ.filter (fun i => W i (ω i) = true), (-1 : ℝ) :=
                Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
          _ = (-1 : ℝ) ^ (Finset.univ.filter fun i => W i (ω i) = true).card := by simp
      have hp2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ W i (ω i) = true),
          (if W i (ω i) then (-1 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [hp1, hp2, mul_one]
    rw [hprod]; dsimp only [xorW]
    rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter fun i => W i (ω i) = true).card with h0 | h1
    · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (Even.neg_one_pow (Nat.even_iff.mpr h0)).symm
    · simp only [h1, decide_true, ↓reduceIte]
      exact (Odd.neg_one_pow (Nat.odd_iff.mpr h1)).symm
  have hbias_prod : boolBias (FinProbSpace.pi P) xorW = ∏ i : ι, boolBias (P i) (W i) := by
    unfold boolBias; rw [← expect_neg_one_pow_bool]; simp_rw [hsign]
    rw [FinProbSpace.pi_expect_prod P (fun i x => if W i x then (-1 : ℝ) else 1), Finset.abs_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [expect_neg_one_pow_bool]
  have hbias_le_exp : boolBias (FinProbSpace.pi P) xorW ≤
      Real.exp (-2 * ∑ i : ι, boolUnbias (P i) (W i)) := by
    rw [hbias_prod, Finset.mul_sum, Real.exp_sum]
    refine finset_prod_le_prod_nonneg Finset.univ _ _ (fun i _ => abs_nonneg _) fun i _ => ?_
    have hle : boolBias (P i) (W i) = -2 * boolUnbias (P i) (W i) + 1 := by
      linarith [bias_add_two_unbias (P i) (W i)]
    rw [hle]; exact Real.add_one_le_exp _
  have hunbias_eq : boolUnbias (FinProbSpace.pi P) xorW =
      (1 - boolBias (FinProbSpace.pi P) xorW) / 2 := by
    linarith [bias_add_two_unbias (FinProbSpace.pi P) xorW]
  set S : ℝ := ∑ i : ι, boolUnbias (P i) (W i)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    le_min ((P i).probOfEvent_nonneg _) ((P i).probOfEvent_nonneg _)
  rw [hunbias_eq]
  by_cases hS : S ≤ 1 / 2
  · refine le_trans (min_le_left _ _) ?_
    have h1 : 1 + 2 * S ≤ Real.exp (2 * S) := by linarith [Real.add_one_le_exp (2 * S)]
    have h2 : 1 ≤ (1 - S) * Real.exp (2 * S) := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - S); nlinarith
    have hexp_le : Real.exp (-2 * S) ≤ 1 - S := by
      have hneg : Real.exp (-2 * S) = (Real.exp (2 * S))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      rw [hneg]; exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by linarith)
    linarith
  · refine le_trans (min_le_right _ _) ?_
    have hSgt : 1 / 2 < S := not_le.mp hS
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2S : (2 : ℝ) ≤ Real.exp (2 * S) := le_trans he1 (Real.exp_le_exp.mpr (by linarith))
    have hexp_le : Real.exp (-2 * S) ≤ 1 / 2 := by
      have hneg : Real.exp (-2 * S) = (Real.exp (2 * S))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      rw [hneg, one_div]; exact inv_anti₀ (by norm_num) he2S
    linarith

private lemma caro_wei_greedy {V : Type} [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hirr : ∀ v, ¬ adj v v) (hsym : ∀ u v, adj u v → adj v u) :
    ∀ n (T : Finset V), T.card ≤ n →
      ∃ I ⊆ T, (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
        ∑ v ∈ T, ((1 : ℝ) / ((1 + (T.filter (adj v)).card : Nat) : ℝ)) ≤ (I.card : ℝ) := by
  intro n
  induction n with
  | zero =>
      intro T hT
      have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
      subst hTe; exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | succ n ih =>
      intro T hT
      by_cases hne : T.Nonempty
      · obtain ⟨u, huT, hmin⟩ := Finset.exists_min_image T (fun v => (T.filter (adj v)).card) hne
        let A : Finset V := insert u (T.filter (adj u))
        let T' : Finset V := T \ A
        have hA_sub : A ⊆ T := Finset.insert_subset huT (Finset.filter_subset _ _)
        have huA : u ∈ A := Finset.mem_insert_self _ _
        have hT'_lt : T'.card < T.card := Finset.card_lt_card (Finset.sdiff_ssubset hA_sub ⟨u, huA⟩)
        obtain ⟨I', hI'sub, hI'indep, hI'sum⟩ := ih T' (by omega)
        have hu_notin : u ∉ I' := fun h => (Finset.mem_sdiff.mp (hI'sub h)).2 huA
        refine ⟨insert u I', Finset.insert_subset huT (hI'sub.trans Finset.sdiff_subset), ?_, ?_⟩
        · intro x hx y hy
          simp only [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
          · exact hirr _
          · exact fun hadj => (Finset.mem_sdiff.mp (hI'sub hy')).2
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                ⟨(Finset.mem_sdiff.mp (hI'sub hy')).1, hadj⟩))
          · exact fun hadj => (Finset.mem_sdiff.mp (hI'sub hx')).2
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                ⟨(Finset.mem_sdiff.mp (hI'sub hx')).1, hsym _ _ hadj⟩))
          · exact hI'indep x hx' y hy'
        · rw [Finset.card_insert_of_notMem hu_notin, Nat.cast_add, Nat.cast_one]
          have hpart : ∑ v ∈ T, ((1 : ℝ) / ((1 + (T.filter (adj v)).card : Nat) : ℝ)) =
              (∑ v ∈ A, ((1 : ℝ) / ((1 + (T.filter (adj v)).card : Nat) : ℝ))) +
              (∑ v ∈ T', ((1 : ℝ) / ((1 + (T.filter (adj v)).card : Nat) : ℝ))) := by
            rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hA_sub]
          rw [hpart]
          have hA_le : ∑ v ∈ A, ((1 : ℝ) / ((1 + (T.filter (adj v)).card : Nat) : ℝ)) ≤ 1 := by
            have hA_card : A.card ≤ 1 + (T.filter (adj u)).card := by
              simpa [A, add_comm] using Finset.card_insert_le u (T.filter (adj u))
            have hpos : (0 : ℝ) < ((1 + (T.filter (adj u)).card : Nat) : ℝ) :=
              Nat.cast_pos.mpr (by omega)
            calc
              ∑ v ∈ A, ((1 : ℝ) / ((1 + (T.filter (adj v)).card : Nat) : ℝ))
                  ≤ ∑ _v ∈ A, ((1 : ℝ) / ((1 + (T.filter (adj u)).card : Nat) : ℝ)) :=
                    Finset.sum_le_sum fun v hv => one_div_le_one_div_of_le hpos
                      (Nat.cast_le.mpr (Nat.add_le_add_left (hmin v (hA_sub hv)) 1))
              _ = (A.card : ℝ) / ((1 + (T.filter (adj u)).card : Nat) : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
              _ ≤ 1 := (div_le_one hpos).mpr (Nat.cast_le.mpr hA_card)
          have hT'_le : ∑ v ∈ T', ((1 : ℝ) / ((1 + (T.filter (adj v)).card : Nat) : ℝ)) ≤
              ∑ v ∈ T', ((1 : ℝ) / ((1 + (T'.filter (adj v)).card : Nat) : ℝ)) :=
            Finset.sum_le_sum fun v _ => one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
              (Nat.cast_le.mpr (Nat.add_le_add_left
                (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) 1))
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
        exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-- **Turán Greedy Independent-Set Theorem (`CELS '18` Footnote 16):**
every finite simple graph on `S : Finset V` contains an independent set `I ⊆ S` with
`|S|² ≤ |I| · (|S| + ∑_{v ∈ S} deg_S(v))`. -/
theorem turan_greedy_indep_set {V : Type} [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hirr : ∀ v, ¬ adj v v) (hsym : ∀ u v, adj u v → adj v u) (S : Finset V) :
    ∃ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
      S.card ^ 2 ≤ I.card * (S.card + ∑ v ∈ S, (S.filter (adj v)).card) := by
  obtain ⟨I, hIsub, hIindep, hIsum⟩ := caro_wei_greedy adj hirr hsym S.card S (le_refl _)
  refine ⟨I, hIsub, hIindep, ?_⟩
  let a : V → ℝ := fun v => Real.sqrt ((1 : ℝ) / ((1 + (S.filter (adj v)).card : Nat) : ℝ))
  let b : V → ℝ := fun v => Real.sqrt (((1 + (S.filter (adj v)).card : Nat) : ℝ))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S a b
  have hab : ∑ v ∈ S, a v * b v = (S.card : ℝ) := by
    have hterm : ∀ v ∈ S, a v * b v = 1 := fun v _ => by
      dsimp only [a, b]
      have hpos : (0 : ℝ) < ((1 + (S.filter (adj v)).card : Nat) : ℝ) :=
        Nat.cast_pos.mpr (by omega)
      rw [← Real.sqrt_mul (div_nonneg zero_le_one (le_of_lt hpos)),
        one_div_mul_cancel (ne_of_gt hpos), Real.sqrt_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have ha2 : ∑ v ∈ S, a v ^ 2 =
      ∑ v ∈ S, ((1 : ℝ) / ((1 + (S.filter (adj v)).card : Nat) : ℝ)) :=
    Finset.sum_congr rfl fun v _ =>
      Real.sq_sqrt (div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hb2 : ∑ v ∈ S, b v ^ 2 = ((S.card + ∑ v ∈ S, (S.filter (adj v)).card : Nat) : ℝ) := by
    have hterm : ∀ v ∈ S, b v ^ 2 = (1 : ℝ) + ((S.filter (adj v)).card : ℝ) := fun v _ => by
      dsimp only [b]; rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast; rfl
  rw [hab, ha2, hb2] at hcs
  have hmul := mul_le_mul_of_nonneg_right hIsum
    (Nat.cast_nonneg (S.card + ∑ v ∈ S, (S.filter (adj v)).card))
  have hreal : ((S.card ^ 2 : Nat) : ℝ) ≤
      ((I.card * (S.card + ∑ v ∈ S, (S.filter (adj v)).card) : Nat) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_mul]; exact le_trans hcs hmul
  exact Nat.cast_le.mp hreal

/-- **Read-16 Segment-Conflict Independent-Set Bound (`CELS '18` Footnote 16):**
given `t` families `segOf : Fin t → Finset (Fin M)` such that every segment `s : Fin M` belongs
to at most `16` sets `segOf i`, and `M ≤ 500 * t`, there exists `I : Finset (Fin t)` of pairwise
segment-disjoint indices satisfying `t ≤ 120001 * I.card`. -/
theorem read16_conflict_indep_set {t M : Nat} (segOf : Fin t → Finset (Fin M))
    (hread16 : ∀ s : Fin M, (Finset.univ.filter fun i : Fin t => s ∈ segOf i).card ≤ 16)
    (hM : M ≤ 500 * t) :
    ∃ I : Finset (Fin t),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (segOf i) (segOf j)) ∧
      t ≤ 120001 * I.card := by
  let adj : Fin t → Fin t → Prop := fun i j => i ≠ j ∧ ¬ Disjoint (segOf i) (segOf j)
  obtain ⟨I, _, hIindep, hIturan⟩ := turan_greedy_indep_set adj
    (fun _ h => h.1 rfl) (fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩) Finset.univ
  have hdeg_sum : ∑ i : Fin t, (Finset.univ.filter (adj i)).card ≤ 240 * M := by
    let pairs : Finset (Fin t × Fin t) := Finset.univ.filter fun p => adj p.1 p.2
    have hcard_eq : ∑ i : Fin t, (Finset.univ.filter (adj i)).card = pairs.card := by
      let emb (i : Fin t) : Fin t ↪ Fin t × Fin t :=
        ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩
      have hbi : pairs = (Finset.univ : Finset (Fin t)).biUnion
          (fun i => (Finset.univ.filter (adj i)).map (emb i)) := by
        ext ⟨i, j⟩
        simp only [pairs, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        exact ⟨fun h => ⟨i, j, h, rfl⟩, fun ⟨a, b, hab, hEq⟩ => by cases hEq; exact hab⟩
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun i _ => (Finset.card_map (emb i)).symm
      · intro i _ i' _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [emb, Finset.mem_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, heq⟩ := hp2
        exact hne (Prod.mk.inj heq).1.symm
    rw [hcard_eq]
    have hcover : pairs ⊆ (Finset.univ : Finset (Fin M)).biUnion fun s =>
        ((Finset.univ.filter fun i : Fin t => s ∈ segOf i) ×ˢ
         (Finset.univ.filter fun j : Fin t => s ∈ segOf j)).filter (fun p => p.1 ≠ p.2) := by
      intro ⟨i, j⟩ hp
      obtain ⟨hne, hnd⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨s, hsi, hsj⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩⟩, hne⟩⟩
    calc
      pairs.card
          ≤ ((Finset.univ : Finset (Fin M)).biUnion fun s =>
              ((Finset.univ.filter fun i : Fin t => s ∈ segOf i) ×ˢ
               (Finset.univ.filter fun j : Fin t => s ∈ segOf j)).filter
                (fun p => p.1 ≠ p.2)).card := Finset.card_le_card hcover
      _ ≤ ∑ s : Fin M,
            (((Finset.univ.filter fun i : Fin t => s ∈ segOf i) ×ˢ
              (Finset.univ.filter fun j : Fin t => s ∈ segOf j)).filter
                (fun p => p.1 ≠ p.2)).card := Finset.card_biUnion_le
      _ ≤ ∑ _s : Fin M, 240 := by
            refine Finset.sum_le_sum fun s _ => ?_
            set Cs := Finset.univ.filter fun i : Fin t => s ∈ segOf i
            have hCs : Cs.card ≤ 16 := hread16 s
            have hdiag : (Cs ×ˢ Cs).filter (fun p => p.1 ≠ p.2) = Cs.offDiag := by
              ext ⟨i, j⟩; simp [Finset.mem_offDiag, and_assoc]
            rw [hdiag, Finset.offDiag_card]
            cases hc : Cs.card with
            | zero => simp
            | succ k =>
                have hk : k ≤ 15 := by omega
                have h1 : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
                  have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
                  omega
                have hmul : (k + 1) * k ≤ 16 * 15 := Nat.mul_le_mul (by omega) hk
                omega
      _ = 240 * M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  refine ⟨I, fun i hi j hj hne => by by_contra hnd; exact hIindep i hi j hj ⟨hne, hnd⟩, ?_⟩
  simp only [Finset.card_univ, Fintype.card_fin] at hIturan
  by_cases ht0 : t = 0
  · subst ht0; omega
  · have h1 : t * t ≤ (120001 * I.card) * t := by
      have hsum_le : t + ∑ v : Fin t, (Finset.univ.filter (adj v)).card ≤ 120001 * t := by omega
      have hsq : t ^ 2 = t * t := sq t
      rw [hsq] at hIturan
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        le_trans hIturan (Nat.mul_le_mul_left I.card hsum_le)
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pos_of_ne_zero ht0)

end PNP.CELS18SeriesParallelMultilinearCore
