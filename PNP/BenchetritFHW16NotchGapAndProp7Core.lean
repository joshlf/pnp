/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BenchetritFHW16ChvatalClosureAndFacesCore

/-!
# Notch, Gap, Optimization, Propositions 3-7, and Corollary 8

This module builds the core parameter theory, optimization algorithm, and lower bounds for
Yohann Benchetrit, Samuel Fiorini, Tony Huynh, and Stefan Weltge, *"Characterizing Polytopes in
the 0/1-Cube with Bounded Chvatal-Gomory Rank"* (*Mathematics of Operations Research*
43(3):718-725, 2018, `doi:10.1287/moor.2017.0880`; `arXiv:1611.06593v3`), importing only
`PNP.BenchetritFHW16ChvatalClosureAndFacesCore` (zero direct Mathlib imports, zero `Real`).

## Main Components

1. **Notch, `0/1`-Spanned Hyperplanes, Gap, and Constructive Well-Definedness (`Section 1`):**
   - `HasNotchLe` and `notch` with boundary values (`notch empty = n + 1`,
     `notch (cubeVertices n) = 0`), monotonicity, empty-face witness extraction, and flip
     invariance (`notch_flipVec`).
   - `IsZeroOneSpanned`, `gap`, and `gapInt`, constructive existence of `0/1`-spanned
     descriptions (`exists_zeroOneSpanned_hrep`), full-dimensional equality
     `gapInt_eq_gap_of_isFullDim`, integer-system bound `gapInt_le_mul_linf_of_int_hrep`, and
     primitive-facet lower bound `signed_facet_delta_le_gapInt`.
2. **Proposition 3 (`Section 2`):**
   - `worstRelaxation`, surviving fractional witness `prop3_witness_survives`, and lower bound
     `prop3_rank_ge_notch_sub_one_of_fin` (`notch S - 1 <= chvatalRank (worstRelaxation S)`).
3. **Proposition 4 (`Section 3`):**
   - Hamming-ball bound `(hammingBall u p).card <= (n + 1) ^ p` and exact optimality of the
     `O(n^p)` oracle algorithm (`prop4_small_notch_opt`).
4. **Pure-`Nat` Proposition 6 (`Section 4`):**
   - `intRelaxation` (`||C||_inf <= 1`), iterated Lemma 5 (`||B||_inf <= n^k`), and pure-`Nat`
     bounds `gapInt S <= n^(k + 1)` and `gap S <= n^(k + 1)` (full-dimensional case).
5. **Repaired Proposition 7 (`n >= 2`), Corollary 8, and `n = 0, 1` Negative Controls (`Section 5`):**
   - Explicit family `prop7Set n` in `{0, 1}^(2n + 2)` for `n >= 2` with `notch <= 7`,
     `IsFullDim`, primitive facet RHS `2^(n + 1)`, `gap >= 2^(n + 1)`, and `Corollary 8` bound
     `n + 1 <= (k + 1) * Nat.clog 2 (2 * n + 2)`, plus explicit `n = 0, 1` negative controls.
-/

set_option autoImplicit false

namespace PNP.BenchetritFHW16

open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore
open scoped Pointwise

/-! ## Section 1: Notch, 0/1-Spanned Hyperplanes, Gap, and Constructive Well-Definedness -/

section NotchAndGap

/-- Every closed rational halfspace `{x | b <= a . x}` is convex. -/
theorem convex_halfspace_ge {n : Nat} (a : Fin n -> Rat) (b : Rat) :
    Convex Rat {x : Fin n -> Rat | b <= dotProduct a x} := by
  intro x1 hx1 x2 hx2 p q hp hq hpq
  simp only [Set.mem_ofPred_eq] at hx1 hx2
  show b <= dotProduct a (HSMul.hSMul p x1 + HSMul.hSMul q x2)
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hx1 hp
  have h2 := mul_le_mul_of_nonneg_left hx2 hq
  have h3 : p * b + q * b = b := by rw [<- add_mul, hpq, one_mul]
  linarith

/-- Every rational hyperplane `{x | a . x = b}` is convex. -/
theorem convex_hyperplane_eq {n : Nat} (a : Fin n -> Rat) (b : Rat) :
    Convex Rat {x : Fin n -> Rat | dotProduct a x = b} := by
  intro x1 hx1 x2 hx2 p q _ _ hpq
  simp only [Set.mem_ofPred_eq] at hx1 hx2
  show dotProduct a (HSMul.hSMul p x1 + HSMul.hSMul q x2) = b
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx1, hx2]
  rw [<- add_mul, hpq, one_mul]

/-- Swapping `I` and `J` in `signedNatForm` sums to `sum_I c + sum_J c`. -/
theorem signedNatForm_add_swap {n : Nat} (c : Fin n -> Nat) (I J : Finset (Fin n)) (x : Fin n -> Rat) :
    signedNatForm c J I x + signedNatForm c I J x =
      ((Finset.sum I c + Finset.sum J c : Nat) : Rat) := by
  unfold signedNatForm signedForm
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have s1 : Finset.sum I (fun i => (c i : Rat) * (1 - x i)) +
      Finset.sum I (fun i => (c i : Rat) * x i) = Finset.sum I (fun i => (c i : Rat)) := by
    rw [<- Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have s2 : Finset.sum J (fun j => (c j : Rat) * x j) +
      Finset.sum J (fun j => (c j : Rat) * (1 - x j)) = Finset.sum J (fun j => (c j : Rat)) := by
    rw [<- Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Every point of `convexHull Rat (insert y T)` (for nonempty `T`) is a convex combination
`p * y + (1 - p) * s` with `0 <= p <= 1` and `s in convexHull Rat T`. -/
theorem mem_convexHull_insert_decomp {n : Nat} {T : Set (Fin n -> Rat)} (hTne : T.Nonempty)
    (y : Fin n -> Rat) {x : Fin n -> Rat} (hx : Membership.mem (convexHull Rat (insert y T)) x) :
    exists s : Fin n -> Rat, Membership.mem (convexHull Rat T) s /\
      exists p : Rat, 0 <= p /\ p <= 1 /\ x = HSMul.hSMul p y + HSMul.hSMul (1 - p) s := by
  let Q : Set (Fin n -> Rat) :=
    {z | exists s : Fin n -> Rat, Membership.mem (convexHull Rat T) s /\
      exists p : Rat, 0 <= p /\ p <= 1 /\ z = HSMul.hSMul p y + HSMul.hSMul (1 - p) s}
  have hQsub : Set.Subset (insert y T) Q := by
    intro z hz
    rcases hz with rfl | hzT
    . cases hTne with
      | intro s0 hs0 =>
        refine Exists.intro s0 (And.intro (subset_convexHull Rat T hs0)
          (Exists.intro 1 (And.intro zero_le_one (And.intro (le_refl 1) ?_))))
        simp
    . refine Exists.intro z (And.intro (subset_convexHull Rat T hzT)
        (Exists.intro 0 (And.intro (le_refl 0) (And.intro zero_le_one ?_))))
      simp
  have hQconv : Convex Rat Q := by
    intro z1 hz1 z2 hz2 a b ha hb hab
    cases hz1 with
    | intro s1 hs1 =>
      cases hs1.2 with
      | intro p1 hp1 =>
        cases hz2 with
        | intro s2 hs2 =>
          cases hs2.2 with
          | intro p2 hp2 =>
            let p : Rat := a * p1 + b * p2
            have hp_nn : 0 <= p := by unfold p; nlinarith [hp1.1, hp2.1]
            have hp_le1 : p <= 1 := by
              unfold p
              have h1 := mul_le_mul_of_nonneg_left hp1.2.1 ha
              have h2 := mul_le_mul_of_nonneg_left hp2.2.1 hb
              linarith
            have hrem : 1 - p = a * (1 - p1) + b * (1 - p2) := by unfold p; linarith
            by_cases hrem0 : 1 - p = 0
            . have hp1_eq : p = 1 := by linarith
              have ha1 : a * (1 - p1) = 0 := by nlinarith [hp1.2.1, hp2.2.1]
              have hb1 : b * (1 - p2) = 0 := by nlinarith [hp1.2.1, hp2.2.1]
              refine Exists.intro s1 (And.intro hs1.1 (Exists.intro 1
                (And.intro zero_le_one (And.intro (le_refl 1) ?_))))
              rw [hp1.2.2, hp2.2.2]
              funext i
              show a * (p1 * y i + (1 - p1) * s1 i) + b * (p2 * y i + (1 - p2) * s2 i) =
                1 * y i + (1 - 1) * s1 i
              have hleft : a * (p1 * y i + (1 - p1) * s1 i) + b * (p2 * y i + (1 - p2) * s2 i) =
                  p * y i + (a * (1 - p1)) * s1 i + (b * (1 - p2)) * s2 i := by unfold p; ring
              rw [hleft, hp1_eq, ha1, hb1]; ring
            . have hrem_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith) (Ne.symm hrem0)
              let w1 : Rat := a * (1 - p1) / (1 - p)
              let w2 : Rat := b * (1 - p2) / (1 - p)
              have hw1 : 0 <= w1 := div_nonneg (mul_nonneg ha (by linarith [hp1.2.1])) (le_of_lt hrem_pos)
              have hw2 : 0 <= w2 := div_nonneg (mul_nonneg hb (by linarith [hp2.2.1])) (le_of_lt hrem_pos)
              have hw12 : w1 + w2 = 1 := by
                unfold w1 w2; rw [<- add_div, <- hrem, div_self (ne_of_gt hrem_pos)]
              let s : Fin n -> Rat := HSMul.hSMul w1 s1 + HSMul.hSMul w2 s2
              have hs_mem : Membership.mem (convexHull Rat T) s :=
                convex_convexHull Rat T hs1.1 hs2.1 hw1 hw2 hw12
              refine Exists.intro s (And.intro hs_mem (Exists.intro p (And.intro hp_nn (And.intro hp_le1 ?_))))
              rw [hp1.2.2, hp2.2.2]
              funext i
              show a * (p1 * y i + (1 - p1) * s1 i) + b * (p2 * y i + (1 - p2) * s2 i) =
                p * y i + (1 - p) * (w1 * s1 i + w2 * s2 i)
              unfold w1 w2 p
              have hne : Ne (1 - (a * p1 + b * p2)) 0 := by unfold p at hrem0; exact hrem0
              field_simp [hne]; ring
  exact convexHull_min hQsub hQconv hx

/-- `S` has notch at most `p` if every `p`-dimensional cube face intersects `S`. -/
def HasNotchLe {n : Nat} (S : Set (Fin n -> Rat)) (p : Nat) : Prop :=
  forall I J : Finset (Fin n), Disjoint I J -> n - (I.card + J.card) = p ->
    (Inter.inter (cubeFace I J) S).Nonempty

/-- The notch of `S`: the least `p : Nat` such that every `p`-face of `[0, 1]^n` meets `S`. -/
noncomputable def notch {n : Nat} (S : Set (Fin n -> Rat)) : Nat :=
  sInf {p : Nat | HasNotchLe S p}

/-- Every subset of `Rat^n` vacuously satisfies `HasNotchLe S (n + 1)`. -/
theorem hasNotchLe_n_add_one {n : Nat} (S : Set (Fin n -> Rat)) : HasNotchLe S (n + 1) := by
  intro I J _ hdim; omega

/-- The notch of `S` itself satisfies `HasNotchLe S (notch S)`. -/
theorem hasNotchLe_notch {n : Nat} (S : Set (Fin n -> Rat)) : HasNotchLe S (notch S) :=
  Nat.sInf_mem (s := {p : Nat | HasNotchLe S p}) (Exists.intro (n + 1) (hasNotchLe_n_add_one S))

/-- Any upper witness `HasNotchLe S p` bounds `notch S <= p`. -/
theorem notch_le_of_hasNotchLe {n : Nat} {S : Set (Fin n -> Rat)} {p : Nat}
    (hp : HasNotchLe S p) : notch S <= p := Nat.sInf_le hp

/-- Every subset has `notch S <= n + 1`. -/
theorem notch_le_n_add_one {n : Nat} (S : Set (Fin n -> Rat)) : notch S <= n + 1 :=
  notch_le_of_hasNotchLe (hasNotchLe_n_add_one S)

/-- `HasNotchLe` is monotone in `p`. -/
theorem hasNotchLe_mono {n : Nat} {S : Set (Fin n -> Rat)} {p q : Nat}
    (hp : HasNotchLe S p) (hpq : p <= q) : HasNotchLe S q := by
  intro I J hdisj hdim
  have hcompl : (Finset.univ \ (Union.union I J)).card = q := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj]
    exact hdim
  cases Finset.exists_subset_card_eq (by omega : q - p <= (Finset.univ \ (Union.union I J)).card) with
  | intro K hK =>
    have hdisj_IK : Disjoint I K := Finset.disjoint_left.mpr fun x hxI hxK =>
      (Finset.mem_sdiff.mp (hK.1 hxK)).2 (Finset.mem_union_left J hxI)
    have hdisj_KJ : Disjoint K J := Finset.disjoint_left.mpr fun x hxK hxJ =>
      (Finset.mem_sdiff.mp (hK.1 hxK)).2 (Finset.mem_union_right I hxJ)
    have hdisj' : Disjoint (Union.union I K) J := Finset.disjoint_union_left.mpr (And.intro hdisj hdisj_KJ)
    have hdim' : n - ((Union.union I K).card + J.card) = p := by
      rw [Finset.card_union_of_disjoint hdisj_IK, hK.2]; omega
    cases hp (Union.union I K) J hdisj' hdim' with
    | intro x hx =>
      exact Exists.intro x (And.intro
        (And.intro hx.1.1 (And.intro (fun i hi => hx.1.2.1 i (Finset.mem_union_left K hi)) hx.1.2.2)) hx.2)

/-- `notch S <= p` implies `HasNotchLe S p`. -/
theorem hasNotchLe_of_notch_le {n : Nat} {S : Set (Fin n -> Rat)} {p : Nat}
    (hp : notch S <= p) : HasNotchLe S p :=
  hasNotchLe_mono (hasNotchLe_notch S) hp

/-- The empty subset has notch `n + 1`. -/
theorem notch_empty (n : Nat) :
    notch (EmptyCollection.emptyCollection : Set (Fin n -> Rat)) = n + 1 := by
  apply le_antisymm (notch_le_n_add_one _)
  by_contra hlt
  have hle : notch (EmptyCollection.emptyCollection : Set (Fin n -> Rat)) <= n := by omega
  have hne := hasNotchLe_of_notch_le hle
    EmptyCollection.emptyCollection EmptyCollection.emptyCollection (Finset.disjoint_empty_left _) (by simp)
  cases hne with | intro _ hx => exact hx.2

/-- The full vertex collection `{0, 1}^n` has notch `0`. -/
theorem notch_full (n : Nat) : notch (cubeVertices n) = 0 := by
  apply Nat.eq_zero_of_le_zero; apply notch_le_of_hasNotchLe
  intro I J hdisj _
  let x : Fin n -> Rat := fun i => if Membership.mem J i then 1 else 0
  refine Exists.intro x (And.intro (And.intro ?_ (And.intro ?_ ?_)) ?_)
  . intro i; dsimp only [x]; by_cases h : Membership.mem J i <;> simp [h]
  . intro i hi; dsimp only [x]; simp [Finset.disjoint_left.mp hdisj hi]
  . intro j hj; dsimp only [x]; simp [hj]
  . intro i; dsimp only [x]; by_cases h : Membership.mem J i
    . simp only [h, ite_true]; exact Or.inr rfl
    . simp only [h, ite_false]; exact Or.inl rfl

/-- A nonempty subset of `unitCube n` has notch at most `n`. -/
theorem notch_le_of_nonempty {n : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (unitCube n)) (hne : S.Nonempty) : notch S <= n := by
  apply notch_le_of_hasNotchLe
  intro I J hdisj hdim
  have hle : I.card + J.card <= n := by
    rw [<- Finset.card_union_of_disjoint hdisj]
    simpa [Fintype.card_fin] using Finset.card_le_univ (Union.union I J)
  have hI0 : I = EmptyCollection.emptyCollection := Finset.card_eq_zero.mp (by omega)
  have hJ0 : J = EmptyCollection.emptyCollection := Finset.card_eq_zero.mp (by omega)
  subst hI0; subst hJ0; rw [cubeFace_empty_empty]
  cases hne with | intro x hx => exact Exists.intro x (And.intro (hS hx) hx)

/-- If `notch S > 0`, there is a `(notch S - 1)`-dimensional cube face disjoint from `S`. -/
theorem exists_disjoint_cubeFace_of_notch_pos {n : Nat} {S : Set (Fin n -> Rat)}
    (hpos : 0 < notch S) :
    exists I J : Finset (Fin n), Disjoint I J /\
      n - (I.card + J.card) = notch S - 1 /\
      Inter.inter (cubeFace I J) S = EmptyCollection.emptyCollection := by
  classical
  have hnot : Not (HasNotchLe S (notch S - 1)) := fun hm => by
    have hle := notch_le_of_hasNotchLe hm; omega
  by_contra hall
  apply hnot; intro I J hdisj hdim; by_contra hemp
  apply hall; refine Exists.intro I (Exists.intro J (And.intro hdisj (And.intro hdim ?_)))
  ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx; exact hemp (Exists.intro x hx)

/-- Coordinate flips act on cube faces by swapping membership on `K`. -/
theorem flipVec_mem_cubeFace_iff {n : Nat} (K I J : Finset (Fin n)) (x : Fin n -> Rat) :
    Membership.mem (cubeFace I J) (flipVec K x) <->
      Membership.mem (cubeFace (Union.union (I \ K) (Inter.inter J K))
        (Union.union (J \ K) (Inter.inter I K))) x := by
  constructor
  . intro hx
    refine And.intro ((flipVec_mem_unitCube_iff K x).mp hx.1) (And.intro ?_ ?_)
    . intro i hi
      rcases Finset.mem_union.mp hi with h1 | h1
      . have h := hx.2.1 i (Finset.mem_sdiff.mp h1).1; unfold flipVec at h
        simp only [(Finset.mem_sdiff.mp h1).2, ite_false] at h; exact h
      . have h := hx.2.2 i (Finset.mem_inter.mp h1).1; unfold flipVec at h
        simp only [(Finset.mem_inter.mp h1).2, ite_true] at h; linarith
    . intro j hj
      rcases Finset.mem_union.mp hj with h1 | h1
      . have h := hx.2.2 j (Finset.mem_sdiff.mp h1).1; unfold flipVec at h
        simp only [(Finset.mem_sdiff.mp h1).2, ite_false] at h; exact h
      . have h := hx.2.1 j (Finset.mem_inter.mp h1).1; unfold flipVec at h
        simp only [(Finset.mem_inter.mp h1).2, ite_true] at h; linarith
  . intro hx
    refine And.intro ((flipVec_mem_unitCube_iff K x).mpr hx.1) (And.intro ?_ ?_)
    . intro i hi; unfold flipVec; by_cases hK : Membership.mem K i
      . simp only [hK, ite_true]
        linarith [hx.2.2 i (Finset.mem_union_right _ (Finset.mem_inter.mpr (And.intro hi hK)))]
      . simp only [hK, ite_false]
        exact hx.2.1 i (Finset.mem_union_left _ (Finset.mem_sdiff.mpr (And.intro hi hK)))
    . intro j hj; unfold flipVec; by_cases hK : Membership.mem K j
      . simp only [hK, ite_true]
        linarith [hx.2.1 j (Finset.mem_union_right _ (Finset.mem_inter.mpr (And.intro hj hK)))]
      . simp only [hK, ite_false]
        exact hx.2.2 j (Finset.mem_union_left _ (Finset.mem_sdiff.mpr (And.intro hj hK)))

/-- Disjointness of `(I \ K) union (J cap K)` and `(J \ K) union (I cap K)` for disjoint `I, J`. -/
theorem disjoint_flip_parts {n : Nat} {K I J : Finset (Fin n)} (hdisj : Disjoint I J) :
    Disjoint (Union.union (I \ K) (Inter.inter J K)) (Union.union (J \ K) (Inter.inter I K)) := by
  rw [Finset.disjoint_left]; intro i h1 h2
  rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
  . exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp h1a).1 (Finset.mem_sdiff.mp h2a).1
  . exact (Finset.mem_sdiff.mp h1a).2 (Finset.mem_inter.mp h2b).2
  . exact (Finset.mem_sdiff.mp h2a).2 (Finset.mem_inter.mp h1b).2
  . exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h2b).1 (Finset.mem_inter.mp h1b).1

/-- `HasNotchLe` is preserved by `flipVec K`. -/
theorem hasNotchLe_flipVec_imp {n : Nat} (K : Finset (Fin n)) {S : Set (Fin n -> Rat)} {p : Nat}
    (hp : HasNotchLe S p) : HasNotchLe (flipVec K '' S) p := by
  intro I J hdisj hdim
  let I' := Union.union (I \ K) (Inter.inter J K)
  let J' := Union.union (J \ K) (Inter.inter I K)
  have hI'c : I'.card = (I \ K).card + (Inter.inter J K).card := Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)
  have hJ'c : J'.card = (J \ K).card + (Inter.inter I K).card := Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)
  have hdim' : n - (I'.card + J'.card) = p := by
    have h1 := Finset.card_sdiff_add_card_inter I K
    have h2 := Finset.card_sdiff_add_card_inter J K
    omega
  cases hp I' J' (disjoint_flip_parts hdisj) hdim' with
  | intro y hy =>
    exact Exists.intro (flipVec K y)
      (And.intro ((flipVec_mem_cubeFace_iff K I J y).mpr hy.1) (Exists.intro y (And.intro hy.2 rfl)))

/-- `notch` is invariant under coordinate flips `flipVec K`. -/
theorem notch_flipVec {n : Nat} (K : Finset (Fin n)) (S : Set (Fin n -> Rat)) :
    notch (flipVec K '' S) = notch S := by
  unfold notch
  have heq : {p : Nat | HasNotchLe (flipVec K '' S) p} = {p : Nat | HasNotchLe S p} := by
    ext p; exact Iff.intro
      (fun h => by have h2 := hasNotchLe_flipVec_imp K h; rw [flipVec_image_involutive] at h2; exact h2)
      (hasNotchLe_flipVec_imp K)
  rw [heq]

/-- A signed nonnegative-integer inequality `signedNatForm c I J x >= delta` is `0/1`-spanned
when its bounding hyperplane `a . x = b` is nonzero and uniquely determined up to scaling by its
`0/1` solutions (plus the degenerate `n = 0, delta = 1` infeasible inequality `0 >= 1`). -/
def IsZeroOneSpanned {n : Nat} (c : Fin n -> Nat) (I J : Finset (Fin n)) (delta : Nat) : Prop :=
  let a := signedNormal (fun i => (c i : Rat)) I J
  let b := signedRhs (fun i => (c i : Rat)) J (delta : Rat)
  (Ne a 0 /\
    forall (u : Fin n -> Rat) (v : Rat),
      (forall x, Membership.mem (cubeVertices n) x -> dotProduct a x = b -> dotProduct u x = v) ->
      exists t : Rat, u = HSMul.hSMul t a /\ v = t * b) \/
  (n = 0 /\ delta = 1)

/-- `signedNatForm` transformed by flipping coordinates in `K`. -/
theorem signedNatForm_flipVec {n : Nat} (K : Finset (Fin n)) (c : Fin n -> Nat)
    {I J : Finset (Fin n)} (hdisj : Disjoint I J) (x : Fin n -> Rat) :
    signedNatForm c I J (flipVec K x) =
      signedNatForm c (Union.union (I \ K) (Inter.inter J K))
        (Union.union (J \ K) (Inter.inter I K)) x := by
  have _ := hdisj
  unfold signedNatForm signedForm
  have hIK_JK : Disjoint (I \ K) (Inter.inter J K) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hJK_IK : Disjoint (J \ K) (Inter.inter I K) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  conv_lhs => rw [(Finset.sdiff_union_inter I K).symm, (Finset.sdiff_union_inter J K).symm]
  rw [Finset.sum_union (Finset.disjoint_sdiff_inter I K), Finset.sum_union (Finset.disjoint_sdiff_inter J K),
      Finset.sum_union hIK_JK, Finset.sum_union hJK_IK]
  have s1 : Finset.sum (I \ K) (fun i => (c i : Rat) * flipVec K x i) =
      Finset.sum (I \ K) (fun i => (c i : Rat) * x i) :=
    Finset.sum_congr rfl fun i hi => by unfold flipVec; simp [(Finset.mem_sdiff.mp hi).2]
  have s2 : Finset.sum (Inter.inter I K) (fun i => (c i : Rat) * flipVec K x i) =
      Finset.sum (Inter.inter I K) (fun i => (c i : Rat) * (1 - x i)) :=
    Finset.sum_congr rfl fun i hi => by unfold flipVec; simp [(Finset.mem_inter.mp hi).2]
  have s3 : Finset.sum (J \ K) (fun j => (c j : Rat) * (1 - flipVec K x j)) =
      Finset.sum (J \ K) (fun j => (c j : Rat) * (1 - x j)) :=
    Finset.sum_congr rfl fun j hj => by unfold flipVec; simp [(Finset.mem_sdiff.mp hj).2]
  have s4 : Finset.sum (Inter.inter J K) (fun j => (c j : Rat) * (1 - flipVec K x j)) =
      Finset.sum (Inter.inter J K) (fun j => (c j : Rat) * x j) :=
    Finset.sum_congr rfl fun j hj => by unfold flipVec; simp [(Finset.mem_inter.mp hj).2]
  rw [s1, s2, s3, s4]; ring

/-- `IsZeroOneSpanned` is preserved under coordinate flips `flipVec K`. -/
theorem isZeroOneSpanned_flipVec {n : Nat} (K : Finset (Fin n)) (c : Fin n -> Nat)
    {I J : Finset (Fin n)} (hdisj : Disjoint I J) (delta : Nat)
    (hspan : IsZeroOneSpanned c I J delta) :
    IsZeroOneSpanned c (Union.union (I \ K) (Inter.inter J K))
      (Union.union (J \ K) (Inter.inter I K)) delta := by
  let I' := Union.union (I \ K) (Inter.inter J K)
  let J' := Union.union (J \ K) (Inter.inter I K)
  have hdisj' : Disjoint I' J' := disjoint_flip_parts hdisj
  rcases hspan with hmain | hz
  . left
    let a := signedNormal (fun i => (c i : Rat)) I J
    let b := signedRhs (fun i => (c i : Rat)) J (delta : Rat)
    let a' := signedNormal (fun i => (c i : Rat)) I' J'
    let b' := signedRhs (fun i => (c i : Rat)) J' (delta : Rat)
    have ha'_eq : forall i, a' i = if Membership.mem K i then -a i else a i := by
      intro i; dsimp only [a', a, I', J']; unfold signedNormal
      by_cases hK : Membership.mem K i
      . by_cases hI : Membership.mem I i
        . simp [hK, hI, Finset.disjoint_left.mp hdisj hI]
        . by_cases hJ : Membership.mem J i <;> simp [hK, hI, hJ]
      . by_cases hI : Membership.mem I i
        . simp [hK, hI, Finset.disjoint_left.mp hdisj hI]
        . by_cases hJ : Membership.mem J i <;> simp [hK, hI, hJ]
    have ha'_ne : Ne a' 0 := by
      intro h0; apply hmain.1; funext i
      have hi := congrFun h0 i; rw [ha'_eq i] at hi
      by_cases hK : Membership.mem K i <;> simp [hK] at hi <;> exact hi
    refine And.intro ha'_ne ?_
    intro u v huv
    let u' : Fin n -> Rat := fun i => if Membership.mem K i then -u i else u i
    let v' : Rat := v - Finset.sum K u
    have huv' : forall x, Membership.mem (cubeVertices n) x -> dotProduct a x = b ->
        dotProduct u' x = v' := by
      intro x hx hax
      have hfax : dotProduct a' (flipVec K x) = b' := by
        rw [<- signedForm_eq_iff _ hdisj', <- signedNatForm]
        have hflip := signedNatForm_flipVec K c hdisj (flipVec K x)
        rw [flipVec_involutive] at hflip
        rw [<- hflip]
        exact (signedForm_eq_iff (fun i => (c i : Rat)) hdisj (delta : Rat) x).mpr hax
      have hufx := huv (flipVec K x) ((flipVec_mem_cubeVertices_iff K x).mpr hx) hfax
      rw [dotProduct_flipVec] at hufx; dsimp only [u', v']; linarith
    cases hmain.2 u' v' huv' with
    | intro t ht =>
      refine Exists.intro t (And.intro ?_ ?_)
      . funext i
        have hi := congrFun ht.1 i
        change u' i = t * a i at hi
        show u i = t * a' i
        rw [ha'_eq i]; dsimp only [u'] at hi
        by_cases hK : Membership.mem K i
        . simp only [hK, ite_true] at hi; simp only [hK, ite_true]; linarith
        . simp only [hK, ite_false] at hi; simp only [hK, ite_false]; exact hi
      . have hsum_K : Finset.sum K u = t * Finset.sum K (fun i => -a i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
          have h1 := congrFun ht.1 i; change u' i = t * a i at h1
          dsimp only [u'] at h1; simp only [hi, ite_true] at h1; linarith
        have hdiff_b : b' = b + Finset.sum K (fun i => -a i) := by
          have h0 := signedNatForm_flipVec K c hdisj 0
          rw [signedNatForm, signedForm_eq_dotProduct_add _ hdisj,
              signedNatForm, signedForm_eq_dotProduct_add _ hdisj'] at h0
          have hdot0 : dotProduct a' 0 = 0 := by unfold dotProduct; simp
          have hdot_flip : dotProduct a (flipVec K 0) = Finset.sum K a := by
            rw [dotProduct_flipVec]
            have h0' : dotProduct (fun i => if Membership.mem K i then -a i else a i) 0 = 0 := by
              unfold dotProduct; simp
            rw [h0', zero_add]
          change dotProduct a (flipVec K 0) + Finset.sum J (fun i => (c i : Rat)) =
              dotProduct a' 0 + Finset.sum J' (fun i => (c i : Rat)) at h0
          rw [hdot0, zero_add, hdot_flip] at h0
          dsimp only [b', b]; unfold signedRhs; rw [Finset.sum_neg_distrib]; linarith
        show v = t * b'
        have hv_eq : v = v' + Finset.sum K u := by dsimp only [v']; ring
        have htv' : v' = t * b := ht.2
        rw [hv_eq, htv', hsum_K, hdiff_b]; ring
  . exact Or.inr hz

/-- Positive rational scaling preserves `0/1`-spannedness of a nonzero signed hyperplane. -/
theorem isZeroOneSpanned_of_pos_scale {n : Nat}
    {c c' : Fin n -> Nat} {I J I' J' : Finset (Fin n)} {delta delta' : Nat}
    (hspan : IsZeroOneSpanned c I J delta)
    (ha_ne : Ne (signedNormal (fun i => (c i : Rat)) I J) 0)
    {s : Rat} (hs : 0 < s)
    (ha_eq : signedNormal (fun i => (c' i : Rat)) I' J' =
      HSMul.hSMul s (signedNormal (fun i => (c i : Rat)) I J))
    (hb_eq : signedRhs (fun i => (c' i : Rat)) J' (delta' : Rat) =
      s * signedRhs (fun i => (c i : Rat)) J (delta : Rat)) :
    IsZeroOneSpanned c' I' J' delta' := by
  have hmain : Ne (signedNormal (fun i => (c i : Rat)) I J) 0 /\
      forall (u : Fin n -> Rat) (v : Rat),
        (forall x, Membership.mem (cubeVertices n) x ->
          dotProduct (signedNormal (fun i => (c i : Rat)) I J) x =
            signedRhs (fun i => (c i : Rat)) J (delta : Rat) -> dotProduct u x = v) ->
        exists t : Rat, u = HSMul.hSMul t (signedNormal (fun i => (c i : Rat)) I J) /\
          v = t * signedRhs (fun i => (c i : Rat)) J (delta : Rat) := by
    rcases hspan with hm | hz
    . exact hm
    . cases hz with
      | intro hn0 _ => exfalso; apply ha_ne; subst hn0; funext i; exact i.elim0
  have hsne : Ne s 0 := ne_of_gt hs
  left
  refine And.intro ?_ ?_
  . intro h0; rw [h0] at ha_eq; apply ha_ne; funext i
    have hi := congrFun ha_eq i; change (0 : Rat) = s * _ at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hsne
  . intro u v huv
    have huv' : forall x, Membership.mem (cubeVertices n) x ->
        dotProduct (signedNormal (fun i => (c i : Rat)) I J) x =
          signedRhs (fun i => (c i : Rat)) J (delta : Rat) -> dotProduct u x = v := by
      intro x hx hax; apply huv x hx; rw [ha_eq, hb_eq, smul_dotProduct, smul_eq_mul, hax]
    cases hmain.2 u v huv' with
    | intro t ht =>
      refine Exists.intro (t / s) (And.intro ?_ ?_)
      . funext i; have hi := congrFun ht.1 i; change u i = t * _ at hi
        show u i = (t / s) * signedNormal (fun r => (c' r : Rat)) I' J' i
        rw [ha_eq]; change u i = (t / s) * (s * _); rw [hi]; field_simp [hsne]
      . rw [hb_eq, ht.2]; field_simp [hsne]

/-- Reversing a nonzero `0/1`-spanned inequality `(c, I, J, delta)` by swapping `I` and `J`
preserves `0/1`-spannedness whenever `delta <= sum_I c + sum_J c`. -/
theorem isZeroOneSpanned_swap {n : Nat} {c : Fin n -> Nat} {I J : Finset (Fin n)} {delta : Nat}
    (hdisj : Disjoint I J)
    (hle : delta <= Finset.sum I c + Finset.sum J c)
    (hspan : IsZeroOneSpanned c I J delta) (hne : Ne (signedNormal (fun i => (c i : Rat)) I J) 0) :
    IsZeroOneSpanned c J I (Finset.sum I c + Finset.sum J c - delta) := by
  have hmain : Ne (signedNormal (fun i => (c i : Rat)) I J) 0 /\
      forall (u : Fin n -> Rat) (v : Rat),
        (forall x, Membership.mem (cubeVertices n) x ->
          dotProduct (signedNormal (fun i => (c i : Rat)) I J) x =
            signedRhs (fun i => (c i : Rat)) J (delta : Rat) -> dotProduct u x = v) ->
        exists t : Rat, u = HSMul.hSMul t (signedNormal (fun i => (c i : Rat)) I J) /\
          v = t * signedRhs (fun i => (c i : Rat)) J (delta : Rat) := by
    rcases hspan with hm | hz
    . exact hm
    . cases hz with
      | intro hn0 _ => exfalso; apply hne; subst hn0; funext i; exact i.elim0
  have ha_neg : signedNormal (fun i => (c i : Rat)) J I = -signedNormal (fun i => (c i : Rat)) I J := by
    funext i; unfold signedNormal
    by_cases hI : Membership.mem I i
    . simp [hI, Finset.disjoint_left.mp hdisj hI]
    . by_cases hJ : Membership.mem J i <;> simp [hI, hJ]
  have hb_neg : signedRhs (fun i => (c i : Rat)) I ((Finset.sum I c + Finset.sum J c - delta : Nat) : Rat) =
      -signedRhs (fun i => (c i : Rat)) J (delta : Rat) := by
    unfold signedRhs; rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]; ring
  left
  refine And.intro (by rw [ha_neg]; intro h0; exact hne (neg_eq_zero.mp h0)) ?_
  intro u v huv
  cases hmain.2 u v (fun x hx hax => huv x hx (by rw [ha_neg, hb_neg, neg_dotProduct, hax])) with
  | intro t ht =>
    refine Exists.intro (-t) (And.intro ?_ ?_)
    . funext i; have hi := congrFun ht.1 i; change u i = t * _ at hi
      show u i = (-t) * signedNormal (fun r => (c r : Rat)) J I i
      rw [ha_neg]; simp only [Pi.neg_apply]; linarith
    . rw [hb_neg, ht.2]; ring

/-- The lower box inequality `x_k >= 0` (`delta = 0`) is `0/1`-spanned. -/
theorem isZeroOneSpanned_box_zero {n : Nat} (k : Fin n) :
    IsZeroOneSpanned (fun _ => 1) ({k} : Finset (Fin n)) EmptyCollection.emptyCollection 0 := by
  left
  have ha_eq : forall i, signedNormal (fun _ : Fin n => ((1 : Nat) : Rat))
      ({k} : Finset (Fin n)) EmptyCollection.emptyCollection i = if i = k then 1 else 0 := fun i => by
    unfold signedNormal; simp
  have hb0 : signedRhs (fun _ : Fin n => ((1 : Nat) : Rat)) EmptyCollection.emptyCollection ((0 : Nat) : Rat) = 0 := by
    unfold signedRhs; simp
  refine And.intro (fun h0 => by have hk := congrFun h0 k; rw [ha_eq k] at hk; simp at hk) ?_
  intro u v huv
  have hv0 : v = 0 := by
    have h := huv 0 (fun _ => Or.inl rfl) (by rw [hb0]; simp); simpa using h.symm
  refine Exists.intro (u k) (And.intro ?_ (by rw [hv0, hb0, mul_zero]))
  funext j; show u j = u k * signedNormal (fun _ : Fin n => ((1 : Nat) : Rat)) ({k} : Finset (Fin n))
    EmptyCollection.emptyCollection j
  rw [ha_eq j]
  by_cases hjk : j = k
  . subst hjk; simp
  . simp only [hjk, ite_false, mul_zero]
    let ej : Fin n -> Rat := fun i => if i = j then 1 else 0
    have hej_mem : Membership.mem (cubeVertices n) ej := fun i => by
      dsimp only [ej]; by_cases h : i = j
      . simp only [h, ite_true]; exact Or.inr rfl
      . simp only [h, ite_false]; exact Or.inl rfl
    have haej : dotProduct (signedNormal (fun _ : Fin n => ((1 : Nat) : Rat))
        ({k} : Finset (Fin n)) EmptyCollection.emptyCollection) ej = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [ha_eq i]; dsimp only [ej]; by_cases hik : i = k
        . subst hik; simp [Ne.symm hjk]
        . simp [hik]
    have huej := huv ej hej_mem (by rw [hb0]; exact haej)
    rw [hv0] at huej
    have hdot : dotProduct u ej = u j := by
      unfold dotProduct; dsimp only [ej]; rw [Finset.sum_eq_single j]
      . simp
      . intro i _ hij; simp [hij]
      . intro hm; exact absurd (Finset.mem_univ j) hm
    rw [hdot] at huej; exact huej

/-- The upper box inequality `1 - x_k >= 0` (`delta = 0`) is `0/1`-spanned. -/
theorem isZeroOneSpanned_box_one {n : Nat} (k : Fin n) :
    IsZeroOneSpanned (fun _ => 1) EmptyCollection.emptyCollection ({k} : Finset (Fin n)) 0 := by
  have h := isZeroOneSpanned_flipVec ({k} : Finset (Fin n)) (fun _ => 1)
    (Finset.disjoint_empty_right ({k} : Finset (Fin n))) 0 (isZeroOneSpanned_box_zero k)
  simpa using h

/-- `S` has gap at most `D` if `convexHull Rat S` is described by finitely many `0/1`-spanned
signed nonnegative-integer inequalities with RHS at most `D`. -/
def HasGapLe {n : Nat} (S : Set (Fin n -> Rat)) (D : Nat) : Prop :=
  exists (m : Nat) (c : Fin m -> Fin n -> Nat) (I J : Fin m -> Finset (Fin n)) (delta : Fin m -> Nat),
    (forall k : Fin m, Disjoint (I k) (J k) /\ delta k <= D /\ IsZeroOneSpanned (c k) (I k) (J k) (delta k)) /\
    convexHull Rat S = {x : Fin n -> Rat | forall k : Fin m,
      (delta k : Rat) <= signedNatForm (c k) (I k) (J k) x}

/-- The gap of `S`: the least `D : Nat` such that `HasGapLe S D`. -/
noncomputable def gap {n : Nat} (S : Set (Fin n -> Rat)) : Nat :=
  sInf {D : Nat | HasGapLe S D}

/-- Relaxed integer gap (without requiring `0/1`-spanned hyperplanes). -/
def HasIntGapLe {n : Nat} (S : Set (Fin n -> Rat)) (D : Nat) : Prop :=
  exists (m : Nat) (c : Fin m -> Fin n -> Nat) (I J : Fin m -> Finset (Fin n)) (delta : Fin m -> Nat),
    (forall k : Fin m, Disjoint (I k) (J k) /\ delta k <= D) /\
    convexHull Rat S = {x : Fin n -> Rat | forall k : Fin m,
      (delta k : Rat) <= signedNatForm (c k) (I k) (J k) x}

/-- The integer-representation gap of `S`. -/
noncomputable def gapInt {n : Nat} (S : Set (Fin n -> Rat)) : Nat :=
  sInf {D : Nat | HasIntGapLe S D}

/-- Every `0/1`-spanned gap witness is also an integer-gap witness. -/
theorem hasIntGapLe_of_hasGapLe {n : Nat} {S : Set (Fin n -> Rat)} {D : Nat}
    (h : HasGapLe S D) : HasIntGapLe S D := by
  cases h with | intro m hm => cases hm with | intro c hc => cases hc with | intro I hI =>
    cases hI with | intro J hJ => cases hJ with | intro delta hd =>
      exact Exists.intro m (Exists.intro c (Exists.intro I (Exists.intro J (Exists.intro delta
        (And.intro (fun k => And.intro (hd.1 k).1 (hd.1 k).2.1) hd.2)))))

/-- `convexHull Rat S` lies inside `unitCube n` whenever `S` lies inside `unitCube n`. -/
theorem convexHull_subset_unitCube {n : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (unitCube n)) : Set.Subset (convexHull Rat S) (unitCube n) :=
  convexHull_min hS (isRationalPolyhedron_convex (unitCube_isRationalPolyhedron n))

/-- The convex hull of `{0, 1}^n` equals `unitCube n`. -/
theorem convexHull_cubeVertices_eq_unitCube (n : Nat) :
    convexHull Rat (cubeVertices n) = unitCube n := by
  apply Set.Subset.antisymm (convexHull_subset_unitCube (cubeVertices_subset_unitCube n))
  have hgen : forall (k : Nat) (x : Fin n -> Rat),
      Membership.mem (unitCube n) x ->
      (Finset.univ.filter fun i : Fin n => Ne (x i) 0 /\ Ne (x i) 1).card <= k ->
      Membership.mem (convexHull Rat (cubeVertices n)) x := by
    intro k; induction k with
    | zero =>
      intro x _ hcard
      have hemp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      apply subset_convexHull Rat (cubeVertices n); intro i; by_contra hnot
      have hm : Membership.mem (Finset.univ.filter fun j : Fin n => Ne (x j) 0 /\ Ne (x j) 1) i :=
        Finset.mem_filter.mpr (And.intro (Finset.mem_univ i)
          (And.intro (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr h))))
      rw [hemp] at hm; exact Finset.notMem_empty i hm
    | succ k ih =>
      intro x hx hcard
      let F := Finset.univ.filter fun i : Fin n => Ne (x i) 0 /\ Ne (x i) 1
      by_cases hF : F.Nonempty
      . cases hF with
        | intro i0 hi0 =>
          let x0 : Fin n -> Rat := fun i => if i = i0 then 0 else x i
          let x1 : Fin n -> Rat := fun i => if i = i0 then 1 else x i
          have hsub0 : LE.le (Finset.univ.filter fun i : Fin n => Ne (x0 i) 0 /\ Ne (x0 i) 1) (F.erase i0) := by
            intro i hi; have h1 := (Finset.mem_filter.mp hi).2; dsimp only [x0] at h1
            by_cases hieq : i = i0
            . simp [hieq] at h1
            . simp only [hieq, ite_false] at h1
              exact Finset.mem_erase.mpr (And.intro hieq (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) h1)))
          have hsub1 : LE.le (Finset.univ.filter fun i : Fin n => Ne (x1 i) 0 /\ Ne (x1 i) 1) (F.erase i0) := by
            intro i hi; have h1 := (Finset.mem_filter.mp hi).2; dsimp only [x1] at h1
            by_cases hieq : i = i0
            . simp [hieq] at h1
            . simp only [hieq, ite_false] at h1
              exact Finset.mem_erase.mpr (And.intro hieq (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) h1)))
          have hFc : F.card <= k + 1 := hcard
          have hec : (F.erase i0).card <= k := by
            have h1 := Finset.card_erase_of_mem hi0
            have h2 := Finset.card_pos.mpr (Exists.intro i0 hi0)
            omega
          have hx0_m := ih x0 (fun i => by dsimp only [x0]; by_cases h : i = i0 <;> simp [h, hx i])
            (le_trans (Finset.card_le_card hsub0) hec)
          have hx1_m := ih x1 (fun i => by dsimp only [x1]; by_cases h : i = i0 <;> simp [h, hx i])
            (le_trans (Finset.card_le_card hsub1) hec)
          have hcomb : HSMul.hSMul (1 - x i0) x0 + HSMul.hSMul (x i0) x1 = x := by
            funext i; show (1 - x i0) * x0 i + x i0 * x1 i = x i; dsimp only [x0, x1]
            by_cases h : i = i0
            . subst h; simp
            . simp [h]; ring
          rw [<- hcomb]
          exact convex_convexHull Rat (cubeVertices n) hx0_m hx1_m (by linarith [(hx i0).2]) (hx i0).1 (by ring)
      . have hF0 : F.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hF)
        exact ih x hx (by change F.card <= k; omega)
  intro x hx
  have hle : (Finset.univ.filter fun i : Fin n => Ne (x i) 0 /\ Ne (x i) 1).card <= n := by
    have h1 := Finset.card_le_univ (Finset.univ.filter fun i : Fin n => Ne (x i) 0 /\ Ne (x i) 1)
    simpa [Fintype.card_fin] using h1
  exact hgen n x hx hle

/-- The full cube `{0, 1}^n` satisfies `HasGapLe (cubeVertices n) 0`. -/
theorem hasGapLe_full_zero (n : Nat) : HasGapLe (cubeVertices n) 0 := by
  let c : Fin (n + n) -> Fin n -> Nat := fun _ _ => 1
  let I : Fin (n + n) -> Finset (Fin n) := fun k =>
    if h : k.1 < n then {Fin.mk k.1 h} else EmptyCollection.emptyCollection
  let J : Fin (n + n) -> Finset (Fin n) := fun k =>
    if h : k.1 < n then EmptyCollection.emptyCollection else {Fin.mk (k.1 - n) (by have := k.2; omega)}
  refine Exists.intro (n + n) (Exists.intro c (Exists.intro I (Exists.intro J (Exists.intro (fun _ => 0)
    (And.intro ?_ ?_)))))
  . intro k; dsimp only [c, I, J]; by_cases h : k.1 < n
    . simp only [h, dite_true]
      exact And.intro (Finset.disjoint_empty_right _) (And.intro (le_refl 0) (isZeroOneSpanned_box_zero _))
    . simp only [h, dite_false]
      exact And.intro (Finset.disjoint_empty_left _) (And.intro (le_refl 0) (isZeroOneSpanned_box_one _))
  . rw [convexHull_cubeVertices_eq_unitCube]; ext x; simp only [Set.mem_ofPred_eq]
    constructor
    . intro hx k; dsimp only [c, I, J]; unfold signedNatForm signedForm; by_cases h : k.1 < n
      . simp only [h, dite_true, Finset.sum_singleton, Finset.sum_empty, Nat.cast_zero,
          Nat.cast_one, one_mul, add_zero]; exact (hx (Fin.mk k.1 h)).1
      . simp only [h, dite_false, Finset.sum_singleton, Finset.sum_empty, Nat.cast_zero,
          Nat.cast_one, one_mul, zero_add]; linarith [(hx (Fin.mk (k.1 - n) (by have := k.2; omega))).2]
    . intro hx i
      have hiLt : i.1 < n := i.2
      have hlo := hx (Fin.mk i.1 (by omega))
      have hhi := hx (Fin.mk (n + i.1) (by omega))
      dsimp only [c, I, J] at hlo hhi; unfold signedNatForm signedForm at hlo hhi
      have h2 : Not (n + i.1 < n) := by omega
      simp only [hiLt, dite_true, Finset.sum_singleton, Finset.sum_empty, Nat.cast_zero,
        Nat.cast_one, one_mul, add_zero] at hlo
      simp only [h2, dite_false, Finset.sum_singleton, Finset.sum_empty, Nat.cast_zero,
        Nat.cast_one, one_mul, zero_add] at hhi
      have hi_eq : (Fin.mk (n + i.1 - n) (by omega) : Fin n) = i := Fin.ext (show n + i.1 - n = i.1 by omega)
      rw [hi_eq] at hhi; exact And.intro hlo (by linarith)

/-- The gap of the full cube `{0, 1}^n` is `0`. -/
theorem gap_full (n : Nat) : gap (cubeVertices n) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (hasGapLe_full_zero n))

/-- No signed nonnegative-integer system with all `delta = 0` can be empty. -/
theorem not_hasIntGapLe_empty_zero (n : Nat) :
    Not (HasIntGapLe (EmptyCollection.emptyCollection : Set (Fin n -> Rat)) 0) := by
  intro h
  cases h with | intro m hm => cases hm with | intro c hc => cases hc with | intro I hI =>
    cases hI with | intro J hJ => cases hJ with | intro delta hd =>
      have h2 := hd.2; rw [convexHull_empty] at h2
      have hmem : Membership.mem
          {x : Fin n -> Rat | forall k : Fin m, (delta k : Rat) <= signedNatForm (c k) (I k) (J k) x}
          (halfOnes n) := by
        intro k; rw [Nat.eq_zero_of_le_zero (hd.1 k).2, Nat.cast_zero]
        unfold signedNatForm signedForm halfOnes
        have s1 : (0 : Rat) <= Finset.sum (I k) (fun i => (c k i : Rat) * (1 / 2 : Rat)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have s2 : (0 : Rat) <= Finset.sum (J k) (fun j => (c k j : Rat) * (1 - (1 / 2 : Rat))) :=
          Finset.sum_nonneg fun j _ => by linarith [(Nat.cast_nonneg (c k j) : (0 : Rat) <= (c k j : Rat))]
        linarith
      rw [<- h2] at hmem; exact hmem

/-- The empty subset satisfies `HasGapLe empty 1` for every `n : Nat`. -/
theorem hasGapLe_empty_one (n : Nat) :
    HasGapLe (EmptyCollection.emptyCollection : Set (Fin n -> Rat)) 1 := by
  cases n with
  | zero =>
    refine Exists.intro 1 (Exists.intro (fun _ _ => 0) (Exists.intro (fun _ => EmptyCollection.emptyCollection)
      (Exists.intro (fun _ => EmptyCollection.emptyCollection) (Exists.intro (fun _ => 1) (And.intro
        (fun _ => And.intro (Finset.disjoint_empty_left _) (And.intro (le_refl 1) (Or.inr (And.intro rfl rfl)))) ?_)))))
    rw [convexHull_empty]; ext x; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
    intro hx; have h0 := hx 0; unfold signedNatForm signedForm at h0; simp at h0
    norm_num at h0
  | succ n' =>
    let z0 : Fin (n' + 1) := Fin.mk 0 (Nat.zero_lt_succ n')
    have hsp0 : IsZeroOneSpanned (fun _ : Fin (n' + 1) => 1) {z0} EmptyCollection.emptyCollection 1 := by
      have hne : Ne (signedNormal (fun _ : Fin (n' + 1) => ((1 : Nat) : Rat))
          EmptyCollection.emptyCollection {z0}) 0 := by
        intro h0; have h := congrFun h0 z0; unfold signedNormal at h; simp at h
      simpa using isZeroOneSpanned_swap (Finset.disjoint_empty_left {z0}) (by simp) (isZeroOneSpanned_box_one z0) hne
    have hsp1 : IsZeroOneSpanned (fun _ : Fin (n' + 1) => 1) EmptyCollection.emptyCollection {z0} 1 := by
      have hne : Ne (signedNormal (fun _ : Fin (n' + 1) => ((1 : Nat) : Rat))
          {z0} EmptyCollection.emptyCollection) 0 := by
        intro h0; have h := congrFun h0 z0; unfold signedNormal at h; simp at h
      simpa using isZeroOneSpanned_swap (Finset.disjoint_empty_right {z0}) (by simp) (isZeroOneSpanned_box_zero z0) hne
    let I : Fin 2 -> Finset (Fin (n' + 1)) := fun k => if k.1 = 0 then {z0} else EmptyCollection.emptyCollection
    let J : Fin 2 -> Finset (Fin (n' + 1)) := fun k => if k.1 = 0 then EmptyCollection.emptyCollection else {z0}
    refine Exists.intro 2 (Exists.intro (fun _ _ => 1) (Exists.intro I (Exists.intro J (Exists.intro (fun _ => 1)
      (And.intro ?_ ?_)))))
    . intro k; dsimp only [I, J]; by_cases hk : k.1 = 0
      . simp only [hk, ite_true]; exact And.intro (Finset.disjoint_empty_right _) (And.intro (le_refl 1) hsp0)
      . simp only [hk, ite_false]; exact And.intro (Finset.disjoint_empty_left _) (And.intro (le_refl 1) hsp1)
    . rw [convexHull_empty]; ext x; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
      intro hx
      have h0 := hx (Fin.mk 0 (by omega))
      have h1 := hx (Fin.mk 1 (by omega))
      dsimp only [I, J] at h0 h1; unfold signedNatForm signedForm at h0 h1
      simp at h0 h1
      linarith

/-- The gap of the empty subset is `1` for every `n : Nat`. -/
theorem gap_empty (n : Nat) : gap (EmptyCollection.emptyCollection : Set (Fin n -> Rat)) = 1 := by
  have hle1 : gap (EmptyCollection.emptyCollection : Set (Fin n -> Rat)) <= 1 :=
    Nat.sInf_le (hasGapLe_empty_one n)
  apply le_antisymm hle1
  by_contra hlt
  have h0 : gap (EmptyCollection.emptyCollection : Set (Fin n -> Rat)) = 0 := by omega
  have hmem : HasGapLe (EmptyCollection.emptyCollection : Set (Fin n -> Rat)) 0 := by
    rw [<- h0]
    exact Nat.sInf_mem (s := {D : Nat | HasGapLe EmptyCollection.emptyCollection D})
      (Exists.intro 1 (hasGapLe_empty_one n))
  exact not_hasIntGapLe_empty_zero n (hasIntGapLe_of_hasGapLe hmem)

/-- `HasGapLe` is preserved by `flipVec K`. -/
theorem hasGapLe_flipVec_imp {n : Nat} (K : Finset (Fin n)) {S : Set (Fin n -> Rat)} {D : Nat}
    (hD : HasGapLe S D) : HasGapLe (flipVec K '' S) D := by
  cases hD with | intro m hm => cases hm with | intro c hc => cases hc with | intro I hI =>
    cases hI with | intro J hJ => cases hJ with | intro delta hd =>
      let I' : Fin m -> Finset (Fin n) := fun k => Union.union (I k \ K) (Inter.inter (J k) K)
      let J' : Fin m -> Finset (Fin n) := fun k => Union.union (J k \ K) (Inter.inter (I k) K)
      refine Exists.intro m (Exists.intro c (Exists.intro I' (Exists.intro J' (Exists.intro delta
        (And.intro (fun k => And.intro (disjoint_flip_parts (hd.1 k).1)
          (And.intro (hd.1 k).2.1 (isZeroOneSpanned_flipVec K (c k) (hd.1 k).1 (delta k) (hd.1 k).2.2))) ?_)))))
      rw [<- flipVec_convexHull, hd.2]; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      . intro hx k
        cases hx with | intro y hy =>
          rw [<- hy.2]
          have hflip := signedNatForm_flipVec K (c k) (hd.1 k).1 (flipVec K y)
          rw [flipVec_involutive] at hflip; rw [<- hflip]; exact hy.1 k
      . intro hx
        refine Exists.intro (flipVec K x) (And.intro (fun k => ?_) (flipVec_involutive K x))
        rw [signedNatForm_flipVec K (c k) (hd.1 k).1 x]; exact hx k

/-- `gap` is invariant under coordinate flips `flipVec K`. -/
theorem gap_flipVec {n : Nat} (K : Finset (Fin n)) (S : Set (Fin n -> Rat)) :
    gap (flipVec K '' S) = gap S := by
  unfold gap
  have heq : {D : Nat | HasGapLe (flipVec K '' S) D} = {D : Nat | HasGapLe S D} := by
    ext D; exact Iff.intro
      (fun h => by have h2 := hasGapLe_flipVec_imp K h; rw [flipVec_image_involutive] at h2; exact h2)
      (hasGapLe_flipVec_imp K)
  rw [heq]

/-- Full-dimensionality of a subset `T` of `Rat^n`: no nontrivial affine equation vanishes on `T`. -/
def IsFullDim {n : Nat} (T : Set (Fin n -> Rat)) : Prop :=
  forall (u : Fin n -> Rat) (v : Rat),
    (forall x, Membership.mem T x -> dotProduct u x = v) -> u = 0 /\ v = 0

/-- The full cube vertex family `{0, 1}^n` is full-dimensional. -/
theorem isFullDim_cubeVertices (n : Nat) : IsFullDim (cubeVertices n) := by
  intro u v huv
  have hv0 : v = 0 := by have h := huv 0 (fun _ => Or.inl rfl); simpa using h.symm
  refine And.intro ?_ hv0; funext j
  let ej : Fin n -> Rat := fun i => if i = j then 1 else 0
  have hej : Membership.mem (cubeVertices n) ej := fun i => by
    dsimp only [ej]; by_cases h : i = j
    . simp only [h, ite_true]; exact Or.inr rfl
    . simp only [h, ite_false]; exact Or.inl rfl
  have h := huv ej hej; rw [hv0] at h
  have hd : dotProduct u ej = u j := by
    unfold dotProduct; dsimp only [ej]; rw [Finset.sum_eq_single j]
    . simp
    . intro i _ hij; simp [hij]
    . intro hm; exact absurd (Finset.mem_univ j) hm
  rw [hd] at h; exact h

/-- Every subset `S` of `cubeVertices n` has a rational polyhedron as its convex hull. -/
theorem isRationalPolyhedron_convexHull_of_subset_cubeVertices {n : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) : IsRationalPolyhedron (convexHull Rat S) := by
  classical
  let F : Finset (Fin n -> Bool) := Finset.univ.filter fun b => Membership.mem S (boolToRat b)
  let e : Equiv (Fin F.card) {b : Fin n -> Bool // Membership.mem F b} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let xs : Fin F.card -> Fin n -> Rat := fun r => boolToRat (e r).1
  have hrange : Set.range xs = S := by
    ext x; constructor
    . intro hx; cases hx with | intro r hr => rw [<- hr]; exact (Finset.mem_filter.mp (e r).2).2
    . intro hx; cases exists_boolToRat_of_mem_cubeVertices (hS hx) with
      | intro b hb =>
        have hbF : Membership.mem F b := Finset.mem_filter.mpr (And.intro (Finset.mem_univ b) (by rw [hb]; exact hx))
        exact Exists.intro (e.symm (Subtype.mk b hbF)) (by dsimp only [xs]; rw [Equiv.apply_symm_apply]; exact hb)
  let psi : Nat := max n (Finset.univ.sup fun r : Fin F.card => vecBitSize (xs r))
  have hsch := schrijver_vrep_to_hrep_bitSize_bound xs (Fin.elim0 : Fin 0 -> Fin n -> Rat) psi
    (le_max_left _ _)
    (fun r => le_trans (Finset.le_sup (f := fun r : Fin F.card => vecBitSize (xs r)) (Finset.mem_univ r))
      (le_max_right _ _))
    (fun j => j.elim0)
  have hcone0 : (PointedCone.hull Rat (Set.range (Fin.elim0 : Fin 0 -> Fin n -> Rat)) : Set (Fin n -> Rat)) = {0} := by
    rw [Set.range_eq_empty]; ext z; simp [PointedCone.hull]
  have hPeq : convexHull Rat (Set.range xs) +
      (PointedCone.hull Rat (Set.range (Fin.elim0 : Fin 0 -> Fin n -> Rat)) : Set (Fin n -> Rat)) =
      convexHull Rat S := by simp [hrange]
  rw [<- hPeq]; exact hsch.1

/-- Uniform positive rational scaling helper over a finite index family. -/
theorem exists_pos_mul_abs_le {iota : Type} (F : Finset iota) (g p : iota -> Rat)
    (hg : forall x, Membership.mem F x -> 0 < g x) :
    exists eps : Rat, 0 < eps /\ forall x, Membership.mem F x -> eps * |p x| <= g x := by
  classical
  let B : Rat := 1 + Finset.sum F (fun x => |p x|)
  have hB : 0 < B := by dsimp only [B]; linarith [Finset.sum_nonneg (s := F) fun x _ => abs_nonneg (p x)]
  by_cases hne : F.Nonempty
  . cases Finset.exists_min_image F g hne with
    | intro x0 hx0 =>
      have hg0 : 0 < g x0 := hg x0 hx0.1
      refine Exists.intro (g x0 / B) (And.intro (div_pos hg0 hB) fun x hx => ?_)
      have habs : |p x| <= B := by dsimp only [B]; linarith [Finset.single_le_sum (fun y _ => abs_nonneg (p y)) hx]
      have h1 : (g x0 / B) * |p x| <= (g x0 / B) * B := mul_le_mul_of_nonneg_left habs (le_of_lt (div_pos hg0 hB))
      have h2 : (g x0 / B) * B = g x0 := by field_simp [ne_of_gt hB]
      linarith [hx0.2 x hx]
  . exact Exists.intro 1 (And.intro zero_lt_one fun x hx => False.elim (hne (Exists.intro x hx)))

/-- Any irredundant row of an H-representation of a full-dimensional `0/1` polytope `conv(T)`
is `T`-spanned. -/
theorem irredundant_row_span_of_isFullDim {n m : Nat} {T : Set (Fin n -> Rat)}
    (hTsub : Set.Subset T (cubeVertices n)) (hTfull : IsFullDim T)
    (a : Fin m -> Fin n -> Rat) (b : Fin m -> Rat)
    (hconv : convexHull Rat T = {x : Fin n -> Rat | forall j : Fin m, b j <= dotProduct (a j) x})
    (i : Fin m) (ha_ne : Ne (a i) 0)
    (hirred : exists z : Fin n -> Rat,
      (forall j : Fin m, Ne j i -> b j <= dotProduct (a j) z) /\ dotProduct (a i) z < b i) :
    forall (u : Fin n -> Rat) (v : Rat),
      (forall x, Membership.mem T x -> dotProduct (a i) x = b i -> dotProduct u x = v) ->
      exists t : Rat, u = HSMul.hSMul t (a i) /\ v = t * b i := by
  classical
  let F : Finset (Fin n -> Bool) := Finset.univ.filter fun w => Membership.mem T (boolToRat w)
  have hTne : T.Nonempty := by
    by_contra hemp; have h0 := hTfull 0 1 (fun x hx => False.elim (hemp (Exists.intro x hx))); norm_num at h0
  have hFne : F.Nonempty := by
    cases hTne with | intro x hx => cases exists_boolToRat_of_mem_cubeVertices (hTsub hx) with
      | intro w hw =>
        exact Exists.intro w (Finset.mem_filter.mpr (And.intro (Finset.mem_univ w) (by rw [hw]; exact hx)))
  have hFpos : (0 : Rat) < (F.card : Rat) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  let xInt : Fin n -> Rat := Finset.centerMass F (fun _ => (1 : Rat)) boolToRat
  have hxInt_mem : Membership.mem (convexHull Rat T) xInt := by
    apply (convex_convexHull Rat T).centerMass_mem (fun _ _ => by norm_num)
    . rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hFpos
    . intro w hw; exact subset_convexHull Rat T (Finset.mem_filter.mp hw).2
  have hxInt_dot : forall c : Fin n -> Rat,
      (F.card : Rat) * dotProduct c xInt = Finset.sum F (fun w => dotProduct c (boolToRat w)) := by
    intro c
    have hx_eq : xInt = HSMul.hSMul (1 / (F.card : Rat)) (Finset.sum F boolToRat) := by
      dsimp only [xInt]; unfold Finset.centerMass
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_div]; simp only [one_smul]
    rw [hx_eq, dotProduct_smul, smul_eq_mul]
    have hmul : (F.card : Rat) * ((1 / (F.card : Rat)) * dotProduct c (Finset.sum F boolToRat)) =
        dotProduct c (Finset.sum F boolToRat) := by field_simp [ne_of_gt hFpos]
    rw [hmul]; unfold dotProduct; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => by rw [Finset.sum_apply, Finset.mul_sum]
  have hxInt_strict : forall j : Fin m, Ne (a j) 0 -> b j < dotProduct (a j) xInt := by
    intro j haj
    have hex : exists x0, Membership.mem T x0 /\ Ne (dotProduct (a j) x0) (b j) := by
      by_contra hall
      exact haj (hTfull (a j) (b j) (fun x hx => by by_contra hne; exact hall (Exists.intro x (And.intro hx hne)))).1
    cases hex with | intro x0 hx0 =>
      have hge_all : forall w, Membership.mem F w -> b j <= dotProduct (a j) (boolToRat w) := fun w hw => by
        have hm := subset_convexHull Rat T (Finset.mem_filter.mp hw).2; rw [hconv] at hm; exact hm j
      cases exists_boolToRat_of_mem_cubeVertices (hTsub hx0.1) with | intro w0 hw0 =>
        have hw0F : Membership.mem F w0 :=
          Finset.mem_filter.mpr (And.intro (Finset.mem_univ w0) (by rw [hw0]; exact hx0.1))
        have hgt0 : b j < dotProduct (a j) (boolToRat w0) :=
          lt_of_le_of_ne (hge_all w0 hw0F) (by rw [hw0]; exact Ne.symm hx0.2)
        have hsum_gt : (F.card : Rat) * b j < Finset.sum F (fun w => dotProduct (a j) (boolToRat w)) := by
          rw [<- (by rw [Finset.sum_const, nsmul_eq_mul] : Finset.sum F (fun _ => b j) = (F.card : Rat) * b j)]
          exact Finset.sum_lt_sum hge_all (Exists.intro w0 (And.intro hw0F hgt0))
        rw [<- hxInt_dot (a j)] at hsum_gt; nlinarith
  cases hirred with | intro z hz =>
    have hai_gt : b i < dotProduct (a i) xInt := hxInt_strict i ha_ne
    have hden_pos : 0 < dotProduct (a i) xInt - dotProduct (a i) z := by linarith [hz.2]
    let tStar : Rat := (dotProduct (a i) xInt - b i) / (dotProduct (a i) xInt - dotProduct (a i) z)
    have htStar_pos : 0 < tStar := div_pos (by linarith) hden_pos
    have htStar_lt1 : tStar < 1 := (div_lt_one hden_pos).mpr (by linarith [hz.2])
    let xStar : Fin n -> Rat := HSMul.hSMul (1 - tStar) xInt + HSMul.hSMul tStar z
    have hdot_xStar : forall c : Fin n -> Rat,
        dotProduct c xStar = (1 - tStar) * dotProduct c xInt + tStar * dotProduct c z := fun c => by
      dsimp only [xStar]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hxStar_eq : dotProduct (a i) xStar = b i := by
      rw [hdot_xStar]; dsimp only [tStar]; have hne := ne_of_gt hden_pos; field_simp [hne]; ring
    have hxStar_strict : forall j : Fin m, Ne j i -> Ne (a j) 0 -> b j < dotProduct (a j) xStar := fun j hji haj => by
      rw [hdot_xStar]; have := hxInt_strict j haj; have := hz.1 j hji; nlinarith
    have hxStar_zero : forall j : Fin m, a j = 0 -> b j <= 0 := fun j haj => by
      have hm := hxInt_mem; rw [hconv] at hm; have hj := hm j; rw [haj, zero_dotProduct] at hj; exact hj
    intro u v huv
    let Fpos := F.filter fun w => b i < dotProduct (a i) (boolToRat w)
    cases exists_pos_mul_abs_le Fpos (fun w => dotProduct (a i) (boolToRat w) - b i)
        (fun w => dotProduct u (boolToRat w) - v)
        (fun w hw => by linarith [(Finset.mem_filter.mp hw).2]) with
    | intro eps heps =>
      have hpert_T : forall x, Membership.mem T x ->
          b i + eps * v <= dotProduct (a i + HSMul.hSMul eps u) x /\
          b i - eps * v <= dotProduct (a i - HSMul.hSMul eps u) x := by
        intro x hx; cases exists_boolToRat_of_mem_cubeVertices (hTsub hx) with
        | intro w hw =>
          rw [<- hw] at hx; rw [<- hw]
          have hwF : Membership.mem F w := Finset.mem_filter.mpr (And.intro (Finset.mem_univ w) hx)
          have hge_w : b i <= dotProduct (a i) (boolToRat w) := by
            have hm := subset_convexHull Rat T hx; rw [hconv] at hm; exact hm i
          rw [add_dotProduct, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
          by_cases heq : dotProduct (a i) (boolToRat w) = b i
          . have huw := huv _ hx heq
            rw [heq, huw]; exact And.intro (by linarith) (by linarith)
          . have hwP : Membership.mem Fpos w :=
              Finset.mem_filter.mpr (And.intro hwF (lt_of_le_of_ne hge_w (Ne.symm heq)))
            have hmul := heps.2 w hwP
            have hneg := neg_abs_le (dotProduct u (boolToRat w) - v)
            have hpos := le_abs_self (dotProduct u (boolToRat w) - v)
            exact And.intro (by nlinarith [heps.1]) (by nlinarith [heps.1])
      have hpert_conv : forall y, Membership.mem (convexHull Rat T) y ->
          b i + eps * v <= dotProduct (a i + HSMul.hSMul eps u) y /\
          b i - eps * v <= dotProduct (a i - HSMul.hSMul eps u) y := fun y hy =>
        And.intro
          (convexHull_min (fun x hx => (hpert_T x hx).1) (convex_halfspace_ge _ _) hy)
          (convexHull_min (fun x hx => (hpert_T x hx).2) (convex_halfspace_ge _ _) hy)
      have hxStar_mem : Membership.mem (convexHull Rat T) xStar := by
        rw [hconv]; intro j; by_cases hji : j = i
        . subst hji; rw [hxStar_eq]
        . by_cases haj : a j = 0
          . rw [haj, zero_dotProduct]; exact hxStar_zero j haj
          . exact le_of_lt (hxStar_strict j hji haj)
      have huxStar : dotProduct u xStar = v := by
        have hpm := hpert_conv xStar hxStar_mem
        rw [add_dotProduct, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, hxStar_eq] at hpm
        nlinarith [heps.1]
      have horth : forall w : Fin n -> Rat, dotProduct (a i) w = 0 -> dotProduct u w = 0 := by
        intro w hw
        let Jact := Finset.univ.filter fun j : Fin m => Ne j i /\ Ne (a j) 0
        cases exists_pos_mul_abs_le Jact (fun j => dotProduct (a j) xStar - b j)
            (fun j => dotProduct (a j) w)
            (fun j hj => by have hp := (Finset.mem_filter.mp hj).2; linarith [hxStar_strict j hp.1 hp.2]) with
        | intro del hdel =>
          have hplus_mem : Membership.mem (convexHull Rat T) (xStar + HSMul.hSMul del w) := by
            rw [hconv]; intro j
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
            by_cases hji : j = i
            . subst hji; rw [hxStar_eq, hw, mul_zero, add_zero]
            . by_cases haj : a j = 0
              . rw [haj, zero_dotProduct, zero_dotProduct, mul_zero, add_zero]; exact hxStar_zero j haj
              . have hmul := hdel.2 j (Finset.mem_filter.mpr (And.intro (Finset.mem_univ j) (And.intro hji haj)))
                have hneg := neg_abs_le (dotProduct (a j) w); nlinarith [hdel.1]
          have hpm := hpert_conv _ hplus_mem
          have h1 := hpm.1
          have h2 := hpm.2
          have ha_plus : dotProduct (a i) (xStar + HSMul.hSMul del w) = b i := by
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxStar_eq, hw, mul_zero, add_zero]
          have hu_plus : dotProduct u (xStar + HSMul.hSMul del w) = v + del * dotProduct u w := by
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul, huxStar]
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul, ha_plus, hu_plus] at h1
          rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ha_plus, hu_plus] at h2
          have h0 : eps * (del * dotProduct u w) = 0 := by linarith
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt heps.1))).resolve_left (ne_of_gt hdel.1)
      have hex_k : exists k0 : Fin n, Ne (a i k0) 0 := by
        by_contra hall; apply ha_ne; funext k; by_contra hne; exact hall (Exists.intro k hne)
      cases hex_k with | intro k0 hk0 =>
        let t : Rat := u k0 / a i k0
        have hu_eq : u = HSMul.hSMul t (a i) := by
          funext j; show u j = t * a i j
          by_cases hjk : j = k0
          . subst hjk; dsimp only [t]; field_simp [hk0]
          . let w : Fin n -> Rat := fun r => if r = j then a i k0 else if r = k0 then -a i j else 0
            have hpair_dot : forall c : Fin n -> Rat, dotProduct c w = c j * a i k0 - c k0 * a i j := fun c => by
              unfold dotProduct; dsimp only [w]
              have hsub : ({j, k0} : Finset (Fin n)).sum
                  (fun r => c r * (if r = j then a i k0 else if r = k0 then -a i j else 0)) =
                  Finset.sum Finset.univ
                    (fun r => c r * (if r = j then a i k0 else if r = k0 then -a i j else 0)) := by
                apply Finset.sum_subset (Finset.subset_univ _); intro r _ hnot
                have h1 : Not (r = j) := fun h => hnot (by rw [h]; exact Finset.mem_insert_self j {k0})
                have h2 : Not (r = k0) := fun h => hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
                simp [h1, h2]
              rw [<- hsub, Finset.sum_pair hjk]; simp [Ne.symm hjk]; ring
            have huw := horth w (by rw [hpair_dot]; ring)
            rw [hpair_dot] at huw; dsimp only [t]; field_simp [hk0]; linarith
        exact Exists.intro t (And.intro hu_eq (by rw [<- huxStar, hu_eq, smul_dotProduct, smul_eq_mul, hxStar_eq]))

/-- Strip redundant rows from any finite signed nonnegative-integer system while preserving the
solution family and keeping every remaining row both nonzero-normal and irredundant. -/
theorem strip_redundant_signed_rows {n : Nat} :
    forall (m : Nat) (c : Fin m -> Fin n -> Nat) (I J : Fin m -> Finset (Fin n))
      (delta : Fin m -> Nat) (P : Set (Fin n -> Rat)),
      P.Nonempty -> (forall k, Disjoint (I k) (J k)) ->
      P = {x : Fin n -> Rat | forall k : Fin m, (delta k : Rat) <= signedNatForm (c k) (I k) (J k) x} ->
      exists (m' : Nat) (idx : Fin m' -> Fin m),
        P = {x : Fin n -> Rat | forall k : Fin m',
          (delta (idx k) : Rat) <= signedNatForm (c (idx k)) (I (idx k)) (J (idx k)) x} /\
        forall k : Fin m',
          Ne (signedNormal (fun i => (c (idx k) i : Rat)) (I (idx k)) (J (idx k))) 0 /\
          exists z : Fin n -> Rat,
            (forall r : Fin m', Ne r k ->
              (delta (idx r) : Rat) <= signedNatForm (c (idx r)) (I (idx r)) (J (idx r)) z) /\
            signedNatForm (c (idx k)) (I (idx k)) (J (idx k)) z < (delta (idx k) : Rat) := by
  intro m; induction m with
  | zero => intro c I J delta P _ _ hP; exact Exists.intro 0 (Exists.intro id (And.intro hP (fun k => k.elim0)))
  | succ m ih =>
    intro c I J delta P hPne hdisj hP
    by_cases hall : forall k : Fin (m + 1), exists z : Fin n -> Rat,
        (forall r : Fin (m + 1), Ne r k -> (delta r : Rat) <= signedNatForm (c r) (I r) (J r) z) /\
        signedNatForm (c k) (I k) (J k) z < (delta k : Rat)
    . refine Exists.intro (m + 1) (Exists.intro id (And.intro hP fun k => And.intro ?_ (hall k)))
      intro ha0; cases hPne with | intro x0 hx0 => cases hall k with | intro z hz =>
        rw [hP] at hx0
        have ha0' : signedNormal (fun i => (c k i : Rat)) (I k) (J k) = 0 := ha0
        have h1 := (signedForm_ge_iff (fun i => (c k i : Rat)) (hdisj k) (delta k : Rat) x0).mp (hx0 k)
        have h2 := signedForm_eq_dotProduct_add (fun i => (c k i : Rat)) (hdisj k) z
        rw [ha0', zero_dotProduct] at h1 h2; unfold signedRhs at h1; unfold signedNatForm at hz; linarith [hz.2]
    . have hex_red : exists k0 : Fin (m + 1), forall z : Fin n -> Rat,
          (forall r : Fin (m + 1), Ne r k0 -> (delta r : Rat) <= signedNatForm (c r) (I r) (J r) z) ->
          (delta k0 : Rat) <= signedNatForm (c k0) (I k0) (J k0) z := by
        by_contra hno; apply hall; intro k; by_contra hnok; apply hno
        exact Exists.intro k fun z hz => by
          by_contra hlt; exact hnok (Exists.intro z (And.intro hz (lt_of_not_ge hlt)))
      cases hex_red with | intro k0 hk0 =>
        let emb : Fin m -> Fin (m + 1) := k0.succAbove
        have hP' : P = {x : Fin n -> Rat | forall r : Fin m,
            (delta (emb r) : Rat) <= signedNatForm (c (emb r)) (I (emb r)) (J (emb r)) x} := by
          rw [hP]; ext x; simp only [Set.mem_ofPred_eq]; constructor
          . intro hx r; exact hx (emb r)
          . intro hx k; by_cases hkeq : k = k0
            . subst hkeq; exact hk0 x fun r hr => by
                cases Fin.exists_succAbove_eq hr with | intro r' hr' => rw [<- hr']; exact hx r'
            . cases Fin.exists_succAbove_eq hkeq with | intro r' hr' => rw [<- hr']; exact hx r'
        cases ih (fun r => c (emb r)) (fun r => I (emb r)) (fun r => J (emb r)) (fun r => delta (emb r))
            P hPne (fun r => hdisj (emb r)) hP' with
        | intro m' hm' => cases hm' with | intro idx hidx =>
            exact Exists.intro m' (Exists.intro (fun r => emb (idx r)) hidx)

/-- Rewrite an arbitrary integer H-representation `{x | forall i, b i <= A i . x}` of a nonempty
`0/1`-polytope `conv(S)` into a signed nonnegative-integer system with all `delta <= n * ||A||_inf`. -/
theorem signed_hrep_of_int_hrep {n m : Nat} {S : Set (Fin n -> Rat)}
    (hSsub : Set.Subset S (cubeVertices n)) (hSne : S.Nonempty)
    (A : Matrix (Fin m) (Fin n) Int) (b : Fin m -> Int)
    (hconv : convexHull Rat S =
      {x : Fin n -> Rat | forall i : Fin m, (b i : Rat) <= dotProduct (intVecToRat (A i)) x}) :
    HasIntGapLe S (n * matLinfNormInt A) := by
  classical
  let rowI : Fin m -> Finset (Fin n) := fun i => Finset.univ.filter fun j : Fin n => 0 < A i j
  let rowJ : Fin m -> Finset (Fin n) := fun i => Finset.univ.filter fun j : Fin n => A i j < 0
  let rowC : Fin m -> Fin n -> Nat := fun i j => (A i j).natAbs
  let rowRhs : Fin m -> Int := fun i => b i + Finset.sum (rowJ i) (fun j => (rowC i j : Int))
  have hrow_disj : forall i, Disjoint (rowI i) (rowJ i) := fun i =>
    Finset.disjoint_left.mpr fun j h1 h2 => by
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      omega
  have hrow_norm : forall i, signedNormal (fun j => (rowC i j : Rat)) (rowI i) (rowJ i) = intVecToRat (A i) := by
    intro i; funext j; unfold signedNormal intVecToRat; dsimp only [rowI, rowJ, rowC]
    by_cases hp : 0 < A i j
    . simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp, ite_true]
      have hZ : ((A i j).natAbs : Int) = A i j := by omega
      rw [<- Int.cast_natCast, hZ]
    . by_cases hn : A i j < 0
      . simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp, hn, ite_false, ite_true]
        have hZ : -((A i j).natAbs : Int) = A i j := by omega
        exact_mod_cast hZ
      . have h0 : A i j = 0 := by omega
        simp [h0]
  have hrow_form : forall i x,
      signedNatForm (rowC i) (rowI i) (rowJ i) x =
        dotProduct (intVecToRat (A i)) x + Finset.sum (rowJ i) (fun j => (rowC i j : Rat)) := fun i x => by
    rw [signedNatForm, signedForm_eq_dotProduct_add _ (hrow_disj i), hrow_norm]
  let M : Nat := (n + n) + m
  let cAll : Fin M -> Fin n -> Nat := fun k =>
    if h1 : k.1 < n + n then fun _ => 1
    else let i : Fin m := Fin.mk (k.1 - (n + n)) (by have := k.2; omega)
      if 0 <= rowRhs i then rowC i else fun _ => 0
  let IAll : Fin M -> Finset (Fin n) := fun k =>
    if h1 : k.1 < n then {Fin.mk k.1 h1}
    else if h2 : k.1 < n + n then EmptyCollection.emptyCollection
    else let i : Fin m := Fin.mk (k.1 - (n + n)) (by have := k.2; omega)
      if 0 <= rowRhs i then rowI i else EmptyCollection.emptyCollection
  let JAll : Fin M -> Finset (Fin n) := fun k =>
    if h1 : k.1 < n then EmptyCollection.emptyCollection
    else if h2 : k.1 < n + n then {Fin.mk (k.1 - n) (by omega)}
    else let i : Fin m := Fin.mk (k.1 - (n + n)) (by have := k.2; omega)
      if 0 <= rowRhs i then rowJ i else EmptyCollection.emptyCollection
  let dAll : Fin M -> Nat := fun k =>
    if h1 : k.1 < n + n then 0
    else let i : Fin m := Fin.mk (k.1 - (n + n)) (by have := k.2; omega)
      if 0 <= rowRhs i then (rowRhs i).toNat else 0
  refine Exists.intro M (Exists.intro cAll (Exists.intro IAll (Exists.intro JAll (Exists.intro dAll
    (And.intro ?_ ?_)))))
  . intro k; dsimp only [IAll, JAll, dAll]
    by_cases h1 : k.1 < n
    . have h12 : k.1 < n + n := by omega
      simp only [h1, h12, dite_true]; exact And.intro (Finset.disjoint_empty_right _) (Nat.zero_le _)
    . by_cases h2 : k.1 < n + n
      . simp only [h1, h2, dite_false, dite_true]; exact And.intro (Finset.disjoint_empty_left _) (Nat.zero_le _)
      . simp only [h1, h2, dite_false]
        by_cases hr : 0 <= rowRhs (Fin.mk (k.1 - (n + n)) (by have := k.2; omega))
        . simp only [hr, ite_true]
          let i : Fin m := Fin.mk (k.1 - (n + n)) (by have := k.2; omega)
          refine And.intro (hrow_disj i) ?_
          cases hSne with | intro x0 hx0 =>
            have hx0_cv := subset_convexHull Rat S hx0; rw [hconv] at hx0_cv
            have hx0_cb := cubeVertices_subset_unitCube n (hSsub hx0)
            have hcastQ : ((rowRhs i).toNat : Rat) = (rowRhs i : Rat) := by exact_mod_cast Int.toNat_of_nonneg hr
            have hle_form : ((rowRhs i).toNat : Rat) <= signedNatForm (rowC i) (rowI i) (rowJ i) x0 := by
              rw [hcastQ, hrow_form]; dsimp only [rowRhs]; push_cast; linarith [hx0_cv i]
            have hform_le : signedNatForm (rowC i) (rowI i) (rowJ i) x0 <= ((n * matLinfNormInt A : Nat) : Rat) := by
              unfold signedNatForm signedForm
              have s1 : Finset.sum (rowI i) (fun j => (rowC i j : Rat) * x0 j) <=
                  Finset.sum (rowI i) (fun _ => (matLinfNormInt A : Rat)) := Finset.sum_le_sum fun j _ => by
                have hcb : (rowC i j : Rat) <= (matLinfNormInt A : Rat) := by
                  exact_mod_cast natAbs_le_matLinfNormInt A i j
                nlinarith [(hx0_cb j).1, (hx0_cb j).2]
              have s2 : Finset.sum (rowJ i) (fun j => (rowC i j : Rat) * (1 - x0 j)) <=
                  Finset.sum (rowJ i) (fun _ => (matLinfNormInt A : Rat)) := Finset.sum_le_sum fun j _ => by
                have hcb : (rowC i j : Rat) <= (matLinfNormInt A : Rat) := by
                  exact_mod_cast natAbs_le_matLinfNormInt A i j
                nlinarith [(hx0_cb j).1, (hx0_cb j).2]
              have hsc : (rowI i).card + (rowJ i).card <= n := by
                rw [<- Finset.card_union_of_disjoint (hrow_disj i)]
                simpa [Fintype.card_fin] using Finset.card_le_univ (Union.union (rowI i) (rowJ i))
              have hscQ : ((rowI i).card : Rat) + ((rowJ i).card : Rat) <= (n : Rat) := by exact_mod_cast hsc
              rw [Finset.sum_const, nsmul_eq_mul] at s1
              rw [Finset.sum_const, nsmul_eq_mul] at s2
              rw [Nat.cast_mul]
              nlinarith [(Nat.cast_nonneg (matLinfNormInt A) : (0 : Rat) <= _)]
            exact_mod_cast le_trans hle_form hform_le
        . simp only [hr, ite_false]; exact And.intro (Finset.disjoint_empty_left _) (Nat.zero_le _)
  . ext x; simp only [Set.mem_ofPred_eq]; constructor
    . intro hx k
      have hxc := convexHull_subset_unitCube (Set.Subset.trans hSsub (cubeVertices_subset_unitCube n)) hx
      rw [hconv] at hx; dsimp only [cAll, IAll, JAll, dAll]
      by_cases h1 : k.1 < n
      . have h12 : k.1 < n + n := by omega
        simp only [h1, h12, dite_true, signedNatForm, signedForm, Finset.sum_singleton,
          Finset.sum_empty, Nat.cast_zero, Nat.cast_one, one_mul, add_zero]; exact (hxc (Fin.mk k.1 h1)).1
      . by_cases h2 : k.1 < n + n
        . simp only [h1, h2, dite_false, dite_true, signedNatForm, signedForm, Finset.sum_singleton,
            Finset.sum_empty, Nat.cast_zero, Nat.cast_one, one_mul, zero_add]
          linarith [(hxc (Fin.mk (k.1 - n) (by omega))).2]
        . simp only [h1, h2, dite_false]
          by_cases hr : 0 <= rowRhs (Fin.mk (k.1 - (n + n)) (by have := k.2; omega))
          . simp only [hr, ite_true]
            let i : Fin m := Fin.mk (k.1 - (n + n)) (by have := k.2; omega)
            have hcastQ : ((rowRhs i).toNat : Rat) = (rowRhs i : Rat) := by exact_mod_cast Int.toNat_of_nonneg hr
            rw [hcastQ, hrow_form]; dsimp only [rowRhs]; push_cast; linarith [hx i]
          . simp only [hr, ite_false, signedNatForm, signedForm, Finset.sum_empty, Nat.cast_zero, add_zero, le_refl]
    . intro hx
      have hxc : Membership.mem (unitCube n) x := fun j => by
        have hjLt : j.1 < n := j.2
        have hlo := hx (Fin.mk j.1 (by omega))
        have hhi := hx (Fin.mk (n + j.1) (by omega))
        dsimp only [cAll, IAll, JAll, dAll] at hlo hhi
        have h12 : j.1 < n + n := by omega
        have h2a : Not (n + j.1 < n) := by omega
        have h2b : n + j.1 < n + n := by omega
        simp only [hjLt, h12, dite_true] at hlo
        unfold signedNatForm signedForm at hlo
        simp only [Finset.sum_singleton, Finset.sum_empty, Nat.cast_zero, Nat.cast_one, one_mul, add_zero] at hlo
        simp only [h2a, h2b, dite_false, dite_true] at hhi
        unfold signedNatForm signedForm at hhi
        simp only [Finset.sum_singleton, Finset.sum_empty, Nat.cast_zero, Nat.cast_one, one_mul, zero_add] at hhi
        have hj_eq : (Fin.mk (n + j.1 - n) (by omega) : Fin n) = j := Fin.ext (show n + j.1 - n = j.1 by omega)
        rw [hj_eq] at hhi; exact And.intro hlo (by linarith)
      rw [hconv]; intro i
      have hiLt : i.1 < m := i.2
      by_cases hr : 0 <= rowRhs i
      . have hk := hx (Fin.mk ((n + n) + i.1) (by omega))
        dsimp only [cAll, IAll, JAll, dAll] at hk
        have h1 : Not ((n + n) + i.1 < n) := by omega
        have h2 : Not ((n + n) + i.1 < n + n) := by omega
        have hi_eq : (Fin.mk ((n + n) + i.1 - (n + n)) (by omega) : Fin m) = i :=
          Fin.ext (show (n + n) + i.1 - (n + n) = i.1 by omega)
        simp only [h1, h2, dite_false, hi_eq, hr, ite_true] at hk
        have hcastQ : ((rowRhs i).toNat : Rat) = (rowRhs i : Rat) := by exact_mod_cast Int.toNat_of_nonneg hr
        rw [hcastQ, hrow_form] at hk; dsimp only [rowRhs] at hk; push_cast at hk; linarith
      . have hnn : (0 : Rat) <= signedNatForm (rowC i) (rowI i) (rowJ i) x := by
          unfold signedNatForm signedForm
          have s1 := Finset.sum_nonneg (s := rowI i) (f := fun j => (rowC i j : Rat) * x j)
            fun j _ => mul_nonneg (Nat.cast_nonneg _) (hxc j).1
          have s2 := Finset.sum_nonneg (s := rowJ i) (f := fun j => (rowC i j : Rat) * (1 - x j))
            fun j _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [(hxc j).2])
          linarith
        rw [hrow_form] at hnn
        have hr_neg : (rowRhs i : Rat) < 0 := by exact_mod_cast lt_of_not_ge hr
        dsimp only [rowRhs] at hr_neg; push_cast at hr_neg; linarith

/-- Every integer H-representation of a nonempty `0/1`-polytope `conv(S)` bounds `gapInt S <= n * ||A||_inf`. -/
theorem gapInt_le_mul_linf_of_int_hrep {n m : Nat} {S : Set (Fin n -> Rat)}
    (hSsub : Set.Subset S (cubeVertices n)) (hSne : S.Nonempty)
    (A : Matrix (Fin m) (Fin n) Int) (b : Fin m -> Int)
    (hconv : convexHull Rat S =
      {x : Fin n -> Rat | forall i : Fin m, (b i : Rat) <= dotProduct (intVecToRat (A i)) x}) :
    gapInt S <= n * matLinfNormInt A :=
  Nat.sInf_le (signed_hrep_of_int_hrep hSsub hSne A b hconv)

/-- For a full-dimensional subset `T` of `{0, 1}^n`, `HasIntGapLe T D` implies `HasGapLe T D`. -/
theorem hasGapLe_of_hasIntGapLe_isFullDim {n : Nat} {T : Set (Fin n -> Rat)}
    (hTsub : Set.Subset T (cubeVertices n)) (hTfull : IsFullDim T) {D : Nat}
    (hD : HasIntGapLe T D) : HasGapLe T D := by
  have hTne : T.Nonempty := by
    by_contra hemp; have h0 := hTfull 0 1 (fun x hx => False.elim (hemp (Exists.intro x hx))); norm_num at h0
  cases hD with | intro m hm => cases hm with | intro c hc => cases hc with | intro I hI =>
    cases hI with | intro J hJ => cases hJ with | intro delta hd =>
      cases hTne with | intro xT0 hxT0 =>
        cases strip_redundant_signed_rows m c I J delta (convexHull Rat T)
            (Exists.intro xT0 (subset_convexHull Rat T hxT0)) (fun k => (hd.1 k).1) hd.2 with
        | intro m' hm' => cases hm' with | intro idx hidx =>
          let c' : Fin m' -> Fin n -> Nat := fun k => c (idx k)
          let I' : Fin m' -> Finset (Fin n) := fun k => I (idx k)
          let J' : Fin m' -> Finset (Fin n) := fun k => J (idx k)
          let d' : Fin m' -> Nat := fun k => delta (idx k)
          have hconv_ab : convexHull Rat T = {x : Fin n -> Rat | forall k : Fin m',
              signedRhs (fun i => (c' k i : Rat)) (J' k) (d' k : Rat) <=
                dotProduct (signedNormal (fun i => (c' k i : Rat)) (I' k) (J' k)) x} := by
            rw [hidx.1]; ext x; simp only [Set.mem_ofPred_eq]
            exact forall_congr' fun k => signedForm_ge_iff _ (hd.1 (idx k)).1 (d' k : Rat) x
          refine Exists.intro m' (Exists.intro c' (Exists.intro I' (Exists.intro J' (Exists.intro d'
            (And.intro (fun k => And.intro (hd.1 (idx k)).1 (And.intro (hd.1 (idx k)).2 ?_)) hidx.1)))))
          left; refine And.intro (hidx.2 k).1 ?_
          have hirr_ab : exists z : Fin n -> Rat,
              (forall r : Fin m', Ne r k -> signedRhs (fun i => (c' r i : Rat)) (J' r) (d' r : Rat) <=
                dotProduct (signedNormal (fun i => (c' r i : Rat)) (I' r) (J' r)) z) /\
              dotProduct (signedNormal (fun i => (c' k i : Rat)) (I' k) (J' k)) z <
                signedRhs (fun i => (c' k i : Rat)) (J' k) (d' k : Rat) := by
            cases (hidx.2 k).2 with | intro z hz =>
              refine Exists.intro z (And.intro (fun r hr =>
                (signedForm_ge_iff _ (hd.1 (idx r)).1 (d' r : Rat) z).mp (hz.1 r hr)) ?_)
              have hfe := signedForm_eq_dotProduct_add (fun i => (c' k i : Rat)) (hd.1 (idx k)).1 z
              unfold signedNatForm at hz; unfold signedRhs; linarith [hz.2]
          have hsp := irredundant_row_span_of_isFullDim hTsub hTfull
            (fun r => signedNormal (fun i => (c' r i : Rat)) (I' r) (J' r))
            (fun r => signedRhs (fun i => (c' r i : Rat)) (J' r) (d' r : Rat)) hconv_ab k (hidx.2 k).1 hirr_ab
          exact fun u v huv => hsp u v (fun x hx hax => huv x (hTsub hx) hax)

/-- Constructive existence of a `0/1`-spanned H-representation for every subset `S` of `{0, 1}^n`. -/
theorem exists_zeroOneSpanned_hrep {n : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) : exists D : Nat, HasGapLe S D := by
  classical
  by_cases hSne : S.Nonempty
  . have hind : forall (rem : Nat) (T : Set (Fin n -> Rat)),
        Set.Subset T (cubeVertices n) -> T.Nonempty ->
        (Finset.univ.filter fun w : Fin n -> Bool => Not (Membership.mem T (boolToRat w))).card <= rem ->
        exists D : Nat, HasGapLe T D := by
      intro rem; induction rem with
      | zero =>
        intro T hTsub _ hcard
        have hemp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        have hTeq : T = cubeVertices n := Set.Subset.antisymm hTsub fun x hx => by
          cases exists_boolToRat_of_mem_cubeVertices hx with | intro w hw =>
            by_contra hnot
            have hm : Membership.mem
                (Finset.univ.filter fun b : Fin n -> Bool => Not (Membership.mem T (boolToRat b))) w :=
              Finset.mem_filter.mpr (And.intro (Finset.mem_univ w) (by rw [hw]; exact hnot))
            rw [hemp] at hm; exact Finset.notMem_empty w hm
        subst hTeq; exact Exists.intro 0 (hasGapLe_full_zero n)
      | succ rem ih =>
        intro T hTsub hTne hcard
        by_cases hfull : IsFullDim T
        . cases isRationalPolyhedron_int_ge_form (isRationalPolyhedron_convexHull_of_subset_cubeVertices hTsub) with
          | intro m hm => cases hm with | intro A hA => cases hA with | intro b hb =>
            exact Exists.intro (n * matLinfNormInt A)
              (hasGapLe_of_hasIntGapLe_isFullDim hTsub hfull (signed_hrep_of_int_hrep hTsub hTne A b hb))
        . have hex_uv : exists (u : Fin n -> Rat) (v : Rat),
              (forall x, Membership.mem T x -> dotProduct u x = v) /\
              exists y, Membership.mem (cubeVertices n) y /\ v < dotProduct u y := by
            have hex1 : exists (u : Fin n -> Rat) (v : Rat),
                (forall x, Membership.mem T x -> dotProduct u x = v) /\ Not (u = 0 /\ v = 0) := by
              by_contra hno; apply hfull; intro u v huv; by_contra hne
              exact hno (Exists.intro u (Exists.intro v (And.intro huv hne)))
            cases hex1 with | intro u hu => cases hu with | intro v hv =>
              have hex_y : exists y, Membership.mem (cubeVertices n) y /\ Ne (dotProduct u y) v := by
                by_contra hall
                exact hv.2 (isFullDim_cubeVertices n u v fun y hy => by
                  by_contra h; exact hall (Exists.intro y (And.intro hy h)))
              cases hex_y with | intro y hy =>
                rcases lt_or_gt_of_ne hy.2 with hlt | hgt
                . exact Exists.intro (-u) (Exists.intro (-v) (And.intro
                    (fun x hx => by rw [neg_dotProduct, hv.1 x hx])
                    (Exists.intro y (And.intro hy.1 (by rw [neg_dotProduct]; linarith)))))
                . exact Exists.intro u (Exists.intro v (And.intro hv.1 (Exists.intro y (And.intro hy.1 hgt))))
          cases hex_uv with | intro u hu => cases hu with | intro v hv => cases hv.2 with | intro y hy =>
            let T1 : Set (Fin n -> Rat) := insert y T
            have hT1sub : Set.Subset T1 (cubeVertices n) := fun x hx => by
              rcases hx with rfl | hxT
              . exact hy.1
              . exact hTsub hxT
            cases exists_boolToRat_of_mem_cubeVertices hy.1 with | intro wy hwy =>
              have hwy_m : Membership.mem
                  (Finset.univ.filter fun w : Fin n -> Bool => Not (Membership.mem T (boolToRat w))) wy :=
                Finset.mem_filter.mpr (And.intro (Finset.mem_univ wy)
                  (fun h => ne_of_gt hy.2 (hv.1 y (by rw [<- hwy]; exact h))))
              have hsub_m : LE.le
                  (Finset.univ.filter fun w : Fin n -> Bool => Not (Membership.mem T1 (boolToRat w)))
                  ((Finset.univ.filter fun w : Fin n -> Bool => Not (Membership.mem T (boolToRat w))).erase wy) := by
                intro w hw; have hnw := (Finset.mem_filter.mp hw).2
                have hneq : Ne w wy := fun heq => hnw (by rw [heq, hwy]; exact Or.inl rfl)
                exact Finset.mem_erase.mpr (And.intro hneq
                  (Finset.mem_filter.mpr (And.intro (Finset.mem_univ w) (fun h => hnw (Or.inr h)))))
              have hcard1 : (Finset.univ.filter fun w : Fin n -> Bool =>
                  Not (Membership.mem T1 (boolToRat w))).card <= rem := by
                have h1 := Finset.card_le_card hsub_m
                have h2 := Finset.card_erase_of_mem hwy_m
                have h3 := Finset.card_pos.mpr (Exists.intro wy hwy_m)
                omega
              cases ih T1 hT1sub (Exists.intro y (Or.inl rfl)) (by convert hcard1) with
              | intro D1 hD1 =>
                cases hD1 with | intro m1 hm1 => cases hm1 with | intro c1 hc1 => cases hc1 with | intro I1 hI1 =>
                  cases hI1 with | intro J1 hJ1 => cases hJ1 with | intro d1 hd1 =>
                    have hface : convexHull Rat T = Inter.inter (convexHull Rat T1) {x | dotProduct u x = v} := by
                      apply Set.Subset.antisymm
                      . exact fun x hx => And.intro (convexHull_mono (fun z hz => Or.inr hz) hx)
                          (convexHull_min hv.1 (convex_hyperplane_eq u v) hx)
                      . intro x hx
                        cases mem_convexHull_insert_decomp hTne y hx.1 with | intro s hs =>
                          cases hs.2 with | intro p hp =>
                            have hus : dotProduct u s = v := convexHull_min hv.1 (convex_hyperplane_eq u v) hs.1
                            have hux : dotProduct u x = v := hx.2
                            have hdot : p * dotProduct u y + (1 - p) * v = v := by
                              have hd := congrArg (dotProduct u) hp.2.2
                              rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
                                  hus, hux] at hd
                              exact hd.symm
                            have hp0 : p = 0 := by nlinarith [hy.2, hp.1]
                            have hxeq : x = s := by
                              have h := hp.2.2; rw [hp0, zero_smul, sub_zero, one_smul, zero_add] at h; exact h
                            rw [hxeq]; exact hs.1
                    have hu_ge : forall x, Membership.mem (convexHull Rat T1) x -> v <= dotProduct u x :=
                      convexHull_min
                        (fun z hz => by
                          rcases hz with rfl | hzT
                          . exact le_of_lt hy.2
                          . exact le_of_eq (hv.1 z hzT).symm)
                        (convex_halfspace_ge u v)
                    let A1 : Matrix (Fin m1) (Fin n) Rat :=
                      Matrix.of fun k => signedNormal (fun i => (c1 k i : Rat)) (I1 k) (J1 k)
                    let b1 : Fin m1 -> Rat := fun k => signedRhs (fun i => (c1 k i : Rat)) (J1 k) (d1 k : Rat)
                    have hconv1_ab : forall x, Membership.mem (convexHull Rat T1) x <->
                        forall k : Fin m1, b1 k <= dotProduct (A1 k) x := fun x => by
                      rw [hd1.2]; simp only [Set.mem_ofPred_eq]
                      exact forall_congr' fun k => signedForm_ge_iff _ (hd1.1 k).1 (d1 k : Rat) x
                    cases (farkas_affine_ge_iff A1 b1 u v
                        (Exists.intro y ((hconv1_ab y).mp (subset_convexHull Rat T1 (Or.inl rfl))))).mp
                        (fun x hx => hu_ge x ((hconv1_ab x).mpr hx)) with
                    | intro lam hlam =>
                      cases hTne with | intro x0 hx0 =>
                        have hx0_1 := (hconv1_ab x0).mp (subset_convexHull Rat T1 (Or.inr hx0))
                        have hlam_b : dotProduct lam b1 = v := by
                          have h1 : dotProduct lam (Matrix.mulVec A1 x0) = v := by
                            rw [<- dotProduct_transpose_mulVec, hlam.2.1, hv.1 x0 hx0]
                          have h2 : dotProduct lam b1 <= dotProduct lam (Matrix.mulVec A1 x0) :=
                            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hx0_1 k) (hlam.1 k)
                          linarith [hlam.2.2]
                        have htight : forall x, Membership.mem (convexHull Rat T1) x -> dotProduct u x = v ->
                            forall k : Fin m1, 0 < lam k -> dotProduct (A1 k) x = b1 k := by
                          intro x hx1 hux k hlk
                          have hxab := (hconv1_ab x).mp hx1
                          have hsum0 : Finset.sum Finset.univ
                              (fun q : Fin m1 => lam q * (dotProduct (A1 q) x - b1 q)) = 0 := by
                            have h1 : dotProduct lam (Matrix.mulVec A1 x) = v := by
                              rw [<- dotProduct_transpose_mulVec, hlam.2.1, hux]
                            have h2 : Finset.sum Finset.univ
                                (fun q : Fin m1 => lam q * (dotProduct (A1 q) x - b1 q)) =
                                dotProduct lam (Matrix.mulVec A1 x) - dotProduct lam b1 := by
                              change Finset.sum Finset.univ
                                  (fun q : Fin m1 => lam q * (dotProduct (A1 q) x - b1 q)) =
                                Finset.sum Finset.univ (fun q : Fin m1 => lam q * dotProduct (A1 q) x) -
                                Finset.sum Finset.univ (fun q : Fin m1 => lam q * b1 q)
                              rw [<- Finset.sum_sub_distrib]
                              exact Finset.sum_congr rfl fun q _ => by ring
                            rw [h2, h1, hlam_b, sub_self]
                          have hq0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
                            mul_nonneg (hlam.1 q) (by linarith [hxab q])).mp hsum0 k (Finset.mem_univ k)
                          linarith [(mul_eq_zero.mp hq0).resolve_left (ne_of_gt hlk)]
                        have hn_ne0 : Ne n 0 := fun hn0 => by
                          subst hn0; have heq : y = x0 := funext fun i => i.elim0
                          rw [heq, hv.1 x0 hx0] at hy; exact lt_irrefl _ hy.2
                        have hA1_ne0 : forall k : Fin m1, Ne (A1 k) 0 := fun k => by
                          rcases (hd1.1 k).2.2 with hsp | hz
                          . exact hsp.1
                          . exact absurd hz.1 hn_ne0
                        have hd1_le : forall k : Fin m1, 0 < lam k ->
                            d1 k <= Finset.sum (I1 k) (c1 k) + Finset.sum (J1 k) (c1 k) := by
                          intro k hlk
                          have heq := (signedForm_eq_iff (fun i => (c1 k i : Rat)) (hd1.1 k).1 (d1 k : Rat) x0).mpr
                            (htight x0 (subset_convexHull Rat T1 (Or.inr hx0)) (hv.1 x0 hx0) k hlk)
                          have hx0c := cubeVertices_subset_unitCube n (hTsub hx0)
                          have hleQ : (d1 k : Rat) <=
                              ((Finset.sum (I1 k) (c1 k) + Finset.sum (J1 k) (c1 k) : Nat) : Rat) := by
                            rw [<- heq, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]; unfold signedForm
                            have s1 : Finset.sum (I1 k) (fun i => (c1 k i : Rat) * x0 i) <=
                                Finset.sum (I1 k) (fun i => (c1 k i : Rat)) :=
                              Finset.sum_le_sum fun i _ => by
                                nlinarith [(hx0c i).2, (Nat.cast_nonneg (c1 k i) : (0 : Rat) <= _)]
                            have s2 : Finset.sum (J1 k) (fun j => (c1 k j : Rat) * (1 - x0 j)) <=
                                Finset.sum (J1 k) (fun j => (c1 k j : Rat)) :=
                              Finset.sum_le_sum fun j _ => by
                                nlinarith [(hx0c j).1, (Nat.cast_nonneg (c1 k j) : (0 : Rat) <= _)]
                            linarith
                          exact_mod_cast hleQ
                        let m2 : Nat := m1 + m1
                        let c2 : Fin m2 -> Fin n -> Nat := fun r =>
                          if h : r.1 < m1 then c1 (Fin.mk r.1 h) else c1 (Fin.mk (r.1 - m1) (by have := r.2; omega))
                        let I2 : Fin m2 -> Finset (Fin n) := fun r =>
                          if h : r.1 < m1 then I1 (Fin.mk r.1 h)
                          else let k : Fin m1 := Fin.mk (r.1 - m1) (by have := r.2; omega)
                            if 0 < lam k then J1 k else I1 k
                        let J2 : Fin m2 -> Finset (Fin n) := fun r =>
                          if h : r.1 < m1 then J1 (Fin.mk r.1 h)
                          else let k : Fin m1 := Fin.mk (r.1 - m1) (by have := r.2; omega)
                            if 0 < lam k then I1 k else J1 k
                        let d2 : Fin m2 -> Nat := fun r =>
                          if h : r.1 < m1 then d1 (Fin.mk r.1 h)
                          else let k : Fin m1 := Fin.mk (r.1 - m1) (by have := r.2; omega)
                            if 0 < lam k then Finset.sum (I1 k) (c1 k) + Finset.sum (J1 k) (c1 k) - d1 k else d1 k
                        refine Exists.intro (Finset.univ.sup d2) (Exists.intro m2 (Exists.intro c2
                          (Exists.intro I2 (Exists.intro J2 (Exists.intro d2 (And.intro ?_ ?_))))))
                        . intro r
                          have hdle : d2 r <= Finset.univ.sup d2 := Finset.le_sup (Finset.mem_univ r)
                          by_cases hr : r.1 < m1
                          . refine And.intro ?_ (And.intro hdle ?_)
                            . dsimp only [I2, J2]; simp only [hr, dite_true]; exact (hd1.1 _).1
                            . dsimp only [c2, I2, J2, d2]; simp only [hr, dite_true]; exact (hd1.1 _).2.2
                          . by_cases hlk : 0 < lam (Fin.mk (r.1 - m1) (by have := r.2; omega))
                            . refine And.intro ?_ (And.intro hdle ?_)
                              . dsimp only [I2, J2]; simp only [hr, dite_false, hlk, ite_true]
                                exact (hd1.1 _).1.symm
                              . dsimp only [c2, I2, J2, d2]; simp only [hr, dite_false, hlk, ite_true]
                                exact isZeroOneSpanned_swap (hd1.1 _).1 (hd1_le _ hlk) (hd1.1 _).2.2 (hA1_ne0 _)
                            . refine And.intro ?_ (And.intro hdle ?_)
                              . dsimp only [I2, J2]; simp only [hr, dite_false, hlk, ite_false]; exact (hd1.1 _).1
                              . dsimp only [c2, I2, J2, d2]; simp only [hr, dite_false, hlk, ite_false]
                                exact (hd1.1 _).2.2
                        . rw [hface]; ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
                          . intro hx r
                            have hx1' := hx.1; rw [hd1.2] at hx1'
                            dsimp only [c2, I2, J2, d2]; by_cases hr : r.1 < m1
                            . simp only [hr, dite_true]; exact hx1' (Fin.mk r.1 hr)
                            . simp only [hr, dite_false]
                              by_cases hlk : 0 < lam (Fin.mk (r.1 - m1) (by have := r.2; omega))
                              . simp only [hlk, ite_true]
                                let k : Fin m1 := Fin.mk (r.1 - m1) (by have := r.2; omega)
                                have hfe := (signedForm_eq_iff (fun i => (c1 k i : Rat)) (hd1.1 k).1 (d1 k : Rat) x).mpr
                                  (htight x hx.1 hx.2 k hlk)
                                have hrev := signedNatForm_add_swap (c1 k) (I1 k) (J1 k) x
                                rw [Nat.cast_sub (hd1_le k hlk)]
                                unfold signedNatForm; unfold signedNatForm at hrev
                                linarith
                              . simp only [hlk, ite_false]; exact hx1' (Fin.mk (r.1 - m1) (by have := r.2; omega))
                          . intro hx
                            have hx1 : Membership.mem (convexHull Rat T1) x := by
                              rw [hd1.2]; intro k
                              have hkLt : k.1 < m1 := k.2
                              have h := hx (Fin.mk k.1 (by omega))
                              dsimp only [c2, I2, J2, d2] at h; simp only [hkLt, dite_true] at h; exact h
                            refine And.intro hx1 (le_antisymm ?_ (hu_ge x hx1))
                            rw [<- hlam.2.1, dotProduct_transpose_mulVec, <- hlam_b]
                            apply Finset.sum_le_sum; intro k _
                            have hkLt : k.1 < m1 := k.2
                            by_cases hlk : 0 < lam k
                            . have h := hx (Fin.mk (m1 + k.1) (by omega))
                              dsimp only [c2, I2, J2, d2] at h
                              have hnot : Not (m1 + k.1 < m1) := by omega
                              have hkeq : (Fin.mk (m1 + k.1 - m1) (by omega) : Fin m1) = k :=
                                Fin.ext (show m1 + k.1 - m1 = k.1 by omega)
                              simp only [hnot, dite_false, hkeq, hlk, ite_true] at h
                              have hrev := signedNatForm_add_swap (c1 k) (I1 k) (J1 k) x
                              rw [Nat.cast_sub (hd1_le k hlk)] at h
                              have hfe := signedForm_eq_dotProduct_add (fun i => (c1 k i : Rat)) (hd1.1 k).1 x
                              have hAkx : dotProduct (A1 k) x <= b1 k := by
                                change dotProduct (signedNormal (fun i => (c1 k i : Rat)) (I1 k) (J1 k)) x <=
                                  signedRhs (fun i => (c1 k i : Rat)) (J1 k) (d1 k : Rat)
                                unfold signedRhs
                                have hrev' : signedNatForm (c1 k) (J1 k) (I1 k) x +
                                    signedForm (fun i => (c1 k i : Rat)) (I1 k) (J1 k) x =
                                    ((Finset.sum (I1 k) (c1 k) + Finset.sum (J1 k) (c1 k) : Nat) : Rat) := hrev
                                linarith
                              exact mul_le_mul_of_nonneg_left hAkx (le_of_lt hlk)
                            . have hl0 : lam k = 0 := le_antisymm (le_of_not_gt hlk) (hlam.1 k)
                              rw [hl0, zero_mul, zero_mul]
    have hcard_init : (Finset.univ.filter fun w : Fin n -> Bool =>
        Not (Membership.mem S (boolToRat w))).card <= 2 ^ n := by
      have h1 := Finset.card_le_univ (Finset.univ.filter fun w : Fin n -> Bool => Not (Membership.mem S (boolToRat w)))
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1
    exact hind (2 ^ n) S hS hSne hcard_init
  . rw [Set.not_nonempty_iff_eq_empty.mp hSne]; exact Exists.intro 1 (hasGapLe_empty_one n)

/-- `gap S` itself satisfies `HasGapLe S (gap S)` for every `S` subset of `{0, 1}^n`. -/
theorem hasGapLe_gap {n : Nat} {S : Set (Fin n -> Rat)} (hS : Set.Subset S (cubeVertices n)) :
    HasGapLe S (gap S) :=
  Nat.sInf_mem (s := {D : Nat | HasGapLe S D}) (exists_zeroOneSpanned_hrep hS)

/-- `HasGapLe S D` bounds `gap S <= D`. -/
theorem gap_le_of_hasGapLe {n : Nat} {S : Set (Fin n -> Rat)} {D : Nat} (h : HasGapLe S D) :
    gap S <= D := Nat.sInf_le h

/-- `gapInt S <= gap S` for every `S` subset of `{0, 1}^n`. -/
theorem gapInt_le_gap {n : Nat} {S : Set (Fin n -> Rat)} (hS : Set.Subset S (cubeVertices n)) :
    gapInt S <= gap S := Nat.sInf_le (hasIntGapLe_of_hasGapLe (hasGapLe_gap hS))

/-- For full-dimensional `0/1` polytopes, `gapInt T = gap T`. -/
theorem gapInt_eq_gap_of_isFullDim {n : Nat} {T : Set (Fin n -> Rat)}
    (hTsub : Set.Subset T (cubeVertices n)) (hTfull : IsFullDim T) : gapInt T = gap T := by
  apply le_antisymm (gapInt_le_gap hTsub)
  have hmem : HasIntGapLe T (gapInt T) :=
    Nat.sInf_mem (s := {D : Nat | HasIntGapLe T D})
      (Exists.intro (gap T) (hasIntGapLe_of_hasGapLe (hasGapLe_gap hTsub)))
  exact gap_le_of_hasGapLe (hasGapLe_of_hasIntGapLe_isFullDim hTsub hTfull hmem)

/-- Primitive-facet lower bound: any valid primitive `S`-spanned facet `(c0, I0, J0, delta0)`
with a strict interior point in `S` bounds `delta0 <= gapInt S`. -/
theorem signed_facet_delta_le_gapInt {n : Nat} {S : Set (Fin n -> Rat)}
    (hSsub : Set.Subset S (cubeVertices n))
    (c0 : Fin n -> Nat) {I0 J0 : Finset (Fin n)} (hdisj0 : Disjoint I0 J0) (delta0 : Nat)
    (ha0_ne : Ne (signedNormal (fun i => (c0 i : Rat)) I0 J0) 0)
    (hvalid : forall x, Membership.mem S x -> (delta0 : Rat) <= signedNatForm c0 I0 J0 x)
    (hspan : forall (u : Fin n -> Rat) (v : Rat),
      (forall x, Membership.mem S x ->
        dotProduct (signedNormal (fun i => (c0 i : Rat)) I0 J0) x =
          signedRhs (fun i => (c0 i : Rat)) J0 (delta0 : Rat) -> dotProduct u x = v) ->
      exists t : Rat, u = HSMul.hSMul t (signedNormal (fun i => (c0 i : Rat)) I0 J0) /\
        v = t * signedRhs (fun i => (c0 i : Rat)) J0 (delta0 : Rat))
    (hstrict : exists xIn, Membership.mem S xIn /\ (delta0 : Rat) < signedNatForm c0 I0 J0 xIn)
    (hprim : forall g : Nat, (forall i : Fin n, Dvd.dvd g (signedNormalInt c0 I0 J0 i).natAbs) -> g = 1) :
    delta0 <= gapInt S := by
  have hmem : HasIntGapLe S (gapInt S) :=
    Nat.sInf_mem (s := {D : Nat | HasIntGapLe S D})
      (Exists.intro (gap S) (hasIntGapLe_of_hasGapLe (hasGapLe_gap hSsub)))
  cases hmem with | intro m hm => cases hm with | intro c hc => cases hc with | intro I hI =>
    cases hI with | intro J hJ => cases hJ with | intro delta hd =>
      let a0 := signedNormal (fun i => (c0 i : Rat)) I0 J0
      let b0 := signedRhs (fun i => (c0 i : Rat)) J0 (delta0 : Rat)
      let A : Matrix (Fin m) (Fin n) Rat := Matrix.of fun k => signedNormal (fun i => (c k i : Rat)) (I k) (J k)
      let b : Fin m -> Rat := fun k => signedRhs (fun i => (c k i : Rat)) (J k) (delta k : Rat)
      have hconv_ab : forall x, Membership.mem (convexHull Rat S) x <->
          forall k : Fin m, b k <= dotProduct (A k) x := fun x => by
        rw [hd.2]; simp only [Set.mem_ofPred_eq]
        exact forall_congr' fun k => signedForm_ge_iff _ (hd.1 k).1 (delta k : Rat) x
      cases hstrict with | intro xIn hxIn =>
        have hvalid_cv : forall x, Membership.mem (convexHull Rat S) x -> b0 <= dotProduct a0 x :=
          convexHull_min (fun x hx => (signedForm_ge_iff _ hdisj0 (delta0 : Rat) x).mp (hvalid x hx))
            (convex_halfspace_ge a0 b0)
        cases (farkas_affine_ge_iff A b a0 b0
            (Exists.intro xIn ((hconv_ab xIn).mp (subset_convexHull Rat S hxIn.1)))).mp
            (fun x hx => hvalid_cv x ((hconv_ab x).mpr hx)) with
        | intro y hy =>
          have hex_tight : exists xT, Membership.mem S xT /\ dotProduct a0 xT = b0 := by
            by_contra hno
            cases hspan 0 1 (fun x hx hax => False.elim (hno (Exists.intro x (And.intro hx hax)))) with
            | intro t ht =>
              have ht0 : t = 0 := by
                by_contra hne; apply ha0_ne; funext i
                have hi := congrFun ht.1 i; change (0 : Rat) = t * a0 i at hi
                exact (mul_eq_zero.mp hi.symm).resolve_left hne
              rw [ht0, zero_mul] at ht; norm_num at ht
          cases hex_tight with | intro xT hxT =>
            have hyb_eq : dotProduct y b = b0 := by
              have h1 : dotProduct y (Matrix.mulVec A xT) = b0 := by
                rw [<- dotProduct_transpose_mulVec, hy.2.1, hxT.2]
              have h2 : dotProduct y b <= dotProduct y (Matrix.mulVec A xT) :=
                Finset.sum_le_sum fun k _ =>
                  mul_le_mul_of_nonneg_left ((hconv_ab xT).mp (subset_convexHull Rat S hxT.1) k) (hy.1 k)
              linarith [hy.2.2]
            have hex_k0 : exists k0 : Fin m, 0 < y k0 /\ Ne (A k0) 0 := by
              by_contra hall; apply ha0_ne
              have ha0_eq : a0 = Matrix.mulVec (Matrix.transpose A) y := hy.2.1.symm
              change a0 = 0; rw [ha0_eq]; funext i
              unfold Matrix.mulVec dotProduct; simp only [Matrix.transpose_apply, Pi.zero_apply]
              refine Finset.sum_eq_zero fun k _ => ?_
              by_cases hyk : 0 < y k
              . have hAk0 : A k = 0 := by by_contra hne; exact hall (Exists.intro k (And.intro hyk hne))
                rw [hAk0]; simp
              . rw [le_antisymm (le_of_not_gt hyk) (hy.1 k), mul_zero]
            cases hex_k0 with | intro k0 hk0 =>
              have htk_eq : forall x, Membership.mem S x -> dotProduct a0 x = b0 -> dotProduct (A k0) x = b k0 := by
                intro x hx hax
                have hxab := (hconv_ab x).mp (subset_convexHull Rat S hx)
                have hsum0 : Finset.sum Finset.univ (fun r : Fin m => y r * (dotProduct (A r) x - b r)) = 0 := by
                  have h1 : dotProduct y (Matrix.mulVec A x) = b0 := by
                    rw [<- dotProduct_transpose_mulVec, hy.2.1, hax]
                  have h2 : Finset.sum Finset.univ (fun r : Fin m => y r * (dotProduct (A r) x - b r)) =
                      dotProduct y (Matrix.mulVec A x) - dotProduct y b := by
                    change Finset.sum Finset.univ (fun r : Fin m => y r * (dotProduct (A r) x - b r)) =
                      Finset.sum Finset.univ (fun r : Fin m => y r * dotProduct (A r) x) -
                      Finset.sum Finset.univ (fun r : Fin m => y r * b r)
                    rw [<- Finset.sum_sub_distrib]
                    exact Finset.sum_congr rfl fun r _ => by ring
                  rw [h2, h1, hyb_eq, sub_self]
                have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
                  mul_nonneg (hy.1 r) (by linarith [hxab r])).mp hsum0 k0 (Finset.mem_univ k0)
                linarith [(mul_eq_zero.mp h0).resolve_left (ne_of_gt hk0.1)]
              cases hspan (A k0) (b k0) htk_eq with | intro tk htk =>
                have htk_pos : 0 < tk := by
                  have hst : b0 < dotProduct a0 xIn := by
                    have hfe := signedForm_eq_dotProduct_add (fun i => (c0 i : Rat)) hdisj0 xIn
                    unfold signedNatForm at hxIn; dsimp only [a0, b0]; unfold signedRhs; linarith [hxIn.2]
                  have hvk := (hconv_ab xIn).mp (subset_convexHull Rat S hxIn.1) k0
                  rw [htk.1, htk.2, smul_dotProduct, smul_eq_mul] at hvk
                  refine lt_of_le_of_ne (by nlinarith) ?_
                  intro ht0; apply hk0.2; rw [htk.1, <- ht0, zero_smul]
                have hden_div : forall i : Fin n, Dvd.dvd tk.den (signedNormalInt c0 I0 J0 i).natAbs := by
                  intro i
                  have hi := congrFun htk.1 i; change A k0 i = tk * a0 i at hi
                  have hAint : A k0 i = (signedNormalInt (c k0) (I k0) (J k0) i : Rat) :=
                    (congrFun (intVecToRat_signedNormalInt (c k0) (I k0) (J k0)) i).symm
                  have ha0int : a0 i = (signedNormalInt c0 I0 J0 i : Rat) :=
                    (congrFun (intVecToRat_signedNormalInt c0 I0 J0) i).symm
                  rw [hAint, ha0int] at hi
                  have hmul : (signedNormalInt (c k0) (I k0) (J k0) i : Rat) * (tk.den : Rat) =
                      (tk.num : Rat) * (signedNormalInt c0 I0 J0 i : Rat) := by
                    rw [hi, mul_assoc, mul_comm (signedNormalInt c0 I0 J0 i : Rat) (tk.den : Rat),
                        <- mul_assoc, Rat.mul_den_eq_num]
                  have hmulZ : signedNormalInt (c k0) (I k0) (J k0) i * (tk.den : Int) =
                      tk.num * signedNormalInt c0 I0 J0 i := by exact_mod_cast hmul
                  have hmulN : (signedNormalInt (c k0) (I k0) (J k0) i).natAbs * tk.den =
                      tk.num.natAbs * (signedNormalInt c0 I0 J0 i).natAbs := by
                    simpa [Int.natAbs_mul] using congrArg Int.natAbs hmulZ
                  exact tk.reduced.symm.dvd_of_dvd_mul_left (by rw [<- hmulN]; exact dvd_mul_left _ _)
                have htk_ge1 : (1 : Rat) <= tk := by
                  have h1 : tk = (tk.num : Rat) := by
                    have h := Rat.mul_den_eq_num tk
                    rw [hprim tk.den hden_div, Nat.cast_one, mul_one] at h; exact h
                  rw [h1]; exact_mod_cast (by have := Rat.num_pos.mpr htk_pos; omega : (1 : Int) <= tk.num)
                have hsumJ_neg : forall (c' : Fin n -> Nat) (I' J' : Finset (Fin n)), Disjoint I' J' ->
                    Finset.sum J' (fun i => (c' i : Rat)) =
                      Finset.sum Finset.univ (fun i => max 0 (-signedNormal (fun r => (c' r : Rat)) I' J' i)) := by
                  intro c' I' J' hdj
                  have hsub : Finset.sum J' (fun i => max 0 (-signedNormal (fun r => (c' r : Rat)) I' J' i)) =
                      Finset.sum Finset.univ (fun i => max 0 (-signedNormal (fun r => (c' r : Rat)) I' J' i)) := by
                    apply Finset.sum_subset (Finset.subset_univ _); intro i _ hnotJ; unfold signedNormal
                    by_cases hI' : Membership.mem I' i
                    . simp only [hI', ite_true]
                      exact max_eq_left (by linarith [(Nat.cast_nonneg (c' i) : (0 : Rat) <= _)])
                    . simp [hI', hnotJ]
                  rw [<- hsub]; refine Finset.sum_congr rfl fun i hiJ => ?_
                  unfold signedNormal; simp only [Finset.disjoint_right.mp hdj hiJ, hiJ, ite_false, ite_true, neg_neg]
                  exact (max_eq_right (Nat.cast_nonneg _)).symm
                have hsumJ_eq : Finset.sum (J k0) (fun i => (c k0 i : Rat)) =
                    tk * Finset.sum J0 (fun i => (c0 i : Rat)) := by
                  rw [hsumJ_neg (c k0) (I k0) (J k0) (hd.1 k0).1, hsumJ_neg c0 I0 J0 hdisj0, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hi := congrFun htk.1 i; change A k0 i = tk * a0 i at hi
                  change max 0 (-A k0 i) = tk * max 0 (-a0 i)
                  rw [hi, <- mul_neg, mul_max_of_nonneg _ _ (le_of_lt htk_pos), mul_zero]
                have hdelta_le : delta0 <= delta k0 := by
                  have hQ : (delta0 : Rat) <= (delta k0 : Rat) := by
                    have h1 : (delta k0 : Rat) = b k0 + Finset.sum (J k0) (fun i => (c k0 i : Rat)) := by
                      dsimp only [b]; unfold signedRhs; ring
                    have h2 : (delta0 : Rat) = b0 + Finset.sum J0 (fun i => (c0 i : Rat)) := by
                      dsimp only [b0]; unfold signedRhs; ring
                    rw [h1, htk.2, hsumJ_eq]; nlinarith [(Nat.cast_nonneg delta0 : (0 : Rat) <= _)]
                  exact_mod_cast hQ
                exact le_trans hdelta_le (hd.1 k0).2

end NotchAndGap

/-! ## Section 2: Proposition 3 (Notch Lower Bound on CG-Rank) -/

section Proposition3

/-- The worst-case relaxation `R` of `S` in `[0, 1]^n`: cuts off each excluded vertex `a notin S`
at Hamming distance `1/2`. -/
def worstRelaxation {n : Nat} (S : Set (Fin n -> Rat)) : Set (Fin n -> Rat) :=
  {x | Membership.mem (unitCube n) x /\
    forall a : Fin n -> Bool, Not (Membership.mem S (boolToRat a)) ->
      (1 / 2 : Rat) <=
        Finset.sum (Finset.univ.filter fun i : Fin n => a i = false) (fun i => x i) +
        Finset.sum (Finset.univ.filter fun i : Fin n => a i = true) (fun i => 1 - x i)}

/-- `worstRelaxation S` is contained in `unitCube n`. -/
theorem worstRelaxation_subset_unitCube {n : Nat} (S : Set (Fin n -> Rat)) :
    Set.Subset (worstRelaxation S) (unitCube n) := fun _ hx => hx.1

/-- `worstRelaxation S cap {0, 1}^n = S` whenever `S` is a subset of `{0, 1}^n`. -/
theorem worstRelaxation_inter_cubeVertices {n : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) :
    Inter.inter (worstRelaxation S) (cubeVertices n) = S := by
  ext x; simp only [Set.mem_inter_iff]; constructor
  . intro hx
    cases exists_boolToRat_of_mem_cubeVertices hx.2 with | intro a ha =>
      by_contra hnot
      have hcut := hx.1.2 a (by rw [ha]; exact hnot); rw [<- ha] at hcut
      have s0 := Finset.sum_eq_zero (s := Finset.univ.filter fun i : Fin n => a i = false)
        (f := fun i => boolToRat a i) fun i hi => by unfold boolToRat; simp [(Finset.mem_filter.mp hi).2]
      have s1 := Finset.sum_eq_zero (s := Finset.univ.filter fun i : Fin n => a i = true)
        (f := fun i => 1 - boolToRat a i) fun i hi => by unfold boolToRat; simp [(Finset.mem_filter.mp hi).2]
      rw [s0, s1] at hcut; linarith
  . intro hx; refine And.intro (And.intro (cubeVertices_subset_unitCube n (hS hx)) ?_) (hS hx)
    intro a ha
    have hex : exists i : Fin n, Ne (x i) (boolToRat a i) := by
      by_contra hall; apply ha
      rw [show boolToRat a = x from funext fun i => by
        by_contra h; exact hall (Exists.intro i (Ne.symm h))]
      exact hx
    cases hex with | intro i hi =>
      have s0_nn := Finset.sum_nonneg (s := Finset.univ.filter fun r : Fin n => a r = false)
        (f := fun r => x r) fun r _ => (cubeVertices_subset_unitCube n (hS hx) r).1
      have s1_nn := Finset.sum_nonneg (s := Finset.univ.filter fun r : Fin n => a r = true)
        (f := fun r => 1 - x r) fun r _ => by linarith [(cubeVertices_subset_unitCube n (hS hx) r).2]
      cases hai : a i
      . have hxi : x i = 1 := by
          unfold boolToRat at hi; simp [hai] at hi
          rcases hS hx i with h0 | h1
          . exact absurd h0 hi
          . exact h1
        have him : Membership.mem (Finset.univ.filter fun r : Fin n => a r = false) i :=
          Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hai)
        have h1 := Finset.single_le_sum (s := Finset.univ.filter fun r : Fin n => a r = false)
          (f := fun r : Fin n => x r) (fun r _ => (cubeVertices_subset_unitCube n (hS hx) r).1) him
        rw [hxi] at h1; linarith
      . have hxi : x i = 0 := by
          unfold boolToRat at hi; simp [hai] at hi
          rcases hS hx i with h0 | h1
          . exact h0
          . exact absurd h1 hi
        have him : Membership.mem (Finset.univ.filter fun r : Fin n => a r = true) i :=
          Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hai)
        have h1 := Finset.single_le_sum (s := Finset.univ.filter fun r : Fin n => a r = true)
          (f := fun r : Fin n => 1 - x r)
          (fun r _ => by linarith [(cubeVertices_subset_unitCube n (hS hx) r).2]) him
        rw [hxi] at h1; linarith

/-- `worstRelaxation S` is a rational polyhedron. -/
theorem worstRelaxation_isRationalPolyhedron {n : Nat} (S : Set (Fin n -> Rat)) :
    IsRationalPolyhedron (worstRelaxation S) := by
  classical
  let cutSet : Finset (Fin n -> Bool) -> Set (Fin n -> Rat) := fun F =>
    {x | Membership.mem (unitCube n) x /\
      forall a : Fin n -> Bool, Membership.mem F a ->
        (1 / 2 : Rat) <=
          Finset.sum (Finset.univ.filter fun i : Fin n => a i = false) (fun i => x i) +
          Finset.sum (Finset.univ.filter fun i : Fin n => a i = true) (fun i => 1 - x i)}
  have hF : forall F : Finset (Fin n -> Bool), IsRationalPolyhedron (cutSet F) := fun F => by
    induction F using Finset.induction_on with
    | empty =>
      have heq : cutSet EmptyCollection.emptyCollection = unitCube n := by ext x; simp [cutSet]
      rw [heq]; exact unitCube_isRationalPolyhedron n
    | @insert a F' _ ih =>
      let I := Finset.univ.filter fun i : Fin n => a i = false
      let J := Finset.univ.filter fun i : Fin n => a i = true
      have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun i h1 h2 =>
        Bool.false_ne_true ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      let u : Fin n -> Rat := -signedNormal (fun _ => 1) I J
      let beta : Rat := -signedRhs (fun _ => 1) J (1 / 2 : Rat)
      have heq : cutSet (insert a F') = Inter.inter (cutSet F') {x | dotProduct u x <= beta} := by
        ext x; simp only [cutSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert]; constructor
        . intro hx
          refine And.intro (And.intro hx.1 (fun b hb => hx.2 b (Or.inr hb))) ?_
          have h3 := (signedForm_ge_iff (fun _ => 1) hdisj (1 / 2 : Rat) x).mp
            (by unfold signedForm; dsimp only [I, J]; simpa using hx.2 a (Or.inl rfl))
          dsimp only [u, beta]; rw [neg_dotProduct]; linarith
        . intro hx; refine And.intro hx.1.1 fun b hb => ?_
          rcases hb with rfl | hb'
          . have h3 : signedRhs (fun _ => 1) J (1 / 2 : Rat) <= dotProduct (signedNormal (fun _ => 1) I J) x := by
              have h := hx.2; dsimp only [u, beta] at h; rw [neg_dotProduct] at h; linarith
            have h2 := (signedForm_ge_iff (fun _ => 1) hdisj (1 / 2 : Rat) x).mpr h3
            unfold signedForm at h2; dsimp only [I, J] at h2; simpa using h2
          . exact hx.1.2 b hb'
      rw [heq]; exact isRationalPolyhedron_inter_le ih u beta
  have heq : worstRelaxation S = cutSet (Finset.univ.filter fun a => Not (Membership.mem S (boolToRat a))) := by
    ext x; simp [worstRelaxation, cutSet]
  rw [heq]; exact hF _

/-- Proposition 3 witness: whenever `2 <= notch S`, there is a fractional point surviving
`notch S - 2` CG-closure rounds of `worstRelaxation S` outside `integerHull (worstRelaxation S)`. -/
theorem prop3_witness_survives {n : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) (hp : 2 <= notch S) :
    exists x : Fin n -> Rat,
      Membership.mem (gcClosureIter (notch S - 2) (worstRelaxation S)) x /\
      Not (Membership.mem (integerHull (worstRelaxation S)) x) := by
  classical
  cases exists_disjoint_cubeFace_of_notch_pos (by omega : 0 < notch S) with
  | intro I hI => cases hI with | intro J hJ =>
    have hdisj : Disjoint I J := hJ.1
    have hdim : n - (I.card + J.card) = notch S - 1 := hJ.2.1
    have hemp : Inter.inter (cubeFace I J) S = EmptyCollection.emptyCollection := hJ.2.2
    let d : Nat := notch S - 2
    have hd1 : d + 1 = notch S - 1 := by omega
    let Free := {k : Fin n // Not (Membership.mem I k) /\ Not (Membership.mem J k)}
    have hcard_free : Fintype.card Free = d + 1 := by
      have h1 : Fintype.card Free = (Finset.univ \ (Union.union I J)).card := by
        rw [Fintype.card_subtype]; congr 1; ext k; simp [Finset.mem_sdiff, Finset.mem_union]
      rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_union_of_disjoint hdisj, hdim, hd1]
    let e : Equiv (Fin (d + 1)) Free := (Fintype.equivFinOfCardEq hcard_free).symm
    have hsub : Set.Subset (embedCubeFace I J e '' cornerRelaxation (d + 1)) (worstRelaxation S) := by
      intro x hx; cases hx with | intro y hy =>
        rw [<- hy.2]
        have hyc := cornerRelaxation_subset_unitCube (d + 1) hy.1
        have hxc : Membership.mem (unitCube n) (embedCubeFace I J e y) := fun k => by
          unfold embedCubeFace
          by_cases hI : Membership.mem I k
          . simp [hI]
          . by_cases hJ : Membership.mem J k
            . simp [hI, hJ]
            . simp only [hI, hJ, dite_false]; exact hyc _
        refine And.intro hxc fun a _ => ?_
        have s0_nn := Finset.sum_nonneg (s := Finset.univ.filter fun i : Fin n => a i = false)
          (f := fun i => embedCubeFace I J e y i) fun i _ => (hxc i).1
        have s1_nn := Finset.sum_nonneg (s := Finset.univ.filter fun i : Fin n => a i = true)
          (f := fun i => 1 - embedCubeFace I J e y i) fun i _ => by linarith [(hxc i).2]
        by_cases haf : (forall i, Membership.mem I i -> a i = false) /\ (forall j, Membership.mem J j -> a j = true)
        . let b : Fin (d + 1) -> Bool := fun r => a (e r).1
          have hsum_eq :
              Finset.sum (Finset.univ.filter fun i : Fin n => a i = false) (fun i => embedCubeFace I J e y i) +
              Finset.sum (Finset.univ.filter fun i : Fin n => a i = true) (fun i => 1 - embedCubeFace I J e y i) =
              Finset.sum Finset.univ (fun r : Fin (d + 1) => if b r = true then 1 - y r else y r) := by
            rw [Finset.sum_filter, Finset.sum_filter, <- Finset.sum_add_distrib]
            have h1 : Finset.sum Finset.univ (fun i : Fin n =>
                (if a i = false then embedCubeFace I J e y i else 0) +
                (if a i = true then 1 - embedCubeFace I J e y i else 0)) =
                Finset.sum Finset.univ (fun i : Fin n =>
                  if a i = true then 1 - embedCubeFace I J e y i else embedCubeFace I J e y i) :=
              Finset.sum_congr rfl fun i _ => by cases a i <;> simp
            rw [h1]
            let g : Fin n -> Rat := fun i =>
              if a i = true then 1 - embedCubeFace I J e y i else embedCubeFace I J e y i
            have hsub_s : Finset.sum (Finset.univ.image fun r : Fin (d + 1) => (e r).1) g =
                Finset.sum Finset.univ g := by
              apply Finset.sum_subset (Finset.subset_univ _); intro i _ hnot
              show (if a i = true then 1 - embedCubeFace I J e y i else embedCubeFace I J e y i) = 0
              unfold embedCubeFace
              by_cases hI : Membership.mem I i
              . simp [hI, haf.1 i hI]
              . by_cases hJ : Membership.mem J i
                . simp [hI, hJ, haf.2 i hJ]
                . exfalso; apply hnot
                  exact Finset.mem_image.mpr (Exists.intro (e.symm (Subtype.mk i (And.intro hI hJ)))
                    (And.intro (Finset.mem_univ _) (by rw [Equiv.apply_symm_apply])))
            rw [<- hsub_s, Finset.sum_image (fun r1 _ r2 _ heq => e.injective (Subtype.ext heq))]
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [g, b]; unfold embedCubeFace
            have h1' := (e r).2.1; have h2' := (e r).2.2
            simp only [h1', h2', dite_false]
            have hsym : e.symm (Subtype.mk (e r).1 (And.intro h1' h2')) = r := by
              rw [show Subtype.mk (e r).1 (And.intro h1' h2') = e r from Subtype.ext rfl, Equiv.symm_apply_apply]
            rw [hsym]
          rw [hsum_eq]; exact hy.1.2 b
        . have hbad : (exists i, Membership.mem I i /\ a i = true) \/
              (exists j, Membership.mem J j /\ a j = false) := by
            by_contra hno; apply haf; constructor
            . intro i hi; cases hai : a i
              . rfl
              . exact False.elim (hno (Or.inl (Exists.intro i (And.intro hi hai))))
            . intro j hj; cases haj : a j
              . exact False.elim (hno (Or.inr (Exists.intro j (And.intro hj haj))))
              . rfl
          rcases hbad with hi_b | hj_b
          . cases hi_b with | intro i hi =>
              have him : Membership.mem (Finset.univ.filter fun r : Fin n => a r = true) i :=
                Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hi.2)
              have h1 := Finset.single_le_sum (s := Finset.univ.filter fun r : Fin n => a r = true)
                (f := fun r : Fin n => 1 - embedCubeFace I J e y r) (fun r _ => by linarith [(hxc r).2]) him
              have hval : 1 - embedCubeFace I J e y i = 1 := by unfold embedCubeFace; simp [hi.1]
              rw [hval] at h1; linarith
          . cases hj_b with | intro j hj =>
              have hjm : Membership.mem (Finset.univ.filter fun r : Fin n => a r = false) j :=
                Finset.mem_filter.mpr (And.intro (Finset.mem_univ j) hj.2)
              have h1 := Finset.single_le_sum (s := Finset.univ.filter fun r : Fin n => a r = false)
                (f := fun r : Fin n => embedCubeFace I J e y r) (fun r _ => (hxc r).1) hjm
              have hval : embedCubeFace I J e y j = 1 := by
                unfold embedCubeFace; simp [Finset.disjoint_right.mp hdisj hj.1, hj.1]
              rw [hval] at h1; linarith
    let xHalf : Fin n -> Rat := embedCubeFace I J e (halfOnes (d + 1))
    refine Exists.intro xHalf (And.intro (gcClosureIter_mono d hsub
      (gcClosureIter_embedCubeFace d I J hdisj e _
        (Exists.intro (halfOnes (d + 1)) (And.intro (cube_corner_half_mem_iter d) rfl)))) ?_)
    intro hx_in
    rw [integerHull_eq_convexHull_cubeVertices (worstRelaxation_subset_unitCube S),
        worstRelaxation_inter_cubeVertices hS] at hx_in
    have hexp := cubeFace_eq_exposed_face hdisj
    have hS_ge : forall s, Membership.mem S s ->
        ((-(J.card : Int) + 1 : Int) : Rat) <= dotProduct (intVecToRat (cubeFaceNormal I J)) s := by
      intro s hs
      have hnot_f : Not (Membership.mem (cubeFace I J) s) := fun hsf => by
        have hm : Membership.mem (Inter.inter (cubeFace I J) S) s := And.intro hsf hs; rw [hemp] at hm; exact hm
      have hgt := lt_of_le_of_ne (hexp.1 s (cubeVertices_subset_unitCube n (hS hs)))
        (Ne.symm fun heq => hnot_f ((hexp.2 s (cubeVertices_subset_unitCube n (hS hs))).mpr heq))
      cases cubeVertices_subset_integerPoints n (hS hs) with | intro z hz =>
        have hdotZ : dotProduct (intVecToRat (cubeFaceNormal I J)) s =
            ((dotProduct (cubeFaceNormal I J) z : Int) : Rat) := by
          rw [<- hz]; unfold dotProduct intVecToRat; push_cast; rfl
        rw [hdotZ] at hgt; rw [hdotZ]
        have hgtZ : -(J.card : Int) < dotProduct (cubeFaceNormal I J) z := by exact_mod_cast hgt
        exact_mod_cast (by omega : -(J.card : Int) + 1 <= dotProduct (cubeFaceNormal I J) z)
    have hxHalf_ge : ((-(J.card : Int) + 1 : Int) : Rat) <= dotProduct (intVecToRat (cubeFaceNormal I J)) xHalf :=
      convexHull_min hS_ge (convex_halfspace_ge _ _) hx_in
    have hxHalf_face : Membership.mem (cubeFace I J) xHalf := by
      refine And.intro (fun k => ?_) (And.intro
        (fun i hi => by dsimp only [xHalf]; unfold embedCubeFace; simp [hi])
        (fun j hj => by dsimp only [xHalf]; unfold embedCubeFace; simp [Finset.disjoint_right.mp hdisj hj, hj]))
      dsimp only [xHalf]; unfold embedCubeFace halfOnes
      by_cases hI : Membership.mem I k
      . simp [hI]
      . by_cases hJ : Membership.mem J k
        . simp [hI, hJ]
        . simp only [hI, hJ, dite_false]; norm_num
    rw [(hexp.2 xHalf hxHalf_face.1).mp hxHalf_face] at hxHalf_ge; push_cast at hxHalf_ge; linarith

/-- Proposition 3: for any `S` subset of `{0, 1}^n`, `worstRelaxation S` has CG-rank at least
`notch S - 1` (assuming finite rank; discharged unconditionally in `M3` via Theorem 1). -/
theorem prop3_rank_ge_notch_sub_one_of_fin {n : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n))
    (hfin : exists k : Nat, gcClosureIter k (worstRelaxation S) = integerHull (worstRelaxation S)) :
    notch S - 1 <= chvatalRank (worstRelaxation S) := by
  by_cases hp : 2 <= notch S
  . cases prop3_witness_survives hS hp with | intro x hx =>
      have hgt := chvatalRank_gt_of_witness (worstRelaxation_isRationalPolyhedron S) hx.1 hx.2 hfin
      omega
  . omega

end Proposition3

/-! ## Section 3: Proposition 4 (Small-Notch Optimization Algorithm) -/

section Proposition4

/-- Optimal `0/1` vertex for a linear objective `c` over the unconstrained cube `{0, 1}^n`. -/
def xStar {n : Nat} (c : Fin n -> Rat) : Fin n -> Bool := fun i => decide (c i < 0)

/-- Hamming distance between two Boolean vectors of length `n`. -/
def hammingDist {n : Nat} (u v : Fin n -> Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => Ne (u i) (v i)).card

/-- Symmetry of Hamming distance. -/
theorem hammingDist_comm {n : Nat} (u v : Fin n -> Bool) : hammingDist u v = hammingDist v u := by
  unfold hammingDist; congr 1; ext i; simp [ne_comm]

/-- Hamming ball of radius `p` around `u` in `{0, 1}^n`. -/
def hammingBall {n : Nat} (u : Fin n -> Bool) (p : Nat) : Finset (Fin n -> Bool) :=
  Finset.univ.filter fun v : Fin n -> Bool => hammingDist u v <= p

/-- Flip coordinate `i` of a Boolean vector `v` (or leave `v` unchanged for `none`). -/
def flipOptBit {n : Nat} (o : Option (Fin n)) (v : Fin n -> Bool) : Fin n -> Bool :=
  match o with
  | none => v
  | some i => fun j => if j = i then !(v j) else v j

/-- Cardinality of the Hamming ball of radius `p` is at most `(n + 1) ^ p`. -/
theorem hammingBall_card_le {n : Nat} (u : Fin n -> Bool) (p : Nat) :
    (hammingBall u p).card <= (n + 1) ^ p := by
  induction p with
  | zero =>
    have hsub : LE.le (hammingBall u 0) ({u} : Finset (Fin n -> Bool)) := fun v hv => by
      have hemp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hv).2)
      refine Finset.mem_singleton.mpr (funext fun i => by
        by_contra hne
        have hm : Membership.mem (Finset.univ.filter fun j : Fin n => Ne (u j) (v j)) i :=
          Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) (Ne.symm hne))
        rw [hemp] at hm; exact Finset.notMem_empty i hm)
    simpa using Finset.card_le_card hsub
  | succ p ih =>
    let prodBall : Finset (Prod (Fin n -> Bool) (Option (Fin n))) :=
      SProd.sprod (hammingBall u p) Finset.univ
    have hsub : LE.le (hammingBall u (p + 1)) (prodBall.image fun x => flipOptBit x.2 x.1) := by
      intro w hw; have hdw := (Finset.mem_filter.mp hw).2
      by_cases hle : hammingDist u w <= p
      . exact Finset.mem_image.mpr (Exists.intro (w, none) (And.intro (Finset.mem_product.mpr
          (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ w) hle)) (Finset.mem_univ none))) rfl))
      . cases Finset.card_pos.mp (by unfold hammingDist at hdw hle; omega :
            0 < (Finset.univ.filter fun i : Fin n => Ne (u i) (w i)).card) with
        | intro i0 hi0 =>
          have hi0_ne := (Finset.mem_filter.mp hi0).2
          let v := flipOptBit (some i0) w
          have hv_back : flipOptBit (some i0) v = w := funext fun j => by
            dsimp only [v]; unfold flipOptBit; by_cases h : j = i0
            . subst h; simp
            . simp [h]
          have hv_f : (Finset.univ.filter fun j : Fin n => Ne (u j) (v j)) =
              (Finset.univ.filter fun j : Fin n => Ne (u j) (w j)).erase i0 := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            dsimp only [v]; unfold flipOptBit; by_cases h : j = i0
            . subst h; simp only [ite_true, ne_eq, not_true_eq_false, false_and, iff_false]
              cases hu : u j <;> cases hwj : w j <;> simp_all
            . simp [h]
          have hdv : hammingDist u v <= p := by
            unfold hammingDist; rw [hv_f, Finset.card_erase_of_mem hi0]; unfold hammingDist at hdw; omega
          exact Finset.mem_image.mpr (Exists.intro (v, some i0) (And.intro (Finset.mem_product.mpr
            (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ v) hdv))
              (Finset.mem_univ (some i0)))) hv_back))
    calc (hammingBall u (p + 1)).card
        <= (prodBall.image fun x => flipOptBit x.2 x.1).card := Finset.card_le_card hsub
      _ <= prodBall.card := Finset.card_image_le
      _ = (hammingBall u p).card * (n + 1) := by
          dsimp only [prodBall]; rw [Finset.card_product, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      _ <= (n + 1) ^ p * (n + 1) := Nat.mul_le_mul_right (n + 1) ih
      _ = (n + 1) ^ (p + 1) := (Nat.pow_succ (n + 1) p).symm

/-- Cost decomposition around `xStar c`: flipping coordinates `v i != xStar c i` adds `|c i|`. -/
theorem dotProduct_eq_xStar_add_abs {n : Nat} (c : Fin n -> Rat) (v : Fin n -> Bool) :
    dotProduct c (boolToRat v) = dotProduct c (boolToRat (xStar c)) +
      Finset.sum (Finset.univ.filter fun i : Fin n => Ne (v i) (xStar c i)) (fun i => |c i|) := by
  unfold dotProduct; rw [Finset.sum_filter, <- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; unfold boolToRat xStar
  by_cases hneg : c i < 0
  . cases v i
    . simp [hneg, abs_of_neg hneg]
    . simp [hneg]
  . cases v i
    . simp [hneg]
    . simp [hneg, abs_of_nonneg (le_of_not_gt hneg)]

/-- Proposition 4: for any `S` subset of `{0, 1}^n` with `HasNotchLe S p` and `p <= n`, and any
cost vector `c`, the minimum of `c . x` over `S` is attained inside `hammingBall (xStar c) p`. -/
theorem prop4_small_notch_opt {n p : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) (hp : HasNotchLe S p) (hpn : p <= n) (c : Fin n -> Rat) :
    exists vOpt : Fin n -> Bool,
      Membership.mem (hammingBall (xStar c) p) vOpt /\
      Membership.mem S (boolToRat vOpt) /\
      (forall x, Membership.mem S x -> dotProduct c (boolToRat vOpt) <= dotProduct c x) /\
      (hammingBall (xStar c) p).card <= (n + 1) ^ p := by
  classical
  let Sbool : Finset (Fin n -> Bool) := Finset.univ.filter fun v => Membership.mem S (boolToRat v)
  have hSbool_ne : Sbool.Nonempty := by
    have hsub_n : n - p <= (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    cases Finset.exists_subset_card_eq hsub_n with | intro I hI =>
      cases hp I EmptyCollection.emptyCollection (Finset.disjoint_empty_right _)
          (by simp only [Finset.card_empty, add_zero, hI.2]; omega) with
      | intro x hx => cases exists_boolToRat_of_mem_cubeVertices (hS hx.2) with
        | intro v hv =>
          exact Exists.intro v (Finset.mem_filter.mpr (And.intro (Finset.mem_univ v) (by rw [hv]; exact hx.2)))
  cases Finset.exists_min_image Sbool (fun v => dotProduct c (boolToRat v)) hSbool_ne with
  | intro v0 hv0 =>
    let Opts := Sbool.filter fun v => dotProduct c (boolToRat v) = dotProduct c (boolToRat v0)
    cases Finset.exists_min_image Opts (fun v => hammingDist (xStar c) v)
        (Exists.intro v0 (Finset.mem_filter.mpr (And.intro hv0.1 rfl))) with
    | intro vOpt hvOpt =>
      have hvOpt_S := (Finset.mem_filter.mp (Finset.mem_filter.mp hvOpt.1).1).2
      have hvOpt_cost := (Finset.mem_filter.mp hvOpt.1).2
      have hdist_le : hammingDist (xStar c) vOpt <= p := by
        by_contra hgt
        let D := Finset.univ.filter fun i : Fin n => Ne (xStar c i) (vOpt i)
        have hD_gt : p < D.card := lt_of_not_ge hgt
        cases Finset.card_pos.mp (by omega : 0 < D.card) with | intro i0 hi0 =>
          have hsub_le : p <= (D.erase i0).card := by have := Finset.card_erase_of_mem hi0; omega
          cases Finset.exists_subset_card_eq hsub_le with
          | intro K hK =>
            let I := (Finset.univ \ K).filter fun i => xStar c i = false
            let J := (Finset.univ \ K).filter fun i => xStar c i = true
            have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun i h1 h2 =>
              Bool.false_ne_true ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            have hunion : Union.union I J = Finset.univ \ K := by
              ext i; simp only [I, J, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
              cases xStar c i <;> simp
            have hdim : n - (I.card + J.card) = p := by
              rw [<- Finset.card_union_of_disjoint hdisj, hunion, Finset.card_sdiff, Finset.inter_univ,
                  Finset.card_univ, Fintype.card_fin, hK.2]; omega
            cases hp I J hdisj hdim with | intro x hx =>
              cases exists_boolToRat_of_mem_cubeVertices (hS hx.2) with | intro w hw =>
                have hw_agree : forall i : Fin n, Not (Membership.mem K i) -> w i = xStar c i := fun i hnotK => by
                  cases hxi : xStar c i
                  . have h0 := hx.1.2.1 i (Finset.mem_filter.mpr (And.intro
                      (Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ i) hnotK)) hxi))
                    rw [<- hw] at h0; unfold boolToRat at h0
                    cases hwi : w i
                    . rfl
                    . simp [hwi] at h0
                  . have h1 := hx.1.2.2 i (Finset.mem_filter.mpr (And.intro
                      (Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ i) hnotK)) hxi))
                    rw [<- hw] at h1; unfold boolToRat at h1
                    cases hwi : w i
                    . simp [hwi] at h1
                    . rfl
                have hw_diff : LE.le (Finset.univ.filter fun i : Fin n => Ne (w i) (xStar c i)) K := fun i hi => by
                  by_contra hnotK; exact (Finset.mem_filter.mp hi).2 (hw_agree i hnotK)
                have hK_D : LE.le K (Finset.univ.filter fun i : Fin n => Ne (vOpt i) (xStar c i)) := fun i hi =>
                  Finset.mem_filter.mpr (And.intro (Finset.mem_univ i)
                    (Ne.symm (Finset.mem_filter.mp (Finset.mem_erase.mp (hK.1 hi)).2).2))
                have hw_le : dotProduct c (boolToRat w) <= dotProduct c (boolToRat vOpt) := by
                  rw [dotProduct_eq_xStar_add_abs c w, dotProduct_eq_xStar_add_abs c vOpt]
                  have hsub_s := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin n => |c i|)
                    (le_trans hw_diff hK_D) (fun i _ _ => abs_nonneg (c i))
                  linarith
                have hw_S : Membership.mem Sbool w :=
                  Finset.mem_filter.mpr (And.intro (Finset.mem_univ w) (by rw [hw]; exact hx.2))
                have hw_Opt : Membership.mem Opts w := Finset.mem_filter.mpr
                  (And.intro hw_S (le_antisymm (by linarith) (hv0.2 w hw_S)))
                have hdw_le : hammingDist (xStar c) w <= p := by
                  rw [hammingDist_comm]; exact le_trans (Finset.card_le_card hw_diff) (le_of_eq hK.2)
                have := hvOpt.2 w hw_Opt; omega
      exact Exists.intro vOpt (And.intro
        (Finset.mem_filter.mpr (And.intro (Finset.mem_univ vOpt) hdist_le))
        (And.intro hvOpt_S (And.intro (fun x hx => by
          cases exists_boolToRat_of_mem_cubeVertices (hS hx) with | intro v hv =>
            rw [<- hv, hvOpt_cost]
            exact hv0.2 v (Finset.mem_filter.mpr (And.intro (Finset.mem_univ v) (by rw [hv]; exact hx))))
          (hammingBall_card_le (xStar c) p))))

end Proposition4

/-! ## Section 4: Pure-Nat Proposition 6 (Integer Relaxation and Iterated Lemma 5) -/

section Proposition6

/-- The integer `0/1`-vertex exclusion relaxation `intRelaxation S` with `||C||_inf <= 1`. -/
def intRelaxation {n : Nat} (S : Set (Fin n -> Rat)) : Set (Fin n -> Rat) :=
  {x | Membership.mem (unitCube n) x /\
    forall a : Fin n -> Bool, Not (Membership.mem S (boolToRat a)) ->
      (1 : Rat) <=
        Finset.sum (Finset.univ.filter fun i : Fin n => a i = false) (fun i => x i) +
        Finset.sum (Finset.univ.filter fun i : Fin n => a i = true) (fun i => 1 - x i)}

/-- `intRelaxation S` is contained in `unitCube n`. -/
theorem intRelaxation_subset_unitCube {n : Nat} (S : Set (Fin n -> Rat)) :
    Set.Subset (intRelaxation S) (unitCube n) := fun _ hx => hx.1

/-- `intRelaxation S` is contained in `worstRelaxation S`. -/
theorem intRelaxation_subset_worstRelaxation {n : Nat} (S : Set (Fin n -> Rat)) :
    Set.Subset (intRelaxation S) (worstRelaxation S) :=
  fun _ hx => And.intro hx.1 (fun a ha => by linarith [hx.2 a ha])

/-- `intRelaxation S cap {0, 1}^n = S` whenever `S` is a subset of `{0, 1}^n`. -/
theorem intRelaxation_inter_cubeVertices {n : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) :
    Inter.inter (intRelaxation S) (cubeVertices n) = S := by
  apply Set.Subset.antisymm
  . intro x hx
    have hw : Membership.mem (Inter.inter (worstRelaxation S) (cubeVertices n)) x :=
      And.intro (intRelaxation_subset_worstRelaxation S hx.1) hx.2
    rw [worstRelaxation_inter_cubeVertices hS] at hw; exact hw
  . intro x hx
    refine And.intro (And.intro (cubeVertices_subset_unitCube n (hS hx)) ?_) (hS hx)
    intro a ha
    have hex : exists i : Fin n, Ne (x i) (boolToRat a i) := by
      by_contra hall; apply ha
      rw [show boolToRat a = x from funext fun i => by
        by_contra h; exact hall (Exists.intro i (Ne.symm h))]
      exact hx
    cases hex with | intro i hi =>
      have s0_nn := Finset.sum_nonneg (s := Finset.univ.filter fun r : Fin n => a r = false)
        (f := fun r => x r) fun r _ => (cubeVertices_subset_unitCube n (hS hx) r).1
      have s1_nn := Finset.sum_nonneg (s := Finset.univ.filter fun r : Fin n => a r = true)
        (f := fun r => 1 - x r) fun r _ => by linarith [(cubeVertices_subset_unitCube n (hS hx) r).2]
      cases hai : a i
      . have hxi : x i = 1 := by
          unfold boolToRat at hi; simp [hai] at hi
          rcases hS hx i with h0 | h1
          . exact absurd h0 hi
          . exact h1
        have him : Membership.mem (Finset.univ.filter fun r : Fin n => a r = false) i :=
          Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hai)
        have h1 := Finset.single_le_sum (s := Finset.univ.filter fun r : Fin n => a r = false)
          (f := fun r : Fin n => x r) (fun r _ => (cubeVertices_subset_unitCube n (hS hx) r).1) him
        rw [hxi] at h1; linarith
      . have hxi : x i = 0 := by
          unfold boolToRat at hi; simp [hai] at hi
          rcases hS hx i with h0 | h1
          . exact h0
          . exact absurd h1 hi
        have him : Membership.mem (Finset.univ.filter fun r : Fin n => a r = true) i :=
          Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hai)
        have h1 := Finset.single_le_sum (s := Finset.univ.filter fun r : Fin n => a r = true)
          (f := fun r : Fin n => 1 - x r)
          (fun r _ => by linarith [(cubeVertices_subset_unitCube n (hS hx) r).2]) him
        rw [hxi] at h1; linarith

/-- `intRelaxation S` has an integer inequality description `{x | forall i, b i <= A i . x}`
with `matLinfNormInt A <= 1`. -/
theorem intRelaxation_int_ge_linf_one {n : Nat} (S : Set (Fin n -> Rat)) :
    exists (m : Nat) (A : Matrix (Fin m) (Fin n) Int) (b : Fin m -> Int),
      intRelaxation S = {x | forall i : Fin m, (b i : Rat) <= dotProduct (intVecToRat (A i)) x} /\
      matLinfNormInt A <= 1 := by
  classical
  let N : Nat := Fintype.card (Fin n -> Bool)
  let e : Equiv (Fin N) (Fin n -> Bool) := (Fintype.equivFin (Fin n -> Bool)).symm
  let m : Nat := (n + n) + N
  let rowA : Fin m -> Fin n -> Int := fun r =>
    if h1 : r.1 < n then fun j => if j.1 = r.1 then 1 else 0
    else if h2 : r.1 < n + n then fun j => if j.1 = r.1 - n then -1 else 0
    else
      let a := e (Fin.mk (r.1 - (n + n)) (by have := r.2; omega))
      if Membership.mem S (boolToRat a) then fun _ => 0
      else fun j => if a j = false then 1 else -1
  let rowB : Fin m -> Int := fun r =>
    if h1 : r.1 < n then 0
    else if h2 : r.1 < n + n then -1
    else
      let a := e (Fin.mk (r.1 - (n + n)) (by have := r.2; omega))
      if Membership.mem S (boolToRat a) then 0
      else 1 - ((Finset.univ.filter fun j : Fin n => a j = true).card : Int)
  let A : Matrix (Fin m) (Fin n) Int := Matrix.of rowA
  have hlinf : matLinfNormInt A <= 1 := by
    rw [matLinfNormInt_le_iff]; intro r j; change (rowA r j).natAbs <= 1
    dsimp only [rowA]
    by_cases h1 : r.1 < n
    . simp only [h1, dite_true]; by_cases hj : j.1 = r.1 <;> simp [hj]
    . by_cases h2 : r.1 < n + n
      . simp only [h1, h2, dite_false, dite_true]; by_cases hj : j.1 = r.1 - n <;> simp [hj]
      . simp only [h1, h2, dite_false]
        by_cases hS : Membership.mem S (boolToRat (e (Fin.mk (r.1 - (n + n)) (by have := r.2; omega))))
        . simp [hS]
        . simp only [hS, ite_false]
          by_cases ha : e (Fin.mk (r.1 - (n + n)) (by have := r.2; omega)) j = false <;> simp [ha]
  have hdot_cut : forall (a : Fin n -> Bool) (x : Fin n -> Rat),
      dotProduct (intVecToRat fun j => if a j = false then (1 : Int) else -1) x =
        Finset.sum (Finset.univ.filter fun j : Fin n => a j = false) (fun j => x j) +
        Finset.sum (Finset.univ.filter fun j : Fin n => a j = true) (fun j => 1 - x j) -
        ((Finset.univ.filter fun j : Fin n => a j = true).card : Rat) := by
    intro a x
    unfold dotProduct intVecToRat
    rw [Finset.sum_filter, Finset.sum_filter, <- Finset.sum_add_distrib]
    have hcard : ((Finset.univ.filter fun j : Fin n => a j = true).card : Rat) =
        Finset.sum Finset.univ (fun j : Fin n => if a j = true then (1 : Rat) else 0) := by
      rw [Finset.sum_boole]
    rw [hcard, <- Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      cases hj : a j
      . simp [hj]
      . simp [hj]
  refine Exists.intro m (Exists.intro A (Exists.intro rowB (And.intro ?_ hlinf)))
  ext x; simp only [Set.mem_ofPred_eq]; constructor
  . intro hx r
    change (rowB r : Rat) <= dotProduct (intVecToRat (rowA r)) x
    dsimp only [rowA, rowB]
    by_cases h1 : r.1 < n
    . simp only [h1, dite_true, Int.cast_zero]
      have hd : dotProduct (intVecToRat fun j : Fin n => if j.1 = r.1 then (1 : Int) else 0) x =
          x (Fin.mk r.1 h1) := by
        unfold dotProduct intVecToRat; rw [Finset.sum_eq_single (Fin.mk r.1 h1)]
        . simp
        . intro j _ hne; have hnv : Ne j.1 r.1 := fun h => hne (Fin.ext h); simp [hnv]
        . intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hd]; exact (hx.1 (Fin.mk r.1 h1)).1
    . by_cases h2 : r.1 < n + n
      . simp only [h1, h2, dite_false, dite_true, Int.cast_neg, Int.cast_one]
        have hd : dotProduct (intVecToRat fun j : Fin n => if j.1 = r.1 - n then (-1 : Int) else 0) x =
            -x (Fin.mk (r.1 - n) (by omega)) := by
          unfold dotProduct intVecToRat; rw [Finset.sum_eq_single (Fin.mk (r.1 - n) (by omega))]
          . simp
          . intro j _ hne; have hnv : Ne j.1 (r.1 - n) := fun h => hne (Fin.ext h); simp [hnv]
          . intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hd]; linarith [(hx.1 (Fin.mk (r.1 - n) (by omega))).2]
      . simp only [h1, h2, dite_false]
        by_cases hS : Membership.mem S (boolToRat (e (Fin.mk (r.1 - (n + n)) (by have := r.2; omega))))
        . simp [hS, intVecToRat, dotProduct]
        . simp only [hS, ite_false]
          rw [hdot_cut]; push_cast
          linarith [hx.2 (e (Fin.mk (r.1 - (n + n)) (by have := r.2; omega))) hS]
  . intro hx
    refine And.intro (fun j => ?_) (fun a ha => ?_)
    . have hjLt : j.1 < n := j.2
      have hlo := hx (Fin.mk j.1 (by omega))
      have hhi := hx (Fin.mk (n + j.1) (by omega))
      change (rowB (Fin.mk j.1 (by omega)) : Rat) <= dotProduct (intVecToRat (rowA (Fin.mk j.1 (by omega)))) x at hlo
      change (rowB (Fin.mk (n + j.1) (by omega)) : Rat) <=
        dotProduct (intVecToRat (rowA (Fin.mk (n + j.1) (by omega)))) x at hhi
      dsimp only [rowA, rowB] at hlo hhi
      have h2a : Not (n + j.1 < n) := by omega
      have h2b : n + j.1 < n + n := by omega
      simp only [hjLt, dite_true, Int.cast_zero] at hlo
      simp only [h2a, h2b, dite_false, dite_true, Int.cast_neg, Int.cast_one] at hhi
      have hd1 : dotProduct (intVecToRat fun i : Fin n => if i.1 = j.1 then (1 : Int) else 0) x = x j := by
        unfold dotProduct intVecToRat; rw [Finset.sum_eq_single j]
        . simp
        . intro i _ hne; have hnv : Ne i.1 j.1 := fun h => hne (Fin.ext h); simp [hnv]
        . intro hm; exact absurd (Finset.mem_univ j) hm
      have hd2 : dotProduct (intVecToRat fun i : Fin n => if i.1 = n + j.1 - n then (-1 : Int) else 0) x = -x j := by
        unfold dotProduct intVecToRat; rw [Finset.sum_eq_single j]
        . simp
        . intro i _ hne
          have hnv : Ne i.1 j.1 := fun h => hne (Fin.ext h)
          simp [hnv]
        . intro hm; exact absurd (Finset.mem_univ j) hm
      rw [hd1] at hlo; rw [hd2] at hhi; exact And.intro hlo (by linarith)
    . let idx : Fin N := e.symm a
      have hiLt : idx.1 < N := idx.2
      have hcut := hx (Fin.mk ((n + n) + idx.1) (by omega))
      change (rowB (Fin.mk ((n + n) + idx.1) (by omega)) : Rat) <=
        dotProduct (intVecToRat (rowA (Fin.mk ((n + n) + idx.1) (by omega)))) x at hcut
      dsimp only [rowA, rowB] at hcut
      have h1 : Not ((n + n) + idx.1 < n) := by omega
      have h2 : Not ((n + n) + idx.1 < n + n) := by omega
      have hieq : (Fin.mk ((n + n) + idx.1 - (n + n)) (by omega) : Fin N) = idx :=
        Fin.ext (show (n + n) + idx.1 - (n + n) = idx.1 by omega)
      have hea : e idx = a := Equiv.apply_symm_apply e a
      simp only [h1, h2, dite_false, hieq, hea, ha, ite_false] at hcut
      rw [hdot_cut] at hcut; push_cast at hcut; linarith

/-- Iterating Lemma 5 `k` times multiplies the infinity norm of the integer constraint matrix by at
most `n ^ k`. -/
theorem lemma5_iter_linf_bound {n : Nat} :
    forall (k m : Nat) (A : Matrix (Fin m) (Fin n) Int) (b : Fin m -> Int),
      let P : Set (Fin n -> Rat) := {x | forall i : Fin m, (b i : Rat) <= dotProduct (intVecToRat (A i)) x}
      exists (m' : Nat) (B : Matrix (Fin m') (Fin n) Int) (c : Fin m' -> Int),
        gcClosureIter k P = {x | forall i : Fin m', (c i : Rat) <= dotProduct (intVecToRat (B i)) x} /\
        matLinfNormInt B <= n ^ k * matLinfNormInt A := by
  intro k; induction k with
  | zero =>
    intro m A b
    refine Exists.intro m (Exists.intro A (Exists.intro b (And.intro rfl ?_)))
    simp
  | succ k ih =>
    intro m A b
    cases ih m A b with | intro m1 hm1 => cases hm1 with | intro B1 hB1 => cases hB1 with | intro c1 hc1 =>
      cases lemma5_chvatal_closure_linf_bound B1 c1 with
      | intro m2 hm2 => cases hm2 with | intro B2 hB2 => cases hB2 with | intro c2 hc2 =>
        refine Exists.intro m2 (Exists.intro B2 (Exists.intro c2 (And.intro ?_ ?_)))
        . rw [gcClosureIter_succ, hc1.1]; exact hc2.1
        . calc matLinfNormInt B2 <= n * matLinfNormInt B1 := hc2.2
            _ <= n * (n ^ k * matLinfNormInt A) := Nat.mul_le_mul_left n hc1.2
            _ = n ^ (k + 1) * matLinfNormInt A := by rw [Nat.pow_succ]; ring

/-- Pure-`Nat` Proposition 6 (general integer-gap form): if `gcClosureIter k (intRelaxation S) =
integerHull (intRelaxation S)` for nonempty `S` subset of `{0, 1}^n`, then `gapInt S <= n ^ (k + 1)`. -/
theorem prop6_gapInt_le_pow {n k : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) (hSne : S.Nonempty)
    (heq : gcClosureIter k (intRelaxation S) = integerHull (intRelaxation S)) :
    gapInt S <= n ^ (k + 1) := by
  cases intRelaxation_int_ge_linf_one S with
  | intro m hm => cases hm with | intro A hA => cases hA with | intro b hb =>
    cases lemma5_iter_linf_bound k m A b with
    | intro m' hm' => cases hm' with | intro B hB => cases hB with | intro c hc =>
      have hconv : convexHull Rat S = {x | forall i : Fin m', (c i : Rat) <= dotProduct (intVecToRat (B i)) x} := by
        rw [<- intRelaxation_inter_cubeVertices hS,
            <- integerHull_eq_convexHull_cubeVertices (intRelaxation_subset_unitCube S),
            <- heq, hb.1]
        exact hc.1
      calc gapInt S <= n * matLinfNormInt B := gapInt_le_mul_linf_of_int_hrep hS hSne B c hconv
        _ <= n * (n ^ k * matLinfNormInt A) := Nat.mul_le_mul_left n hc.2
        _ <= n * (n ^ k * 1) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left (n ^ k) hb.2)
        _ = n ^ (k + 1) := by rw [mul_one, Nat.pow_succ, mul_comm]

/-- Pure-`Nat` Proposition 6 (full-dimensional case): `gap S <= n ^ (k + 1)`. -/
theorem prop6_fullDim_gap_le_pow {n k : Nat} {S : Set (Fin n -> Rat)}
    (hS : Set.Subset S (cubeVertices n)) (hSne : S.Nonempty) (hfull : IsFullDim S)
    (heq : gcClosureIter k (intRelaxation S) = integerHull (intRelaxation S)) :
    gap S <= n ^ (k + 1) := by
  rw [<- gapInt_eq_gap_of_isFullDim hS hfull]
  exact prop6_gapInt_le_pow hS hSne heq

end Proposition6

/-! ## Section 5: Repaired Proposition 7 (n >= 2), Corollary 8, and Negative Controls -/

section Proposition7AndCor8

/-- `0/1` indicator vector of a finite coordinate family `A` in `Rat^m`. -/
def finsetInd {m : Nat} (A : Finset (Fin m)) : Fin m -> Rat :=
  fun i => if Membership.mem A i then 1 else 0

/-- Every `finsetInd A` belongs to `cubeVertices m`. -/
theorem finsetInd_mem_cubeVertices {m : Nat} (A : Finset (Fin m)) :
    Membership.mem (cubeVertices m) (finsetInd A) := fun i => by
  unfold finsetInd; by_cases h : Membership.mem A i
  . simp only [h, ite_true]; exact Or.inr rfl
  . simp only [h, ite_false]; exact Or.inl rfl

/-- `dotProduct u (finsetInd A) = Finset.sum A u`. -/
theorem dotProduct_finsetInd {m : Nat} (u : Fin m -> Rat) (A : Finset (Fin m)) :
    dotProduct u (finsetInd A) = Finset.sum A u := by
  unfold dotProduct finsetInd
  have hsub : Finset.sum A (fun i => u i * (if Membership.mem A i then (1 : Rat) else 0)) =
      Finset.sum Finset.univ (fun i => u i * (if Membership.mem A i then (1 : Rat) else 0)) :=
    Finset.sum_subset (Finset.subset_univ A) fun i _ hnot => by simp [hnot]
  rw [<- hsub]; exact Finset.sum_congr rfl fun i hi => by simp [hi]

/-- Exact divisibility of `2^k + 1` (odd `k`) and `2^k - 1` (even `k`) by `3`. -/
theorem pow_two_mod_three (k : Nat) : (k % 2 = 1 -> Dvd.dvd 3 (2 ^ k + 1)) /\ (k % 2 = 0 -> Dvd.dvd 3 (2 ^ k - 1)) := by
  induction k with
  | zero => exact And.intro (fun h => by omega) (fun _ => by simp)
  | succ k ih =>
    constructor
    . intro hodd
      cases ih.2 (by omega) with | intro q hq =>
        have hpos : 1 <= 2 ^ k := Nat.one_le_pow k 2 (by omega)
        refine Exists.intro (2 * q + 1) ?_
        rw [Nat.pow_succ]; omega
    . intro hev
      cases ih.1 (by omega) with | intro q hq =>
        have hpos : 1 <= 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
        refine Exists.intro (2 * q - 1) ?_
        have hq1 : 1 <= q := by omega
        rw [Nat.pow_succ]; omega

/-- The exact integer sequence `prop7Seq n k = (2^n - (-1)^k * 2^(n-k)) / 3` for `k <= n`. -/
def prop7Seq (n k : Nat) : Nat :=
  if k % 2 = 1 then (2 ^ n + 2 ^ (n - k)) / 3 else (2 ^ n - 2 ^ (n - k)) / 3

/-- Exact identity `3 * prop7Seq n k = 2^n + 2^(n - k)` for odd `k <= n`. -/
theorem prop7Seq_mul_three_odd {n k : Nat} (hkn : k <= n) (hodd : k % 2 = 1) :
    3 * prop7Seq n k = 2 ^ n + 2 ^ (n - k) := by
  unfold prop7Seq; simp only [hodd, ite_true]
  have hfact : 2 ^ n + 2 ^ (n - k) = 2 ^ (n - k) * (2 ^ k + 1) := by
    rw [mul_add, mul_one, <- Nat.pow_add, Nat.sub_add_cancel hkn]
  have hdvd : Dvd.dvd 3 (2 ^ n + 2 ^ (n - k)) := by
    rw [hfact]; exact dvd_mul_of_dvd_right ((pow_two_mod_three k).1 hodd) _
  exact Nat.mul_div_cancel' hdvd

/-- Exact identity `3 * prop7Seq n k + 2^(n - k) = 2^n` for even `k <= n`. -/
theorem prop7Seq_mul_three_even {n k : Nat} (hkn : k <= n) (hev : k % 2 = 0) :
    3 * prop7Seq n k + 2 ^ (n - k) = 2 ^ n := by
  unfold prop7Seq; have hne : Not (k % 2 = 1) := by omega
  simp only [hne, ite_false]
  have hle : 2 ^ (n - k) <= 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n k)
  have hfact : 2 ^ n - 2 ^ (n - k) = 2 ^ (n - k) * (2 ^ k - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, <- Nat.pow_add, Nat.sub_add_cancel hkn]
  have hdvd : Dvd.dvd 3 (2 ^ n - 2 ^ (n - k)) := by
    rw [hfact]; exact dvd_mul_of_dvd_right ((pow_two_mod_three k).2 hev) _
  have hdiv := Nat.mul_div_cancel' hdvd; omega

/-- `prop7Seq n 1 = 2^(n - 1)` for `1 <= n`. -/
theorem prop7Seq_one {n : Nat} (hn : 1 <= n) : 2 * prop7Seq n 1 = 2 ^ n := by
  have h3 := prop7Seq_mul_three_odd hn (by decide)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [<- Nat.sub_add_cancel hn, Nat.pow_succ, mul_comm]
  omega

/-- Recurrence `2 * prop7Seq n (k + 1) + prop7Seq n k = 2^n` for `k + 1 <= n`. -/
theorem prop7Seq_recurrence {n k : Nat} (hkn : k + 1 <= n) :
    2 * prop7Seq n (k + 1) + prop7Seq n k = 2 ^ n := by
  have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
    have heq : n - k = (n - (k + 1)) + 1 := by omega
    rw [heq, Nat.pow_succ, mul_comm]
  by_cases hodd : k % 2 = 1
  . have h1 := prop7Seq_mul_three_odd (by omega : k <= n) hodd
    have h2 := prop7Seq_mul_three_even hkn (by omega)
    omega
  . have h1 := prop7Seq_mul_three_even (by omega : k <= n) (by omega)
    have h2 := prop7Seq_mul_three_odd hkn (by omega)
    omega

/-- `prop7Seq n k <= 2^n` for `k <= n`. -/
theorem prop7Seq_le_pow {n k : Nat} (hkn : k <= n) : prop7Seq n k <= 2 ^ n := by
  by_cases hodd : k % 2 = 1
  . have h1 := prop7Seq_mul_three_odd hkn hodd
    have h2 : 2 ^ (n - k) <= 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n k)
    omega
  . have h1 := prop7Seq_mul_three_even hkn (by omega)
    have hle3 : 3 * prop7Seq n k <= 2 ^ n := Nat.le.intro h1
    omega

/-- `prop7Seq n n` is odd whenever `n >= 2`. -/
theorem prop7Seq_n_odd {n : Nat} (hn : 2 <= n) : prop7Seq n n % 2 = 1 := by
  have h2ev : 2 ^ n % 2 = 0 := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [<- Nat.sub_add_cancel (by omega : 1 <= n), Nat.pow_succ, mul_comm]
    omega
  by_cases hodd : n % 2 = 1
  . have h1 := prop7Seq_mul_three_odd (le_refl n) hodd; simp at h1; omega
  . have h1 := prop7Seq_mul_three_even (le_refl n) (by omega); simp at h1; omega

/-- Proposition 7 weight vector `c : Fin (2 * n + 2) -> Nat` (0-indexed). -/
def prop7Weight (n : Nat) (i : Fin (2 * n + 2)) : Nat :=
  if i.1 = 0 then 2 ^ n
  else if i.1 = 2 * n + 1 then 2 ^ n - prop7Seq n n
  else prop7Seq n ((i.1 + 1) / 2)

/-- Proposition 7 `0/1` vertex family `S_n` in `{0, 1}^(2n + 2)`. -/
def prop7Set (n : Nat) : Set (Fin (2 * n + 2) -> Rat) :=
  {x | Membership.mem (cubeVertices (2 * n + 2)) x /\
    ((2 ^ (n + 1) : Nat) : Rat) <= signedNatForm (prop7Weight n) Finset.univ EmptyCollection.emptyCollection x}

/-- `prop7Set n` is a subset of `cubeVertices (2 * n + 2)`. -/
theorem prop7Set_subset_cubeVertices (n : Nat) :
    Set.Subset (prop7Set n) (cubeVertices (2 * n + 2)) := fun _ hx => hx.1

/-- `signedNatForm (prop7Weight n) univ empty x = dotProduct (fun i => prop7Weight n i) x`. -/
theorem prop7_form_eq_dot (n : Nat) (x : Fin (2 * n + 2) -> Rat) :
    signedNatForm (prop7Weight n) Finset.univ EmptyCollection.emptyCollection x =
      dotProduct (fun i => (prop7Weight n i : Rat)) x := by
  unfold signedNatForm signedForm dotProduct; simp

/-- For `n >= 2`, the tight `0/1` points of `prop7Set n` uniquely span the facet hyperplane. -/
theorem prop7Set_tight_span {n : Nat} (hn : 2 <= n) :
    forall (u : Fin (2 * n + 2) -> Rat) (v : Rat),
      (forall x, Membership.mem (prop7Set n) x ->
        dotProduct (signedNormal (fun i => (prop7Weight n i : Rat)) Finset.univ EmptyCollection.emptyCollection) x =
          signedRhs (fun i => (prop7Weight n i : Rat)) EmptyCollection.emptyCollection ((2 ^ (n + 1) : Nat) : Rat) ->
        dotProduct u x = v) ->
      exists t : Rat,
        u = HSMul.hSMul t
          (signedNormal (fun i => (prop7Weight n i : Rat)) Finset.univ EmptyCollection.emptyCollection) /\
        v = t * signedRhs (fun i => (prop7Weight n i : Rat))
          EmptyCollection.emptyCollection ((2 ^ (n + 1) : Nat) : Rat) := by
  intro u v huv
  have hnorm : signedNormal (fun i => (prop7Weight n i : Rat)) Finset.univ EmptyCollection.emptyCollection =
      fun i => (prop7Weight n i : Rat) := by funext i; unfold signedNormal; simp
  have hrhs : signedRhs (fun i => (prop7Weight n i : Rat)) EmptyCollection.emptyCollection ((2 ^ (n + 1) : Nat) : Rat) =
      ((2 ^ (n + 1) : Nat) : Rat) := by unfold signedRhs; simp
  rw [hnorm, hrhs] at huv; rw [hnorm, hrhs]
  have htightA : forall A : Finset (Fin (2 * n + 2)),
      Finset.sum A (prop7Weight n) = 2 ^ (n + 1) -> Finset.sum A u = v := by
    intro A hA
    have hdot_c : dotProduct (fun i => (prop7Weight n i : Rat)) (finsetInd A) = ((2 ^ (n + 1) : Nat) : Rat) := by
      rw [dotProduct_finsetInd, <- Nat.cast_sum, hA]
    have hmem : Membership.mem (prop7Set n) (finsetInd A) :=
      And.intro (finsetInd_mem_cubeVertices A) (by rw [prop7_form_eq_dot, hdot_c])
    rw [<- dotProduct_finsetInd]; exact huv (finsetInd A) hmem hdot_c
  let mkF : forall (m : Nat), m < 2 * n + 2 -> Fin (2 * n + 2) := fun m hm => Fin.mk m hm
  have mkF_ne : forall (m1 m2 : Nat) (h1 : m1 < 2 * n + 2) (h2 : m2 < 2 * n + 2),
      Ne m1 m2 -> Ne (mkF m1 h1) (mkF m2 h2) := fun _ _ _ _ h heq => h (congrArg Fin.val heq)
  have h3 : forall (a b c : Fin (2 * n + 2)), Ne a b -> Ne a c -> Ne b c ->
      prop7Weight n a + prop7Weight n b + prop7Weight n c = 2 ^ (n + 1) -> u a + u b + u c = v := by
    intro a b c hab hac hbc hsum
    have h1 : Finset.sum ({a, b, c} : Finset (Fin (2 * n + 2))) (prop7Weight n) = 2 ^ (n + 1) := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; omega
    have h2 := htightA {a, b, c} h1
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at h2; linarith
  have h4 : forall (a b c d : Fin (2 * n + 2)),
      Ne a b -> Ne a c -> Ne a d -> Ne b c -> Ne b d -> Ne c d ->
      prop7Weight n a + prop7Weight n b + prop7Weight n c + prop7Weight n d = 2 ^ (n + 1) ->
      u a + u b + u c + u d = v := by
    intro a b c d hab hac had hbc hbd hcd hsum
    have h1 : Finset.sum ({a, b, c, d} : Finset (Fin (2 * n + 2))) (prop7Weight n) = 2 ^ (n + 1) := by
      rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
          Finset.sum_pair hcd]; omega
    have h2 := htightA {a, b, c, d} h1
    rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_pair hcd] at h2; linarith
  have hw0 : prop7Weight n (mkF 0 (by omega)) = 2 ^ n := by simp [prop7Weight, mkF]
  have hw_last : prop7Weight n (mkF (2 * n + 1) (by omega)) = 2 ^ n - prop7Seq n n := by
    simp [prop7Weight, mkF]
  have hw_mid : forall (m : Nat) (hm : m < 2 * n + 2), 1 <= m -> m <= 2 * n ->
      prop7Weight n (mkF m hm) = prop7Seq n ((m + 1) / 2) := fun m hm h1 h2 => by
    unfold prop7Weight mkF; simp [show Ne m 0 by omega, show Ne m (2 * n + 1) by omega]
  have h2pow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  have eq012 : u (mkF 0 (by omega)) + u (mkF 1 (by omega)) + u (mkF 2 (by omega)) = v :=
    h3 _ _ _ (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (by
      rw [hw0, hw_mid 1 _ (by omega) (by omega), hw_mid 2 _ (by omega) (by omega)]
      have d1 : (1 + 1) / 2 = 1 := rfl
      rw [d1]
      have h1 := prop7Seq_one (by omega : 1 <= n)
      omega)
  have eq_end1 : u (mkF 0 (by omega)) + u (mkF (2 * n - 1) (by omega)) + u (mkF (2 * n + 1) (by omega)) = v :=
    h3 _ _ _ (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (by
      rw [hw0, hw_mid (2 * n - 1) _ (by omega) (by omega), hw_last]
      have hd : (2 * n - 1 + 1) / 2 = n := by omega
      rw [hd]
      have hle := prop7Seq_le_pow (le_refl n)
      omega)
  have eq_end2 : u (mkF 0 (by omega)) + u (mkF (2 * n) (by omega)) + u (mkF (2 * n + 1) (by omega)) = v :=
    h3 _ _ _ (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (by
      rw [hw0, hw_mid (2 * n) _ (by omega) (by omega), hw_last]
      have hd : (2 * n + 1) / 2 = n := by omega
      rw [hd]
      have hle := prop7Seq_le_pow (le_refl n)
      omega)
  have eq_wrap : u (mkF 1 (by omega)) + u (mkF 2 (by omega)) +
      u (mkF (2 * n) (by omega)) + u (mkF (2 * n + 1) (by omega)) = v :=
    h4 _ _ _ _ (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega))
      (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (by
      rw [hw_mid 1 _ (by omega) (by omega), hw_mid 2 _ (by omega) (by omega),
          hw_mid (2 * n) _ (by omega) (by omega), hw_last]
      have d1 : (1 + 1) / 2 = 1 := rfl
      have hd : (2 * n + 1) / 2 = n := by omega
      rw [d1, hd]
      have h1 := prop7Seq_one (by omega : 1 <= n)
      have hle := prop7Seq_le_pow (le_refl n)
      omega)
  have eq_stepA : forall (k : Nat) (hk1 : 2 <= k) (hk2 : k <= n),
      u (mkF 0 (by omega)) + u (mkF (2 * k - 3) (by omega)) +
      u (mkF (2 * k - 1) (by omega)) + u (mkF (2 * k) (by omega)) = v := fun k hk1 hk2 =>
    h4 _ _ _ _ (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega))
      (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (by
      rw [hw0, hw_mid (2 * k - 3) _ (by omega) (by omega),
          hw_mid (2 * k - 1) _ (by omega) (by omega), hw_mid (2 * k) _ (by omega) (by omega)]
      have d1 : (2 * k - 3 + 1) / 2 = k - 1 := by omega
      have d2 : (2 * k - 1 + 1) / 2 = k := by omega
      have d3 : (2 * k + 1) / 2 = k := by omega
      rw [d1, d2, d3]
      have hrec := prop7Seq_recurrence (n := n) (k := k - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 <= k)] at hrec
      omega)
  have eq_stepB : forall (k : Nat) (hk1 : 2 <= k) (hk2 : k <= n),
      u (mkF 0 (by omega)) + u (mkF (2 * k - 2) (by omega)) +
      u (mkF (2 * k - 1) (by omega)) + u (mkF (2 * k) (by omega)) = v := fun k hk1 hk2 =>
    h4 _ _ _ _ (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega))
      (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (mkF_ne _ _ _ _ (by omega)) (by
      rw [hw0, hw_mid (2 * k - 2) _ (by omega) (by omega),
          hw_mid (2 * k - 1) _ (by omega) (by omega), hw_mid (2 * k) _ (by omega) (by omega)]
      have d1 : (2 * k - 2 + 1) / 2 = k - 1 := by omega
      have d2 : (2 * k - 1 + 1) / 2 = k := by omega
      have d3 : (2 * k + 1) / 2 = k := by omega
      rw [d1, d2, d3]
      have hrec := prop7Seq_recurrence (n := n) (k := k - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 <= k)] at hrec
      omega)
  have hpair_eq : forall (k : Nat) (hk1 : 1 <= k) (hk2 : k <= n),
      u (mkF (2 * k - 1) (by omega)) = u (mkF (2 * k) (by omega)) := by
    intro k hk1 hk2
    by_cases hkn : k = n
    . subst hkn; linarith
    . have hA := eq_stepA (k + 1) (by omega) (by omega)
      have hB := eq_stepB (k + 1) (by omega) (by omega)
      have f1 : mkF (2 * (k + 1) - 3) (by omega) = mkF (2 * k - 1) (by omega) :=
        Fin.ext (show 2 * (k + 1) - 3 = 2 * k - 1 by omega)
      have f2 : mkF (2 * (k + 1) - 2) (by omega) = mkF (2 * k) (by omega) :=
        Fin.ext (show 2 * (k + 1) - 2 = 2 * k by omega)
      rw [f1] at hA; rw [f2] at hB; linarith
  let u0 : Rat := u (mkF 0 (by omega))
  let t : Rat := u0 / ((2 ^ n : Nat) : Rat)
  have hpow_ne : Ne ((2 ^ n : Nat) : Rat) 0 := by positivity
  have hu0_eq : u (mkF 0 (by omega)) = t * ((2 ^ n : Nat) : Rat) := by
    change u0 = t * ((2 ^ n : Nat) : Rat); dsimp only [t]; field_simp [hpow_ne]
  have hv_eq : v = 2 * u (mkF 0 (by omega)) := by
    have h12 : u (mkF 1 (by omega)) + u (mkF 2 (by omega)) = u (mkF 0 (by omega)) := by linarith
    linarith
  have hu_seq : forall (k : Nat) (hk1 : 1 <= k) (hk2 : k <= n),
      u (mkF (2 * k - 1) (by omega)) = t * (prop7Seq n k : Rat) /\
      u (mkF (2 * k) (by omega)) = t * (prop7Seq n k : Rat) := by
    intro k; induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk1 hk2
      by_cases hk0 : k = 0
      . subst hk0
        have hp1 := hpair_eq 1 (by omega) (by omega)
        have hseq1 : (2 : Rat) * (prop7Seq n 1 : Rat) = ((2 ^ n : Nat) : Rat) := by
          exact_mod_cast prop7Seq_one (by omega : 1 <= n)
        have hmul1 : t * ((2 : Rat) * (prop7Seq n 1 : Rat)) = t * ((2 ^ n : Nat) : Rat) := by rw [hseq1]
        have h1 : u (mkF 1 (by omega)) = t * (prop7Seq n 1 : Rat) := by linarith
        exact And.intro h1 (by linarith)
      . have hprev := (ih (by omega) (by omega)).2
        have hpeq := hpair_eq (k + 1) (by omega) hk2
        have hB := eq_stepB (k + 1) (by omega) hk2
        have f2 : mkF (2 * (k + 1) - 2) (by omega) = mkF (2 * k) (by omega) :=
          Fin.ext (show 2 * (k + 1) - 2 = 2 * k by omega)
        rw [f2, hprev] at hB
        have hrecQ : (2 : Rat) * (prop7Seq n (k + 1) : Rat) + (prop7Seq n k : Rat) = ((2 ^ n : Nat) : Rat) := by
          exact_mod_cast prop7Seq_recurrence (n := n) (k := k) hk2
        have hmul_rec : t * ((2 : Rat) * (prop7Seq n (k + 1) : Rat) + (prop7Seq n k : Rat)) =
            t * ((2 ^ n : Nat) : Rat) := by rw [hrecQ]
        have h1 : u (mkF (2 * (k + 1) - 1) (by omega)) = t * (prop7Seq n (k + 1) : Rat) := by linarith
        exact And.intro h1 (by linarith)
  refine Exists.intro t (And.intro ?_ ?_)
  . funext i; show u i = t * (prop7Weight n i : Rat)
    have hiLt : i.1 < 2 * n + 2 := i.2
    by_cases h0 : i.1 = 0
    . have hieq : i = mkF 0 (by omega) := Fin.ext h0
      rw [hieq, hw0]; exact hu0_eq
    . by_cases hlast : i.1 = 2 * n + 1
      . have hieq : i = mkF (2 * n + 1) (by omega) := Fin.ext hlast
        rw [hieq, hw_last, Nat.cast_sub (prop7Seq_le_pow (le_refl n))]
        have h2n := (hu_seq n (by omega) (le_refl n)).2
        linarith
      . let k : Nat := (i.1 + 1) / 2
        have hk1 : 1 <= k := by dsimp only [k]; omega
        have hk2 : k <= n := by dsimp only [k]; omega
        have hwk : prop7Weight n i = prop7Seq n k := by
          have := hw_mid i.1 hiLt (by omega) (by omega); exact this
        rw [hwk]
        by_cases hpar : i.1 % 2 = 1
        . have hieq : i = mkF (2 * k - 1) (by omega) := Fin.ext (show i.1 = 2 * k - 1 by dsimp only [k]; omega)
          rw [hieq]; exact (hu_seq k hk1 hk2).1
        . have hieq : i = mkF (2 * k) (by omega) := Fin.ext (show i.1 = 2 * k by dsimp only [k]; omega)
          rw [hieq]; exact (hu_seq k hk1 hk2).2
  . rw [hv_eq, hu0_eq, h2pow, Nat.cast_add]; ring

/-- For `n >= 2`, `prop7Set n` has `allOnes` as a strict interior point and is full-dimensional. -/
theorem prop7Set_strict_and_isFullDim {n : Nat} (hn : 2 <= n) :
    (exists xIn, Membership.mem (prop7Set n) xIn /\
      ((2 ^ (n + 1) : Nat) : Rat) < signedNatForm (prop7Weight n) Finset.univ EmptyCollection.emptyCollection xIn) /\
    IsFullDim (prop7Set n) := by
  let xAll : Fin (2 * n + 2) -> Rat := fun _ => 1
  have hsum_gt : 2 ^ (n + 1) < Finset.sum Finset.univ (prop7Weight n) := by
    let f0 : Fin (2 * n + 2) := Fin.mk 0 (by omega)
    let f1 : Fin (2 * n + 2) := Fin.mk 1 (by omega)
    let f2 : Fin (2 * n + 2) := Fin.mk 2 (by omega)
    let f3 : Fin (2 * n + 2) := Fin.mk 3 (by omega)
    have hsub : LE.le ({f0, f1, f2, f3} : Finset (Fin (2 * n + 2))) Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := prop7Weight n) hsub
    have h23 : Ne f2 f3 := fun h => by have := congrArg Fin.val h; dsimp [f2, f3] at this; omega
    rw [Finset.sum_insert (by simp [f0, f1, f2, f3]), Finset.sum_insert (by simp [f1, f2, f3]),
        Finset.sum_pair h23] at hle
    have hw0 : prop7Weight n f0 = 2 ^ n := by simp [prop7Weight, f0]
    have hw1 : prop7Weight n f1 = prop7Seq n 1 := by
      unfold prop7Weight; dsimp only [f1]
      have hne : Ne n 0 := by omega
      simp [hne]
    have hw2 : prop7Weight n f2 = prop7Seq n 1 := by
      unfold prop7Weight; dsimp only [f2]
      have hne : Ne (2 : Nat) (2 * n + 1) := by omega
      simp [hne]
    have hw3 : prop7Weight n f3 = prop7Seq n 2 := by
      unfold prop7Weight; dsimp only [f3]
      have hne : Ne (3 : Nat) (2 * n + 1) := by omega
      simp [hne]
    have hseq1 := prop7Seq_one (by omega : 1 <= n)
    have hseq2_3 := prop7Seq_mul_three_even (n := n) (k := 2) hn (by decide)
    have hpow2 : 2 ^ (n - 2) < 2 ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2n1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    change prop7Weight n f0 + (prop7Weight n f1 + (prop7Weight n f2 + prop7Weight n f3)) <=
      Finset.sum Finset.univ (prop7Weight n) at hle
    rw [hw0, hw1, hw2, hw3] at hle
    omega
  have hval_all : signedNatForm (prop7Weight n) Finset.univ EmptyCollection.emptyCollection xAll =
      ((Finset.sum Finset.univ (prop7Weight n) : Nat) : Rat) := by
    rw [prop7_form_eq_dot]; unfold dotProduct xAll; simp [Nat.cast_sum]
  have hgt_all : ((2 ^ (n + 1) : Nat) : Rat) <
      signedNatForm (prop7Weight n) Finset.univ EmptyCollection.emptyCollection xAll := by
    rw [hval_all]; exact_mod_cast hsum_gt
  have hxAll_mem : Membership.mem (prop7Set n) xAll :=
    And.intro (fun _ => Or.inr rfl) (le_of_lt hgt_all)
  refine And.intro (Exists.intro xAll (And.intro hxAll_mem hgt_all)) ?_
  intro u v huv
  cases prop7Set_tight_span hn u v (fun x hx _ => huv x hx) with
  | intro t ht =>
    have h1 := huv xAll hxAll_mem
    have hnorm : signedNormal (fun i => (prop7Weight n i : Rat)) Finset.univ EmptyCollection.emptyCollection =
        fun i => (prop7Weight n i : Rat) := by funext i; unfold signedNormal; simp
    have hrhs : signedRhs (fun i => (prop7Weight n i : Rat))
        EmptyCollection.emptyCollection ((2 ^ (n + 1) : Nat) : Rat) = ((2 ^ (n + 1) : Nat) : Rat) := by
      unfold signedRhs; simp
    rw [hnorm, hrhs] at ht
    rw [ht.1, ht.2, smul_dotProduct, smul_eq_mul, <- prop7_form_eq_dot] at h1
    have ht0 : t = 0 := by nlinarith
    rw [ht0, zero_smul, zero_mul] at ht; exact ht

/-- For `n >= 2`, the Proposition 7 weight vector is primitive (`gcd = 1`). -/
theorem prop7Set_primitive {n : Nat} (hn : 2 <= n) :
    forall g : Nat, (forall i : Fin (2 * n + 2),
      Dvd.dvd g (signedNormalInt (prop7Weight n) Finset.univ EmptyCollection.emptyCollection i).natAbs) -> g = 1 := by
  intro g hg
  have h0 := hg (Fin.mk 0 (by omega))
  have h2n := hg (Fin.mk (2 * n) (by omega))
  have ha0 : (signedNormalInt (prop7Weight n) Finset.univ EmptyCollection.emptyCollection
      (Fin.mk 0 (by omega))).natAbs = 2 ^ n := by unfold signedNormalInt prop7Weight; simp
  have ha2n : (signedNormalInt (prop7Weight n) Finset.univ EmptyCollection.emptyCollection
      (Fin.mk (2 * n) (by omega))).natAbs = prop7Seq n n := by
    unfold signedNormalInt prop7Weight
    have h1 : Ne (2 * n) 0 := by omega
    have h3 : (2 * n + 1) / 2 = n := by omega
    simp [h1, h3]
  rw [ha0] at h0; rw [ha2n] at h2n
  have hodd := prop7Seq_n_odd hn
  have hcop2 : Nat.Coprime 2 (prop7Seq n n) := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
  have hcop : Nat.Coprime (2 ^ n) (prop7Seq n n) := hcop2.pow_left n
  exact Nat.eq_one_of_dvd_one (Eq.subst hcop.gcd_eq_one (Nat.dvd_gcd h0 h2n))

/-- Uniform deficit-sum proof that `notch (prop7Set n) <= 7` for EVERY `n >= 2` (without sorting!). -/
theorem prop7Set_notch_le_seven {n : Nat} (hn : 2 <= n) : notch (prop7Set n) <= 7 := by
  apply notch_le_of_hasNotchLe
  intro I J hdisj hdim
  -- Every coordinate outside `I` can be assigned `1`; its support `A := univ \ I` has `|A| >= 7`.
  let A : Finset (Fin (2 * n + 2)) := Finset.univ \ I
  have hA_card : 7 <= A.card := by
    dsimp only [A]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  -- Define per-coordinate deficit `defi i` against `(85 / 256) * 2^n`.
  let defi : Fin (2 * n + 2) -> Nat := fun i =>
    if i.1 = 3 \/ i.1 = 4 then 21
    else if i.1 = 7 \/ i.1 = 8 then 5
    else if i.1 = 11 \/ i.1 = 12 then 1
    else 0
  have hbound : forall i : Fin (2 * n + 2), 85 * 2 ^ n <= 256 * prop7Weight n i + defi i * 2 ^ n := by
    intro i
    have hiLt : i.1 < 2 * n + 2 := i.2
    have hpow2 : 4 <= 2 ^ n := by
      calc 4 = 2 ^ 2 := by decide
        _ <= 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    by_cases h0 : i.1 = 0
    . have hw : prop7Weight n i = 2 ^ n := by unfold prop7Weight; simp [h0]
      rw [hw]; omega
    . by_cases hlast : i.1 = 2 * n + 1
      . have hw : prop7Weight n i = 2 ^ n - prop7Seq n n := by unfold prop7Weight; simp [hlast]
        rw [hw]
        have hle := prop7Seq_le_pow (le_refl n)
        have h3le : 3 * prop7Seq n n <= 2 ^ n + 1 := by
          by_cases hodd : n % 2 = 1
          . have := prop7Seq_mul_three_odd (le_refl n) hodd; simp at this; omega
          . have := prop7Seq_mul_three_even (le_refl n) (by omega); simp at this; omega
        have hbase : 85 * 2 ^ n <= 256 * (2 ^ n - prop7Seq n n) := by omega
        omega
      . let k : Nat := (i.1 + 1) / 2
        have hkn : k <= n := by dsimp only [k]; omega
        have hw : prop7Weight n i = prop7Seq n k := by unfold prop7Weight; simp [h0, hlast]; rfl
        rw [hw]
        by_cases hodd : k % 2 = 1
        . have h3 := prop7Seq_mul_three_odd hkn hodd
          have hpos : 1 <= 2 ^ (n - k) := Nat.one_le_pow _ _ (by omega)
          have hbase : 85 * 2 ^ n <= 256 * prop7Seq n k := by omega
          omega
        . have hev : k % 2 = 0 := by omega
          have h3 := prop7Seq_mul_three_even hkn hev
          have hkge2 : 2 <= k := by dsimp only [k]; omega
          by_cases hk2 : k = 2
          . have hdef : defi i = 21 := by
              have h34 : i.1 = 3 \/ i.1 = 4 := by dsimp only [k] at hk2; omega
              dsimp only [defi]; simp [h34]
            rw [hk2] at h3; rw [hdef, hk2]
            have hp : 2 ^ n = 4 * 2 ^ (n - 2) := by
              calc 2 ^ n = 2 ^ (n - 2 + 2) := by rw [Nat.sub_add_cancel hn]
                _ = 2 ^ (n - 2) * 2 ^ 2 := Nat.pow_add 2 (n - 2) 2
                _ = 4 * 2 ^ (n - 2) := by ring
            omega
          . by_cases hk4 : k = 4
            . have hdef : defi i = 5 := by
                have h78 : i.1 = 7 \/ i.1 = 8 := by dsimp only [k] at hk4; omega
                have h34 : Not (i.1 = 3 \/ i.1 = 4) := by omega
                dsimp only [defi]; simp [h34, h78]
              rw [hk4] at h3; rw [hdef, hk4]
              have hp : 2 ^ n = 16 * 2 ^ (n - 4) := by
                have hn4 : 4 <= n := by omega
                calc 2 ^ n = 2 ^ (n - 4 + 4) := by rw [Nat.sub_add_cancel hn4]
                  _ = 2 ^ (n - 4) * 2 ^ 4 := Nat.pow_add 2 (n - 4) 4
                  _ = 16 * 2 ^ (n - 4) := by ring
              omega
            . by_cases hk6 : k = 6
              . have hdef : defi i = 1 := by
                  have h1112 : i.1 = 11 \/ i.1 = 12 := by dsimp only [k] at hk6; omega
                  have h34 : Not (i.1 = 3 \/ i.1 = 4) := by omega
                  have h78 : Not (i.1 = 7 \/ i.1 = 8) := by omega
                  dsimp only [defi]; simp [h34, h78, h1112]
                rw [hk6] at h3; rw [hdef, hk6]
                have hp : 2 ^ n = 64 * 2 ^ (n - 6) := by
                  have hn6 : 6 <= n := by omega
                  calc 2 ^ n = 2 ^ (n - 6 + 6) := by rw [Nat.sub_add_cancel hn6]
                    _ = 2 ^ (n - 6) * 2 ^ 6 := Nat.pow_add 2 (n - 6) 6
                    _ = 64 * 2 ^ (n - 6) := by ring
                omega
              . have hk8 : 8 <= k := by omega
                have hpow_le : 256 * 2 ^ (n - k) <= 2 ^ n := by
                  have h256 : (256 : Nat) = 2 ^ 8 := by decide
                  rw [h256, <- Nat.pow_add]
                  exact Nat.pow_le_pow_right (by omega) (by omega)
                have hbase : 85 * 2 ^ n <= 256 * prop7Seq n k := by omega
                omega
  -- Total deficit across all indices is at most `2 * (21 + 5 + 1) = 54`.
  have hdef_sum : Finset.sum A defi <= 54 := by
    have h1 := Finset.sum_le_sum_of_subset (f := defi) (Finset.subset_univ A)
    let S6 : Finset (Fin (2 * n + 2)) := Finset.univ.filter fun i : Fin (2 * n + 2) =>
      i.1 = 3 \/ i.1 = 4 \/ i.1 = 7 \/ i.1 = 8 \/ i.1 = 11 \/ i.1 = 12
    have h2 : Finset.sum Finset.univ defi = Finset.sum S6 defi := by
      symm; apply Finset.sum_subset (Finset.subset_univ S6); intro i _ hnot
      have hno : Not (i.1 = 3 \/ i.1 = 4 \/ i.1 = 7 \/ i.1 = 8 \/ i.1 = 11 \/ i.1 = 12) := fun h =>
        hnot (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) h))
      have a1 : Not (i.1 = 3 \/ i.1 = 4) := fun h => hno (by rcases h with h | h <;> omega)
      have a2 : Not (i.1 = 7 \/ i.1 = 8) := fun h => hno (by rcases h with h | h <;> omega)
      have a3 : Not (i.1 = 11 \/ i.1 = 12) := fun h => hno (by rcases h with h | h <;> omega)
      show (if i.1 = 3 \/ i.1 = 4 then 21 else if i.1 = 7 \/ i.1 = 8 then 5
        else if i.1 = 11 \/ i.1 = 12 then 1 else 0) = 0
      simp [a1, a2, a3]
    have h3 : Finset.sum S6 defi <= 54 := by
      let fD : Nat -> Nat := fun m =>
        if m = 3 \/ m = 4 then 21 else if m = 7 \/ m = 8 then 5 else if m = 11 \/ m = 12 then 1 else 0
      have himg : Finset.sum S6 defi = Finset.sum (S6.image Fin.val) fD := by
        rw [Finset.sum_image (fun a _ b _ heq => Fin.ext heq)]
      have hsub13 : LE.le (S6.image Fin.val) (Finset.range 13) := by
        intro m hm; cases Finset.mem_image.mp hm with | intro i hi =>
          have hp := (Finset.mem_filter.mp hi.1).2; rw [<- hi.2]; apply Finset.mem_range.mpr; omega
      have hle13 := Finset.sum_le_sum_of_subset (f := fD) hsub13
      have heval : Finset.sum (Finset.range 13) fD = 54 := by decide
      calc Finset.sum S6 defi = Finset.sum (S6.image Fin.val) fD := himg
        _ <= Finset.sum (Finset.range 13) fD := hle13
        _ = 54 := heval
    calc Finset.sum A defi <= Finset.sum Finset.univ defi := h1
      _ = Finset.sum S6 defi := h2
      _ <= 54 := h3
  have hsum_A : 2 ^ (n + 1) <= Finset.sum A (prop7Weight n) := by
    have h1 := Finset.sum_le_sum (s := A) fun i _ => hbound i
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, <- Finset.mul_sum, <- Finset.sum_mul] at h1
    change A.card * (85 * 2 ^ n) <= 256 * Finset.sum A (prop7Weight n) + Finset.sum A defi * 2 ^ n at h1
    have h7 : 7 * (85 * 2 ^ n) <= A.card * (85 * 2 ^ n) := Nat.mul_le_mul_right _ hA_card
    have h54 : Finset.sum A defi * 2 ^ n <= 54 * 2 ^ n := Nat.mul_le_mul_right _ hdef_sum
    have h2n1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have hlin : 541 * 2 ^ n <= 256 * Finset.sum A (prop7Weight n) := by omega
    omega
  refine Exists.intro (finsetInd A) (And.intro (And.intro ?_ (And.intro ?_ ?_)) ?_)
  . exact cubeVertices_subset_unitCube _ (finsetInd_mem_cubeVertices A)
  . intro i hi; unfold finsetInd; dsimp only [A]; simp [hi]
  . intro j hj; unfold finsetInd; dsimp only [A]; simp [Finset.disjoint_right.mp hdisj hj]
  . refine And.intro (finsetInd_mem_cubeVertices A) ?_
    rw [prop7_form_eq_dot, dotProduct_finsetInd, <- Nat.cast_sum]
    exact_mod_cast hsum_A

/-- Repaired Proposition 7 (`n >= 2`): `prop7Set n` in `{0, 1}^(2n + 2)` has `notch <= 7` and
`2 ^ (n + 1) <= gap (prop7Set n)` (and even `2 ^ (n + 1) <= gapInt (prop7Set n)`). -/
theorem prop7_notch_le_seven_and_gap_ge_pow {n : Nat} (hn : 2 <= n) :
    notch (prop7Set n) <= 7 /\
    2 ^ (n + 1) <= gapInt (prop7Set n) /\
    2 ^ (n + 1) <= gap (prop7Set n) := by
  have ha_ne : Ne (signedNormal (fun i => (prop7Weight n i : Rat)) Finset.univ EmptyCollection.emptyCollection) 0 := by
    intro h0; have h := congrFun h0 (Fin.mk 0 (by omega))
    unfold signedNormal prop7Weight at h; simp at h
  have hgapInt : 2 ^ (n + 1) <= gapInt (prop7Set n) :=
    signed_facet_delta_le_gapInt (prop7Set_subset_cubeVertices n) (prop7Weight n)
      (Finset.disjoint_empty_right _) (2 ^ (n + 1)) ha_ne
      (fun _ hx => hx.2) (prop7Set_tight_span hn)
      (prop7Set_strict_and_isFullDim hn).1 (prop7Set_primitive hn)
  exact And.intro (prop7Set_notch_le_seven hn)
    (And.intro hgapInt (le_trans hgapInt (gapInt_le_gap (prop7Set_subset_cubeVertices n))))

/-- Corollary 8 (`n >= 2`): `R := intRelaxation (prop7Set n)` has `notch <= 7`, and every `k`
with `gcClosureIter k R = integerHull R` satisfies `2 ^ (n + 1) <= (2 * n + 2) ^ (k + 1)` and
`n + 1 <= (k + 1) * Nat.clog 2 (2 * n + 2)` (`Omega(n / log n)` CG-rank). -/
theorem cor8_notch_seven_rank_lower_bound {n k : Nat} (hn : 2 <= n)
    (heq : gcClosureIter k (intRelaxation (prop7Set n)) = integerHull (intRelaxation (prop7Set n))) :
    notch (prop7Set n) <= 7 /\
    2 ^ (n + 1) <= (2 * n + 2) ^ (k + 1) /\
    n + 1 <= (k + 1) * Nat.clog 2 (2 * n + 2) := by
  have hp7 := prop7_notch_le_seven_and_gap_ge_pow hn
  have hSne : (prop7Set n).Nonempty := by
    cases (prop7Set_strict_and_isFullDim hn).1 with | intro x hx => exact Exists.intro x hx.1
  have hpow : 2 ^ (n + 1) <= (2 * n + 2) ^ (k + 1) :=
    le_trans hp7.2.1 (prop6_gapInt_le_pow (prop7Set_subset_cubeVertices n) hSne heq)
  have hclog : 2 * n + 2 <= 2 ^ Nat.clog 2 (2 * n + 2) := Nat.le_pow_clog (by omega) (2 * n + 2)
  have hpow2 : 2 ^ (n + 1) <= 2 ^ ((k + 1) * Nat.clog 2 (2 * n + 2)) := by
    calc 2 ^ (n + 1) <= (2 * n + 2) ^ (k + 1) := hpow
      _ <= (2 ^ Nat.clog 2 (2 * n + 2)) ^ (k + 1) := Nat.pow_le_pow_left hclog (k + 1)
      _ = 2 ^ ((k + 1) * Nat.clog 2 (2 * n + 2)) := by rw [<- Nat.pow_mul, mul_comm]
  have hlin : n + 1 <= (k + 1) * Nat.clog 2 (2 * n + 2) :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow2
  exact And.intro hp7.1 (And.intro hpow hlin)

/-- Negative control (`[BFHW16-E1]`, `n = 0`): `2 * c_2 = 1` has no integer solution and
`gap empty = 1 < 2 ^ (0 + 1)`. -/
theorem prop7_nc_zero :
    Not (exists c2 : Int, 2 * c2 = 1) /\
    gap (EmptyCollection.emptyCollection : Set (Fin 2 -> Rat)) < 2 ^ (0 + 1) := by
  refine And.intro (fun h => by cases h with | intro c hc => omega) ?_
  rw [gap_empty]; decide

/-- Negative control family (`[BFHW16-E1]`, `n = 1`): `{x in {0,1}^4 | 2 x_0 + x_1 + x_2 + x_3 >= 4}`. -/
def prop7SetOne : Set (Fin 4 -> Rat) :=
  {x | Membership.mem (cubeVertices 4) x /\ (4 : Rat) <= 2 * x 0 + x 1 + x 2 + x 3}

/-- Negative control (`[BFHW16-E1]`, `n = 1`): `x_0 = 1` identically on `prop7SetOne` (not
full-dimensional) and `gap prop7SetOne <= 2 < 4 = 2 ^ (1 + 1)`. -/
theorem prop7_nc_one :
    (forall x, Membership.mem prop7SetOne x -> x 0 = 1) /\
    gap prop7SetOne <= 2 /\ gap prop7SetOne < 2 ^ (1 + 1) := by
  have hx0_eq : forall x, Membership.mem prop7SetOne x -> x 0 = 1 := by
    intro x hx
    have hcb := cubeVertices_subset_unitCube 4 hx.1
    rcases hx.1 0 with h0 | h1
    . linarith [(hcb 1).2, (hcb 2).2, (hcb 3).2, hx.2]
    . exact h1
  -- Exhibit a `0/1`-spanned H-rep of `conv(prop7SetOne)` with max RHS `2`:
  -- rows `0..7` = box `0 <= x_i <= 1` (`delta = 0`), row `8` = `x_0 >= 1` (`delta = 1`),
  -- row `9` = `x_1 + x_2 + x_3 >= 2` (`delta = 2`).
  let I9 : Finset (Fin 4) := {1, 2, 3}
  have hsp8 : IsZeroOneSpanned (fun _ : Fin 4 => 1) ({0} : Finset (Fin 4)) EmptyCollection.emptyCollection 1 := by
    have hne : Ne (signedNormal (fun _ : Fin 4 => ((1 : Nat) : Rat)) EmptyCollection.emptyCollection {0}) 0 := by
      intro h0; have h := congrFun h0 0; unfold signedNormal at h; simp at h
    simpa using isZeroOneSpanned_swap (Finset.disjoint_empty_left {0}) (by simp) (isZeroOneSpanned_box_one 0) hne
  have hsp9 : IsZeroOneSpanned (fun _ : Fin 4 => 1) I9 EmptyCollection.emptyCollection 2 := by
    left
    have ha_eq : forall i : Fin 4, signedNormal (fun _ : Fin 4 => ((1 : Nat) : Rat)) I9
        EmptyCollection.emptyCollection i = if Membership.mem I9 i then 1 else 0 := fun i => by
      unfold signedNormal; simp
    have hb_eq : signedRhs (fun _ : Fin 4 => ((1 : Nat) : Rat))
        EmptyCollection.emptyCollection ((2 : Nat) : Rat) = 2 := by unfold signedRhs; simp
    refine And.intro (fun h0 => by have h := congrFun h0 1; rw [ha_eq 1] at h; simp [I9] at h) ?_
    intro u v huv
    have ht : forall A : Finset (Fin 4),
        Finset.sum A (fun i => if Membership.mem I9 i then (1 : Rat) else 0) = 2 -> Finset.sum A u = v := fun A hA => by
      rw [<- dotProduct_finsetInd]
      apply huv (finsetInd A) (finsetInd_mem_cubeVertices A)
      rw [hb_eq, dotProduct_finsetInd]
      have hcongr : Finset.sum A
          (signedNormal (fun _ : Fin 4 => ((1 : Nat) : Rat)) I9 EmptyCollection.emptyCollection) =
          Finset.sum A (fun i => if Membership.mem I9 i then (1 : Rat) else 0) :=
        Finset.sum_congr rfl fun i _ => ha_eq i
      rw [hcongr]; exact hA
    have e12 : u 1 + u 2 = v := by
      have h := ht {1, 2} (by rw [Finset.sum_pair (by decide)]; simp [I9]; norm_num)
      rw [Finset.sum_pair (by decide)] at h; exact h
    have e13 : u 1 + u 3 = v := by
      have h := ht {1, 3} (by rw [Finset.sum_pair (by decide)]; simp [I9]; norm_num)
      rw [Finset.sum_pair (by decide)] at h; exact h
    have e23 : u 2 + u 3 = v := by
      have h := ht {2, 3} (by rw [Finset.sum_pair (by decide)]; simp [I9]; norm_num)
      rw [Finset.sum_pair (by decide)] at h; exact h
    have e012 : u 0 + u 1 + u 2 = v := by
      have h := ht {0, 1, 2} (by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp [I9]; norm_num)
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h; linarith
    refine Exists.intro (u 1) (And.intro ?_ (by rw [hb_eq]; linarith))
    funext i; show u i = u 1 * signedNormal (fun _ : Fin 4 => ((1 : Nat) : Rat)) I9 EmptyCollection.emptyCollection i
    rw [ha_eq i]; match i with
    | Fin.mk 0 _ => simp [I9]; linarith
    | Fin.mk 1 _ => simp [I9]
    | Fin.mk 2 _ => simp [I9]; linarith
    | Fin.mk 3 _ => simp [I9]; linarith
  -- Build the 10-row `HasGapLe prop7SetOne 2` witness!
  let I : Fin 10 -> Finset (Fin 4) := fun k =>
    if h : k.1 < 4 then {Fin.mk k.1 h}
    else if k.1 < 8 then EmptyCollection.emptyCollection
    else if k.1 = 8 then {0} else I9
  let J : Fin 10 -> Finset (Fin 4) := fun k =>
    if k.1 < 4 then EmptyCollection.emptyCollection
    else if h : k.1 < 8 then {Fin.mk (k.1 - 4) (by omega)}
    else EmptyCollection.emptyCollection
  let d : Fin 10 -> Nat := fun k => if k.1 < 8 then 0 else if k.1 = 8 then 1 else 2
  have hgap2 : HasGapLe prop7SetOne 2 := by
    refine Exists.intro 10 (Exists.intro (fun _ _ => 1) (Exists.intro I (Exists.intro J (Exists.intro d
      (And.intro ?_ ?_)))))
    . intro k; dsimp only [I, J, d]
      by_cases h4 : k.1 < 4
      . have h8 : k.1 < 8 := by omega
        simp only [h4, h8, dite_true, ite_true]
        exact And.intro (Finset.disjoint_empty_right _) (And.intro (by omega) (isZeroOneSpanned_box_zero _))
      . by_cases h8 : k.1 < 8
        . simp only [h4, h8, dite_false, dite_true, ite_true]
          exact And.intro (Finset.disjoint_empty_left _) (And.intro (by omega) (isZeroOneSpanned_box_one _))
        . by_cases he8 : k.1 = 8
          . simp only [h4, h8, dite_false, ite_false]
            simp only [he8, ite_true]
            exact And.intro (Finset.disjoint_empty_right _) (And.intro (by decide) hsp8)
          . simp only [h4, h8, he8, dite_false, ite_false]
            exact And.intro (Finset.disjoint_empty_right _) (And.intro (le_refl 2) hsp9)
    . apply Set.Subset.antisymm
      . have hconv_rhs : Convex Rat {x : Fin 4 -> Rat |
            forall k : Fin 10, (d k : Rat) <= signedNatForm (fun _ => 1) (I k) (J k) x} := by
          intro x1 hx1 x2 hx2 p q hp hq hpq k
          simp only [Set.mem_ofPred_eq] at hx1 hx2
          have hd_k : Disjoint (I k) (J k) := by
            dsimp only [I, J]; by_cases h4 : k.1 < 4
            . simp [h4]
            . by_cases h8 : k.1 < 8 <;> simp [h4, h8]
          have h1 := (signedForm_ge_iff (fun _ => 1) hd_k (d k : Rat) x1).mp (hx1 k)
          have h2 := (signedForm_ge_iff (fun _ => 1) hd_k (d k : Rat) x2).mp (hx2 k)
          exact (signedForm_ge_iff (fun _ => 1) hd_k (d k : Rat) _).mpr
            (convex_halfspace_ge _ _ h1 h2 hp hq hpq)
        apply convexHull_min _ hconv_rhs
        intro x hx k
        have hcb := cubeVertices_subset_unitCube 4 hx.1
        have hx0 := hx0_eq x hx
        dsimp only [I, J, d]; unfold signedNatForm signedForm
        by_cases h4 : k.1 < 4
        . have h8 : k.1 < 8 := by omega
          simp only [h4, h8, dite_true, ite_true, Finset.sum_singleton, Finset.sum_empty,
            Nat.cast_zero, Nat.cast_one, one_mul, add_zero]; exact (hcb _).1
        . by_cases h8 : k.1 < 8
          . simp only [h4, h8, dite_false, dite_true, ite_false, ite_true, Finset.sum_singleton, Finset.sum_empty,
              Nat.cast_zero, Nat.cast_one, one_mul, zero_add]
            linarith [(hcb (Fin.mk (k.1 - 4) (by omega))).2]
          . by_cases he8 : k.1 = 8
            . simp [he8, hx0]
            . simp only [h4, h8, he8, dite_false, ite_false, Finset.sum_empty, Nat.cast_ofNat, Nat.cast_one,
                one_mul, add_zero, I9]
              rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; linarith [hx.2]
      . -- Explicit 4-vertex convex combination inside `prop7SetOne`!
        intro x hx
        have hx_cb : Membership.mem (unitCube 4) x := fun i => by
          have hiLt : i.1 < 4 := i.2
          have hlo := hx (Fin.mk i.1 (by omega))
          have hhi := hx (Fin.mk (4 + i.1) (by omega))
          dsimp only [I, J, d] at hlo hhi; unfold signedNatForm signedForm at hlo hhi
          have h1 : i.1 < 8 := by omega
          have h2a : Not (4 + i.1 < 4) := by omega
          have h2b : 4 + i.1 < 8 := by omega
          simp only [hiLt, h1, dite_true, ite_true, Finset.sum_singleton, Finset.sum_empty,
            Nat.cast_zero, Nat.cast_one, one_mul, add_zero] at hlo
          simp only [h2a, h2b, dite_false, dite_true, ite_false, ite_true, Finset.sum_singleton, Finset.sum_empty,
            Nat.cast_zero, Nat.cast_one, one_mul, zero_add] at hhi
          have hieq : (Fin.mk (4 + i.1 - 4) (by omega) : Fin 4) = i := Fin.ext (show 4 + i.1 - 4 = i.1 by omega)
          rw [hieq] at hhi; exact And.intro hlo (by linarith)
        have hx8 : 1 <= x 0 := by
          have h := hx (Fin.mk 8 (by decide)); dsimp only [I, J, d] at h
          unfold signedNatForm signedForm at h; simpa using h
        have hx0_1 : x 0 = 1 := le_antisymm (hx_cb 0).2 hx8
        have hx9 : 2 <= x 1 + x 2 + x 3 := by
          have h := hx (Fin.mk 9 (by decide)); dsimp only [I, J, d] at h
          unfold signedNatForm signedForm at h
          have h1 : (2 : Rat) <= Finset.sum I9 x := by simpa using h
          dsimp only [I9] at h1; rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h1; linarith
        let v : Fin 4 -> Fin 4 -> Rat := fun r =>
          match r with
          | Fin.mk 0 _ => finsetInd {0, 1, 2}
          | Fin.mk 1 _ => finsetInd {0, 1, 3}
          | Fin.mk 2 _ => finsetInd {0, 2, 3}
          | Fin.mk 3 _ => finsetInd {0, 1, 2, 3}
        let w : Fin 4 -> Rat := fun r =>
          match r with
          | Fin.mk 0 _ => 1 - x 3
          | Fin.mk 1 _ => 1 - x 2
          | Fin.mk 2 _ => 1 - x 1
          | Fin.mk 3 _ => x 1 + x 2 + x 3 - 2
        have hv_mem : forall r : Fin 4, Membership.mem prop7SetOne (v r) := fun r => by
          match r with
          | Fin.mk 0 _ =>
            refine And.intro (finsetInd_mem_cubeVertices _) ?_
            show (4 : Rat) <= 2 * finsetInd {0, 1, 2} 0 + finsetInd {0, 1, 2} 1 +
              finsetInd {0, 1, 2} 2 + finsetInd {0, 1, 2} 3
            unfold finsetInd; simp; norm_num
          | Fin.mk 1 _ =>
            refine And.intro (finsetInd_mem_cubeVertices _) ?_
            show (4 : Rat) <= 2 * finsetInd {0, 1, 3} 0 + finsetInd {0, 1, 3} 1 +
              finsetInd {0, 1, 3} 2 + finsetInd {0, 1, 3} 3
            unfold finsetInd; simp; norm_num
          | Fin.mk 2 _ =>
            refine And.intro (finsetInd_mem_cubeVertices _) ?_
            show (4 : Rat) <= 2 * finsetInd {0, 2, 3} 0 + finsetInd {0, 2, 3} 1 +
              finsetInd {0, 2, 3} 2 + finsetInd {0, 2, 3} 3
            unfold finsetInd; simp; norm_num
          | Fin.mk 3 _ =>
            refine And.intro (finsetInd_mem_cubeVertices _) ?_
            show (4 : Rat) <= 2 * finsetInd {0, 1, 2, 3} 0 + finsetInd {0, 1, 2, 3} 1 +
              finsetInd {0, 1, 2, 3} 2 + finsetInd {0, 1, 2, 3} 3
            unfold finsetInd; simp; norm_num
        have hw_sum : Finset.sum Finset.univ w = 1 := by
          rw [Fin.sum_univ_four]; dsimp only [w]; ring
        have hcm_eq : Finset.centerMass Finset.univ w v = x := by
          funext i; unfold Finset.centerMass; rw [hw_sum, inv_one, one_smul]
          rw [Finset.sum_apply, Fin.sum_univ_four]; dsimp only [w, v]; unfold finsetInd
          match i with
          | Fin.mk 0 _ => simp; linarith [hx0_1]
          | Fin.mk 1 _ => simp; ring
          | Fin.mk 2 _ => simp; ring
          | Fin.mk 3 _ => simp; ring
        rw [<- hcm_eq]
        exact (convex_convexHull Rat prop7SetOne).centerMass_mem
          (fun r _ => by match r with
            | Fin.mk 0 _ => dsimp only [w]; linarith [(hx_cb 3).2]
            | Fin.mk 1 _ => dsimp only [w]; linarith [(hx_cb 2).2]
            | Fin.mk 2 _ => dsimp only [w]; linarith [(hx_cb 1).2]
            | Fin.mk 3 _ => dsimp only [w]; linarith)
          (by rw [hw_sum]; norm_num)
          (fun r _ => subset_convexHull Rat prop7SetOne (hv_mem r))
  have hle : gap prop7SetOne <= 2 := gap_le_of_hasGapLe hgap2
  exact And.intro hx0_eq (And.intro hle (by omega))

end Proposition7AndCor8

end PNP.BenchetritFHW16
