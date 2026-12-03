/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKLMPseudorandomGadgetCore

/-!
# Blockwise Uniformity, Density Restoration, and Hitting for Abstract Pseudorandom Gadgets

This module proves the gadget-independent engine behind the simulation theorems of
Chattopadhyay, Koucký, Loff, and Mukhopadhyay (*Comput. Complex.* 28(4):617–659, 2019). Every
statement holds for an arbitrary gadget `g : X → Y → Bool` whose sign matrix satisfies the
spectral row bound `RowBound g L`; no particular gadget is fixed.

1. **Fibers and agreement classes.** The agreement class of `x ∈ Z^n` on `S` has exactly
   `|Z|^{n - |S|}` points (`card_agreeClass`), which yields a transfer principle between sums over
   a set and sums over the whole cube for `S`-measurable functions (`sum_fibc_mul`).
2. **Tensorization of the spectral bound.** If `RowBound g L`, then the `n`-fold block character
   `χ_S` satisfies `∑_u (∑_v β(v) χ_S(u, v))² ≤ L^{|S|} |X|^{n-|S|} Q_S(β)`, where `Q_S` is the
   `S`-agreement quadratic form (`block_row_bound`). Consequences: the second-moment bound over a
   blockwise dense set (`second_moment`) and the block Lindsey bound
   `corr_S(A, B)² ≤ L^{|S|} (∑_{x ∈ A} |A_S(x)|) (∑_{y ∈ B} |B_S(y)|)` (`block_corr_sq_le`).
3. **Deficiency calculus and density restoration.**
   * `max_violation`: either `A` is blockwise dense on `J`, or the maximally violated block set
     `I` and point `x₀` give a fiber that is dense on `J \ I`;
   * `cklm_density_restoration`: if `A` is fixed outside `U` and `|Z|^{|U|} ≤ |A| Δ`, the
     restored fiber satisfies `|Z|^{|I|} ≤ D^{|I|} Δ`; in bits (`fixed_coords_le_deficiency`),
     if `D · 2^q ≤ |Z|` and `Δ = 2^k` then `q |I| ≤ k`, i.e. `|I| ≤ D_∞(A) / gap`;
   * `restore_two_sided`: alternating restoration on Alice's and Bob's sides terminates with
     both sides simultaneously dense on the remaining coordinates, and the total number of fixed
     coordinates satisfies `N^{|I|} ≤ D^{|I|} Δ_A Δ_B`.
4. **Abstract hitting and near-uniformity (`cklm_pseudorandom_hitting`).** If `RowBound g L`, both
   sides are blockwise dense on `I` (density `D`, slacks `c_A, c_B`), `L E² c_A c_B ≤ D²`, and
   `4 |I| ≤ E`, then `g^I(A × B) = {0,1}^I` and every output string has
   `|2^{|I|} · #{(x, y) : g^I(x, y) = z} - |A| |B|| ≤ (2|I| / E) |A| |B|`. Packaged forms:
   `hasBlockUniformity_of_rowBound`, `hasBlockHitting_of_rowBound`, and the logarithmic-regime
   instances for `IP_b` (`ip_block_hitting`) and the Paley gadget (`paley_block_hitting`).
5. **One-sided goodness.** Points whose Fourier correlations against a dense set are small split
   every target evenly (`good_hits`), and at least half of a blockwise dense set is good
   (`good_filter`); these feed the restoration step of the simulation theorem.

## References

- Arkadev Chattopadhyay, Michal Koucký, Bruno Loff, and Sagnik Mukhopadhyay (2019),
  *Simulation theorems via pseudo-random properties*, *Computational Complexity* 28(4):617–659,
  `doi:10.1007/s00037-019-00190-7`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs.
  partition number*, *SIAM J. Comput.* 47(6):2435–2450, `doi:10.1137/16M1059369` (blockwise
  min-entropy and density restoration).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CKLMUniformityAndHittingCore

open Finset
open PNP.CKLMPseudorandomGadgetCore

/-! ## Section 1: Fibers and agreement classes -/

section Fibers

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {n : ℕ}

/-- Membership in a fiber: lying in `A` and agreeing with `x` on `S`. -/
theorem mem_fiberOn (S : Finset (Fin n)) (A : Finset (Fin n → Z)) (x x' : Fin n → Z) :
    x' ∈ fiberOn S A x ↔ x' ∈ A ∧ ∀ i ∈ S, x' i = x i := by
  simp [fiberOn]

/-- A fiber of `A` is a subset of `A`. -/
theorem fiberOn_subset (S : Finset (Fin n)) (A : Finset (Fin n → Z)) (x : Fin n → Z) :
    fiberOn S A x ⊆ A :=
  Finset.filter_subset _ _

/-- Fibers are monotone in the underlying set. -/
theorem fiberOn_mono (S : Finset (Fin n)) {A A' : Finset (Fin n → Z)} (h : A' ⊆ A)
    (x : Fin n → Z) : fiberOn S A' x ⊆ fiberOn S A x :=
  Finset.filter_subset_filter _ h

/-- The fiber on the empty block set is the whole set. -/
theorem fiberOn_empty (A : Finset (Fin n → Z)) (x : Fin n → Z) : fiberOn ∅ A x = A := by
  ext x'
  simp [fiberOn]

/-- Fiber sizes are monotone in the underlying set. -/
theorem fibc_mono (S : Finset (Fin n)) {A A' : Finset (Fin n → Z)} (h : A' ⊆ A)
    (x : Fin n → Z) : fibc S A' x ≤ fibc S A x :=
  Finset.card_le_card (fiberOn_mono S h x)

/-- The fiber on the empty block set has the size of the whole set. -/
theorem fibc_empty (A : Finset (Fin n → Z)) (x : Fin n → Z) : fibc ∅ A x = A.card := by
  rw [fibc, fiberOn_empty]

/-- Every point of `A` lies in its own fiber. -/
theorem self_mem_fiberOn (S : Finset (Fin n)) {A : Finset (Fin n → Z)} {x : Fin n → Z}
    (hx : x ∈ A) : x ∈ fiberOn S A x :=
  (mem_fiberOn S A x x).mpr ⟨hx, fun _ _ => rfl⟩

/-- A fiber of a fiber is a fiber on the union of the block sets. -/
theorem fiberOn_fiberOn (I S : Finset (Fin n)) (A : Finset (Fin n → Z)) (x₀ x : Fin n → Z)
    (hx : ∀ i ∈ I, x i = x₀ i) : fiberOn S (fiberOn I A x₀) x = fiberOn (I ∪ S) A x := by
  ext x'
  simp only [mem_fiberOn, Finset.mem_union]
  constructor
  · rintro ⟨⟨hA, hI⟩, hS⟩
    refine ⟨hA, fun i hi => ?_⟩
    rcases hi with hi | hi
    · rw [hI i hi, hx i hi]
    · exact hS i hi
  · rintro ⟨hA, h⟩
    exact ⟨⟨hA, fun i hi => by rw [h i (Or.inl hi), hx i hi]⟩, fun i hi => h i (Or.inr hi)⟩

/-- Points agreeing on `S` have the same fiber on `S`. -/
theorem fiberOn_eq_of_agree (S : Finset (Fin n)) (A : Finset (Fin n → Z)) {u u' : Fin n → Z}
    (h : ∀ i ∈ S, u i = u' i) : fiberOn S A u = fiberOn S A u' := by
  ext x
  simp only [mem_fiberOn]
  constructor
  · rintro ⟨hx, hS⟩
    exact ⟨hx, fun i hi => (hS i hi).trans (h i hi)⟩
  · rintro ⟨hx, hS⟩
    exact ⟨hx, fun i hi => (hS i hi).trans (h i hi).symm⟩

/-- Points agreeing on `S` have the same fiber size on `S`. -/
theorem fibc_eq_of_agree (S : Finset (Fin n)) (A : Finset (Fin n → Z)) {u u' : Fin n → Z}
    (h : ∀ i ∈ S, u i = u' i) : fibc S A u = fibc S A u' := by
  unfold fibc
  rw [fiberOn_eq_of_agree S A h]

/-- A bound on the fibers through points of `A` bounds the fibers through every point. -/
theorem fibc_le_of_forall (S : Finset (Fin n)) (A : Finset (Fin n → Z)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ A, (fibc S A x : ℝ) ≤ M) (u : Fin n → Z) : (fibc S A u : ℝ) ≤ M := by
  by_cases hne : (fiberOn S A u).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hxA : x ∈ A := fiberOn_subset S A u hx
    have hxu : ∀ i ∈ S, x i = u i := ((mem_fiberOn S A u x).mp hx).2
    rw [fibc_eq_of_agree S A (fun i hi => (hxu i hi).symm)]
    exact hM x hxA
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [fibc, hne, Finset.card_empty, Nat.cast_zero]
    exact hM0

/-- The agreement class of `x` on `S`: all points of `Z^n` agreeing with `x` on `S`. -/
def agreeClass (S : Finset (Fin n)) (x : Fin n → Z) : Finset (Fin n → Z) :=
  univ.filter fun u => ∀ i ∈ S, u i = x i

/-- **Agreement classes have `|Z|^{n - |S|}` points.** -/
theorem card_agreeClass (S : Finset (Fin n)) (x : Fin n → Z) :
    (agreeClass S x).card = Fintype.card Z ^ (n - S.card) := by
  have hpi : agreeClass S x = Fintype.piFinset (fun i => if i ∈ S then {x i} else univ) := by
    ext u
    simp only [agreeClass, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · rw [ite_of_pos hi]
        exact Finset.mem_singleton.mpr (h i hi)
      · rw [ite_of_neg hi]
        exact Finset.mem_univ _
    · intro h i hi
      have := h i
      rw [ite_of_pos hi] at this
      exact Finset.mem_singleton.mp this
  rw [hpi, Fintype.card_piFinset]
  have hc : ∀ i, (if i ∈ S then ({x i} : Finset Z) else univ).card =
      if i ∈ S then 1 else Fintype.card Z := by
    intro i
    by_cases hi : i ∈ S
    · rw [ite_of_pos hi, ite_of_pos hi, Finset.card_singleton]
    · rw [ite_of_neg hi, ite_of_neg hi, Finset.card_univ]
  simp_rw [hc]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hf : (univ.filter fun i : Fin n => i ∉ S) = univ \ S := by
    ext i
    simp
  rw [hf, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

/-- **Transfer principle.** For a function `F` that only depends on the coordinates in `S`,
`∑_u |A_S(u)| F(u) = |Z|^{n - |S|} ∑_{x ∈ A} F(x)`. -/
theorem sum_fibc_mul (S : Finset (Fin n)) (A : Finset (Fin n → Z)) (F : (Fin n → Z) → ℝ)
    (hF : ∀ u u', (∀ i ∈ S, u i = u' i) → F u = F u') :
    ∑ u, (fibc S A u : ℝ) * F u = (Fintype.card Z : ℝ) ^ (n - S.card) * ∑ x ∈ A, F x := by
  have h1 : ∀ u, (fibc S A u : ℝ) * F u = ∑ x ∈ A, if (∀ i ∈ S, x i = u i) then F u else 0 := by
    intro u
    unfold fibc fiberOn
    rw [Finset.natCast_card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : ∀ i ∈ S, x i = u i
    · rw [ite_of_pos h, ite_of_pos h, one_mul]
    · rw [ite_of_neg h, ite_of_neg h, zero_mul]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : ∀ u, (if (∀ i ∈ S, x i = u i) then F u else 0) =
      if u ∈ agreeClass S x then F x else 0 := by
    intro u
    by_cases h : ∀ i ∈ S, x i = u i
    · have hu : u ∈ agreeClass S x := by
        simp only [agreeClass, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun i hi => (h i hi).symm
      rw [ite_of_pos h, ite_of_pos hu]
      exact hF u x (fun i hi => (h i hi).symm)
    · have hu : u ∉ agreeClass S x := by
        simp only [agreeClass, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h' => h fun i hi => (h' i hi).symm
      rw [ite_of_neg h, ite_of_neg hu]
  rw [Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, card_agreeClass, nsmul_eq_mul]
  push_cast
  ring

end Fibers

/-! ## Section 2: Tensorization of the spectral bound -/

section Tensor

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {n : ℕ}

/-- The block character on the empty block set is `1`. -/
theorem chiS_empty (g : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) : chiS g ∅ x y = 1 := by
  simp [chiS]

/-- Peeling one coordinate off the block character. -/
theorem chiS_insert (g : X → Y → Bool) {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (x : Fin n → X) (y : Fin n → Y) :
    chiS g (insert i S) x y = sgnG g (x i) (y i) * chiS g S x y := by
  unfold chiS
  rw [Finset.prod_insert hi]

/-- The block character on `S` only depends on Alice's coordinates in `S`. -/
theorem chiS_agree (g : X → Y → Bool) (S : Finset (Fin n)) {u u' : Fin n → X}
    (h : ∀ i ∈ S, u i = u' i) (v : Fin n → Y) : chiS g S u v = chiS g S u' v := by
  unfold chiS
  exact Finset.prod_congr rfl fun i hi => by rw [h i hi]

/-- Updating Alice's coordinate outside `S` does not change `χ_S`. -/
theorem chiS_update (g : X → Y → Bool) {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (u : Fin n → X) (p : X) (v : Fin n → Y) : chiS g S (Function.update u i p) v = chiS g S u v := by
  refine chiS_agree g S (fun j hj => ?_) v
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  rw [Function.update_of_ne hji]

/-- The indicator `[v ≡_S v']` of agreement on `S`, as a real number. -/
def agreeInd (S : Finset (Fin n)) (v v' : Fin n → Y) : ℝ :=
  if ∀ i ∈ S, v i = v' i then 1 else 0

/-- The `S`-agreement quadratic form `Q_S(β) = ∑_{v ≡_S v'} β(v) β(v')`. -/
def Qform (S : Finset (Fin n)) (β : (Fin n → Y) → ℝ) : ℝ :=
  ∑ v, ∑ v', β v * β v' * agreeInd S v v'

/-- The one-sided Fourier correlation `∑_{y ∈ O} χ_S(x, y)` of a point `x` against a set `O`. -/
def charSum (g : X → Y → Bool) (S : Finset (Fin n)) (O : Finset (Fin n → Y)) (x : Fin n → X) :
    ℝ :=
  ∑ y ∈ O, chiS g S x y

/-- Fibers with equal values on a coordinate set can be matched by updating one coordinate. -/
theorem sum_filter_eval_eq (i : Fin n) (F : (Fin n → X) → ℝ)
    (hF : ∀ u p, F (Function.update u i p) = F u) (p p' : X) :
    ∑ u ∈ univ.filter (fun u : Fin n → X => u i = p), F u =
      ∑ u ∈ univ.filter (fun u : Fin n → X => u i = p'), F u := by
  refine Finset.sum_nbij' (fun u => Function.update u i p') (fun u => Function.update u i p)
    ?_ ?_ ?_ ?_ ?_
  · intro u _
    simp
  · intro u _
    simp
  · intro u hu
    have hui : u i = p := (Finset.mem_filter.mp hu).2
    simp only [Function.update_idem]
    rw [Function.update_eq_self_iff]
    exact hui.symm
  · intro u hu
    have hui : u i = p' := (Finset.mem_filter.mp hu).2
    simp only [Function.update_idem]
    rw [Function.update_eq_self_iff]
    exact hui.symm
  · intro u _
    exact (hF u p').symm

/-- **Coordinate averaging.** If `G u p` does not depend on `u_i`, then
`|X| ∑_u G(u, u_i) = ∑_u ∑_p G(u, p)`. -/
theorem avg_coord (i : Fin n) (G : (Fin n → X) → X → ℝ)
    (hG : ∀ u p p', G (Function.update u i p') p = G u p) :
    (Fintype.card X : ℝ) * ∑ u, G u (u i) = ∑ u, ∑ p, G u p := by
  have h1 : ∑ u, G u (u i) = ∑ p, ∑ u ∈ univ.filter (fun u : Fin n → X => u i = p), G u p := by
    rw [← Finset.sum_fiberwise univ (fun u : Fin n → X => u i) (fun u => G u (u i))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u hu => ?_
    rw [(Finset.mem_filter.mp hu).2]
  have h2 : ∑ u, ∑ p, G u p =
      ∑ p, ∑ p', ∑ u ∈ univ.filter (fun u : Fin n → X => u i = p'), G u p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_fiberwise univ (fun u : Fin n → X => u i) (fun u => G u p)]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl fun p' _ =>
    sum_filter_eval_eq i (fun u => G u p) (fun u q => hG u p q) p' p,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The quadratic forms of the coordinate slices `β · [v_i = q]` add up to the form on
`insert i S`. -/
theorem sum_Qform_slices (i : Fin n) (S : Finset (Fin n)) (β : (Fin n → Y) → ℝ) :
    ∑ q, Qform S (fun v => β v * if v i = q then 1 else 0) = Qform (insert i S) β := by
  have hind : ∀ v v' : Fin n → Y,
      ∑ q, (if v i = q then (1 : ℝ) else 0) * (if v' i = q then 1 else 0) =
        if v i = v' i then 1 else 0 := by
    intro v v'
    rw [Finset.sum_eq_single (v i)]
    · simp [eq_comm]
    · intro q _ hq
      rw [ite_of_neg (Ne.symm hq), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hagree : ∀ v v' : Fin n → Y,
      agreeInd (insert i S) v v' = (if v i = v' i then 1 else 0) * agreeInd S v v' := by
    intro v v'
    unfold agreeInd
    by_cases h1 : v i = v' i
    · by_cases h2 : ∀ j ∈ S, v j = v' j
      · have h3 : ∀ j ∈ insert i S, v j = v' j := by
          intro j hj
          rcases Finset.mem_insert.mp hj with hj | hj
          · rw [hj]; exact h1
          · exact h2 j hj
        rw [ite_of_pos h3, ite_of_pos h1, ite_of_pos h2, one_mul]
      · have h3 : ¬ ∀ j ∈ insert i S, v j = v' j :=
          fun h => h2 fun j hj => h j (Finset.mem_insert_of_mem hj)
        rw [ite_of_neg h3, ite_of_neg h2, mul_zero]
    · have h3 : ¬ ∀ j ∈ insert i S, v j = v' j :=
        fun h => h1 (h i (Finset.mem_insert_self i S))
      rw [ite_of_neg h3, ite_of_neg h1, zero_mul]
  unfold Qform
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v' _ => ?_
  calc ∑ q, β v * (if v i = q then (1 : ℝ) else 0) * (β v' * if v' i = q then 1 else 0) *
        agreeInd S v v'
      = ∑ q, (β v * β v' * agreeInd S v v') *
          ((if v i = q then (1 : ℝ) else 0) * (if v' i = q then 1 else 0)) :=
        Finset.sum_congr rfl fun q _ => by ring
    _ = (β v * β v' * agreeInd S v v') *
          ∑ q, (if v i = q then (1 : ℝ) else 0) * (if v' i = q then 1 else 0) := by
        rw [Finset.mul_sum]
    _ = β v * β v' * agreeInd (insert i S) v v' := by
        rw [hind, hagree]
        ring

/-- **Tensorized spectral bound.** If `RowBound g L` with `L ≥ 0`, then for every block set `S`
and every weight `β` on `Y^n`,
`∑_u (∑_v β(v) χ_S(u, v))² ≤ L^{|S|} |X|^{n - |S|} Q_S(β)`. -/
theorem block_row_bound [Nonempty X] (g : X → Y → Bool) {L : ℝ} (hg : RowBound g L)
    (hL : 0 ≤ L) :
    ∀ (S : Finset (Fin n)) (β : (Fin n → Y) → ℝ),
      ∑ u : Fin n → X, (∑ v, β v * chiS g S u v) ^ 2 ≤
        L ^ S.card * (Fintype.card X : ℝ) ^ (n - S.card) * Qform S β := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro β
    have hq : Qform ∅ β = (∑ v, β v) ^ 2 := by
      unfold Qform agreeInd
      rw [sq, Finset.sum_mul_sum]
      simp
    simp only [chiS_empty, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, hq]
    push_cast
    exact le_refl _
  | insert i S hi ih =>
    intro β
    set W : Y → (Fin n → X) → ℝ :=
      fun q u => ∑ v, (β v * if v i = q then 1 else 0) * chiS g S u v with hW
    have hexpand : ∀ u, ∑ v, β v * chiS g (insert i S) u v = ∑ q, sgnG g (u i) q * W q u := by
      intro u
      simp only [hW, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [chiS_insert g hi, Finset.sum_eq_single (v i)]
      · simp only [ite_true, mul_one]
        ring
      · intro q _ hq
        rw [ite_of_neg (Ne.symm hq)]
        ring
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hWinv : ∀ q u p, W q (Function.update u i p) = W q u := by
      intro q u p
      simp only [hW, chiS_update g hi]
    have hstep : (Fintype.card X : ℝ) * ∑ u, (∑ v, β v * chiS g (insert i S) u v) ^ 2 =
        ∑ u, ∑ p, (∑ q, sgnG g p q * W q u) ^ 2 := by
      simp_rw [hexpand]
      exact avg_coord i (fun u p => (∑ q, sgnG g p q * W q u) ^ 2)
        (fun u p p' => by simp only [hWinv])
    have hrow : ∀ u, ∑ p, (∑ q, sgnG g p q * W q u) ^ 2 ≤ L * ∑ q, W q u ^ 2 :=
      fun u => hg (fun q => W q u)
    have hWq : ∀ q, ∑ u, W q u ^ 2 ≤ L ^ S.card * (Fintype.card X : ℝ) ^ (n - S.card) *
        Qform S (fun v => β v * if v i = q then 1 else 0) := fun q => ih _
    have hcard : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
    have hSn : S.card + 1 ≤ n := by
      have h1 := Finset.card_le_univ (insert i S)
      rw [hcard, Fintype.card_fin] at h1
      exact h1
    have hNpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    have hpow : (Fintype.card X : ℝ) ^ (n - S.card) =
        (Fintype.card X : ℝ) * (Fintype.card X : ℝ) ^ (n - (S.card + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have hmain : (Fintype.card X : ℝ) * ∑ u, (∑ v, β v * chiS g (insert i S) u v) ^ 2 ≤
        (Fintype.card X : ℝ) * (L ^ (insert i S).card *
          (Fintype.card X : ℝ) ^ (n - (insert i S).card) * Qform (insert i S) β) := by
      rw [hstep]
      calc ∑ u, ∑ p, (∑ q, sgnG g p q * W q u) ^ 2
          ≤ ∑ u, L * ∑ q, W q u ^ 2 := Finset.sum_le_sum fun u _ => hrow u
        _ = L * ∑ q, ∑ u, W q u ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ L * ∑ q, L ^ S.card * (Fintype.card X : ℝ) ^ (n - S.card) *
              Qform S (fun v => β v * if v i = q then 1 else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hWq q) hL
        _ = L ^ (S.card + 1) * (Fintype.card X : ℝ) ^ (n - S.card) *
              ∑ q, Qform S (fun v => β v * if v i = q then 1 else 0) := by
            rw [← Finset.mul_sum, pow_succ]
            ring
        _ = _ := by
            rw [sum_Qform_slices, hcard, hpow]
            ring
    exact le_of_mul_le_mul_left hmain hNpos

/-- The quadratic form of an indicator vector counts the pairs of points of `O` agreeing on `S`. -/
theorem Qform_indicator (S : Finset (Fin n)) (O : Finset (Fin n → Y)) :
    Qform S (fun v => if v ∈ O then 1 else 0) = ∑ y ∈ O, (fibc S O y : ℝ) := by
  have hrow : ∀ v : Fin n → Y, ∑ v' : Fin n → Y, (if v ∈ O then (1 : ℝ) else 0) *
      (if v' ∈ O then 1 else 0) * agreeInd S v v' = if v ∈ O then (fibc S O v : ℝ) else 0 := by
    intro v
    have hin : ∑ v' : Fin n → Y, (if v' ∈ O then (1 : ℝ) else 0) * agreeInd S v v' =
        (fibc S O v : ℝ) := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      unfold fibc fiberOn
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun v' _ => ?_
      unfold agreeInd
      by_cases h : ∀ i ∈ S, v i = v' i
      · rw [ite_of_pos h, ite_of_pos (fun i hi => (h i hi).symm)]
      · rw [ite_of_neg h, ite_of_neg (fun h' => h fun i hi => (h' i hi).symm)]
    by_cases hv : v ∈ O
    · simp only [hv, ite_true, one_mul]
      exact hin
    · simp [hv]
  show ∑ v, ∑ v', (if v ∈ O then (1 : ℝ) else 0) * (if v' ∈ O then 1 else 0) * agreeInd S v v' = _
  rw [Finset.sum_congr rfl fun v _ => hrow v, Finset.sum_ite_mem, Finset.univ_inter]

/-- The total squared one-sided correlation over the whole cube:
`∑_u (∑_{y ∈ O} χ_S(u, y))² ≤ L^{|S|} |X|^{n - |S|} ∑_{y ∈ O} |O_S(y)|`. -/
theorem sum_charSum_sq_le [Nonempty X] (g : X → Y → Bool) {L : ℝ} (hg : RowBound g L)
    (hL : 0 ≤ L) (S : Finset (Fin n)) (O : Finset (Fin n → Y)) :
    ∑ u : Fin n → X, charSum g S O u ^ 2 ≤
      L ^ S.card * (Fintype.card X : ℝ) ^ (n - S.card) * ∑ y ∈ O, (fibc S O y : ℝ) := by
  have h := block_row_bound g hg hL S (fun v => if v ∈ O then 1 else 0)
  rw [Qform_indicator] at h
  have hcs : ∀ u, charSum g S O u = ∑ v, (if v ∈ O then (1 : ℝ) else 0) * chiS g S u v := by
    intro u
    unfold charSum
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hcs]
  exact h

/-- One-sided correlations only depend on the point's coordinates in `S`. -/
theorem charSum_agree (g : X → Y → Bool) (S : Finset (Fin n)) (O : Finset (Fin n → Y))
    {u u' : Fin n → X} (h : ∀ i ∈ S, u i = u' i) : charSum g S O u = charSum g S O u' := by
  unfold charSum
  exact Finset.sum_congr rfl fun y _ => chiS_agree g S h y

/-- **Second-moment bound.** If every fiber of `R` on `S` has at most `M` points, then
`∑_{x ∈ R} (∑_{y ∈ O} χ_S(x, y))² ≤ M L^{|S|} ∑_{y ∈ O} |O_S(y)|`. -/
theorem second_moment [Nonempty X] (g : X → Y → Bool) {L : ℝ} (hg : RowBound g L) (hL : 0 ≤ L)
    (S : Finset (Fin n)) (O : Finset (Fin n → Y)) (R : Finset (Fin n → X)) (M : ℝ)
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ R, (fibc S R x : ℝ) ≤ M) :
    ∑ x ∈ R, charSum g S O x ^ 2 ≤ M * (L ^ S.card * ∑ y ∈ O, (fibc S O y : ℝ)) := by
  have htr := sum_fibc_mul S R (fun u => charSum g S O u ^ 2)
    (fun u u' h => by simp only [charSum_agree g S O h])
  have hNpos : (0 : ℝ) < (Fintype.card X : ℝ) ^ (n - S.card) := by
    have : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    positivity
  have hbound : ∑ u, (fibc S R u : ℝ) * charSum g S O u ^ 2 ≤ M * ∑ u, charSum g S O u ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_right (fibc_le_of_forall S R M hM0 hM u) (sq_nonneg _)
  have hall := sum_charSum_sq_le g hg hL S O
  have h2 : (Fintype.card X : ℝ) ^ (n - S.card) * ∑ x ∈ R, charSum g S O x ^ 2 ≤
      (Fintype.card X : ℝ) ^ (n - S.card) * (M * (L ^ S.card * ∑ y ∈ O, (fibc S O y : ℝ))) := by
    rw [← htr]
    calc _ ≤ M * ∑ u, charSum g S O u ^ 2 := hbound
      _ ≤ M * (L ^ S.card * (Fintype.card X : ℝ) ^ (n - S.card) * ∑ y ∈ O, (fibc S O y : ℝ)) :=
          mul_le_mul_of_nonneg_left hall hM0
      _ = _ := by ring
  exact le_of_mul_le_mul_left h2 hNpos

/-- **Block Lindsey bound for an abstract gadget.** If `RowBound g L` with `L ≥ 0`, then
`corr_S(A, B)² ≤ L^{|S|} (∑_{x ∈ A} |A_S(x)|) (∑_{y ∈ B} |B_S(y)|)`. -/
theorem block_corr_sq_le [Nonempty X] (g : X → Y → Bool) {L : ℝ} (hg : RowBound g L)
    (hL : 0 ≤ L) (S : Finset (Fin n)) (A : Finset (Fin n → X)) (B : Finset (Fin n → Y)) :
    corr g S A B ^ 2 ≤
      L ^ S.card * (∑ x ∈ A, (fibc S A x : ℝ)) * ∑ y ∈ B, (fibc S B y : ℝ) := by
  set K : ℝ := (Fintype.card X : ℝ) ^ (n - S.card) with hK
  have hKpos : 0 < K := by
    have : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    rw [hK]
    positivity
  have hcorr : corr g S A B = ∑ x ∈ A, charSum g S B x := rfl
  have htr := sum_fibc_mul S A (fun u => charSum g S B u)
    (fun u u' h => charSum_agree g S B h)
  have htr2 := sum_fibc_mul S A (fun u => (fibc S A u : ℝ))
    (fun u u' h => by simp only [fibc_eq_of_agree S A h])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun u => (fibc S A u : ℝ))
    (fun u => charSum g S B u)
  have hall := sum_charSum_sq_le g hg hL S B
  have hsq : ∑ u : Fin n → X, (fibc S A u : ℝ) ^ 2 = K * ∑ x ∈ A, (fibc S A x : ℝ) := by
    rw [← htr2]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [← hK] at htr hall
  have hmain : (K * corr g S A B) ^ 2 ≤
      (K * ∑ x ∈ A, (fibc S A x : ℝ)) * (L ^ S.card * K * ∑ y ∈ B, (fibc S B y : ℝ)) := by
    rw [hcorr, ← htr, ← hsq]
    exact hcs.trans (mul_le_mul_of_nonneg_left hall (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hK2 : 0 < K ^ 2 := by positivity
  have h3 : K ^ 2 * corr g S A B ^ 2 ≤
      K ^ 2 * (L ^ S.card * (∑ x ∈ A, (fibc S A x : ℝ)) * ∑ y ∈ B, (fibc S B y : ℝ)) := by
    calc K ^ 2 * corr g S A B ^ 2 = (K * corr g S A B) ^ 2 := by ring
      _ ≤ _ := hmain
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 hK2

end Tensor

/-! ## Section 3: Deficiency calculus and density restoration -/

section Density

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {n : ℕ}

/-- Passing to a subset that keeps a `1/k` fraction multiplies the density slack by `k`. -/
theorem denseOn_of_subset {J : Finset (Fin n)} {D c k : ℕ} {A A' : Finset (Fin n → Z)}
    (hA : DenseOn J D c A) (hsub : A' ⊆ A) (hk : A.card ≤ k * A'.card) :
    DenseOn J D (c * k) A' := by
  intro S hS x hx
  calc fibc S A' x * D ^ S.card ≤ fibc S A x * D ^ S.card :=
        Nat.mul_le_mul_right _ (fibc_mono S hsub x)
    _ ≤ c * A.card := hA S hS x (hsub hx)
    _ ≤ c * (k * A'.card) := Nat.mul_le_mul_left _ hk
    _ = c * k * A'.card := by ring

/-- Density on a coordinate set restricts to density on any smaller coordinate set. -/
theorem denseOn_anti {J J' : Finset (Fin n)} {D c : ℕ} {A : Finset (Fin n → Z)}
    (hA : DenseOn J D c A) (hJ : J' ⊆ J) : DenseOn J' D c A :=
  fun S hS x hx => hA S (hS.trans hJ) x hx

/-- Every set is dense on the empty coordinate set (with any slack `c ≥ 1`). -/
theorem denseOn_empty_coords (D c : ℕ) (hc : 1 ≤ c) (A : Finset (Fin n → Z)) :
    DenseOn (∅ : Finset (Fin n)) D c A := by
  intro S hS x _
  rw [Finset.subset_empty] at hS
  subst hS
  rw [fibc_empty, Finset.card_empty, pow_zero, mul_one]
  exact Nat.le_mul_of_pos_left _ hc

/-- **Maximal-violation density restoration.** Either `A` is exactly `D`-dense on `J`, or the
fiber `(I, x₀)` maximizing `|A_I(x₀)| · D^{|I|}` is heavier than `|A| / D^{|I|}` and exactly
dense on the remaining coordinates `J \ I`. -/
theorem max_violation (J : Finset (Fin n)) (D : ℕ) (A : Finset (Fin n → Z)) (hA : A.Nonempty) :
    DenseOn J D 1 A ∨ ∃ I ⊆ J, I.Nonempty ∧ ∃ x₀ ∈ A,
      A.card < fibc I A x₀ * D ^ I.card ∧ DenseOn (J \ I) D 1 (fiberOn I A x₀) := by
  obtain ⟨a, ha⟩ := hA
  have hne : (J.powerset ×ˢ A).Nonempty :=
    ⟨(∅, a), Finset.mem_product.mpr ⟨Finset.empty_mem_powerset J, ha⟩⟩
  obtain ⟨⟨I, x₀⟩, hmem, hmax⟩ :=
    Finset.exists_max_image (J.powerset ×ˢ A) (fun p => fibc p.1 A p.2 * D ^ p.1.card) hne
  rw [Finset.mem_product, Finset.mem_powerset] at hmem
  obtain ⟨hIJ, hx₀⟩ := hmem
  have hmax' : ∀ S ⊆ J, ∀ x ∈ A, fibc S A x * D ^ S.card ≤ fibc I A x₀ * D ^ I.card :=
    fun S hS x hx => hmax (S, x) (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hS, hx⟩)
  by_cases hle : fibc I A x₀ * D ^ I.card ≤ A.card
  · left
    intro S hS x hx
    rw [one_mul]
    exact (hmax' S hS x hx).trans hle
  · right
    rw [not_le] at hle
    have hIne : I.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [fibc_empty, Finset.card_empty, pow_zero, mul_one] at hle
      exact lt_irrefl _ hle
    refine ⟨I, hIJ, hIne, x₀, hx₀, hle, ?_⟩
    intro S hS x hx
    rw [one_mul]
    have hSJ : S ⊆ J := hS.trans Finset.sdiff_subset
    have hdisj : Disjoint I S := by
      rw [Finset.disjoint_left]
      intro i hiI hiS
      exact (Finset.mem_sdiff.mp (hS hiS)).2 hiI
    have hxA : x ∈ A := fiberOn_subset I A x₀ hx
    have hxI : ∀ i ∈ I, x i = x₀ i := ((mem_fiberOn I A x₀ x).mp hx).2
    have hfib : fibc S (fiberOn I A x₀) x = fibc (I ∪ S) A x := by
      unfold fibc
      rw [fiberOn_fiberOn I S A x₀ x hxI]
    have hcard : (I ∪ S).card = I.card + S.card := Finset.card_union_of_disjoint hdisj
    have hbound := hmax' (I ∪ S) (Finset.union_subset hIJ hSJ) x hxA
    rw [hcard, pow_add] at hbound
    have hpos : 0 < D ^ I.card := by
      rcases Nat.eq_zero_or_pos (D ^ I.card) with h0 | h0
      · rw [h0, mul_zero] at hle
        exact absurd hle (Nat.not_lt_zero _)
      · exact h0
    rw [hfib]
    have : fibc (I ∪ S) A x * D ^ S.card * D ^ I.card ≤ (fiberOn I A x₀).card * D ^ I.card := by
      calc fibc (I ∪ S) A x * D ^ S.card * D ^ I.card
          = fibc (I ∪ S) A x * (D ^ I.card * D ^ S.card) := by ring
        _ ≤ fibc I A x₀ * D ^ I.card := hbound
        _ = (fiberOn I A x₀).card * D ^ I.card := rfl
    exact Nat.le_of_mul_le_mul_right this hpos

/-- All points of `A` agree on every coordinate outside `U` (the fixed coordinates). -/
def AgreeOutside (U : Finset (Fin n)) (A : Finset (Fin n → Z)) : Prop :=
  ∀ x ∈ A, ∀ x' ∈ A, ∀ i ∉ U, x i = x' i

/-- A set fixed outside `U` has at most `|Z|^{|U|}` points. -/
theorem card_le_of_agreeOutside {U : Finset (Fin n)} {A : Finset (Fin n → Z)}
    (hA : AgreeOutside U A) : A.card ≤ Fintype.card Z ^ U.card := by
  have hinj : Set.InjOn (fun (x : Fin n → Z) (u : U) => x u) (A : Set _) := by
    intro x hx x' hx' h
    funext i
    by_cases hi : i ∈ U
    · exact congrFun h ⟨i, hi⟩
    · exact hA x hx x' hx' i hi
  have := Finset.card_le_card_of_injOn (t := (univ : Finset (U → Z)))
    (fun (x : Fin n → Z) (u : U) => x u) (fun _ _ => by simp) hinj
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe] at this
  exact this

/-- Fixing the coordinates `I` shrinks the free set by `I`. -/
theorem agreeOutside_fiberOn {U I : Finset (Fin n)} {A : Finset (Fin n → Z)}
    (hA : AgreeOutside U A) (x₀ : Fin n → Z) : AgreeOutside (U \ I) (fiberOn I A x₀) := by
  intro x hx x' hx' i hi
  have hxI := ((mem_fiberOn I A x₀ x).mp hx).2
  have hx'I := ((mem_fiberOn I A x₀ x').mp hx').2
  by_cases hiI : i ∈ I
  · rw [hxI i hiI, hx'I i hiI]
  · have hiU : i ∉ U := fun h => hi (Finset.mem_sdiff.mpr ⟨h, hiI⟩)
    exact hA x (fiberOn_subset I A x₀ hx) x' (fiberOn_subset I A x₀ hx') i hiU

/-- Subsets of a set fixed outside `U` are fixed outside `U`. -/
theorem agreeOutside_subset {U : Finset (Fin n)} {A A' : Finset (Fin n → Z)}
    (hA : AgreeOutside U A) (h : A' ⊆ A) : AgreeOutside U A' :=
  fun x hx x' hx' i hi => hA x (h hx) x' (h hx') i hi

/-- Splitting `|Z|^{|U|} = |Z|^{|U \ I|} · |Z|^{|I|}` for `I ⊆ U`. -/
theorem pow_card_split (N : ℝ) {U I : Finset (Fin n)} (hIU : I ⊆ U) :
    N ^ U.card = N ^ (U \ I).card * N ^ I.card := by
  rw [← pow_add, Finset.card_sdiff_of_subset hIU, Nat.sub_add_cancel (Finset.card_le_card hIU)]

/-- **Heavy fibers exist.** Some fiber of a nonempty set `B` on `I` carries at least a
`|Z|^{-|I|}` fraction of `B`. -/
theorem exists_heavy_fiber (I : Finset (Fin n)) (B : Finset (Fin n → Z)) (hB : B.Nonempty) :
    ∃ y₀ ∈ B, B.card ≤ Fintype.card Z ^ I.card * fibc I B y₀ := by
  set f : (Fin n → Z) → (I → Z) := fun y i => y i with hf
  have hsum : B.card = ∑ w : I → Z, (B.filter fun y => f y = w).card :=
    Finset.card_eq_sum_card_fiberwise (fun y _ => Finset.mem_univ (f y))
  have ht : (univ : Finset (I → Z)).card = Fintype.card Z ^ I.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
  obtain ⟨w, -, hw⟩ : ∃ w ∈ (univ : Finset (I → Z)),
      B.card ≤ Fintype.card Z ^ I.card * (B.filter fun y => f y = w).card := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ w : I → Z, Fintype.card Z ^ I.card * (B.filter fun y => f y = w).card <
        ∑ _w : I → Z, B.card :=
      Finset.sum_lt_sum_of_nonempty ⟨f hB.choose, Finset.mem_univ _⟩ hcon
    rw [← Finset.mul_sum, ← hsum, Finset.sum_const, smul_eq_mul, ht, mul_comm] at hlt
    exact lt_irrefl _ hlt
  have hpos : 0 < (B.filter fun y => f y = w).card := by
    have := hB.card_pos
    rcases Nat.eq_zero_or_pos (B.filter fun y => f y = w).card with h0 | h0
    · rw [h0, mul_zero] at hw
      omega
    · exact h0
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos
  have hy₀B : y₀ ∈ B := (Finset.mem_filter.mp hy₀).1
  have hy₀w : f y₀ = w := (Finset.mem_filter.mp hy₀).2
  refine ⟨y₀, hy₀B, ?_⟩
  have heq : (B.filter fun y => f y = w) = fiberOn I B y₀ := by
    ext y
    simp only [Finset.mem_filter, mem_fiberOn, ← hy₀w, hf, funext_iff, Subtype.forall]
  rw [heq] at hw
  exact hw

/-- A deficiency factor `Δ` for a nonempty set fixed outside `U` is at least `1`. -/
theorem one_le_deficiency [Nonempty Z] {U : Finset (Fin n)} {A : Finset (Fin n → Z)}
    (hA : A.Nonempty) (hag : AgreeOutside U A) {Δ : ℝ}
    (hsz : (Fintype.card Z : ℝ) ^ U.card ≤ A.card * Δ) : 1 ≤ Δ := by
  have hN : (0 : ℝ) < (Fintype.card Z : ℝ) ^ U.card := by
    have : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
    positivity
  have hle : (A.card : ℝ) ≤ (Fintype.card Z : ℝ) ^ U.card := by
    exact_mod_cast card_le_of_agreeOutside hag
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  by_contra hlt
  push Not at hlt
  have : (A.card : ℝ) * Δ < A.card * 1 := mul_lt_mul_of_pos_left hlt hApos
  linarith

/-- **CKLM density restoration with the fixed-coordinate bound.** Let `A ⊆ Z^n` be nonempty and
fixed outside `U ⊇ J`, with deficiency factor `Δ` (`|Z|^{|U|} ≤ |A| Δ`, i.e.
`D_∞(A) = log₂ Δ`). Then some block set `I ⊆ J` and point `x₀ ∈ A` give a fiber that is exactly
`D`-dense on `J \ I`, the number of fixed coordinates satisfies `|Z|^{|I|} ≤ D^{|I|} Δ`, and the
fiber has the updated deficiency factor `D^{|I|} Δ / |Z|^{|I|}` on `U \ I`. -/
theorem cklm_density_restoration [Nonempty Z] (J U : Finset (Fin n)) (hJU : J ⊆ U) (D : ℕ)
    (A : Finset (Fin n → Z)) (hA : A.Nonempty) (hag : AgreeOutside U A) (Δ : ℝ)
    (hsz : (Fintype.card Z : ℝ) ^ U.card ≤ A.card * Δ) :
    ∃ I ⊆ J, ∃ x₀ ∈ A, DenseOn (J \ I) D 1 (fiberOn I A x₀) ∧
      (Fintype.card Z : ℝ) ^ I.card ≤ (D : ℝ) ^ I.card * Δ ∧
      (Fintype.card Z : ℝ) ^ (U \ I).card * (Fintype.card Z : ℝ) ^ I.card ≤
        (fiberOn I A x₀).card * ((D : ℝ) ^ I.card * Δ) := by
  have hΔ : 1 ≤ Δ := one_le_deficiency hA hag hsz
  have hNpos : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  rcases max_violation J D A hA with hd | ⟨I, hIJ, _, x₀, hx₀, hheavy, hdense⟩
  · obtain ⟨a, ha⟩ := hA
    refine ⟨∅, Finset.empty_subset _, a, ha, ?_, ?_, ?_⟩
    · rw [fiberOn_empty, Finset.sdiff_empty]
      exact hd
    · simp only [Finset.card_empty, pow_zero, one_mul]
      exact hΔ
    · rw [fiberOn_empty, Finset.sdiff_empty]
      simp only [Finset.card_empty, pow_zero, mul_one, one_mul]
      exact hsz
  · refine ⟨I, hIJ, x₀, hx₀, hdense, ?_, ?_⟩
    · have hfib : ((fiberOn I A x₀).card : ℝ) ≤ (Fintype.card Z : ℝ) ^ (U \ I).card := by
        exact_mod_cast card_le_of_agreeOutside (agreeOutside_fiberOn (I := I) hag x₀)
      have hheavyR : (A.card : ℝ) ≤ (fiberOn I A x₀).card * (D : ℝ) ^ I.card := by
        exact_mod_cast hheavy.le
      have hsplit := pow_card_split (Fintype.card Z : ℝ) (hIJ.trans hJU)
      have hΔ0 : 0 ≤ Δ := by linarith
      have hD0 : (0 : ℝ) ≤ (D : ℝ) ^ I.card := by positivity
      have hpos : (0 : ℝ) < (Fintype.card Z : ℝ) ^ (U \ I).card := by positivity
      have h1 : (Fintype.card Z : ℝ) ^ (U \ I).card * (Fintype.card Z : ℝ) ^ I.card ≤
          (Fintype.card Z : ℝ) ^ (U \ I).card * ((D : ℝ) ^ I.card * Δ) := by
        rw [← hsplit]
        calc (Fintype.card Z : ℝ) ^ U.card ≤ A.card * Δ := hsz
          _ ≤ ((fiberOn I A x₀).card * (D : ℝ) ^ I.card) * Δ :=
              mul_le_mul_of_nonneg_right hheavyR hΔ0
          _ ≤ ((Fintype.card Z : ℝ) ^ (U \ I).card * (D : ℝ) ^ I.card) * Δ := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left h1 hpos
    · have hheavyR : (A.card : ℝ) ≤ (fiberOn I A x₀).card * (D : ℝ) ^ I.card := by
        exact_mod_cast hheavy.le
      have hΔ0 : 0 ≤ Δ := by linarith
      rw [← pow_card_split (Fintype.card Z : ℝ) (hIJ.trans hJU)]
      calc (Fintype.card Z : ℝ) ^ U.card ≤ A.card * Δ := hsz
        _ ≤ ((fiberOn I A x₀).card * (D : ℝ) ^ I.card) * Δ :=
            mul_le_mul_of_nonneg_right hheavyR hΔ0
        _ = _ := by ring

/-- **Fixed coordinates versus deficiency (in bits).** If the per-block gap is `q` bits
(`D · 2^q ≤ |Z|`) and the deficiency factor is `2^k`, then any restoration bound
`|Z|^{|I|} ≤ D^{|I|} 2^k` forces `q |I| ≤ k`, i.e. `|I| ≤ D_∞(A) / gap`. -/
theorem fixed_coords_le_deficiency (I : Finset (Fin n)) (D q k : ℕ) (hD : 0 < D)
    (hgap : D * 2 ^ q ≤ Fintype.card Z)
    (h : (Fintype.card Z : ℝ) ^ I.card ≤ (D : ℝ) ^ I.card * 2 ^ k) : q * I.card ≤ k := by
  have h1 : ((D : ℝ) * 2 ^ q) ^ I.card ≤ (Fintype.card Z : ℝ) ^ I.card := by
    have : (D : ℝ) * 2 ^ q ≤ Fintype.card Z := by exact_mod_cast hgap
    exact pow_le_pow_left₀ (by positivity) this _
  have hDpos : (0 : ℝ) < (D : ℝ) ^ I.card := by positivity
  have h2 : (D : ℝ) ^ I.card * (2 : ℝ) ^ (q * I.card) ≤ (D : ℝ) ^ I.card * 2 ^ k := by
    calc (D : ℝ) ^ I.card * (2 : ℝ) ^ (q * I.card) = ((D : ℝ) * 2 ^ q) ^ I.card := by
          rw [mul_pow, ← pow_mul]
      _ ≤ _ := h1.trans h
  have h3 : (2 : ℝ) ^ (q * I.card) ≤ 2 ^ k := le_of_mul_le_mul_left h2 hDpos
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h3

end Density

/-- Removing two block sets in turn removes their union. -/
theorem sdiff_union_eq {n : ℕ} (U I I' : Finset (Fin n)) : U \ (I ∪ I') = (U \ I) \ I' := by
  ext a
  simp [and_assoc]

section TwoSided

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Nonempty X] [Nonempty Y] {n : ℕ}

/-- **Two-sided alternating density restoration (`restoreTwoSided`).** Start from nonempty
`A ⊆ X^n`, `B ⊆ Y^n`, fixed outside `U_A ⊇ J` and `U_B ⊇ J`, with deficiency factors `Δ_A`,
`Δ_B`. Repeatedly fix a maximally violated block set on whichever side is not dense, and move the
other side to its heaviest fiber on the same block set. The process terminates with a block set
`I ⊆ J` and subsets `A' ⊆ A`, `B' ⊆ B` that are simultaneously exactly `D`-dense on `J \ I`, and
for every `N ≤ min(|X|, |Y|)` the total number of fixed coordinates satisfies
`N^{|I|} ≤ D^{|I|} Δ_A Δ_B`, i.e. `|I| ≤ (D_∞(A) + D_∞(B)) / log₂(N / D)`. -/
theorem restore_two_sided (D N : ℕ) (hNX : N ≤ Fintype.card X) (hNY : N ≤ Fintype.card Y) :
    ∀ (k : ℕ) (J UA UB : Finset (Fin n)) (A : Finset (Fin n → X)) (B : Finset (Fin n → Y))
      (ΔA ΔB : ℝ), J.card ≤ k → J ⊆ UA → J ⊆ UB → A.Nonempty → B.Nonempty →
      AgreeOutside UA A → AgreeOutside UB B →
      (Fintype.card X : ℝ) ^ UA.card ≤ A.card * ΔA →
      (Fintype.card Y : ℝ) ^ UB.card ≤ B.card * ΔB →
      ∃ I ⊆ J, ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
        AgreeOutside (UA \ I) A' ∧ AgreeOutside (UB \ I) B' ∧
        DenseOn (J \ I) D 1 A' ∧ DenseOn (J \ I) D 1 B' ∧
        (N : ℝ) ^ I.card ≤ (D : ℝ) ^ I.card * (ΔA * ΔB) := by
  have hNXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hNYpos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hNXr : (N : ℝ) ≤ Fintype.card X := by exact_mod_cast hNX
  have hNYr : (N : ℝ) ≤ Fintype.card Y := by exact_mod_cast hNY
  intro k
  induction k with
  | zero =>
    intro J UA UB A B ΔA ΔB hJ hJA hJB hA hB hagA hagB hszA hszB
    have hJe : J = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hJe
    have hΔA := one_le_deficiency hA hagA hszA
    have hΔB := one_le_deficiency hB hagB hszB
    refine ⟨∅, Finset.empty_subset _, A, subset_rfl, B, subset_rfl, hA, hB, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hagA
    · simpa using hagB
    · exact denseOn_empty_coords D 1 le_rfl A
    · exact denseOn_empty_coords D 1 le_rfl B
    · simp only [Finset.card_empty, pow_zero, one_mul]
      nlinarith
  | succ k ih =>
    intro J UA UB A B ΔA ΔB hJ hJA hJB hA hB hagA hagB hszA hszB
    have hΔA := one_le_deficiency hA hagA hszA
    have hΔB := one_le_deficiency hB hagB hszB
    obtain ⟨I1, hI1J, x₀, hx₀, hd1, hgain1, hsz1⟩ :=
      cklm_density_restoration J UA hJA D A hA hagA ΔA hszA
    by_cases hI1 : I1 = ∅
    · subst hI1
      rw [fiberOn_empty, Finset.sdiff_empty] at hd1
      obtain ⟨I2, hI2J, y₀, hy₀, hd2, hgain2, hsz2⟩ :=
        cklm_density_restoration J UB hJB D B hB hagB ΔB hszB
      by_cases hI2 : I2 = ∅
      · subst hI2
        rw [fiberOn_empty, Finset.sdiff_empty] at hd2
        refine ⟨∅, Finset.empty_subset _, A, subset_rfl, B, subset_rfl, hA, hB, ?_, ?_, ?_, ?_, ?_⟩
        · simpa using hagA
        · simpa using hagB
        · simpa using hd1
        · simpa using hd2
        · simp only [Finset.card_empty, pow_zero, one_mul]
          nlinarith
      · -- Bob restores on `I2`; Alice moves to her heaviest fiber on `I2`.
        have hI2ne : I2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI2
        obtain ⟨x₁, hx₁, hheavyA⟩ := exists_heavy_fiber I2 A hA
        set A2 := fiberOn I2 A x₁ with hA2
        set B2 := fiberOn I2 B y₀ with hB2
        set ΔB2 : ℝ := (D : ℝ) ^ I2.card * ΔB / (Fintype.card Y : ℝ) ^ I2.card with hΔB2
        have hcardJ : (J \ I2).card ≤ k := by
          rw [Finset.card_sdiff_of_subset hI2J]
          have := hI2ne.card_pos
          omega
        have hszA2 : (Fintype.card X : ℝ) ^ (UA \ I2).card ≤ A2.card * ΔA := by
          have hsplit := pow_card_split (Fintype.card X : ℝ) (hI2J.trans hJA)
          have hheavyR : (A.card : ℝ) ≤ (Fintype.card X : ℝ) ^ I2.card * A2.card := by
            exact_mod_cast hheavyA
          have hpos : (0 : ℝ) < (Fintype.card X : ℝ) ^ I2.card := by positivity
          have h1 : (Fintype.card X : ℝ) ^ (UA \ I2).card * (Fintype.card X : ℝ) ^ I2.card ≤
              (A2.card * ΔA) * (Fintype.card X : ℝ) ^ I2.card := by
            rw [← hsplit]
            calc (Fintype.card X : ℝ) ^ UA.card ≤ A.card * ΔA := hszA
              _ ≤ ((Fintype.card X : ℝ) ^ I2.card * A2.card) * ΔA :=
                  mul_le_mul_of_nonneg_right hheavyR (by linarith)
              _ = _ := by ring
          exact le_of_mul_le_mul_right h1 hpos
        have hszB2 : (Fintype.card Y : ℝ) ^ (UB \ I2).card ≤ B2.card * ΔB2 := by
          have hpos : (0 : ℝ) < (Fintype.card Y : ℝ) ^ I2.card := by positivity
          rw [hΔB2, mul_div_assoc', le_div_iff₀ hpos]
          calc (Fintype.card Y : ℝ) ^ (UB \ I2).card * (Fintype.card Y : ℝ) ^ I2.card
              ≤ B2.card * ((D : ℝ) ^ I2.card * ΔB) := hsz2
            _ = _ := by ring
        obtain ⟨I', hI'J, A', hA'A2, B', hB'B2, hA'ne, hB'ne, hagA', hagB', hdA', hdB', hgain'⟩ :=
          ih (J \ I2) (UA \ I2) (UB \ I2) A2 B2 ΔA ΔB2 hcardJ
            (Finset.sdiff_subset_sdiff hJA le_rfl) (Finset.sdiff_subset_sdiff hJB le_rfl)
            ⟨x₁, self_mem_fiberOn I2 hx₁⟩ ⟨y₀, self_mem_fiberOn I2 hy₀⟩
            (agreeOutside_fiberOn hagA x₁) (agreeOutside_fiberOn hagB y₀) hszA2 hszB2
        have hdisj : Disjoint I2 I' := by
          rw [Finset.disjoint_left]
          intro i hi hi'
          exact (Finset.mem_sdiff.mp (hI'J hi')).2 hi
        refine ⟨I2 ∪ I', Finset.union_subset hI2J (hI'J.trans Finset.sdiff_subset), A',
          hA'A2.trans (fiberOn_subset _ _ _), B', hB'B2.trans (fiberOn_subset _ _ _), hA'ne, hB'ne,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [sdiff_union_eq]; exact hagA'
        · rw [sdiff_union_eq]; exact hagB'
        · rw [sdiff_union_eq]; exact hdA'
        · rw [sdiff_union_eq]; exact hdB'
        · rw [Finset.card_union_of_disjoint hdisj, pow_add, pow_add]
          have hpos : (0 : ℝ) < (Fintype.card Y : ℝ) ^ I2.card := by positivity
          have hNY2 : (N : ℝ) ^ I2.card ≤ (Fintype.card Y : ℝ) ^ I2.card :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hNYr _
          have hΔB20 : 0 ≤ ΔB2 := by rw [hΔB2]; positivity
          have hkey : (Fintype.card Y : ℝ) ^ I2.card * ΔB2 = (D : ℝ) ^ I2.card * ΔB := by
            rw [hΔB2]; field_simp
          calc (N : ℝ) ^ I2.card * (N : ℝ) ^ I'.card
              ≤ (Fintype.card Y : ℝ) ^ I2.card * ((D : ℝ) ^ I'.card * (ΔA * ΔB2)) :=
                mul_le_mul hNY2 hgain' (by positivity) (by positivity)
            _ = (D : ℝ) ^ I'.card * ΔA * ((Fintype.card Y : ℝ) ^ I2.card * ΔB2) := by ring
            _ = (D : ℝ) ^ I2.card * (D : ℝ) ^ I'.card * (ΔA * ΔB) := by rw [hkey]; ring
    · -- Alice restores on `I1`; Bob moves to his heaviest fiber on `I1`.
      have hI1ne : I1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI1
      obtain ⟨y₁, hy₁, hheavyB⟩ := exists_heavy_fiber I1 B hB
      set A1 := fiberOn I1 A x₀ with hA1
      set B1 := fiberOn I1 B y₁ with hB1
      set ΔA1 : ℝ := (D : ℝ) ^ I1.card * ΔA / (Fintype.card X : ℝ) ^ I1.card with hΔA1
      have hcardJ : (J \ I1).card ≤ k := by
        rw [Finset.card_sdiff_of_subset hI1J]
        have := hI1ne.card_pos
        omega
      have hszB1 : (Fintype.card Y : ℝ) ^ (UB \ I1).card ≤ B1.card * ΔB := by
        have hsplit := pow_card_split (Fintype.card Y : ℝ) (hI1J.trans hJB)
        have hheavyR : (B.card : ℝ) ≤ (Fintype.card Y : ℝ) ^ I1.card * B1.card := by
          exact_mod_cast hheavyB
        have hpos : (0 : ℝ) < (Fintype.card Y : ℝ) ^ I1.card := by positivity
        have h1 : (Fintype.card Y : ℝ) ^ (UB \ I1).card * (Fintype.card Y : ℝ) ^ I1.card ≤
            (B1.card * ΔB) * (Fintype.card Y : ℝ) ^ I1.card := by
          rw [← hsplit]
          calc (Fintype.card Y : ℝ) ^ UB.card ≤ B.card * ΔB := hszB
            _ ≤ ((Fintype.card Y : ℝ) ^ I1.card * B1.card) * ΔB :=
                mul_le_mul_of_nonneg_right hheavyR (by linarith)
            _ = _ := by ring
        exact le_of_mul_le_mul_right h1 hpos
      have hszA1 : (Fintype.card X : ℝ) ^ (UA \ I1).card ≤ A1.card * ΔA1 := by
        have hpos : (0 : ℝ) < (Fintype.card X : ℝ) ^ I1.card := by positivity
        rw [hΔA1, mul_div_assoc', le_div_iff₀ hpos]
        calc (Fintype.card X : ℝ) ^ (UA \ I1).card * (Fintype.card X : ℝ) ^ I1.card
            ≤ A1.card * ((D : ℝ) ^ I1.card * ΔA) := hsz1
          _ = _ := by ring
      obtain ⟨I', hI'J, A', hA'A1, B', hB'B1, hA'ne, hB'ne, hagA', hagB', hdA', hdB', hgain'⟩ :=
        ih (J \ I1) (UA \ I1) (UB \ I1) A1 B1 ΔA1 ΔB hcardJ
          (Finset.sdiff_subset_sdiff hJA le_rfl) (Finset.sdiff_subset_sdiff hJB le_rfl)
          ⟨x₀, self_mem_fiberOn I1 hx₀⟩ ⟨y₁, self_mem_fiberOn I1 hy₁⟩
          (agreeOutside_fiberOn hagA x₀) (agreeOutside_fiberOn hagB y₁) hszA1 hszB1
      have hdisj : Disjoint I1 I' := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        exact (Finset.mem_sdiff.mp (hI'J hi')).2 hi
      refine ⟨I1 ∪ I', Finset.union_subset hI1J (hI'J.trans Finset.sdiff_subset), A',
        hA'A1.trans (fiberOn_subset _ _ _), B', hB'B1.trans (fiberOn_subset _ _ _), hA'ne, hB'ne,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [sdiff_union_eq]; exact hagA'
      · rw [sdiff_union_eq]; exact hagB'
      · rw [sdiff_union_eq]; exact hdA'
      · rw [sdiff_union_eq]; exact hdB'
      · rw [Finset.card_union_of_disjoint hdisj, pow_add, pow_add]
        have hNX1 : (N : ℝ) ^ I1.card ≤ (Fintype.card X : ℝ) ^ I1.card :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hNXr _
        have hΔA10 : 0 ≤ ΔA1 := by rw [hΔA1]; positivity
        have hkey : (Fintype.card X : ℝ) ^ I1.card * ΔA1 = (D : ℝ) ^ I1.card * ΔA := by
          rw [hΔA1]; field_simp
        calc (N : ℝ) ^ I1.card * (N : ℝ) ^ I'.card
            ≤ (Fintype.card X : ℝ) ^ I1.card * ((D : ℝ) ^ I'.card * (ΔA1 * ΔB)) :=
              mul_le_mul hNX1 hgain' (by positivity) (by positivity)
          _ = (D : ℝ) ^ I'.card * ΔB * ((Fintype.card X : ℝ) ^ I1.card * ΔA1) := by ring
          _ = (D : ℝ) ^ I1.card * (D : ℝ) ^ I'.card * (ΔA * ΔB) := by rw [hkey]; ring

end TwoSided

/-! ## Section 4: Fourier counting, abstract hitting, and near-uniformity -/

section Hitting

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {n : ℕ}

/-- The sign pattern `∏_{i ∈ S} (-1)^{z_i}` of a target string on a block set. -/
def signOn (S : Finset (Fin n)) (z : Fin n → Bool) : ℝ := ∏ i ∈ S, sgn (z i)

/-- Sign patterns have absolute value one. -/
theorem abs_signOn (S : Finset (Fin n)) (z : Fin n → Bool) : |signOn S z| = 1 := by
  unfold signOn
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => abs_sgn _

/-- The two-valued indicator identity `1 + (-1)^c (-1)^g = 2 [g = c]`. -/
theorem one_add_sgn_mul (g c : Bool) : 1 + sgn c * sgn g = if g = c then 2 else 0 := by
  cases g <;> cases c <;> norm_num [sgn]

/-- The correlation with the empty block character is the size of the rectangle. -/
theorem corr_empty (g : X → Y → Bool) (A : Finset (Fin n → X)) (B : Finset (Fin n → Y)) :
    corr g ∅ A B = A.card * B.card := by
  simp [corr, chiS_empty, Finset.sum_const, nsmul_eq_mul]

/-- Fourier expansion of the hitting indicator of the composed gadget:
`2^{|I|} [g^I(x, y) = z_I] = ∑_{S ⊆ I} (-1)^{⟨z, S⟩} χ_S(x, y)`. -/
theorem indicator_expand (g : X → Y → Bool) (I : Finset (Fin n)) (z : Fin n → Bool)
    (x : Fin n → X) (y : Fin n → Y) :
    (if ∀ i ∈ I, g (x i) (y i) = z i then (2 : ℝ) ^ I.card else 0) =
      ∑ S ∈ I.powerset, signOn S z * chiS g S x y := by
  have hprod : ∑ S ∈ I.powerset, signOn S z * chiS g S x y =
      ∏ i ∈ I, (1 + sgn (z i) * sgnG g (x i) (y i)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold signOn chiS
    rw [Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [sgnG, one_add_sgn_mul]
  by_cases h : ∀ i ∈ I, g (x i) (y i) = z i
  · rw [ite_of_pos h, Finset.prod_congr rfl (fun i hi => ite_of_pos (h i hi) _ _),
      Finset.prod_const]
  · rw [ite_of_neg h]
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ I, ¬ g (x i) (y i) = z i := by
      by_contra hc
      exact h fun i hi => by_contra fun hne => hc ⟨i, hi, hne⟩
    exact (Finset.prod_eq_zero hi (ite_of_neg hne _ _)).symm

/-- **Fourier counting identity.**
`2^{|I|} · #{(x, y) ∈ A × B : g^I(x, y) = z_I} = ∑_{S ⊆ I} (-1)^{⟨z, S⟩} corr_S(A, B)`. -/
theorem hitCount_identity (g : X → Y → Bool) (I : Finset (Fin n)) (z : Fin n → Bool)
    (A : Finset (Fin n → X)) (B : Finset (Fin n → Y)) :
    (2 : ℝ) ^ I.card * hitCount g I z A B = ∑ S ∈ I.powerset, signOn S z * corr g S A B := by
  have hpt : ∀ (x : Fin n → X) (y : Fin n → Y),
      (2 : ℝ) ^ I.card * (if ∀ i ∈ I, g (x i) (y i) = z i then 1 else 0) =
        ∑ S ∈ I.powerset, signOn S z * chiS g S x y := by
    intro x y
    rw [← indicator_expand, mul_ite, mul_one, mul_zero]
  unfold hitCount
  calc (2 : ℝ) ^ I.card * ((A ×ˢ B).filter fun p => ∀ i ∈ I, g (p.1 i) (p.2 i) = z i).card
      = ∑ x ∈ A, ∑ y ∈ B, ∑ S ∈ I.powerset, signOn S z * chiS g S x y := by
        rw [Finset.natCast_card_filter, Finset.mul_sum, Finset.sum_product]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hpt x y
    _ = ∑ S ∈ I.powerset, ∑ x ∈ A, ∑ y ∈ B, signOn S z * chiS g S x y := by
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
        exact Finset.sum_comm
    _ = _ := by simp only [corr, Finset.mul_sum]

/-- Per-block parameters imply the per-set parameters for every nonempty set. -/
theorem param_pow_real (L E D c : ℝ) (s : ℕ) (hs : 1 ≤ s) (hL : 0 ≤ L)
    (hc : 1 ≤ c) (hpar : L * E ^ 2 * c ≤ D ^ 2) : L ^ s * (E ^ s) ^ 2 * c ≤ (D ^ s) ^ 2 := by
  have h1 : c ≤ c ^ s := le_self_pow₀ hc (by omega)
  have h2 : (L * E ^ 2 * c) ^ s ≤ (D ^ 2) ^ s :=
    pow_le_pow_left₀ (by positivity) hpar s
  calc L ^ s * (E ^ s) ^ 2 * c ≤ L ^ s * (E ^ s) ^ 2 * c ^ s :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (L * E ^ 2 * c) ^ s := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ (D ^ 2) ^ s := h2
    _ = (D ^ s) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]

/-- **Correlation bound from two-sided blockwise density.** If both sides are blockwise dense on
`S` (density `D`, slacks `c_A`, `c_B`), `RowBound g L`, and
`L^{|S|} E^{2|S|} c_A c_B ≤ D^{2|S|}`, then `|corr_S(A, B)| ≤ |A| |B| / E^{|S|}`. -/
theorem abs_corr_le_of_dense [Nonempty X] (g : X → Y → Bool) {L : ℝ} (hg : RowBound g L)
    (hL : 0 ≤ L) (S : Finset (Fin n)) (A : Finset (Fin n → X)) (B : Finset (Fin n → Y))
    (D E cA cB : ℕ) (hD : 0 < D) (hE : 0 < E)
    (hA : ∀ x ∈ A, fibc S A x * D ^ S.card ≤ cA * A.card)
    (hB : ∀ y ∈ B, fibc S B y * D ^ S.card ≤ cB * B.card)
    (hpar : L ^ S.card * ((E : ℝ) ^ S.card) ^ 2 * ((cA : ℝ) * cB) ≤ ((D : ℝ) ^ S.card) ^ 2) :
    |corr g S A B| ≤ ((E : ℝ) ^ S.card)⁻¹ * (A.card * B.card) := by
  set s := S.card with hs
  set Dd : ℝ := (D : ℝ) ^ s with hDd
  set Ee : ℝ := (E : ℝ) ^ s with hEe
  set K : ℝ := L ^ s with hK
  set SA : ℝ := ∑ x ∈ A, (fibc S A x : ℝ) with hSA
  set SB : ℝ := ∑ y ∈ B, (fibc S B y : ℝ) with hSB
  set P : ℝ := (A.card : ℝ) * B.card with hP
  have hDdpos : 0 < Dd := by positivity
  have hEepos : 0 < Ee := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hsA : SA * Dd ≤ cA * ((A.card : ℝ) * A.card) := by
    rw [hSA, Finset.sum_mul]
    calc ∑ x ∈ A, (fibc S A x : ℝ) * Dd ≤ ∑ _x ∈ A, (cA : ℝ) * A.card :=
          Finset.sum_le_sum fun x hx => by rw [hDd]; exact_mod_cast hA x hx
      _ = cA * ((A.card : ℝ) * A.card) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsB : SB * Dd ≤ cB * ((B.card : ℝ) * B.card) := by
    rw [hSB, Finset.sum_mul]
    calc ∑ y ∈ B, (fibc S B y : ℝ) * Dd ≤ ∑ _y ∈ B, (cB : ℝ) * B.card :=
          Finset.sum_le_sum fun y hy => by rw [hDd]; exact_mod_cast hB y hy
      _ = cB * ((B.card : ℝ) * B.card) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hSB0 : 0 ≤ SB * Dd := by positivity
  have hcorr := block_corr_sq_le g hg hL S A B
  rw [← hs, ← hK, ← hSA, ← hSB] at hcorr
  have h1 : corr g S A B ^ 2 * Ee ^ 2 * Dd ^ 2 ≤ P ^ 2 * Dd ^ 2 := by
    calc corr g S A B ^ 2 * Ee ^ 2 * Dd ^ 2 ≤ (K * SA * SB) * Ee ^ 2 * Dd ^ 2 := by gcongr
      _ = K * Ee ^ 2 * (SA * Dd) * (SB * Dd) := by ring
      _ ≤ K * Ee ^ 2 * (cA * ((A.card : ℝ) * A.card)) * (cB * ((B.card : ℝ) * B.card)) := by
          gcongr
      _ = (K * Ee ^ 2 * ((cA : ℝ) * cB)) * P ^ 2 := by rw [hP]; ring
      _ ≤ Dd ^ 2 * P ^ 2 := by gcongr
      _ = P ^ 2 * Dd ^ 2 := by ring
  have h2 : corr g S A B ^ 2 * Ee ^ 2 ≤ P ^ 2 := le_of_mul_le_mul_right h1 (by positivity)
  have h3 : corr g S A B ^ 2 ≤ (Ee⁻¹ * P) ^ 2 := by
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h2
  exact abs_le_of_sq_le_sq h3 (by positivity)

/-- A linear upper bound on `(1 + t)^k` valid while `2 k t ≤ 1`. -/
theorem one_add_pow_le (t : ℝ) (ht : 0 ≤ t) : ∀ k : ℕ, 2 * k * t ≤ 1 → (1 + t) ^ k ≤ 1 + 2 * k * t
  | 0, _ => by simp
  | k + 1, h => by
    push_cast at h ⊢
    have hk : 2 * (k : ℝ) * t ≤ 1 := by nlinarith
    have ih := one_add_pow_le t ht k hk
    rw [pow_succ]
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + t)
    have h2 := mul_nonneg ht (sub_nonneg.mpr hk)
    nlinarith

/-- The sum of `t^{|S|}` over the nonempty subsets `S ⊆ I` equals `(1 + t)^{|I|} - 1`. -/
theorem sum_nonempty_pow (I : Finset (Fin n)) (t : ℝ) :
    ∑ S ∈ I.powerset.erase ∅, t ^ S.card = (1 + t) ^ I.card - 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow t 1 I
  simp only [one_pow, mul_one] at h
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset I)] at h
  simp only [Finset.card_empty, pow_zero] at h
  rw [add_comm t 1] at h
  linarith

/-- **Near-uniformity of the composed gadget on dense rectangles.** Under two-sided blockwise
density on `I` with `L E² c_A c_B ≤ D²` and `4 |I| ≤ E`, every output string `z` satisfies
`|2^{|I|} · #{(x, y) ∈ A × B : g^I(x, y) = z_I} - |A| |B|| ≤ (2 |I| / E) |A| |B|`. -/
theorem dense_pair_hit_bound [Nonempty X] (g : X → Y → Bool) {L : ℝ} (hg : RowBound g L)
    (hL : 0 ≤ L) (I : Finset (Fin n)) (z : Fin n → Bool) (A : Finset (Fin n → X))
    (B : Finset (Fin n → Y)) (D E cA cB : ℕ) (hD : 0 < D) (hE : 0 < E) (hcA : 1 ≤ cA)
    (hcB : 1 ≤ cB) (hA : DenseOn I D cA A) (hB : DenseOn I D cB B)
    (hpar : L * (E : ℝ) ^ 2 * ((cA : ℝ) * cB) ≤ (D : ℝ) ^ 2) (hm : 4 * I.card ≤ E) :
    |(2 : ℝ) ^ I.card * hitCount g I z A B - A.card * B.card| ≤
      (2 * I.card / E) * (A.card * B.card) := by
  set P : ℝ := (A.card : ℝ) * B.card with hPdef
  set t : ℝ := (E : ℝ)⁻¹ with htdef
  have hEpos : (0 : ℝ) < E := by exact_mod_cast hE
  have ht : 0 ≤ t := by positivity
  have hP : 0 ≤ P := by positivity
  have hid := hitCount_identity g I z A B
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset I)] at hid
  simp only [signOn, Finset.prod_empty, one_mul, corr_empty] at hid
  have hcc : (1 : ℝ) ≤ (cA : ℝ) * cB := by
    have h1 : (1 : ℝ) ≤ cA := by exact_mod_cast hcA
    have h2 : (1 : ℝ) ≤ cB := by exact_mod_cast hcB
    nlinarith
  have hterm : ∀ S ∈ I.powerset.erase ∅,
      |(∏ i ∈ S, sgn (z i)) * corr g S A B| ≤ t ^ S.card * P := by
    intro S hS
    have hSI : S ⊆ I := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
    have hSne : S ≠ ∅ := Finset.ne_of_mem_erase hS
    have hs1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    rw [abs_mul]
    have hsg : |∏ i ∈ S, sgn (z i)| = 1 := abs_signOn S z
    rw [hsg, one_mul]
    have hc := abs_corr_le_of_dense g hg hL S A B D E cA cB hD hE (hA S hSI) (hB S hSI)
      (param_pow_real L E D _ S.card hs1 hL hcc hpar)
    rw [← inv_pow] at hc
    exact hc
  have hkt : 2 * (I.card : ℝ) * t ≤ 1 / 2 := by
    have h4 : (4 : ℝ) * I.card ≤ E := by exact_mod_cast hm
    rw [htdef, ← div_eq_mul_inv, div_le_iff₀ hEpos]
    linarith
  have hsum : |∑ S ∈ I.powerset.erase ∅, (∏ i ∈ S, sgn (z i)) * corr g S A B| ≤
      (2 * I.card / E) * P := by
    calc _ ≤ ∑ S ∈ I.powerset.erase ∅, |(∏ i ∈ S, sgn (z i)) * corr g S A B| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ I.powerset.erase ∅, t ^ S.card * P := Finset.sum_le_sum hterm
      _ = ((1 + t) ^ I.card - 1) * P := by rw [← Finset.sum_mul, sum_nonempty_pow]
      _ ≤ (2 * I.card * t) * P := by
          have := one_add_pow_le t ht I.card (by linarith)
          exact mul_le_mul_of_nonneg_right (by linarith) hP
      _ = (2 * I.card / E) * P := by rw [htdef, div_eq_mul_inv]
  have hdiff : (2 : ℝ) ^ I.card * hitCount g I z A B - A.card * B.card =
      ∑ S ∈ I.powerset.erase ∅, (∏ i ∈ S, sgn (z i)) * corr g S A B := by
    rw [hid]
    ring
  rw [hdiff]
  exact hsum

/-- **CKLM abstract hitting and near-uniformity theorem (`cklm_pseudorandom_hitting`).**
Let `g` satisfy `RowBound g L` and let `A × B ⊆ X^n × Y^n` be a nonempty rectangle that is
blockwise dense on the free coordinates `I` on both sides (density `D`, slacks `c_A, c_B ≥ 1`).
If `L E² c_A c_B ≤ D²` and `4 |I| ≤ E`, then
1. **surjectivity:** `g^I(A × B) = {0,1}^I` (every output string on `I` is hit), and
2. **balance:** `|2^{|I|} · #{(x, y) : g^I(x, y) = z_I} - |A| |B|| ≤ (2 |I| / E) |A| |B|`.
For `IP_b` (`L = 2^b`, `D = 2^d`, `E = 2^m`) the hypothesis reads `b + 2m ≤ 2d`: with blockwise
min-entropy rate `d / b = 3/4`, block length `b ≥ 4 ⌈log₂(4|I|)⌉` suffices. -/
theorem cklm_pseudorandom_hitting [Nonempty X] (g : X → Y → Bool) {L : ℝ} (hg : RowBound g L)
    (hL : 0 ≤ L) (I : Finset (Fin n)) (A : Finset (Fin n → X)) (B : Finset (Fin n → Y))
    (D E cA cB : ℕ) (hD : 0 < D) (hE : 0 < E) (hcA : 1 ≤ cA) (hcB : 1 ≤ cB)
    (hA : DenseOn I D cA A) (hB : DenseOn I D cB B)
    (hpar : L * (E : ℝ) ^ 2 * ((cA : ℝ) * cB) ≤ (D : ℝ) ^ 2) (hm : 4 * I.card ≤ E)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    (∀ z : Fin n → Bool, ∃ x ∈ A, ∃ y ∈ B, ∀ i ∈ I, g (x i) (y i) = z i) ∧
      (∀ z : Fin n → Bool, |(2 : ℝ) ^ I.card * hitCount g I z A B - A.card * B.card| ≤
        (2 * I.card / E) * (A.card * B.card)) := by
  refine ⟨fun z => ?_, fun z =>
    dense_pair_hit_bound g hg hL I z A B D E cA cB hD hE hcA hcB hA hB hpar hm⟩
  have h := dense_pair_hit_bound g hg hL I z A B D E cA cB hD hE hcA hcB hA hB hpar hm
  have hEpos : (0 : ℝ) < E := by exact_mod_cast hE
  have hP : (0 : ℝ) < (A.card : ℝ) * B.card := by
    have h1 : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
    have h2 : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
    positivity
  have hk : 2 * (I.card : ℝ) / E ≤ 1 / 2 := by
    have h4 : (4 : ℝ) * I.card ≤ E := by exact_mod_cast hm
    rw [div_le_iff₀ hEpos]
    linarith
  have hpos : 0 < hitCount g I z A B := by
    by_contra h0
    have h0' : hitCount g I z A B = 0 := by omega
    rw [h0'] at h
    simp only [Nat.cast_zero, mul_zero, zero_sub, abs_neg] at h
    rw [abs_of_pos hP] at h
    nlinarith
  unfold hitCount at hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_product] at hp
  exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2⟩

/-- **Fourier pseudorandomness ⇒ blockwise uniformity.** If `RowBound g L`, `D > 0`, `c ≥ 1`,
`ε ≥ 0`, and `L c² ≤ ε² D²`, then `g` is `(D, c, ε)`-blockwise uniform. -/
theorem hasBlockUniformity_of_rowBound [Nonempty X] (g : X → Y → Bool) {L : ℝ}
    (hg : RowBound g L) (hL : 0 ≤ L) (D c : ℕ) (ε : ℝ) (hD : 0 < D) (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (hpar : L * (c : ℝ) ^ 2 ≤ ε ^ 2 * (D : ℝ) ^ 2) : HasBlockUniformity g D c ε := by
  intro m S hS A B hA hB
  set s := S.card with hs
  have hs1 : 1 ≤ s := Finset.card_pos.mpr hS
  set Dd : ℝ := (D : ℝ) ^ s with hDd
  set SA : ℝ := ∑ x ∈ A, (fibc S A x : ℝ) with hSA
  set SB : ℝ := ∑ y ∈ B, (fibc S B y : ℝ) with hSB
  set P : ℝ := (A.card : ℝ) * B.card with hP
  have hDdpos : 0 < Dd := by positivity
  have hsA : SA * Dd ≤ c * ((A.card : ℝ) * A.card) := by
    rw [hSA, Finset.sum_mul]
    calc ∑ x ∈ A, (fibc S A x : ℝ) * Dd ≤ ∑ _x ∈ A, (c : ℝ) * A.card :=
          Finset.sum_le_sum fun x hx => by rw [hDd]; exact_mod_cast hA S subset_rfl x hx
      _ = c * ((A.card : ℝ) * A.card) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsB : SB * Dd ≤ c * ((B.card : ℝ) * B.card) := by
    rw [hSB, Finset.sum_mul]
    calc ∑ y ∈ B, (fibc S B y : ℝ) * Dd ≤ ∑ _y ∈ B, (c : ℝ) * B.card :=
          Finset.sum_le_sum fun y hy => by rw [hDd]; exact_mod_cast hB S subset_rfl y hy
      _ = c * ((B.card : ℝ) * B.card) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hcorr := block_corr_sq_le g hg hL S A B
  rw [← hs, ← hSA, ← hSB] at hcorr
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcc : (c : ℝ) * c ≤ ((c : ℝ) ^ 2) ^ s := by
    have := le_self_pow₀ (show (1 : ℝ) ≤ (c : ℝ) ^ 2 by nlinarith) (show s ≠ 0 by omega)
    nlinarith
  have hparS : L ^ s * ((c : ℝ) ^ 2) ^ s ≤ (ε ^ s) ^ 2 * Dd ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hpar s
    rw [mul_pow, mul_pow] at this
    calc L ^ s * ((c : ℝ) ^ 2) ^ s ≤ (ε ^ 2) ^ s * ((D : ℝ) ^ 2) ^ s := this
      _ = (ε ^ s) ^ 2 * Dd ^ 2 := by rw [hDd]; ring
  have h1 : corr g S A B ^ 2 * Dd ^ 2 ≤ ((ε ^ s) * P) ^ 2 * Dd ^ 2 := by
    calc corr g S A B ^ 2 * Dd ^ 2 ≤ (L ^ s * SA * SB) * Dd ^ 2 := by gcongr
      _ = L ^ s * (SA * Dd) * (SB * Dd) := by ring
      _ ≤ L ^ s * (c * ((A.card : ℝ) * A.card)) * (c * ((B.card : ℝ) * B.card)) := by
          have hSB0 : 0 ≤ SB * Dd := by positivity
          gcongr
      _ = L ^ s * ((c : ℝ) * c) * P ^ 2 := by rw [hP]; ring
      _ ≤ L ^ s * ((c : ℝ) ^ 2) ^ s * P ^ 2 := by gcongr
      _ ≤ (ε ^ s) ^ 2 * Dd ^ 2 * P ^ 2 := by gcongr
      _ = ((ε ^ s) * P) ^ 2 * Dd ^ 2 := by ring
  have h2 : corr g S A B ^ 2 ≤ ((ε ^ s) * P) ^ 2 := le_of_mul_le_mul_right h1 (by positivity)
  exact abs_le_of_sq_le_sq h2 (by positivity)

/-- **Fourier pseudorandomness ⇒ blockwise hitting.** If `RowBound g L`, `L E² ≤ D²`, and
`4 k ≤ E`, then `g^J` reaches every output string on every exactly `D`-dense nonempty rectangle
with at most `k` free coordinates. -/
theorem hasBlockHitting_of_rowBound [Nonempty X] (g : X → Y → Bool) {L : ℝ} (hg : RowBound g L)
    (hL : 0 ≤ L) (D E k : ℕ) (hD : 0 < D) (hE : 0 < E) (hpar : L * (E : ℝ) ^ 2 ≤ (D : ℝ) ^ 2)
    (hk : 4 * k ≤ E) : HasBlockHitting g D k := by
  intro m J hJ A B hAne hBne hA hB z
  refine (cklm_pseudorandom_hitting g hg hL J A B D E 1 1 hD hE le_rfl le_rfl hA hB ?_ (by omega)
    hAne hBne).1 z
  simpa using hpar

/-- **`IP_b` blockwise hitting at logarithmic block length.** If both sides have blockwise
min-entropy at least `d` bits per block, `b + 2m ≤ 2d`, and `4k ≤ 2^m`, then `IP_b^J` is onto
`{0,1}^J` for every `|J| ≤ k`. At min-entropy rate `d / b = 3/4` this needs only
`b ≥ 4m = 4 ⌈log₂(4k)⌉`. -/
theorem ip_block_hitting (b d m k : ℕ) (hpar : b + 2 * m ≤ 2 * d) (hk : 4 * k ≤ 2 ^ m) :
    HasBlockHitting (ipGadget b) (2 ^ d) k := by
  refine hasBlockHitting_of_rowBound (ipGadget b) (ip_rowBound b) (by positivity) (2 ^ d) (2 ^ m)
    k (by positivity) (by positivity) ?_ hk
  push_cast
  rw [← pow_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Paley blockwise hitting at logarithmic block length.** If `4p E² ≤ D²` and `4k ≤ E`, then
the Paley gadget's `n`-fold composition is onto `{0,1}^J` on exactly `D`-dense rectangles with
`|J| ≤ k`. Taking `D ≈ p^{3/4}` and `E = 4k`, the condition holds once `p ≥ (64 k²)²`, so the
gadget input length `log₂ p = O(log k)`. -/
theorem paley_block_hitting (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (D E k : ℕ) (hD : 0 < D)
    (hE : 0 < E) (hpar : 4 * (p : ℝ) * (E : ℝ) ^ 2 ≤ (D : ℝ) ^ 2) (hk : 4 * k ≤ E) :
    HasBlockHitting (paleyGadget p) D k :=
  hasBlockHitting_of_rowBound (paleyGadget p) (paley_rowBound p hp2) (by positivity) D E k hD hE
    hpar hk

end Hitting

/-! ## Section 5: One-sided goodness and the good filter -/

section Goodness

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {n : ℕ}

/-- The goodness defect of a point `x` against a set `O` on the free coordinates `J`:
the total absolute Fourier correlation `∑_{∅ ≠ S ⊆ J} |∑_{y ∈ O} χ_S(x, y)|`. -/
noncomputable def goodSum (g : X → Y → Bool) (J : Finset (Fin n)) (O : Finset (Fin n → Y))
    (x : Fin n → X) : ℝ :=
  ∑ S ∈ J.powerset.erase ∅, |charSum g S O x|

/-- The points of `R` that are good against `O`: their goodness defect is at most `|O| / 2`. -/
noncomputable def goodPart (g : X → Y → Bool) (J : Finset (Fin n)) (O : Finset (Fin n → Y))
    (R : Finset (Fin n → X)) : Finset (Fin n → X) :=
  R.filter fun x => 2 * goodSum g J O x ≤ O.card

/-- The good part of `R` is a subset of `R`. -/
theorem goodPart_subset (g : X → Y → Bool) (J : Finset (Fin n)) (O : Finset (Fin n → Y))
    (R : Finset (Fin n → X)) : goodPart g J O R ⊆ R :=
  Finset.filter_subset _ _

/-- The slice of `O` consistent with the gadget outputs `z` on `I` against a fixed point `x`:
`{y ∈ O : g(x_i, y_i) = z_i for all i ∈ I}`. -/
def sliceOn (g : X → Y → Bool) (I : Finset (Fin n)) (z : Fin n → Bool) (O : Finset (Fin n → Y))
    (x : Fin n → X) : Finset (Fin n → Y) :=
  O.filter fun y => ∀ i ∈ I, g (x i) (y i) = z i

/-- Membership in a slice: lying in `O` and realizing `z` on `I` against `x`. -/
theorem mem_sliceOn (g : X → Y → Bool) (I : Finset (Fin n)) (z : Fin n → Bool)
    (O : Finset (Fin n → Y)) (x : Fin n → X) (y : Fin n → Y) :
    y ∈ sliceOn g I z O x ↔ y ∈ O ∧ ∀ i ∈ I, g (x i) (y i) = z i := by
  simp [sliceOn]

/-- A slice of `O` is a subset of `O`. -/
theorem sliceOn_subset (g : X → Y → Bool) (I : Finset (Fin n)) (z : Fin n → Bool)
    (O : Finset (Fin n → Y)) (x : Fin n → X) : sliceOn g I z O x ⊆ O :=
  Finset.filter_subset _ _

/-- One-sided Fourier counting identity for a fixed point `x`:
`2^{|I|} |sliceOn I z O x| = ∑_{S ⊆ I} (-1)^{⟨z, S⟩} ∑_{y ∈ O} χ_S(x, y)`. -/
theorem one_sided_identity (g : X → Y → Bool) (I : Finset (Fin n)) (z : Fin n → Bool)
    (O : Finset (Fin n → Y)) (x : Fin n → X) :
    (2 : ℝ) ^ I.card * (sliceOn g I z O x).card =
      ∑ S ∈ I.powerset, signOn S z * charSum g S O x := by
  unfold sliceOn
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  have hpt : ∀ y ∈ O, (2 : ℝ) ^ I.card * (if ∀ i ∈ I, g (x i) (y i) = z i then 1 else 0) =
      ∑ S ∈ I.powerset, signOn S z * chiS g S x y := by
    intro y _
    rw [mul_ite, mul_one, mul_zero, indicator_expand g I z x y]
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  simp only [charSum, Finset.mul_sum]

/-- **First-moment bound.** Under blockwise density of `R` (slack `c_R`) and exact density of
`O` on `S`, with `L^{|S|} E^{2|S|} c_R ≤ D^{2|S|}`, the total correlation mass satisfies
`∑_{x ∈ R} |∑_{y ∈ O} χ_S(x, y)| ≤ |R| |O| / E^{|S|}`. -/
theorem first_moment [Nonempty X] (g : X → Y → Bool) {L : ℝ} (hg : RowBound g L) (hL : 0 ≤ L)
    (S : Finset (Fin n)) (O : Finset (Fin n → Y)) (R : Finset (Fin n → X)) (D E cR : ℕ)
    (hD : 0 < D) (hE : 0 < E) (hR : ∀ x ∈ R, fibc S R x * D ^ S.card ≤ cR * R.card)
    (hO : ∀ y ∈ O, fibc S O y * D ^ S.card ≤ 1 * O.card)
    (hpar : L ^ S.card * ((E : ℝ) ^ S.card) ^ 2 * cR ≤ ((D : ℝ) ^ S.card) ^ 2) :
    ∑ x ∈ R, |charSum g S O x| ≤ ((E : ℝ) ^ S.card)⁻¹ * (R.card * O.card) := by
  set s := S.card with hs
  set Dd : ℝ := (D : ℝ) ^ s with hDd
  set Ee : ℝ := (E : ℝ) ^ s with hEe
  set K : ℝ := L ^ s with hK
  have hDdpos : 0 < Dd := by positivity
  have hEepos : 0 < Ee := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hRc : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  have hOc : (0 : ℝ) ≤ O.card := Nat.cast_nonneg _
  have hM : ∀ x ∈ R, (fibc S R x : ℝ) ≤ cR * R.card / Dd := by
    intro x hx
    rw [le_div_iff₀ hDdpos, hDd]
    exact_mod_cast hR x hx
  have hsm := second_moment g hg hL S O R (cR * R.card / Dd) (by positivity) hM
  rw [← hs, ← hK] at hsm
  have hOsum : (∑ y ∈ O, (fibc S O y : ℝ)) * Dd ≤ (O.card : ℝ) * O.card := by
    rw [Finset.sum_mul]
    calc ∑ y ∈ O, (fibc S O y : ℝ) * Dd ≤ ∑ _y ∈ O, (O.card : ℝ) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have := hO y hy
          rw [one_mul] at this
          rw [hDd]
          exact_mod_cast this
      _ = (O.card : ℝ) * O.card := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (fun x => |charSum g S O x|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  set F : ℝ := ∑ x ∈ R, |charSum g S O x|
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have key : F ^ 2 * Ee ^ 2 * Dd ^ 2 ≤ ((R.card : ℝ) * O.card) ^ 2 * Dd ^ 2 := by
    have h1 : F ^ 2 * Dd ^ 2 ≤ (R.card : ℝ) * (cR * R.card * K) * ((O.card : ℝ) * O.card) := by
      calc F ^ 2 * Dd ^ 2 ≤ ((R.card : ℝ) * ∑ x ∈ R, charSum g S O x ^ 2) * Dd ^ 2 := by gcongr
        _ ≤ ((R.card : ℝ) * (cR * R.card / Dd * (K * ∑ y ∈ O, (fibc S O y : ℝ)))) * Dd ^ 2 := by
            gcongr
        _ = (R.card : ℝ) * (cR * R.card * K) * ((∑ y ∈ O, (fibc S O y : ℝ)) * Dd) := by
            field_simp
        _ ≤ (R.card : ℝ) * (cR * R.card * K) * ((O.card : ℝ) * O.card) := by gcongr
    calc F ^ 2 * Ee ^ 2 * Dd ^ 2 = (F ^ 2 * Dd ^ 2) * Ee ^ 2 := by ring
      _ ≤ ((R.card : ℝ) * (cR * R.card * K) * ((O.card : ℝ) * O.card)) * Ee ^ 2 := by gcongr
      _ = ((R.card : ℝ) * O.card) ^ 2 * (K * Ee ^ 2 * cR) := by ring
      _ ≤ ((R.card : ℝ) * O.card) ^ 2 * Dd ^ 2 := by gcongr
  have h2 : F ^ 2 * Ee ^ 2 ≤ ((R.card : ℝ) * O.card) ^ 2 :=
    le_of_mul_le_mul_right key (by positivity)
  have h3 : F ^ 2 ≤ (Ee⁻¹ * ((R.card : ℝ) * O.card)) ^ 2 := by
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h2
  have := abs_le_of_sq_le_sq h3 (by positivity)
  rwa [abs_of_nonneg hF0] at this

/-- **Good filter.** If `R` is blockwise dense on `J` with slack `c_R ≥ 1`, `O` is nonempty and
exactly dense on `J`, `L E² c_R ≤ D²`, and `8 |J| ≤ E`, then at least half of `R` is good
against `O`. -/
theorem good_filter [Nonempty X] (g : X → Y → Bool) {L : ℝ} (hg : RowBound g L) (hL : 0 ≤ L)
    (J : Finset (Fin n)) (O : Finset (Fin n → Y)) (R : Finset (Fin n → X)) (D E cR : ℕ)
    (hD : 0 < D) (hE : 0 < E) (hcR : 1 ≤ cR) (hR : DenseOn J D cR R) (hO : DenseOn J D 1 O)
    (hOne : O.Nonempty) (hpar : L * (E : ℝ) ^ 2 * cR ≤ (D : ℝ) ^ 2) (hm : 8 * J.card ≤ E) :
    R.card ≤ 2 * (goodPart g J O R).card := by
  set t : ℝ := (E : ℝ)⁻¹ with htdef
  have hEpos : (0 : ℝ) < E := by exact_mod_cast hE
  have ht : 0 ≤ t := by positivity
  have hRc : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  have hOpos : (0 : ℝ) < O.card := by exact_mod_cast hOne.card_pos
  have hcR1 : (1 : ℝ) ≤ cR := by exact_mod_cast hcR
  have htotal : ∑ x ∈ R, goodSum g J O x ≤ (R.card : ℝ) * O.card / 4 := by
    unfold goodSum
    rw [Finset.sum_comm]
    calc ∑ S ∈ J.powerset.erase ∅, ∑ x ∈ R, |charSum g S O x|
        ≤ ∑ S ∈ J.powerset.erase ∅, t ^ S.card * ((R.card : ℝ) * O.card) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hSJ : S ⊆ J := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
          have hs1 : 1 ≤ S.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
          have h := first_moment g hg hL S O R D E cR hD hE (hR S hSJ) (hO S hSJ)
            (param_pow_real L E D cR S.card hs1 hL hcR1 hpar)
          rw [← inv_pow] at h
          exact h
      _ = ((1 + t) ^ J.card - 1) * ((R.card : ℝ) * O.card) := by
          rw [← Finset.sum_mul, sum_nonempty_pow]
      _ ≤ (2 * J.card * t) * ((R.card : ℝ) * O.card) := by
          have hkt : 2 * (J.card : ℝ) * t ≤ 1 := by
            have h8 : (8 : ℝ) * J.card ≤ E := by exact_mod_cast hm
            rw [htdef, ← div_eq_mul_inv, div_le_one hEpos]
            linarith [Nat.cast_nonneg (α := ℝ) J.card]
          have := one_add_pow_le t ht J.card hkt
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (R.card : ℝ) * O.card / 4 := by
          have hkt : 2 * (J.card : ℝ) * t ≤ 1 / 4 := by
            have h8 : (8 : ℝ) * J.card ≤ E := by exact_mod_cast hm
            rw [htdef, ← div_eq_mul_inv, div_le_iff₀ hEpos]
            linarith
          have hP : (0 : ℝ) ≤ (R.card : ℝ) * O.card := by positivity
          nlinarith
  set bad := R.filter fun x => ¬ 2 * goodSum g J O x ≤ O.card
  have hsplit : (goodPart g J O R).card + bad.card = R.card :=
    Finset.card_filter_add_card_filter_not _
  have hbad : (bad.card : ℝ) * O.card ≤ (R.card : ℝ) * O.card / 2 := by
    have hg0 : ∀ x ∈ R, 0 ≤ goodSum g J O x := fun x _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc (bad.card : ℝ) * O.card = ∑ _x ∈ bad, (O.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ bad, 2 * goodSum g J O x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have := (Finset.mem_filter.mp hx).2
          exact (not_le.mp this).le
      _ ≤ ∑ x ∈ R, 2 * goodSum g J O x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun x hx _ => by linarith [hg0 x hx])
      _ = 2 * ∑ x ∈ R, goodSum g J O x := by rw [Finset.mul_sum]
      _ ≤ (R.card : ℝ) * O.card / 2 := by linarith
  have hbad' : (bad.card : ℝ) ≤ (R.card : ℝ) / 2 := by
    have := hbad
    rw [div_eq_mul_inv, mul_assoc, mul_comm (O.card : ℝ), ← mul_assoc] at this
    have h2 := le_of_mul_le_mul_right this hOpos
    linarith
  have hfin : (R.card : ℝ) ≤ 2 * (goodPart g J O R).card := by
    have : ((goodPart g J O R).card : ℝ) + bad.card = R.card := by exact_mod_cast hsplit
    linarith
  exact_mod_cast hfin

/-- **Good points split every target evenly enough.** If `x` is good against `O` on `J`, then for
every `I ⊆ J` and every target `z`, at least a `2^{-(|I|+1)}` fraction of `O` satisfies
`g^I(x, y) = z_I`. -/
theorem good_hits (g : X → Y → Bool) (J I : Finset (Fin n)) (hIJ : I ⊆ J)
    (O : Finset (Fin n → Y)) (x : Fin n → X) (hx : 2 * goodSum g J O x ≤ O.card)
    (z : Fin n → Bool) : O.card ≤ 2 ^ (I.card + 1) * (sliceOn g I z O x).card := by
  have hid := one_sided_identity g I z O x
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset I)] at hid
  have hempty : signOn ∅ z * charSum g ∅ O x = O.card := by
    simp [signOn, charSum, chiS_empty, Finset.sum_const, nsmul_eq_mul]
  rw [hempty] at hid
  have hrest : |∑ S ∈ I.powerset.erase ∅, signOn S z * charSum g S O x| ≤ goodSum g J O x := by
    calc _ ≤ ∑ S ∈ I.powerset.erase ∅, |signOn S z * charSum g S O x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ I.powerset.erase ∅, |charSum g S O x| :=
          Finset.sum_congr rfl fun S _ => by rw [abs_mul, abs_signOn, one_mul]
      _ ≤ goodSum g J O x := by
          unfold goodSum
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
          intro S hS
          rw [Finset.mem_erase, Finset.mem_powerset] at hS ⊢
          exact ⟨hS.1, hS.2.trans hIJ⟩
  have hlow := neg_abs_le (∑ S ∈ I.powerset.erase ∅, signOn S z * charSum g S O x)
  have hR : (O.card : ℝ) ≤ 2 ^ (I.card + 1) * (sliceOn g I z O x).card := by
    rw [pow_succ]
    linarith
  exact_mod_cast hR

end Goodness

end PNP.CKLMUniformityAndHittingCore
