/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LowDiscrepancyGadgetCore

/-!
# Two-Sided Blockwise Density Restoration for Inner-Product Lifting

This module supplies the combinatorial and second-moment tools that keep both players' input sets
blockwise dense during a lifting simulation with the inner product gadget, in the style of
Chattopadhyay, Filmus, Koroth, Meir, and Pitassi (*SIAM J. Comput.* 50(1):171–210, 2021).
A set `A ⊆ ({0,1}^b)^n` is *`d`-dense on `J` with slack `c`* (`DenseOn J d c A`) when every fiber
of `A` on every `S ⊆ J` has at most `c |A| / 2^{d|S|}` points.

1. **Fibers and density bookkeeping.** Fibers of fibers are fibers (`fiberOn_fiberOn`); passing
   to a subset keeping a `1/k` fraction multiplies the slack by `k` (`denseOn_of_subset`).
2. **Maximal violations.** Either `A` is exactly dense on `J`, or the fiber `(I, x₀)` maximizing
   `|A_I(x₀)| · 2^{d|I|}` is heavier than `|A| / 2^{d|I|}` and exactly dense on `J \ I`
   (`max_violation`).
3. **Size of fixed sets.** A set fixed outside `U` has at most `2^{b|U|}` points
   (`card_le_of_agreeOutside`); this converts the heaviness of a fiber into a drop of the size
   deficit.
4. **Second moment and goodness.** For a point `x` the Fourier correlations
   `∑_{y ∈ O} χ_S(y, x)` measure how unevenly `O` splits under `IP(x, ·)`. Block Parseval and
   Cauchy–Schwarz bound their total mass over a dense set `R` (`second_moment`, `first_moment`).
   By Markov's inequality at least half of `R` is *good* against an exactly dense `O`
   (`good_filter`), and for a good `x` every target `z_I` is consistent with at least a
   `2^{-(|I|+1)}` fraction of `O` (`good_hits`).
5. **The restoration step.** `restore_step` packages the above: pass to the good half of `R` and
   either stop (it is dense) or fix a maximally violated block set `I` at a good point `x₀`.

The slack parameter matters: in the simulation the side that was just filtered can carry slack
up to `2^{|I|+1}`, and the condition `2^b 2^{2m} c_R ≤ 2^{2d}` of `good_filter` then forces the
block length to grow linearly with `n` (see the lifting-theorem module).

## References

- Arkadev Chattopadhyay, Yuval Filmus, Sajin Koroth, Or Meir, and Toniann Pitassi (2021),
  *Query-to-communication lifting using low-discrepancy gadgets*, *SIAM J. Comput.*
  50(1):171–210, `doi:10.1137/19m1310153`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs.
  partition number*, *SIAM J. Comput.* 47(6):2435–2459, `doi:10.1137/16M1082007`
  (density-restoring partitions).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CFKMPTwoSidedDensityRestoreCore

open Finset
open PNP.LowDiscrepancyGadgetCore

variable {n b : ℕ}

/-! ## Section 1: Fibers -/

/-- Fiber sizes are monotone in the underlying set. -/
theorem fibc_mono (S : Finset (Fin n)) {A A' : Finset (Fin n → Fin b → Bool)} (h : A' ⊆ A)
    (x : Fin n → Fin b → Bool) : fibc S A' x ≤ fibc S A x :=
  Finset.card_le_card (fiberOn_mono S h x)

/-- The fiber on the empty block set has the size of the whole set. -/
theorem fibc_empty (A : Finset (Fin n → Fin b → Bool)) (x : Fin n → Fin b → Bool) :
    fibc ∅ A x = A.card := by
  rw [fibc, fiberOn_empty]

/-- Every point of `A` lies in its own fiber. -/
theorem self_mem_fiberOn (S : Finset (Fin n)) {A : Finset (Fin n → Fin b → Bool)}
    {x : Fin n → Fin b → Bool} (hx : x ∈ A) : x ∈ fiberOn S A x :=
  (mem_fiberOn S A x x).mpr ⟨hx, fun _ _ => rfl⟩

/-- A fiber of a fiber is a fiber on the union of the block sets. -/
theorem fiberOn_fiberOn (I S : Finset (Fin n)) (A : Finset (Fin n → Fin b → Bool))
    (x₀ x : Fin n → Fin b → Bool) (hx : ∀ i ∈ I, x i = x₀ i) :
    fiberOn S (fiberOn I A x₀) x = fiberOn (I ∪ S) A x := by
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

/-! ## Section 2: Density bookkeeping -/

/-- Passing to a subset that keeps a `1/k` fraction multiplies the density slack by `k`. -/
theorem denseOn_of_subset {J : Finset (Fin n)} {d c k : ℕ} {A A' : Finset (Fin n → Fin b → Bool)}
    (hA : DenseOn J d c A) (hsub : A' ⊆ A) (hk : A.card ≤ k * A'.card) : DenseOn J d (c * k) A' := by
  intro S hS x hx
  calc fibc S A' x * 2 ^ (d * S.card) ≤ fibc S A x * 2 ^ (d * S.card) :=
        Nat.mul_le_mul_right _ (fibc_mono S hsub x)
    _ ≤ c * A.card := hA S hS x (hsub hx)
    _ ≤ c * (k * A'.card) := Nat.mul_le_mul_left _ hk
    _ = c * k * A'.card := by ring

/-- Density on a coordinate set restricts to density on any smaller coordinate set. -/
theorem denseOn_anti {J J' : Finset (Fin n)} {d c : ℕ} {A : Finset (Fin n → Fin b → Bool)}
    (hA : DenseOn J d c A) (hJ : J' ⊆ J) : DenseOn J' d c A :=
  fun S hS x hx => hA S (hS.trans hJ) x hx

/-! ## Section 3: Maximal violations restore density -/

/-- **Maximal-violation density restoration.** Either `A` is already exactly `d`-dense on `J`, or
there is a nonempty violated block set `I ⊆ J` and a point `x₀ ∈ A` whose fiber is heavier than
`|A| / 2^{d|I|}` and is exactly `d`-dense on the remaining coordinates `J \ I`. The fiber is the
one maximizing `|A_I(x₀)| · 2^{d|I|}`. -/
theorem max_violation (J : Finset (Fin n)) (d : ℕ) (A : Finset (Fin n → Fin b → Bool))
    (hA : A.Nonempty) :
    DenseOn J d 1 A ∨ ∃ I ⊆ J, I.Nonempty ∧ ∃ x₀ ∈ A,
      A.card < fibc I A x₀ * 2 ^ (d * I.card) ∧ DenseOn (J \ I) d 1 (fiberOn I A x₀) := by
  obtain ⟨a, ha⟩ := hA
  have hne : (J.powerset ×ˢ A).Nonempty :=
    ⟨(∅, a), Finset.mem_product.mpr ⟨Finset.empty_mem_powerset J, ha⟩⟩
  obtain ⟨⟨I, x₀⟩, hmem, hmax⟩ :=
    Finset.exists_max_image (J.powerset ×ˢ A) (fun p => fibc p.1 A p.2 * 2 ^ (d * p.1.card)) hne
  rw [Finset.mem_product, Finset.mem_powerset] at hmem
  obtain ⟨hIJ, hx₀⟩ := hmem
  have hmax' : ∀ S ⊆ J, ∀ x ∈ A, fibc S A x * 2 ^ (d * S.card) ≤ fibc I A x₀ * 2 ^ (d * I.card) :=
    fun S hS x hx => hmax (S, x) (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hS, hx⟩)
  by_cases hle : fibc I A x₀ * 2 ^ (d * I.card) ≤ A.card
  · left
    intro S hS x hx
    rw [one_mul]
    exact (hmax' S hS x hx).trans hle
  · right
    rw [not_le] at hle
    have hIne : I.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [fibc_empty, Finset.card_empty, mul_zero, pow_zero, mul_one] at hle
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
    rw [hcard, Nat.mul_add, pow_add] at hbound
    have hpos : 0 < 2 ^ (d * I.card) := by positivity
    rw [hfib]
    have : fibc (I ∪ S) A x * 2 ^ (d * S.card) * 2 ^ (d * I.card) ≤
        (fiberOn I A x₀).card * 2 ^ (d * I.card) := by
      calc fibc (I ∪ S) A x * 2 ^ (d * S.card) * 2 ^ (d * I.card)
          = fibc (I ∪ S) A x * (2 ^ (d * I.card) * 2 ^ (d * S.card)) := by ring
        _ ≤ fibc I A x₀ * 2 ^ (d * I.card) := hbound
        _ = (fiberOn I A x₀).card * 2 ^ (d * I.card) := rfl
    exact Nat.le_of_mul_le_mul_right this hpos

/-! ## Section 4: Sets fixed outside a coordinate set, and their size -/

/-- All points of `A` agree on every coordinate outside `U`. -/
def AgreeOutside (U : Finset (Fin n)) (A : Finset (Fin n → Fin b → Bool)) : Prop :=
  ∀ x ∈ A, ∀ x' ∈ A, ∀ i ∉ U, x i = x' i

/-- A set fixed outside `U` has at most `2^{b|U|}` points. -/
theorem card_le_of_agreeOutside {U : Finset (Fin n)} {A : Finset (Fin n → Fin b → Bool)}
    (hA : AgreeOutside U A) : A.card ≤ 2 ^ (b * U.card) := by
  have hinj : Set.InjOn (fun (x : Fin n → Fin b → Bool) (u : U) => x u) (A : Set _) := by
    intro x hx x' hx' h
    funext i
    by_cases hi : i ∈ U
    · exact congrFun h ⟨i, hi⟩
    · exact hA x hx x' hx' i hi
  have := Finset.card_le_card_of_injOn (t := (univ : Finset (U → Fin b → Bool)))
    (fun (x : Fin n → Fin b → Bool) (u : U) => x u) (fun _ _ => by simp) hinj
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_coe] at this
  rw [pow_mul]
  exact this

/-- Fixing the coordinates `I` shrinks the free set by `I`. -/
theorem agreeOutside_fiberOn {U I : Finset (Fin n)} {A : Finset (Fin n → Fin b → Bool)}
    (hA : AgreeOutside U A) (x₀ : Fin n → Fin b → Bool) :
    AgreeOutside (U \ I) (fiberOn I A x₀) := by
  intro x hx x' hx' i hi
  have hxI := ((mem_fiberOn I A x₀ x).mp hx).2
  have hx'I := ((mem_fiberOn I A x₀ x').mp hx').2
  by_cases hiI : i ∈ I
  · rw [hxI i hiI, hx'I i hiI]
  · have hiU : i ∉ U := fun h => hi (Finset.mem_sdiff.mpr ⟨h, hiI⟩)
    exact hA x (fiberOn_subset I A x₀ hx) x' (fiberOn_subset I A x₀ hx') i hiU

/-- Subsets of a set fixed outside `U` are fixed outside `U`. -/
theorem agreeOutside_subset {U : Finset (Fin n)} {A A' : Finset (Fin n → Fin b → Bool)}
    (hA : AgreeOutside U A) (h : A' ⊆ A) : AgreeOutside U A' :=
  fun x hx x' hx' i hi => hA x (h hx) x' (h hx') i hi

/-! ## Section 5: Second moment, goodness, and the good filter -/

/-- **Second-moment bound.** If every fiber of `R` on `S` has at most `M` points, then
`∑_{x ∈ R} (∑_{y ∈ O} χ_S(y, x))² ≤ M · 2^{b|S|} · ∑_{y ∈ O} |O_S(y)|`. -/
theorem second_moment (S : Finset (Fin n)) (O R : Finset (Fin n → Fin b → Bool)) (M : ℝ)
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ R, (fibc S R x : ℝ) ≤ M) :
    ∑ x ∈ R, charSum S O x ^ 2 ≤ M * (((2 : ℝ) ^ b) ^ S.card * ∑ y ∈ O, (fibc S O y : ℝ)) := by
  have h1 : ∑ x ∈ R, charSum S O x ^ 2 = ∑ x ∈ R, (fun v => charSum S O v ^ 2) (projOn S x) :=
    Finset.sum_congr rfl fun x _ => by
      simp only [charSum]
      congr 1
      exact Finset.sum_congr rfl fun y _ => (chiS_projOn S y x).symm
  rw [h1, sum_comp_projOn S R (fun v => charSum S O v ^ 2)]
  have hpc : ∀ v ∈ Fintype.piFinset (cubeSlots (ι := Fin b) S), projCount S R v ≤ M := by
    intro v _
    by_cases hv : ∃ x ∈ R, projOn S x = v
    · obtain ⟨x, hx, rfl⟩ := hv
      rw [projCount_projOn]
      exact hM x hx
    · rw [projCount_eq_zero S R v (fun x hx h => hv ⟨x, hx, h⟩)]
      exact hM0
  have hcube := sum_charSum_sq_cube (ι := Fin b) S O
  rw [Fintype.card_fin] at hcube
  rw [← hcube, Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (hpc v hv) (sq_nonneg _)

/-- **First-moment bound.** Under blockwise density of `R` (slack `c_R`) and exact density of `O`
on `S`, with `2^{b|S|} 2^{2m|S|} c_R ≤ 2^{2d|S|}`, the total correlation mass satisfies
`∑_{x ∈ R} |∑_{y ∈ O} χ_S(y, x)| ≤ |R| |O| / 2^{m|S|}`. -/
theorem first_moment (S : Finset (Fin n)) (O R : Finset (Fin n → Fin b → Bool)) (d m cR : ℕ)
    (hR : ∀ x ∈ R, fibc S R x * 2 ^ (d * S.card) ≤ cR * R.card)
    (hO : ∀ y ∈ O, fibc S O y * 2 ^ (d * S.card) ≤ 1 * O.card)
    (hpar : (2 ^ b) ^ S.card * (2 ^ (m * S.card)) ^ 2 * cR ≤ (2 ^ (d * S.card)) ^ 2) :
    ∑ x ∈ R, |charSum S O x| ≤ ((2 : ℝ) ^ (m * S.card))⁻¹ * (R.card * O.card) := by
  set s := S.card with hs
  set D : ℝ := (2 : ℝ) ^ (d * s) with hDdef
  set E : ℝ := (2 : ℝ) ^ (m * s) with hEdef
  set K : ℝ := ((2 : ℝ) ^ b) ^ s with hKdef
  have hD : 0 < D := by positivity
  have hE : 0 < E := by positivity
  have hRc : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  have hOc : (0 : ℝ) ≤ O.card := Nat.cast_nonneg _
  have hM : ∀ x ∈ R, (fibc S R x : ℝ) ≤ cR * R.card / D := by
    intro x hx
    rw [le_div_iff₀ hD, hDdef]
    exact_mod_cast hR x hx
  have hsm := second_moment S O R (cR * R.card / D) (by positivity) hM
  have hOsum : (∑ y ∈ O, (fibc S O y : ℝ)) * D ≤ (O.card : ℝ) * O.card := by
    rw [Finset.sum_mul]
    calc ∑ y ∈ O, (fibc S O y : ℝ) * D ≤ ∑ _y ∈ O, (O.card : ℝ) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have := hO y hy
          rw [one_mul] at this
          rw [hDdef]
          exact_mod_cast this
      _ = (O.card : ℝ) * O.card := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (fun x => |charSum S O x|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hparR : K * E ^ 2 * cR ≤ D ^ 2 := by
    rw [hKdef, hEdef, hDdef]
    exact_mod_cast hpar
  set F : ℝ := ∑ x ∈ R, |charSum S O x|
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have key : F ^ 2 * E ^ 2 * D ^ 2 ≤ ((R.card : ℝ) * O.card) ^ 2 * D ^ 2 := by
    have h1 : F ^ 2 * D ^ 2 ≤ (R.card : ℝ) * (cR * R.card * K) * ((O.card : ℝ) * O.card) := by
      calc F ^ 2 * D ^ 2 ≤ ((R.card : ℝ) * ∑ x ∈ R, charSum S O x ^ 2) * D ^ 2 := by gcongr
        _ ≤ ((R.card : ℝ) * (cR * R.card / D * (K * ∑ y ∈ O, (fibc S O y : ℝ)))) * D ^ 2 := by
            gcongr
        _ = (R.card : ℝ) * (cR * R.card * K) * ((∑ y ∈ O, (fibc S O y : ℝ)) * D) := by
            field_simp
        _ ≤ (R.card : ℝ) * (cR * R.card * K) * ((O.card : ℝ) * O.card) := by gcongr
    calc F ^ 2 * E ^ 2 * D ^ 2 = (F ^ 2 * D ^ 2) * E ^ 2 := by ring
      _ ≤ ((R.card : ℝ) * (cR * R.card * K) * ((O.card : ℝ) * O.card)) * E ^ 2 := by gcongr
      _ = ((R.card : ℝ) * O.card) ^ 2 * (K * E ^ 2 * cR) := by ring
      _ ≤ ((R.card : ℝ) * O.card) ^ 2 * D ^ 2 := by gcongr
  have h2 : F ^ 2 * E ^ 2 ≤ ((R.card : ℝ) * O.card) ^ 2 :=
    le_of_mul_le_mul_right key (by positivity)
  have h3 : F ^ 2 ≤ (E⁻¹ * ((R.card : ℝ) * O.card)) ^ 2 := by
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h2
  have := abs_le_of_sq_le_sq h3 (by positivity)
  rwa [abs_of_nonneg hF0] at this

/-- The goodness defect of a point `x` against a set `O` on the free coordinates `J`:
the total absolute Fourier correlation `∑_{∅ ≠ S ⊆ J} |∑_{y ∈ O} χ_S(y, x)|`. -/
noncomputable def goodSum (J : Finset (Fin n)) (O : Finset (Fin n → Fin b → Bool))
    (x : Fin n → Fin b → Bool) : ℝ :=
  ∑ S ∈ J.powerset.erase ∅, |charSum S O x|

/-- The points of `R` that are good against `O`: their goodness defect is at most `|O| / 2`. -/
noncomputable def goodPart (J : Finset (Fin n)) (O R : Finset (Fin n → Fin b → Bool)) :
    Finset (Fin n → Fin b → Bool) :=
  R.filter fun x => 2 * goodSum J O x ≤ O.card

/-- The good part of `R` is a subset of `R`. -/
theorem goodPart_subset (J : Finset (Fin n)) (O R : Finset (Fin n → Fin b → Bool)) :
    goodPart J O R ⊆ R :=
  Finset.filter_subset _ _

/-- **Good filter.** If `R` is blockwise dense with slack `c_R`, `O` is nonempty and exactly
dense on `J`, `2^b 2^{2m} c_R ≤ 2^{2d}`, and `8 |J| ≤ 2^m`, then at least half of `R` is good
against `O`. -/
theorem good_filter (J : Finset (Fin n)) (O R : Finset (Fin n → Fin b → Bool)) (d m cR : ℕ)
    (hR : DenseOn J d cR R) (hO : DenseOn J d 1 O) (hOne : O.Nonempty)
    (hpar : 2 ^ b * (2 ^ m) ^ 2 * cR ≤ (2 ^ d) ^ 2) (hm : 8 * J.card ≤ 2 ^ m) :
    R.card ≤ 2 * (goodPart J O R).card := by
  set t : ℝ := ((2 : ℝ) ^ m)⁻¹ with htdef
  have ht : 0 ≤ t := by positivity
  have hRc : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  have hOpos : (0 : ℝ) < O.card := by exact_mod_cast hOne.card_pos
  have htotal : ∑ x ∈ R, goodSum J O x ≤ (R.card : ℝ) * O.card / 4 := by
    unfold goodSum
    rw [Finset.sum_comm]
    calc ∑ S ∈ J.powerset.erase ∅, ∑ x ∈ R, |charSum S O x|
        ≤ ∑ S ∈ J.powerset.erase ∅, t ^ S.card * ((R.card : ℝ) * O.card) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hSJ : S ⊆ J := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
          have hs1 : 1 ≤ S.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
          have h := first_moment S O R d m cR (hR S hSJ) (hO S hSJ)
            (param_pow b m d cR S.card hs1 hpar)
          rw [pow_mul, ← inv_pow] at h
          exact h
      _ = ((1 + t) ^ J.card - 1) * ((R.card : ℝ) * O.card) := by
          rw [← Finset.sum_mul, sum_nonempty_pow]
      _ ≤ (2 * J.card * t) * ((R.card : ℝ) * O.card) := by
          have hkt : 2 * (J.card : ℝ) * t ≤ 1 := by
            have h8 : (8 : ℝ) * J.card ≤ 2 ^ m := by exact_mod_cast hm
            have h2m : (0 : ℝ) < 2 ^ m := by positivity
            rw [htdef, ← div_eq_mul_inv, div_le_one h2m]
            linarith [Nat.cast_nonneg (α := ℝ) J.card]
          have := one_add_pow_le t ht J.card hkt
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (R.card : ℝ) * O.card / 4 := by
          have hkt : 2 * (J.card : ℝ) * t ≤ 1 / 4 := by
            have h8 : (8 : ℝ) * J.card ≤ 2 ^ m := by exact_mod_cast hm
            have h2m : (0 : ℝ) < 2 ^ m := by positivity
            rw [htdef, ← div_eq_mul_inv, div_le_iff₀ h2m]
            linarith
          have hP : (0 : ℝ) ≤ (R.card : ℝ) * O.card := by positivity
          nlinarith
  set bad := R.filter fun x => ¬ 2 * goodSum J O x ≤ O.card
  have hsplit : (goodPart J O R).card + bad.card = R.card :=
    Finset.card_filter_add_card_filter_not _
  have hbad : (bad.card : ℝ) * O.card ≤ (R.card : ℝ) * O.card / 2 := by
    have hg0 : ∀ x ∈ R, 0 ≤ goodSum J O x := fun x _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc (bad.card : ℝ) * O.card = ∑ _x ∈ bad, (O.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ bad, 2 * goodSum J O x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have := (Finset.mem_filter.mp hx).2
          exact (not_le.mp this).le
      _ ≤ ∑ x ∈ R, 2 * goodSum J O x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun x hx _ => by linarith [hg0 x hx])
      _ = 2 * ∑ x ∈ R, goodSum J O x := by rw [Finset.mul_sum]
      _ ≤ (R.card : ℝ) * O.card / 2 := by linarith
  have hbad' : (bad.card : ℝ) ≤ (R.card : ℝ) / 2 := by
    have := hbad
    rw [div_eq_mul_inv, mul_assoc, mul_comm (O.card : ℝ), ← mul_assoc] at this
    have h2 := le_of_mul_le_mul_right this hOpos
    linarith
  have hfin : (R.card : ℝ) ≤ 2 * (goodPart J O R).card := by
    have : ((goodPart J O R).card : ℝ) + bad.card = R.card := by exact_mod_cast hsplit
    linarith
  exact_mod_cast hfin

/-- **Good points split every target evenly enough.** If `x` is good against `O` on `J`, then for
every `I ⊆ J` and every target `z`, at least a `2^{-(|I|+1)}` fraction of `O` satisfies
`IP^I(x, y) = z_I`. -/
theorem good_hits (J I : Finset (Fin n)) (hIJ : I ⊆ J) (O : Finset (Fin n → Fin b → Bool))
    (x : Fin n → Fin b → Bool) (hx : 2 * goodSum J O x ≤ O.card) (z : Fin n → Bool) :
    O.card ≤ 2 ^ (I.card + 1) * (sliceOn I z O x).card := by
  have hid := one_sided_identity I z O x
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset I)] at hid
  have hempty : signOn ∅ z * charSum ∅ O x = O.card := by
    simp [signOn, charSum, chiS_empty, Finset.sum_const, nsmul_eq_mul]
  rw [hempty] at hid
  have hrest : |∑ S ∈ I.powerset.erase ∅, signOn S z * charSum S O x| ≤ goodSum J O x := by
    calc _ ≤ ∑ S ∈ I.powerset.erase ∅, |signOn S z * charSum S O x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ I.powerset.erase ∅, |charSum S O x| :=
          Finset.sum_congr rfl fun S _ => by rw [abs_mul, abs_signOn, one_mul]
      _ ≤ goodSum J O x := by
          unfold goodSum
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
          intro S hS
          rw [Finset.mem_erase, Finset.mem_powerset] at hS ⊢
          exact ⟨hS.1, hS.2.trans hIJ⟩
  have hlow := neg_abs_le (∑ S ∈ I.powerset.erase ∅, signOn S z * charSum S O x)
  have hR : (O.card : ℝ) ≤ 2 ^ (I.card + 1) * (sliceOn I z O x).card := by
    rw [pow_succ]
    linarith
  exact_mod_cast hR

/-! ## Section 6: The packaged one-sided restoration step -/

/-- **Restoration step.** Let `R` be blockwise dense on `J` with slack `c_R` and `O` nonempty and
exactly dense on `J`. Then `R` has a good part `R_g` carrying at least half its mass, all of whose
points are good against `O`, and either `R_g` is already exactly dense on `J`, or a maximal
violation `(I, x₀)` of `R_g` yields a fiber exactly dense on `J \ I` and heavier than
`|R_g| / 2^{d|I|}`. -/
theorem restore_step (J : Finset (Fin n)) (d m cR : ℕ) (R O : Finset (Fin n → Fin b → Bool))
    (hRne : R.Nonempty) (hOne : O.Nonempty) (hR : DenseOn J d cR R) (hO : DenseOn J d 1 O)
    (hpar : 2 ^ b * (2 ^ m) ^ 2 * cR ≤ (2 ^ d) ^ 2) (hm : 8 * J.card ≤ 2 ^ m) :
    ∃ Rg ⊆ R, Rg.Nonempty ∧ R.card ≤ 2 * Rg.card ∧ (∀ x ∈ Rg, 2 * goodSum J O x ≤ O.card) ∧
      (DenseOn J d 1 Rg ∨ ∃ I ⊆ J, I.Nonempty ∧ ∃ x₀ ∈ Rg,
        Rg.card < fibc I Rg x₀ * 2 ^ (d * I.card) ∧ DenseOn (J \ I) d 1 (fiberOn I Rg x₀)) := by
  have hg := good_filter J O R d m cR hR hO hOne hpar hm
  have hgne : (goodPart J O R).Nonempty := by
    rw [← Finset.card_pos]
    have := hRne.card_pos
    omega
  refine ⟨goodPart J O R, goodPart_subset J O R, hgne, hg, fun x hx => (Finset.mem_filter.mp hx).2,
    max_violation J d _ hgne⟩

end PNP.CFKMPTwoSidedDensityRestoreCore
