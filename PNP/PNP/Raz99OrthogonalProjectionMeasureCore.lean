/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Raz99SubspacePromiseQuantumCore
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.FiniteType
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Orthogonality Structure of the Sign-Vector Family: a Frankl–Wilson Dimension Bound

This module supplies the combinatorial and linear-algebraic engine behind the classical lower
bound for the finite sign-vector subfamily of Raz's problem built in
`PNP.Raz99SubspacePromiseQuantumCore` (Ran Raz, *Exponential Separation of Quantum and Classical
Communication Complexity*, STOC 1999, `doi:10.1145/301250.301343`).

## Why orthogonality matters

On the sign-vector subfamily, Alice holds a set `S`, Bob holds a set `T`, and Raz's quantum
protocol distinguishes `S = T` (the transformed vector lies in `M₀`) from `s_S ⊥ s_T` (it lies in
`M₁`). For `n = 4p` and `|S| = |T| = 2p`, the identity `⟨s_S, s_T⟩ = 4|S ∩ T| - 4p`
(`PNP.Raz99SubspacePromiseQuantumCore.signVec_dot`) shows that `s_S ⊥ s_T` exactly when
`|S ∩ T| = p`. A classical protocol that declares "`M₀`" on a combinatorial rectangle must avoid
every orthogonal pair inside that rectangle, so the diagonal part of such a rectangle is an
*orthogonality-free* family (`OrthFree`). This module shows that orthogonality-free families of
balanced sets are exponentially small.

## The Frankl–Wilson argument (`frankl_wilson_mod_p`)

Let `p` be prime and let `F` be a family of subsets of `Fin n` whose sizes are divisible by `p`
while no pairwise intersection of distinct members is. For `S ∈ F` consider the function
`f_S(X) = 1 - |S ∩ X|^{p-1}` over `ZMod p`. By Fermat's little theorem, `f_S(T) = 1` if
`p ∣ |S ∩ T|` and `0` otherwise, so the `f_S` restricted to `F` form an identity matrix and are
linearly independent. On the other hand `|S ∩ X| = ∑_{i ∈ S} x_i` is linear in the indicator
coordinates `x_i`, and the identity `x_i · x_I = x_{I ∪ {i}}` on `0/1` vectors shows that every
`f_S` lies in the span of the multilinear monomials `x_I` with `|I| ≤ p - 1`. Hence
`|F| ≤ #{I ⊆ Fin n : |I| ≤ p - 1}`.

## Counting (`orthFree_density`)

Splitting an orthogonality-free family of `2p`-subsets of `Fin (4p)` by membership of the point
`0` guarantees nonempty pairwise intersections, so Frankl–Wilson applies to each half. A weighted
binomial count `3^{3p+1} · #{I : |I| ≤ p - 1} ≤ 4^{4p}` and the central-binomial bound
`16^p ≤ (4p + 1) · C(4p, 2p)` then give

  `3 · 27^p · |D| ≤ 2 · 256^p`  and  `16^p ≤ (4p + 1) · #{balanced sets}`,

so an orthogonality-free family is smaller than the whole balanced family by a factor of at
least `(3/2) · (432/256)^p / (4p + 1) = 2^{Ω(p)}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.Raz99OrthogonalProjectionMeasureCore

open Finset

/-! ## Section 1: Multilinear monomials on subsets -/

section Monomials

variable {n p : ℕ}

/-- The multilinear monomial `x_I = ∏_{i ∈ I} x_i`, evaluated on the indicator vector of `X`:
it equals `1` when `I ⊆ X` and `0` otherwise. -/
def monoFn (p : ℕ) (I : Finset (Fin n)) : Finset (Fin n) → ZMod p :=
  fun X => if I ⊆ X then 1 else 0

/-- The coordinate function `x_i`, evaluated on the indicator vector of `X`. -/
def coordFn (p : ℕ) (i : Fin n) : Finset (Fin n) → ZMod p :=
  fun X => if i ∈ X then 1 else 0

/-- The index sets of the monomials of degree at most `j`. -/
def lowDegSets (n j : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun I => I.card ≤ j

/-- The monomials of degree at most `j`, as a finite set of functions. -/
def lowDegGens (p n j : ℕ) : Finset (Finset (Fin n) → ZMod p) :=
  (lowDegSets n j).image (monoFn p)

/-- The space of multilinear polynomials of degree at most `j`, viewed as functions on subsets of
`Fin n` with values in `ZMod p`. -/
def lowDegSpace (p n j : ℕ) : Submodule (ZMod p) (Finset (Fin n) → ZMod p) :=
  Submodule.span (ZMod p) (lowDegGens p n j : Set (Finset (Fin n) → ZMod p))

/-- Multiplying a monomial by a coordinate adds the coordinate to the index set:
`x_i · x_I = x_{insert i I}` on `0/1` vectors. -/
theorem coordFn_mul_monoFn (i : Fin n) (I : Finset (Fin n)) :
    coordFn p i * monoFn p I = monoFn p (insert i I) := by
  funext X
  simp only [Pi.mul_apply, coordFn, monoFn, Finset.insert_subset_iff]
  by_cases hi : i ∈ X <;> by_cases hI : I ⊆ X <;> simp [hi, hI]

/-- Each monomial of degree at most `j` lies in `lowDegSpace p n j`. -/
theorem monoFn_mem {j : ℕ} {I : Finset (Fin n)} (hI : I.card ≤ j) :
    monoFn p I ∈ lowDegSpace p n j := by
  apply Submodule.subset_span
  simp only [lowDegGens, lowDegSets, coe_image, coe_filter, mem_univ, true_and]
  exact ⟨I, hI, rfl⟩

/-- The degree filtration is monotone. -/
theorem lowDegSpace_mono {j k : ℕ} (hjk : j ≤ k) : lowDegSpace p n j ≤ lowDegSpace p n k := by
  apply Submodule.span_mono
  intro f hf
  simp only [lowDegGens, lowDegSets, coe_image, coe_filter, mem_univ, true_and,
    Set.mem_image, Set.mem_ofPred_eq] at hf ⊢
  obtain ⟨I, hI, rfl⟩ := hf
  exact ⟨I, hI.trans hjk, rfl⟩

/-- Multiplication by a coordinate raises the degree by at most one. -/
theorem coordFn_mul_mem {j : ℕ} (i : Fin n) {g : Finset (Fin n) → ZMod p}
    (hg : g ∈ lowDegSpace p n j) : coordFn p i * g ∈ lowDegSpace p n (j + 1) := by
  let L : (Finset (Fin n) → ZMod p) →ₗ[ZMod p] (Finset (Fin n) → ZMod p) :=
    LinearMap.mulLeft (ZMod p) (coordFn p i)
  have hle : lowDegSpace p n j ≤ (lowDegSpace p n (j + 1)).comap L := by
    unfold lowDegSpace
    rw [Submodule.span_le]
    intro f hf
    simp only [lowDegGens, lowDegSets, coe_image, coe_filter, mem_univ, true_and,
      Set.mem_image, Set.mem_ofPred_eq] at hf
    obtain ⟨I, hI, rfl⟩ := hf
    show L (monoFn p I) ∈ lowDegSpace p n (j + 1)
    rw [LinearMap.mulLeft_apply, coordFn_mul_monoFn]
    exact monoFn_mem ((Finset.card_insert_le i I).trans (by omega))
  exact hle hg

/-- The intersection-size function `X ↦ |S ∩ X| (mod p)`. -/
def sumFn (p : ℕ) (S : Finset (Fin n)) : Finset (Fin n) → ZMod p :=
  fun X => ((S ∩ X).card : ZMod p)

/-- `|S ∩ X| = ∑_{i ∈ S} x_i`: the intersection size is linear in the coordinates. -/
theorem sumFn_eq_sum (S : Finset (Fin n)) : sumFn p S = ∑ i ∈ S, coordFn p i := by
  funext X
  simp only [sumFn, Finset.sum_apply, coordFn, Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- The `j`-th power of the intersection-size function has degree at most `j`. -/
theorem sumFn_pow_mem (S : Finset (Fin n)) (j : ℕ) : sumFn p S ^ j ∈ lowDegSpace p n j := by
  induction j with
  | zero =>
      have h1 : (sumFn p S) ^ 0 = monoFn p ∅ := by
        funext X
        simp [monoFn]
      rw [h1]
      exact monoFn_mem (by simp)
  | succ j ih =>
      rw [pow_succ', sumFn_eq_sum, Finset.sum_mul]
      exact Submodule.sum_mem _ fun i _ => coordFn_mul_mem i (by rwa [← sumFn_eq_sum])

/-- The Frankl–Wilson test function `f_S = 1 - |S ∩ X|^{p-1}`. -/
def fwFn (p : ℕ) (S : Finset (Fin n)) : Finset (Fin n) → ZMod p :=
  1 - sumFn p S ^ (p - 1)

/-- `f_S` is a multilinear polynomial of degree at most `p - 1`. -/
theorem fwFn_mem (S : Finset (Fin n)) : fwFn p S ∈ lowDegSpace p n (p - 1) := by
  have h1 : (1 : Finset (Fin n) → ZMod p) = monoFn p ∅ := by
    funext X
    simp [monoFn]
  unfold fwFn
  refine Submodule.sub_mem _ ?_ (sumFn_pow_mem S (p - 1))
  rw [h1]
  exact monoFn_mem (by simp)

/-- **Fermat evaluation.** `f_S(X) = 1` if `p ∣ |S ∩ X|` and `f_S(X) = 0` otherwise. -/
theorem fwFn_apply [hp : Fact p.Prime] (S X : Finset (Fin n)) :
    fwFn p S X = if ((S ∩ X).card : ZMod p) = 0 then 1 else 0 := by
  have hp2 := hp.out.two_le
  simp only [fwFn, Pi.sub_apply, Pi.one_apply, Pi.pow_apply, sumFn]
  split_ifs with h
  · rw [h, zero_pow (by omega), sub_zero]
  · rw [ZMod.pow_card_sub_one_eq_one h, sub_self]

end Monomials

/-! ## Section 2: The Frankl–Wilson modular intersection theorem -/

/-- **Frankl–Wilson modular bound (`frankl_wilson_mod_p`).** Let `p` be prime and `F` a family of
subsets of `Fin n` with every size divisible by `p` and no intersection of two distinct members
divisible by `p`. Then `|F|` is at most the number of subsets of `Fin n` of size at most
`p - 1`. -/
theorem frankl_wilson_mod_p {n p : ℕ} [hp : Fact p.Prime] (F : Finset (Finset (Fin n)))
    (hcard : ∀ S ∈ F, (S.card : ZMod p) = 0)
    (hinter : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → ((S ∩ T).card : ZMod p) ≠ 0) :
    F.card ≤ (lowDegSets n (p - 1)).card := by
  let b : F → (Finset (Fin n) → ZMod p) := fun S => fwFn p S.1
  have hli : LinearIndependent (ZMod p) b := by
    rw [linearIndependent_iff']
    intro s g hsum T hT
    have hT' := congrFun hsum T.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b] at hT'
    rw [Finset.sum_eq_single T] at hT'
    · rw [fwFn_apply, Finset.inter_self] at hT'
      simpa [hcard _ T.2] using hT'
    · intro S _ hST
      rw [fwFn_apply]
      simp [hinter _ S.2 _ T.2 (fun h => hST (Subtype.ext h))]
    · intro hTs
      exact absurd hT hTs
  have h1 : Fintype.card F ≤ (Set.range b).finrank (ZMod p) :=
    linearIndependent_iff_card_le_finrank_span.mp hli
  have h2 : (Set.range b).finrank (ZMod p) ≤
      (lowDegGens p n (p - 1) : Set (Finset (Fin n) → ZMod p)).finrank (ZMod p) := by
    unfold Set.finrank
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    exact fwFn_mem S.1
  have h3 := finrank_span_finset_le_card (R := ZMod p) (lowDegGens p n (p - 1))
  have h4 : (lowDegGens p n (p - 1)).card ≤ (lowDegSets n (p - 1)).card :=
    Finset.card_image_le
  rw [Fintype.card_coe] at h1
  omega

/-! ## Section 3: Counting low-degree monomials -/

/-- **Weighted binomial count.** `3^{n-j} · #{I ⊆ Fin n : |I| ≤ j} ≤ 4^n`, from
`∑_{I ⊆ [n]} 3^{n-|I|} = 4^n`. -/
theorem lowDegSets_card_mul_le (n j : ℕ) : 3 ^ (n - j) * (lowDegSets n j).card ≤ 4 ^ n := by
  have hsum : ∑ I ∈ (univ : Finset (Fin n)).powerset, 1 ^ I.card * 3 ^ (n - I.card) = 4 ^ n := by
    have := Finset.sum_pow_mul_eq_add_pow (1 : ℕ) 3 (univ : Finset (Fin n))
    simpa only [card_univ, Fintype.card_fin, show (1 : ℕ) + 3 = 4 from rfl] using this
  rw [← hsum, Finset.powerset_univ, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  calc ∑ _ ∈ lowDegSets n j, 3 ^ (n - j)
      ≤ ∑ I ∈ lowDegSets n j, 1 ^ I.card * 3 ^ (n - I.card) := by
        apply Finset.sum_le_sum
        intro I hI
        simp only [lowDegSets, mem_filter, mem_univ, true_and] at hI
        rw [one_pow, one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ ∑ I : Finset (Fin n), 1 ^ I.card * 3 ^ (n - I.card) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-! ## Section 4: Orthogonality-free families of balanced sets -/

/-- The balanced sets: all `2p`-element subsets of `Fin (4p)`. Their sign vectors are exactly the
balanced `±1` vectors of length `4p`. -/
def balancedSets (p : ℕ) : Finset (Finset (Fin (4 * p))) :=
  (univ : Finset (Fin (4 * p))).powersetCard (2 * p)

/-- A family of subsets of `Fin (4p)` is orthogonality-free when no two members (equal or not)
meet in exactly `p` elements, i.e. no two of their sign vectors are orthogonal. -/
def OrthFree {p : ℕ} (D : Finset (Finset (Fin (4 * p)))) : Prop :=
  ∀ S ∈ D, ∀ T ∈ D, (S ∩ T).card ≠ p

/-- Membership in `balancedSets p` means having exactly `2p` elements. -/
theorem mem_balancedSets {p : ℕ} {S : Finset (Fin (4 * p))} :
    S ∈ balancedSets p ↔ S.card = 2 * p := by
  simp [balancedSets, mem_powersetCard]

/-- The number of balanced sets is `C(4p, 2p)`. -/
theorem balancedSets_card (p : ℕ) : (balancedSets p).card = (4 * p).choose (2 * p) := by
  simp [balancedSets, card_powersetCard]

/-- **Central binomial bound.** `16^p ≤ (4p + 1) · C(4p, 2p)`. -/
theorem balancedSets_card_ge (p : ℕ) : 16 ^ p ≤ (4 * p + 1) * (balancedSets p).card := by
  rw [balancedSets_card]
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (2 * p)
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have e1 : 2 * (2 * p) = 4 * p := by ring
  have e2 : (4 : ℕ) ^ (2 * p) = 16 ^ p := by rw [pow_mul]; norm_num
  rw [e1, e2] at h
  exact h

/-- An intersection size strictly between `0` and `2p` and different from `p` is not divisible by
`p`. -/
theorem natCast_inter_ne_zero {p m : ℕ} (h1 : 1 ≤ m) (h2 : m < 2 * p)
    (h3 : m ≠ p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  rintro ⟨k, rfl⟩
  rcases k with _ | _ | k
  · omega
  · exact h3 (by ring)
  · nlinarith

/-- Two distinct balanced sets meet in fewer than `2p` elements. -/
theorem inter_card_lt {p : ℕ} {S T : Finset (Fin (4 * p))} (hS : S.card = 2 * p)
    (hT : T.card = 2 * p) (hST : S ≠ T) : (S ∩ T).card < 2 * p := by
  by_contra hlt
  have h1 : S ∩ T = S :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have h2 : S ∩ T = T :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hST (h1.symm.trans h2)

/-- The Frankl–Wilson hypotheses for a subfamily of balanced sets with pairwise nonempty
intersections and no intersection of size `p`. -/
theorem fw_card_of_meeting {p : ℕ} [hp : Fact p.Prime] (D : Finset (Finset (Fin (4 * p))))
    (hD : D ⊆ balancedSets p) (hfree : OrthFree D)
    (hmeet : ∀ S ∈ D, ∀ T ∈ D, 1 ≤ (S ∩ T).card) :
    D.card ≤ (lowDegSets (4 * p) (p - 1)).card := by
  have hp0 := hp.out.pos
  apply frankl_wilson_mod_p D
  · intro S hS
    rw [mem_balancedSets.mp (hD hS)]
    push_cast
    rw [ZMod.natCast_self, mul_zero]
  · intro S hS T hT hST
    exact natCast_inter_ne_zero (hmeet S hS T hT)
      (inter_card_lt (mem_balancedSets.mp (hD hS)) (mem_balancedSets.mp (hD hT)) hST)
      (hfree S hS T hT)

/-- **Orthogonality-free families are small.** An orthogonality-free family of balanced sets has
at most twice as many members as there are subsets of `Fin (4p)` of size at most `p - 1`. -/
theorem orthFree_card_le {p : ℕ} [hp : Fact p.Prime] (D : Finset (Finset (Fin (4 * p))))
    (hD : D ⊆ balancedSets p) (hfree : OrthFree D) :
    D.card ≤ 2 * (lowDegSets (4 * p) (p - 1)).card := by
  have hp0 := hp.out.pos
  let a0 : Fin (4 * p) := ⟨0, by omega⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := D) (fun S => a0 ∈ S)
  have hA : (D.filter fun S => a0 ∈ S).card ≤ (lowDegSets (4 * p) (p - 1)).card := by
    apply fw_card_of_meeting
    · exact (Finset.filter_subset _ _).trans hD
    · intro S hS T hT
      exact hfree S (Finset.mem_of_mem_filter _ hS) T (Finset.mem_of_mem_filter _ hT)
    · intro S hS T hT
      apply Finset.card_pos.mpr
      exact ⟨a0, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hS).2, (Finset.mem_filter.mp hT).2⟩⟩
  have hB : (D.filter fun S => a0 ∉ S).card ≤ (lowDegSets (4 * p) (p - 1)).card := by
    apply fw_card_of_meeting
    · exact (Finset.filter_subset _ _).trans hD
    · intro S hS T hT
      exact hfree S (Finset.mem_of_mem_filter _ hS) T (Finset.mem_of_mem_filter _ hT)
    · intro S hS T hT
      obtain ⟨hSD, hSa⟩ := Finset.mem_filter.mp hS
      obtain ⟨hTD, hTa⟩ := Finset.mem_filter.mp hT
      have hSc := mem_balancedSets.mp (hD hSD)
      have hTc := mem_balancedSets.mp (hD hTD)
      have hU : S ∪ T ⊆ univ.erase a0 := by
        intro x hx
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        rcases Finset.mem_union.mp hx with h | h
        · exact hSa h
        · exact hTa h
      have hUc := Finset.card_le_card hU
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hUc
      have hui := Finset.card_union_add_card_inter S T
      omega
  omega

/-- **Density of orthogonality-free families.** For prime `p`, every orthogonality-free family
`D` of balanced sets satisfies `3 · 27^p · |D| ≤ 2 · 256^p`, while the whole balanced family
satisfies `16^p ≤ (4p + 1) · C(4p, 2p)`. -/
theorem orthFree_density {p : ℕ} [hp : Fact p.Prime] (D : Finset (Finset (Fin (4 * p))))
    (hD : D ⊆ balancedSets p) (hfree : OrthFree D) :
    3 * 27 ^ p * D.card ≤ 2 * 256 ^ p := by
  have hp0 := hp.out.pos
  have hFW := orthFree_card_le D hD hfree
  have hcount := lowDegSets_card_mul_le (4 * p) (p - 1)
  have e1 : 4 * p - (p - 1) = 3 * p + 1 := by omega
  have e2 : (3 : ℕ) ^ (3 * p + 1) = 3 * 27 ^ p := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have e3 : (4 : ℕ) ^ (4 * p) = 256 ^ p := by rw [pow_mul]; norm_num
  rw [e1, e2, e3] at hcount
  calc 3 * 27 ^ p * D.card ≤ 3 * 27 ^ p * (2 * (lowDegSets (4 * p) (p - 1)).card) :=
        Nat.mul_le_mul_left _ hFW
    _ = 2 * (3 * 27 ^ p * (lowDegSets (4 * p) (p - 1)).card) := by ring
    _ ≤ 2 * 256 ^ p := Nat.mul_le_mul_left _ hcount

/-- A single balanced set meets itself in `2p ≠ p` elements, so singletons are orthogonality-free
(for `p > 0`): the bound of `orthFree_density` is a statement about families of many sets. -/
theorem orthFree_singleton {p : ℕ} (hp : 0 < p) {S : Finset (Fin (4 * p))}
    (hS : S ∈ balancedSets p) : OrthFree {S} := by
  intro A hA B hB
  rw [Finset.mem_singleton] at hA hB
  subst hA hB
  rw [Finset.inter_self, mem_balancedSets.mp hS]
  omega

/-! ## Section 5: Bridge to orthogonality of sign vectors -/

open PNP.Raz99SubspacePromiseQuantumCore in
/-- For balanced sets, the sign-vector promise answer `true` (orthogonal sign vectors) holds
exactly when the two sets meet in `p` elements. -/
theorem signPromise_true_iff {p : ℕ} {S T : Finset (Fin (4 * p))} (hS : S.card = 2 * p)
    (hT : T.card = 2 * p) : SignPromise (4 * p) S T true ↔ (S ∩ T).card = p := by
  show 4 * p + 4 * (S ∩ T).card = 2 * S.card + 2 * T.card ↔ _
  rw [hS, hT]
  omega

open PNP.Raz99SubspacePromiseQuantumCore in
/-- For balanced sets, orthogonality of the real sign vectors is the same as meeting in exactly
`p` elements. -/
theorem signVec_orth_iff_inter {p : ℕ} {S T : Finset (Fin (4 * p))} (hS : S.card = 2 * p)
    (hT : T.card = 2 * p) : signVec S ⬝ᵥ signVec T = 0 ↔ (S ∩ T).card = p := by
  rw [signVec_orth_iff, ← signPromise_true_iff hS hT]
  rfl

end PNP.Raz99OrthogonalProjectionMeasureCore
