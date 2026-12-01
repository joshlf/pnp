/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ModularBoundedArithCore
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Composite-Modulus Multilinear `ZMod m` Polynomials, Möbius Inversion, and Prime-Power `OR_n` Degree Walls

This module develops the algebraic core for weak and strong polynomial representations of Boolean
functions modulo arbitrary integers `m ≥ 2` (Barrington–Beigel–Rudich, *Comput. Complex.*
4(4):367–382, 1994; Tardos–Barrington 1998) over `ZMod m`, building directly on
`PNP.ModularBoundedArithCore.MultilinearPoly`.

## Related Mechanizations & Scope

Constructively credits external Lean 4 prior art in `cslib-community/cslib-frontier`
(`Circuit/Boolean/Smolensky*`, `ApproximateDegree/*` for prime-modulus Smolensky approximation
and real approximate degree) and `open-goat/pequalnp-proofs` (`ProofComplexity/*` for
prime-modulus proof-complexity helpers). This file focuses on exact `ZMod m` weak and strong
multilinear polynomial representations (`WeakRepMod`, `StrongRepMod`), commutative-ring Möbius
inversion, Lucas binomial identities over `ZMod p`, and tight linear lower bounds for `OR_n`
modulo every prime `p` and prime power `p ^ k`.

## Main Components

1. **Multilinear `ZMod m` Polynomials & Exact Degree (`Section 1`):**
   - Aliases `ZModMLPoly m n := MultilinearPoly (ZMod m) n` with computable Boolean evaluation
     `ZModMLPoly.evalBool`, computable exact degree `ZModMLPoly.degree` (`P.degree ≤ D ↔ P.degLe D`),
     and representation predicates `WeakRepMod` (`P(x) = 0 ↔ f(x) = false`) and `StrongRepMod`
     (`P(x) = if f(x) then 1 else 0`).
2. **Commutative-Ring Möbius Inversion & Universal Strong-Degree Wall (`Section 2`):**
   - Proves exact multilinear Möbius inversion `multilinear_mobius_inversion` and Boolean-domain
     coefficient uniqueness `multilinear_unique_of_evalBool_eq` over an arbitrary commutative ring `R`.
   - Proves `strongRep_or_deg_eq_n`: for EVERY modulus `m ≥ 2` (prime or composite) and every `n`,
     any strong representing polynomial of `OR_n` modulo `m` has exact degree `n`, with matching
     constructive witness `orStrongPoly m n`.
   - Deduces `weakRep_or_mod2_deg_eq_n`: over `ZMod 2`, weak and strong representations coincide,
     so every weak representing polynomial of `OR_n` modulo `2` has exact degree `n`.
3. **Elementary Symmetric Polynomials & Lucas's Theorem Corollaries (`Section 3`):**
   - Defines `elemSymPoly` via Pascal recursion, proving exact degree `r * d` and binomial
     evaluation `C(cnt, r)` on `{0, 1}`-valued polynomial lists over any commutative ring `R`.
   - Proves three Lucas binomial identities over `ZMod p` (`p` prime):
     - `lucas_choose_add_primePow_sub_one`: `C(s + p^k - 1, p^k - 1) ≡ [p^k ∣ s] (mod p)`,
     - `lucas_choose_primePow_digit`: `C(s, p^j) ≡ (s / p^j) % p (mod p)`,
     - `lucas_choose_periodic_primePow`: `C(s + p^a, r) ≡ C(s, r) (mod p)` for all `r < p^a`.
4. **Tight Prime & Prime-Power Linear Lower Bounds for `OR_n` (`Section 4`):**
   - `or_weakRep_prime_deg_lower_bound`: for every prime `p`, any weak rep of `OR_n` mod `p`
     satisfies `n ≤ (p - 1) * P.degree`, matched by the exact block-sum upper bound
     `or_weakRep_prime_deg_tight_upper_bound` (`⌈n / (p - 1)⌉`).
   - `or_weakRep_primePow_deg_linear`: for every prime power `p ^ k` (`1 ≤ k`), any weak rep of
     `OR_n` mod `p ^ k` satisfies `n ≤ (p ^ k - 1) * P.degree` (BBR94 Theorem 2.1, via
     elementary-symmetric reduction modulo `p` and `lucas_choose_add_primePow_sub_one`).
-/

namespace PNP.CompositeModulusPolynomialCore

open PNP.ModularBoundedArith
open scoped BigOperators

/-! ## Section 1: Multilinear `ZMod m` Polynomials, Evaluation, Degree, and Representations -/

/-- Multilinear polynomial in `n` Boolean variables over `ZMod m`, reusing
`PNP.ModularBoundedArith.MultilinearPoly` directly. -/
abbrev ZModMLPoly (m n : Nat) := MultilinearPoly (ZMod m) n

/-- Computable evaluation of a multilinear `ZMod m` polynomial on a Boolean vector
`x : Fin n → Bool`. -/
def ZModMLPoly.evalBool {m n : Nat} (P : ZModMLPoly m n) (x : Fin n → Bool) : ZMod m :=
  MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x)

/-- Computable exact total degree of `P : ZModMLPoly m n`, defined as the maximum cardinality of
a monomial with nonzero coefficient (`0` for the zero polynomial). -/
def ZModMLPoly.degree {m n : Nat} (P : ZModMLPoly m n) : Nat :=
  (Finset.univ.filter fun S : Finset (Fin n) => P S ≠ 0).sup Finset.card

/-- Every monomial with nonzero coefficient in `P` has cardinality at most `P.degree`. -/
theorem ZModMLPoly.card_le_degree_of_ne_zero {m n : Nat} (P : ZModMLPoly m n)
    {S : Finset (Fin n)} (hS : P S ≠ 0) : S.card ≤ P.degree := by
  dsimp only [ZModMLPoly.degree]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Exact equivalence between computable `P.degree ≤ D` and `MultilinearPoly.degLe P D`. -/
theorem ZModMLPoly.degree_le_iff_degLe {m n D : Nat} (P : ZModMLPoly m n) :
    P.degree ≤ D ↔ P.degLe D := by
  constructor
  · intro hdeg S hS
    by_contra hne
    have hcard := P.card_le_degree_of_ne_zero hne
    omega
  · intro hle
    dsimp only [ZModMLPoly.degree]
    refine Finset.sup_le fun S hS => ?_
    have hne : P S ≠ 0 := (Finset.mem_filter.mp hS).2
    by_contra hgt
    exact hne (hle S (Nat.lt_of_not_ge hgt))

/-- Every multilinear polynomial in `n` variables has degree at most `n`. -/
theorem ZModMLPoly.degree_le_n {m n : Nat} (P : ZModMLPoly m n) : P.degree ≤ n := by
  dsimp only [ZModMLPoly.degree]
  refine Finset.sup_le fun S _ => ?_
  calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
    _ = n := Fintype.card_fin n

/-- Exact degree bound from a `degLe` proof. -/
theorem ZModMLPoly.degree_le_of_degLe {m n D : Nat} {P : ZModMLPoly m n} (h : P.degLe D) :
    P.degree ≤ D :=
  (P.degree_le_iff_degLe).mpr h

/-- `degLe` from `degree ≤ D`. -/
theorem ZModMLPoly.degLe_of_degree_le {m n D : Nat} {P : ZModMLPoly m n} (h : P.degree ≤ D) :
    P.degLe D :=
  (P.degree_le_iff_degLe).mp h

/-- Every multilinear polynomial satisfies `P.degLe P.degree`. -/
theorem ZModMLPoly.degLe_degree {m n : Nat} (P : ZModMLPoly m n) : P.degLe P.degree :=
  P.degLe_of_degree_le (Nat.le_refl _)

/-- Hamming weight of a Boolean vector `x : Fin n → Bool`. -/
def hammingWeightBool {n : Nat} (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- `hammingWeightBool x` never exceeds `n`. -/
theorem hammingWeightBool_le {n : Nat} (x : Fin n → Bool) : hammingWeightBool x ≤ n := by
  dsimp only [hammingWeightBool]
  calc (Finset.univ.filter fun i : Fin n => x i = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

/-- `hammingWeightBool x = 0` iff every coordinate of `x` is `false`. -/
theorem hammingWeightBool_eq_zero_iff {n : Nat} (x : Fin n → Bool) :
    hammingWeightBool x = 0 ↔ ∀ i : Fin n, x i = false := by
  dsimp only [hammingWeightBool]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i
    cases hx : x i with
    | false => rfl
    | true => exact absurd hx (h (Finset.mem_univ i))
  · intro h i _
    rw [h i]; decide

/-- `n`-variable Boolean disjunction `OR_n(x) = ⋁_{i < n} x_i`. -/
def orFin (n : Nat) (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, x i = true)

/-- `n`-variable Boolean conjunction `AND_n(x) = ⋀_{i < n} x_i`. -/
def andFin (n : Nat) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, x i = true)

/-- `orFin n x = false` iff every coordinate is `false`. -/
theorem orFin_eq_false_iff {n : Nat} (x : Fin n → Bool) :
    orFin n x = false ↔ ∀ i : Fin n, x i = false := by
  dsimp only [orFin]
  rw [decide_eq_false_iff_not]
  constructor
  · intro h i
    cases hx : x i with
    | false => rfl
    | true => exact absurd ⟨i, hx⟩ h
  · rintro h ⟨i, hi⟩
    rw [h i] at hi
    cases hi

/-- `orFin n x = false` iff `hammingWeightBool x = 0`. -/
theorem orFin_eq_false_iff_hw_zero {n : Nat} (x : Fin n → Bool) :
    orFin n x = false ↔ hammingWeightBool x = 0 :=
  (orFin_eq_false_iff x).trans (hammingWeightBool_eq_zero_iff x).symm

/-- `orFin n x = true` iff some coordinate is `true`. -/
theorem orFin_eq_true_iff {n : Nat} (x : Fin n → Bool) :
    orFin n x = true ↔ ∃ i : Fin n, x i = true := by
  dsimp only [orFin]
  exact decide_eq_true_iff

/-- Weak representation of `f : (Fin n → Bool) → Bool` modulo `m`:
`P(x) = 0 (mod m)` iff `f(x) = false`. -/
def WeakRepMod (m n : Nat) (f : (Fin n → Bool) → Bool) (P : ZModMLPoly m n) : Prop :=
  ∀ x : Fin n → Bool, P.evalBool x = 0 ↔ f x = false

/-- Strong representation of `f : (Fin n → Bool) → Bool` modulo `m`:
`P(x) = 1 (mod m)` when `f(x) = true` and `P(x) = 0 (mod m)` when `f(x) = false`. -/
def StrongRepMod (m n : Nat) (f : (Fin n → Bool) → Bool) (P : ZModMLPoly m n) : Prop :=
  ∀ x : Fin n → Bool, P.evalBool x = if f x then 1 else 0

/-- For every modulus `m ≥ 2`, `(1 : ZMod m) ≠ 0`. -/
theorem zmod_one_ne_zero {m : Nat} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < m)] at hval
  omega

/-- Every strong representation modulo `m ≥ 2` is also a weak representation modulo `m`. -/
theorem strongRepMod_imp_weakRepMod {m n : Nat} (hm : 2 ≤ m) {f : (Fin n → Bool) → Bool}
    {P : ZModMLPoly m n} (h : StrongRepMod m n f P) : WeakRepMod m n f P := by
  intro x
  rw [h x]
  cases hf : f x with
  | false => simp
  | true => simp [zmod_one_ne_zero hm]

/-- Modulo `2`, weak and strong representations are logically identical. -/
theorem weakRepMod_two_iff_strongRepMod_two {n : Nat} {f : (Fin n → Bool) → Bool}
    {P : ZModMLPoly 2 n} : WeakRepMod 2 n f P ↔ StrongRepMod 2 n f P := by
  constructor
  · intro hw x
    cases hf : f x with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hw x).mpr hf
    | true =>
        simp only [↓reduceIte]
        have hne : P.evalBool x ≠ 0 := fun h0 => by
          have hf0 := (hw x).mp h0
          rw [hf] at hf0
          cases hf0
        have hlt : (P.evalBool x).val < 2 := ZMod.val_lt (P.evalBool x)
        have hcast : (((P.evalBool x).val : Nat) : ZMod 2) = P.evalBool x :=
          ZMod.natCast_zmod_val (P.evalBool x)
        have hv1 : (P.evalBool x).val = 1 := by
          by_contra hne1
          have h0 : (P.evalBool x).val = 0 := by omega
          rw [h0, Nat.cast_zero] at hcast
          exact hne hcast.symm
        rw [← hcast, hv1, Nat.cast_one]
  · exact strongRepMod_imp_weakRepMod (by decide)

/-! ## Section 2: Commutative-Ring Möbius Inversion & Universal Strong-Degree Wall (`= n`) -/

/-- Characteristic Boolean vector `χ_T : Fin n → Bool` of a subset `T : Finset (Fin n)`. -/
def indicatorVec {n : Nat} (T : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ T)

/-- Evaluating a monomial `∏ i ∈ S, boolToRing (χ_T i)` returns `1` iff `S ⊆ T`, else `0`. -/
theorem prod_indicatorVec {R : Type*} [CommRing R] {n : Nat} (S T : Finset (Fin n)) :
    (∏ i ∈ S, MultilinearPoly.boolToRing (R := R) (indicatorVec T i)) =
      if S ⊆ T then 1 else 0 := by
  by_cases hST : S ⊆ T
  · simp only [hST, ↓reduceIte]
    refine Finset.prod_eq_one fun i hi => ?_
    simp [MultilinearPoly.boolToRing, indicatorVec, hST hi]
  · simp only [hST, ↓reduceIte]
    rw [Finset.not_subset] at hST
    obtain ⟨i, hiS, hiT⟩ := hST
    refine Finset.prod_eq_zero hiS ?_
    simp [MultilinearPoly.boolToRing, indicatorVec, hiT]

/-- Evaluating any `MultilinearPoly R n` at `χ_T` equals the subset sum `∑ S ∈ T.powerset, P S`. -/
theorem eval_indicatorVec_eq_powerset_sum {R : Type*} [CommRing R] {n : Nat}
    (P : MultilinearPoly R n) (T : Finset (Fin n)) :
    P.eval (MultilinearPoly.boolVecToRing (indicatorVec T)) = ∑ S ∈ T.powerset, P S := by
  dsimp only [MultilinearPoly.eval, MultilinearPoly.boolVecToRing]
  have hterm : ∀ S : Finset (Fin n),
      P S * (∏ i ∈ S, MultilinearPoly.boolToRing (R := R) (indicatorVec T i)) =
        if S ⊆ T then P S else 0 := fun S => by
    rw [prod_indicatorVec]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp [Finset.mem_powerset]

private theorem alternating_powerset_sum {R : Type*} [CommRing R] {n : Nat}
    (U : Finset (Fin n)) :
    (∑ B ∈ U.powerset, (-1 : R) ^ B.card) = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · have hcard : ∀ B ∈ U.powerset, (insert a B).card = B.card + 1 := fun B hB => by
            have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
            exact Finset.card_insert_of_notMem haB
          have hsum2 : (∑ B ∈ U.powerset, (-1 : R) ^ (insert a B).card) =
              -(∑ B ∈ U.powerset, (-1 : R) ^ B.card) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun B hB => ?_
            rw [hcard B hB, pow_succ]
            ring
          rw [hsum2, add_neg_cancel]
          simp [Finset.insert_ne_empty]
        · intro B₁ hB₁ B₂ hB₂ heq
          have ha₁ : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
          have ha₂ : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
          have := congrArg (fun s => Finset.erase s a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · rw [Finset.disjoint_left]
        intro s hs1 hs2
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hs2
        exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a B))

/-- **Multilinear Möbius Inversion Over Arbitrary Commutative Rings (`multilinear_mobius_inversion`):**
Every coefficient `P T` of a multilinear polynomial `P : MultilinearPoly R n` is uniquely recovered
from its Boolean evaluations via the alternating inclusion-exclusion sum over subsets `A ⊆ T`. -/
theorem multilinear_mobius_inversion {R : Type*} [CommRing R] {n : Nat}
    (P : MultilinearPoly R n) (T : Finset (Fin n)) :
    P T = ∑ A ∈ T.powerset,
      (-1 : R) ^ (T.card - A.card) * P.eval (MultilinearPoly.boolVecToRing (indicatorVec A)) := by
  simp_rw [eval_indicatorVec_eq_powerset_sum]
  calc P T
      = ∑ S ∈ T.powerset, P S * (if T \ S = ∅ then (1 : R) else 0) := by
        rw [Finset.sum_eq_single T]
        · simp
        · intro S hS hne
          have hsub : S ⊆ T := Finset.mem_powerset.mp hS
          have hne_diff : T \ S ≠ ∅ := by
            intro hemp
            have hTS : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
            exact hne (Finset.Subset.antisymm hsub hTS)
          simp [hne_diff]
        · intro h
          exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl T)) h
    _ = ∑ S ∈ T.powerset, P S * (∑ B ∈ (T \ S).powerset, (-1 : R) ^ B.card) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [alternating_powerset_sum]
    _ = ∑ S ∈ T.powerset,
          ∑ A ∈ T.powerset.filter (fun A => S ⊆ A), (-1 : R) ^ (T.card - A.card) * P S := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have hST : S ⊆ T := Finset.mem_powerset.mp hS
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun B _ => T \ B)
          (fun B hB => by
            have hBsub : B ⊆ T \ S := Finset.mem_powerset.mp hB
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.sdiff_subset, fun i hiS => ?_⟩
            rw [Finset.mem_sdiff]
            exact ⟨hST hiS, fun hiB => (Finset.mem_sdiff.mp (hBsub hiB)).2 hiS⟩)
          (fun B₁ hB₁ B₂ hB₂ heq => by
            have h1 : B₁ ⊆ T := Finset.Subset.trans (Finset.mem_powerset.mp hB₁) Finset.sdiff_subset
            have h2 : B₂ ⊆ T := Finset.Subset.trans (Finset.mem_powerset.mp hB₂) Finset.sdiff_subset
            have h := congrArg (fun X => T \ X) heq
            simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using h)
          (fun A hA => by
            rw [Finset.mem_filter, Finset.mem_powerset] at hA
            refine ⟨T \ A, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.Subset.refl T) hA.2),
              Finset.sdiff_sdiff_eq_self hA.1⟩)
          (fun B hB => by
            have hBT : B ⊆ T := Finset.Subset.trans (Finset.mem_powerset.mp hB) Finset.sdiff_subset
            have hcard : (T \ B).card = T.card - B.card := Finset.card_sdiff_of_subset hBT
            have hle : B.card ≤ T.card := Finset.card_le_card hBT
            have hsub_eq : T.card - (T \ B).card = B.card := by omega
            rw [hsub_eq, mul_comm])
    _ = ∑ A ∈ T.powerset, ∑ S ∈ A.powerset, (-1 : R) ^ (T.card - A.card) * P S := by
        have h1 : (∑ S ∈ T.powerset, ∑ A ∈ T.powerset.filter (fun A => S ⊆ A),
            (-1 : R) ^ (T.card - A.card) * P S) =
          ∑ S ∈ T.powerset, ∑ A ∈ T.powerset,
            if S ⊆ A then (-1 : R) ^ (T.card - A.card) * P S else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_filter]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAT : A ⊆ T := Finset.mem_powerset.mp hA
        rw [← Finset.sum_filter]
        congr 1
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨Finset.Subset.trans h hAT, h⟩⟩
    _ = ∑ A ∈ T.powerset, (-1 : R) ^ (T.card - A.card) * ∑ S ∈ A.powerset, P S := by
        refine Finset.sum_congr rfl fun A _ => (Finset.mul_sum _ _ _).symm

/-- **Uniqueness of Multilinear Polynomials Over Any Commutative Ring (`multilinear_unique_of_evalBool_eq`):**
Two multilinear polynomials agreeing on all `{0, 1}^n` Boolean inputs have identical coefficients. -/
theorem multilinear_unique_of_evalBool_eq {R : Type*} [CommRing R] {n : Nat}
    {P Q : MultilinearPoly R n}
    (h : ∀ x : Fin n → Bool,
      P.eval (MultilinearPoly.boolVecToRing x) = Q.eval (MultilinearPoly.boolVecToRing x)) :
    P = Q := by
  funext T
  rw [multilinear_mobius_inversion P T, multilinear_mobius_inversion Q T]
  refine Finset.sum_congr rfl fun A _ => by rw [h (indicatorVec A)]

/-- Canonical strong representing polynomial of `OR_n` modulo `m`:
`1 - ∏_{i < n} (1 - x_i)`. -/
def orStrongPoly (m n : Nat) : ZModMLPoly m n :=
  MultilinearPoly.compl (MultilinearPoly.prod01List
    ((List.finRange n).map fun i => MultilinearPoly.compl (MultilinearPoly.var i)))

/-- `orStrongPoly m n` strongly represents `OR_n` modulo every `m`. -/
theorem strongRep_orStrongPoly (m n : Nat) : StrongRepMod m n (orFin n) (orStrongPoly m n) := by
  intro x
  dsimp only [ZModMLPoly.evalBool, orStrongPoly]
  rw [MultilinearPoly.eval_compl,
    MultilinearPoly.eval_prod01List _ (MultilinearPoly.boolVecToRing_idempotent x),
    List.map_map]
  have hmap : ((List.finRange n).map
      ((fun P => MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x)) ∘
        fun i => MultilinearPoly.compl (MultilinearPoly.var (R := ZMod m) i))) =
      (List.finRange n).map (fun i => if x i then (0 : ZMod m) else 1) := by
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, MultilinearPoly.eval_compl, MultilinearPoly.eval_var,
      MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing]
    cases x i <;> simp
  rw [hmap]
  cases hor : orFin n x with
  | false =>
      have hall := (orFin_eq_false_iff x).mp hor
      have hprod : ((List.finRange n).map (fun i => if x i then (0 : ZMod m) else 1)).prod = 1 :=
        List.prod_eq_one fun a ha => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
          simp [hall i]
      rw [hprod]
      simp
  | true =>
      obtain ⟨i, hi⟩ := (orFin_eq_true_iff x).mp hor
      have h0mem : (0 : ZMod m) ∈
          (List.finRange n).map (fun j => if x j then (0 : ZMod m) else 1) :=
        List.mem_map.mpr ⟨i, List.mem_finRange i, by simp [hi]⟩
      rw [List.prod_eq_zero h0mem]
      simp

/-- Top-monomial coefficient of any strong representing polynomial of `OR_n` (`n ≥ 1`):
`P Finset.univ = (-1) ^ (n + 1)` in `ZMod m`. -/
theorem strongRep_or_top_coeff {m n : Nat} (hn : 1 ≤ n) {P : ZModMLPoly m n}
    (h : StrongRepMod m n (orFin n) P) :
    P Finset.univ = (-1 : ZMod m) ^ (n + 1) := by
  rw [multilinear_mobius_inversion P Finset.univ]
  have hev : ∀ A : Finset (Fin n),
      P.eval (MultilinearPoly.boolVecToRing (indicatorVec A)) = if A = ∅ then 0 else 1 := by
    intro A
    have hA : P.eval (MultilinearPoly.boolVecToRing (indicatorVec A)) = P.evalBool (indicatorVec A) := rfl
    rw [hA, h (indicatorVec A)]
    by_cases hAe : A = ∅
    · subst hAe
      have hf : orFin n (indicatorVec (∅ : Finset (Fin n))) = false :=
        (orFin_eq_false_iff _).mpr fun i => by simp [indicatorVec]
      simp [hf]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hAe
      have ht : orFin n (indicatorVec A) = true :=
        (orFin_eq_true_iff _).mpr ⟨i, by simp [indicatorVec, hi]⟩
      simp [hAe, ht]
  simp_rw [hev]
  have hsum_all : (∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
      (-1 : ZMod m) ^ ((Finset.univ : Finset (Fin n)).card - A.card)) = 0 := by
    have hbij : (∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ZMod m) ^ ((Finset.univ : Finset (Fin n)).card - A.card)) =
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ZMod m) ^ B.card := by
      refine Finset.sum_bij (fun A _ => Finset.univ \ A)
        (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
        (fun A₁ _ A₂ _ heq => by
          have h := congrArg (fun X => Finset.univ \ X) heq
          simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ A₁),
            Finset.sdiff_sdiff_eq_self (Finset.subset_univ A₂)] using h)
        (fun B _ => ⟨Finset.univ \ B, Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ B)⟩)
        (fun A _ => by rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)])
    rw [hbij, alternating_powerset_sum]
    have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
      intro hemp
      have hcard := congrArg Finset.card hemp
      simp [Fintype.card_fin] at hcard
      omega
    simp [hne]
  have hsplit : (∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
      (-1 : ZMod m) ^ ((Finset.univ : Finset (Fin n)).card - A.card) *
        if A = ∅ then (0 : ZMod m) else 1) +
      (-1 : ZMod m) ^ ((Finset.univ : Finset (Fin n)).card - (∅ : Finset (Fin n)).card) =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ZMod m) ^ ((Finset.univ : Finset (Fin n)).card - A.card) := by
    have hmem0 : (∅ : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    have hL := Finset.add_sum_erase (Finset.univ : Finset (Fin n)).powerset
      (fun A : Finset (Fin n) => (-1 : ZMod m) ^ ((Finset.univ : Finset (Fin n)).card - A.card) *
        if A = ∅ then (0 : ZMod m) else 1) hmem0
    have hR := Finset.add_sum_erase (Finset.univ : Finset (Fin n)).powerset
      (fun A : Finset (Fin n) =>
        (-1 : ZMod m) ^ ((Finset.univ : Finset (Fin n)).card - A.card)) hmem0
    rw [← hL, ← hR]
    simp only [↓reduceIte, mul_zero, zero_add]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun A hA => ?_
    have hne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
    simp [hne]
  rw [hsum_all] at hsplit
  have hcardU : (Finset.univ : Finset (Fin n)).card - (∅ : Finset (Fin n)).card = n := by
    simp [Fintype.card_fin]
  rw [hcardU] at hsplit
  have hneg := eq_neg_of_add_eq_zero_left hsplit
  rw [hneg, pow_succ]
  ring

/-- **Universal Strong-Representation Degree Wall (`strongRep_or_deg_eq_n`):**
For EVERY modulus `m ≥ 2` (prime, prime-power, OR composite such as `m = 6` or `m = 30`) and every
`n : Nat`, ANY strong representing polynomial of `OR_n` over `ZMod m` has exact degree `n`. -/
theorem strongRep_or_deg_eq_n {m n : Nat} (hm : 2 ≤ m) {P : ZModMLPoly m n}
    (h : StrongRepMod m n (orFin n) P) : P.degree = n := by
  cases n with
  | zero => exact Nat.le_zero.mp P.degree_le_n
  | succ n' =>
      have htop := strongRep_or_top_coeff (Nat.succ_pos n') h
      have hne : P Finset.univ ≠ 0 := by
        rw [htop]
        intro h0
        have hsq : ((-1 : ZMod m) ^ (n' + 1 + 1)) * ((-1 : ZMod m) ^ (n' + 1 + 1)) = 1 := by
          rw [← mul_pow]
          simp
        rw [h0, zero_mul] at hsq
        exact zmod_one_ne_zero hm hsq.symm
      have hge : n' + 1 ≤ P.degree := by
        have hc := P.card_le_degree_of_ne_zero hne
        rwa [Finset.card_univ, Fintype.card_fin] at hc
      exact Nat.le_antisymm P.degree_le_n hge

/-- **Exact Mod-`2` Weak-Degree Wall (`weakRep_or_mod2_deg_eq_n`):**
Over `ZMod 2`, any weak representing polynomial of `OR_n` has exact degree `n`. -/
theorem weakRep_or_mod2_deg_eq_n {n : Nat} {P : ZModMLPoly 2 n}
    (h : WeakRepMod 2 n (orFin n) P) : P.degree = n :=
  strongRep_or_deg_eq_n (by decide) (weakRepMod_two_iff_strongRepMod_two.mp h)

/-! ## Section 3: Elementary Symmetric Multilinear Polynomials & Lucas's Theorem Corollaries -/

/-- Single multilinear monomial `∏ i ∈ S, x_i` over any commutative ring `R`. -/
def monoPoly {R : Type*} [CommRing R] {n : Nat} (S : Finset (Fin n)) : MultilinearPoly R n :=
  fun T => if T = S then 1 else 0

/-- `monoPoly S` has degree `≤ S.card`. -/
theorem degLe_monoPoly {R : Type*} [CommRing R] {n : Nat} (S : Finset (Fin n)) :
    (monoPoly (R := R) S).degLe S.card := by
  intro T hT
  have hne : T ≠ S := fun h => by subst h; omega
  simp [monoPoly, hne]

/-- Evaluating `monoPoly S` on a Boolean vector returns `1` iff all bits in `S` are `true`,
else `0`. -/
theorem eval_monoPoly_bool {R : Type*} [CommRing R] {n : Nat} (S : Finset (Fin n))
    (x : Fin n → Bool) :
    (monoPoly (R := R) S).eval (MultilinearPoly.boolVecToRing x) =
      MultilinearPoly.boolToRing (decide (∀ i ∈ S, x i = true)) := by
  dsimp only [MultilinearPoly.eval, monoPoly, MultilinearPoly.boolVecToRing]
  rw [Finset.sum_eq_single S]
  · simp only [↓reduceIte, one_mul]
    by_cases hall : ∀ i ∈ S, x i = true
    · rw [decide_eq_true hall]
      simp only [MultilinearPoly.boolToRing, ↓reduceIte]
      exact Finset.prod_eq_one fun i hi => by simp [hall i hi]
    · rw [decide_eq_false hall]
      simp only [MultilinearPoly.boolToRing, Bool.false_eq_true, ↓reduceIte]
      push Not at hall
      obtain ⟨i, hiS, hxi⟩ := hall
      have hxf : x i = false := Bool.eq_false_iff.mpr hxi
      exact Finset.prod_eq_zero hiS (by simp [hxf])
  · intro T _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ S) h

/-- `r`-th elementary symmetric polynomial `e_r(P_1, …, P_L)` over Boolean inputs via Pascal's
recurrence: `e_0(_) = 1`, `e_{r+1}([]) = 0`, `e_{r+1}(P :: Ps) = P · e_r(Ps) + e_{r+1}(Ps)`. -/
def elemSymPoly {R : Type*} [CommRing R] {n : Nat} :
    Nat → List (MultilinearPoly R n) → MultilinearPoly R n
  | 0, _ => MultilinearPoly.const 1
  | _ + 1, [] => MultilinearPoly.const 0
  | r + 1, P :: Ps =>
      MultilinearPoly.add (MultilinearPoly.mul01 P (elemSymPoly r Ps)) (elemSymPoly (r + 1) Ps)

/-- Degree bound for `elemSymPoly r Ps`: if every `P ∈ Ps` has `degLe d`, then
`elemSymPoly r Ps` has `degLe (r * d)`. -/
theorem degLe_elemSymPoly {R : Type*} [CommRing R] {n d : Nat} :
    ∀ (r : Nat) (Ps : List (MultilinearPoly R n)),
      (∀ P ∈ Ps, P.degLe d) → (elemSymPoly r Ps).degLe (r * d)
  | 0, _, _ => by simpa [elemSymPoly] using MultilinearPoly.degLe_const (n := n) (1 : R)
  | r + 1, [], _ => by
      simpa [elemSymPoly] using
        MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const (n := n) (0 : R)) (Nat.zero_le _)
  | r + 1, P :: Ps, h => by
      dsimp only [elemSymPoly]
      have hP := h P List.mem_cons_self
      have hPs := fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
      have h1 : (MultilinearPoly.mul01 P (elemSymPoly r Ps)).degLe ((r + 1) * d) := by
        have hm := MultilinearPoly.degLe_mul01 hP (degLe_elemSymPoly r Ps hPs)
        have heq : d + r * d = (r + 1) * d := by ring
        rwa [heq] at hm
      have h2 := degLe_elemSymPoly (r + 1) Ps hPs
      simpa using MultilinearPoly.degLe_add h1 h2

/-- Evaluation of `elemSymPoly r Ps` on a Boolean vector `x`: if each `P_j` evaluates to
`boolToRing b_j`, then `(elemSymPoly r Ps)(x) = C(countTrue bs, r)` in `R`. -/
theorem eval_elemSymPoly_bool {R : Type*} [CommRing R] {n : Nat} (x : Fin n → Bool) :
    ∀ (Ps : List (MultilinearPoly R n)) (bs : List Bool) (r : Nat) (hlen : bs.length = Ps.length),
      (∀ (j : Nat) (hj : j < Ps.length),
        (Ps[j]'hj).eval (MultilinearPoly.boolVecToRing x) =
          MultilinearPoly.boolToRing (bs[j]'(hlen.symm ▸ hj))) →
      (elemSymPoly r Ps).eval (MultilinearPoly.boolVecToRing x) =
        ((Nat.choose (bs.countP id) r : Nat) : R)
  | _, _, 0, _, _ => by
      simp [elemSymPoly]
  | [], bs, r + 1, hlen, _ => by
      cases bs with
      | nil => simp [elemSymPoly]
      | cons _ _ => simp at hlen
  | P :: Ps, bs, r + 1, hlen, hmatch => by
      cases bs with
      | nil => simp at hlen
      | cons b bs' =>
          have hlen' : bs'.length = Ps.length := by simpa using hlen
          have hhead : P.eval (MultilinearPoly.boolVecToRing x) = MultilinearPoly.boolToRing b :=
            hmatch 0 (Nat.zero_lt_succ _)
          have htail : ∀ (j : Nat) (hj : j < Ps.length),
              (Ps[j]'hj).eval (MultilinearPoly.boolVecToRing x) =
                MultilinearPoly.boolToRing (bs'[j]'(hlen'.symm ▸ hj)) :=
            fun j hj => hmatch (j + 1) (Nat.succ_lt_succ hj)
          dsimp only [elemSymPoly]
          rw [MultilinearPoly.eval_add,
            MultilinearPoly.eval_mul01 _ _ _ (MultilinearPoly.boolVecToRing_idempotent x),
            hhead, eval_elemSymPoly_bool x Ps bs' r hlen' htail,
            eval_elemSymPoly_bool x Ps bs' (r + 1) hlen' htail, List.countP_cons]
          cases b with
          | false =>
              simp [MultilinearPoly.boolToRing]
          | true =>
              simp only [MultilinearPoly.boolToRing, ↓reduceIte, id_eq, one_mul,
                Nat.choose_succ_succ, Nat.cast_add]

/-- Standard `r`-th elementary symmetric polynomial `e_r(x_1, …, x_n)` over `ZMod m`. -/
def stdElemSym (m n r : Nat) : ZModMLPoly m n :=
  elemSymPoly r ((List.finRange n).map MultilinearPoly.var)

/-- `stdElemSym m n r` has degree at most `r`. -/
theorem stdElemSym_degLe (m n r : Nat) : (stdElemSym m n r).degLe r := by
  have h := degLe_elemSymPoly (R := ZMod m) (d := 1) r
    ((List.finRange n).map MultilinearPoly.var) (fun P hP => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
      exact MultilinearPoly.degLe_var i)
  simpa [stdElemSym] using h

/-- `stdElemSym m n r` evaluates to `(Nat.choose (hammingWeightBool x) r : ZMod m)`. -/
theorem stdElemSym_evalBool (m n r : Nat) (x : Fin n → Bool) :
    (stdElemSym m n r).evalBool x = ((Nat.choose (hammingWeightBool x) r : Nat) : ZMod m) := by
  let Ps : List (MultilinearPoly (ZMod m) n) := (List.finRange n).map MultilinearPoly.var
  let bs : List Bool := (List.finRange n).map x
  have hlen : bs.length = Ps.length := by simp [bs, Ps]
  have hmatch : ∀ (j : Nat) (hj : j < Ps.length),
      (Ps[j]'hj).eval (MultilinearPoly.boolVecToRing x) =
        MultilinearPoly.boolToRing (bs[j]'(hlen.symm ▸ hj)) := by
    intro j hj
    have hjn : j < n := by simpa [Ps] using hj
    simp [Ps, bs, List.getElem_map, List.getElem_finRange, MultilinearPoly.boolVecToRing]
  have hev := eval_elemSymPoly_bool (R := ZMod m) x Ps bs r hlen hmatch
  have hcnt : bs.countP id = hammingWeightBool x := by
    dsimp only [bs, hammingWeightBool]
    rw [List.countP_map, List.countP_eq_length_filter]
    have hnd : ((List.finRange n).filter (id ∘ x)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp
  rw [hcnt] at hev
  exact hev

/-- **Lucas Prime-Power Divisibility Identity (`lucas_choose_add_primePow_sub_one`):**
For every prime `p`, exponent `k`, and natural number `s`:
`C(s + p^k - 1, p^k - 1) ≡ 1 (mod p)` if `p^k ∣ s`, and `≡ 0 (mod p)` otherwise. -/
theorem lucas_choose_add_primePow_sub_one {p : Nat} [Fact p.Prime] :
    ∀ (k s : Nat),
      ((Nat.choose (s + (p ^ k - 1)) (p ^ k - 1) : Nat) : ZMod p) =
        if p ^ k ∣ s then 1 else 0
  | 0, s => by
      simp
  | k + 1, s => by
      have hp : p.Prime := Fact.out
      have hp_pos : 0 < p := hp.pos
      have hp2 : 2 ≤ p := hp.two_le
      have hpk_pos : 1 ≤ p ^ k := Nat.pow_pos hp_pos
      have hdecomp_k : p ^ (k + 1) - 1 = p * (p ^ k - 1) + (p - 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p]
        have h1 : p * (p ^ k - 1) + p = p * p ^ k := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have hle : p ≤ p * p ^ k := Nat.le_mul_of_pos_right p hpk_pos
          omega
        omega
      have hmod_k : (p ^ (k + 1) - 1) % p = p - 1 := by
        rw [hdecomp_k, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
      have hdiv_k : (p ^ (k + 1) - 1) / p = p ^ k - 1 := by
        rw [hdecomp_k, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega : p - 1 < p), Nat.add_zero]
      have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
        (n := s + (p ^ (k + 1) - 1)) (k := p ^ (k + 1) - 1)
      have hcast : ((Nat.choose (s + (p ^ (k + 1) - 1)) (p ^ (k + 1) - 1) : Nat) : ZMod p) =
          ((Nat.choose ((s + (p ^ (k + 1) - 1)) % p) ((p ^ (k + 1) - 1) % p) : Nat) : ZMod p) *
          ((Nat.choose ((s + (p ^ (k + 1) - 1)) / p) ((p ^ (k + 1) - 1) / p) : Nat) : ZMod p) := by
        rw [← Nat.cast_mul]
        exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hlucas
      rw [hcast, hmod_k, hdiv_k]
      let q := s / p
      let r := s % p
      have hs_eq : s = p * q + r := by
        dsimp only [q, r]; exact (Nat.div_add_mod s p).symm
      have hr_lt : r < p := Nat.mod_lt s hp_pos
      by_cases hr0 : r = 0
      · have hs_pq : s = p * q := by omega
        have hsum_eq : s + (p ^ (k + 1) - 1) = p * (q + (p ^ k - 1)) + (p - 1) := by
          rw [hs_pq, hdecomp_k]; ring
        have hmod_s : (s + (p ^ (k + 1) - 1)) % p = p - 1 := by
          rw [hsum_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
        have hdiv_s : (s + (p ^ (k + 1) - 1)) / p = q + (p ^ k - 1) := by
          rw [hsum_eq, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega : p - 1 < p), Nat.add_zero]
        rw [hmod_s, hdiv_s, Nat.choose_self, Nat.cast_one, one_mul,
          lucas_choose_add_primePow_sub_one k q]
        have hdvd_iff : p ^ k ∣ q ↔ p ^ (k + 1) ∣ s := by
          rw [hs_pq, Nat.pow_succ, Nat.mul_comm (p ^ k) p]
          exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hp_pos)).symm
        by_cases hq : p ^ k ∣ q
        · have hs' : p ^ (k + 1) ∣ s := hdvd_iff.mp hq
          simp only [hq, hs', ↓reduceIte]
        · have hs' : ¬ p ^ (k + 1) ∣ s := fun h => hq (hdvd_iff.mpr h)
          simp only [hq, hs', ↓reduceIte]
      · have hr_pos : 1 ≤ r := by omega
        have hsum_eq : s + (p ^ (k + 1) - 1) = p * (q + p ^ k) + (r - 1) := by
          rw [hs_eq, hdecomp_k]
          have h2 : p * (p ^ k - 1) + p = p * p ^ k := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
            have hle : p ≤ p * p ^ k := Nat.le_mul_of_pos_right p hpk_pos
            omega
          have h3 : p * (q + p ^ k) = p * q + p * p ^ k := Nat.mul_add p q (p ^ k)
          omega
        have hmod_s : (s + (p ^ (k + 1) - 1)) % p = r - 1 := by
          rw [hsum_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r - 1 < p)]
        rw [hmod_s, Nat.choose_eq_zero_of_lt (by omega : r - 1 < p - 1), Nat.cast_zero, zero_mul]
        have hndvd : ¬ p ^ (k + 1) ∣ s := by
          intro hdvd
          have hpdvd : p ∣ s := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hdvd
          exact hr0 (Nat.mod_eq_zero_of_dvd hpdvd)
        simp only [hndvd, ↓reduceIte]

/-- **Lucas Base-`p` Digit Extraction (`lucas_choose_primePow_digit`):**
For every prime `p`, position `j`, and `s : Nat`, `C(s, p^j) ≡ (s / p^j) % p (mod p)`. -/
theorem lucas_choose_primePow_digit {p : Nat} [Fact p.Prime] :
    ∀ (j s : Nat),
      ((Nat.choose s (p ^ j) : Nat) : ZMod p) = (((s / p ^ j) % p : Nat) : ZMod p)
  | 0, s => by
      simp only [pow_zero, Nat.choose_one_right, Nat.div_one, ZMod.natCast_mod]
  | j + 1, s => by
      have hp : p.Prime := Fact.out
      have hp_pos : 0 < p := hp.pos
      have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
        (n := s) (k := p ^ (j + 1))
      have hcast : ((Nat.choose s (p ^ (j + 1)) : Nat) : ZMod p) =
          ((Nat.choose (s % p) (p ^ (j + 1) % p) : Nat) : ZMod p) *
          ((Nat.choose (s / p) (p ^ (j + 1) / p) : Nat) : ZMod p) := by
        rw [← Nat.cast_mul]
        exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hlucas
      have hmod0 : p ^ (j + 1) % p = 0 := by
        rw [Nat.pow_succ]; exact Nat.mul_mod_left (p ^ j) p
      have hdivp : p ^ (j + 1) / p = p ^ j := by
        rw [Nat.pow_succ]; exact Nat.mul_div_cancel (p ^ j) hp_pos
      rw [hcast, hmod0, hdivp, Nat.choose_zero_right, Nat.cast_one, one_mul,
        lucas_choose_primePow_digit j (s / p), Nat.div_div_eq_div_mul,
        Nat.pow_succ, Nat.mul_comm p (p ^ j)]

/-- **Lucas Periodicity Modulo `p` (`lucas_choose_periodic_primePow`):**
For every prime `p`, exponent `a`, and `r < p ^ a`, `C(s + p^a, r) ≡ C(s, r) (mod p)`. -/
theorem lucas_choose_periodic_primePow {p : Nat} [Fact p.Prime] :
    ∀ (a s r : Nat), r < p ^ a →
      ((Nat.choose (s + p ^ a) r : Nat) : ZMod p) = ((Nat.choose s r : Nat) : ZMod p)
  | 0, s, r, hr => by
      have hr0 : r = 0 := by simp at hr; omega
      subst hr0; simp
  | a + 1, s, r, hr => by
      have hp : p.Prime := Fact.out
      have hp_pos : 0 < p := hp.pos
      have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
        (n := s + p ^ (a + 1)) (k := r)
      have h2 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
        (n := s) (k := r)
      have hc1 : ((Nat.choose (s + p ^ (a + 1)) r : Nat) : ZMod p) =
          ((Nat.choose ((s + p ^ (a + 1)) % p) (r % p) : Nat) : ZMod p) *
          ((Nat.choose ((s + p ^ (a + 1)) / p) (r / p) : Nat) : ZMod p) := by
        rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr h1
      have hc2 : ((Nat.choose s r : Nat) : ZMod p) =
          ((Nat.choose (s % p) (r % p) : Nat) : ZMod p) *
          ((Nat.choose (s / p) (r / p) : Nat) : ZMod p) := by
        rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr h2
      have hmod_s : (s + p ^ (a + 1)) % p = s % p := by
        rw [Nat.pow_succ, Nat.add_mul_mod_self_right]
      have hdiv_s : (s + p ^ (a + 1)) / p = s / p + p ^ a := by
        rw [Nat.pow_succ, Nat.add_mul_div_right _ _ hp_pos]
      have hr_div : r / p < p ^ a := by
        rw [Nat.div_lt_iff_lt_mul hp_pos]
        rwa [Nat.pow_succ] at hr
      rw [hc1, hc2, hmod_s, hdiv_s, lucas_choose_periodic_primePow a (s / p) (r / p) hr_div]

/-! ## Section 4: Tight Prime & Prime-Power Linear Lower Bounds for `OR_n` -/

/-- **Exact Prime-Modulus Weak-Degree Lower Bound (`or_weakRep_prime_deg_lower_bound`):**
For every prime `p` and `n : Nat`, any weak representing polynomial `P` of `OR_n` over `ZMod p`
satisfies `n ≤ (p - 1) * P.degree`. -/
theorem or_weakRep_prime_deg_lower_bound {p n : Nat} [Fact p.Prime] {P : ZModMLPoly p n}
    (h : WeakRepMod p n (orFin n) P) : n ≤ (p - 1) * P.degree := by
  have hp : p.Prime := Fact.out
  let Q : ZModMLPoly p n := MultilinearPoly.pow01 P (p - 1)
  have hstrong : StrongRepMod p n (orFin n) Q := by
    intro x
    dsimp only [ZModMLPoly.evalBool, Q]
    rw [MultilinearPoly.eval_pow01 P _ (MultilinearPoly.boolVecToRing_idempotent x)]
    cases hor : orFin n x with
    | false =>
        have h0 : P.evalBool x = 0 := (h x).mpr hor
        change (P.evalBool x) ^ (p - 1) = if false then 1 else 0
        rw [h0, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)]
        rfl
    | true =>
        have hne : P.evalBool x ≠ 0 := fun h0 => by
          have hf := (h x).mp h0
          rw [hor] at hf; cases hf
        change (P.evalBool x) ^ (p - 1) = if true then 1 else 0
        rw [ZMod.pow_card_sub_one_eq_one hne]
        rfl
  have hdegQ : Q.degree = n := strongRep_or_deg_eq_n hp.two_le hstrong
  have hle : Q.degree ≤ (p - 1) * P.degree :=
    Q.degree_le_of_degLe (MultilinearPoly.degLe_pow01 P.degLe_degree (p - 1))
  omega

/-- Ceiling-division form of the prime-modulus weak-degree lower bound:
`⌈n / (p - 1)⌉ ≤ P.degree`. -/
theorem or_weakRep_prime_deg_ceil_lower_bound {p n : Nat} [Fact p.Prime] {P : ZModMLPoly p n}
    (h : WeakRepMod p n (orFin n) P) : (n + (p - 2)) / (p - 1) ≤ P.degree := by
  have hp : p.Prime := Fact.out
  have hpm1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hlb := or_weakRep_prime_deg_lower_bound h
  exact (Nat.div_le_iff_le_mul_add_pred hpm1).mpr (by omega)

/-- Strong representing polynomial of the disjunction over a subset of variables `S : Finset (Fin n)`. -/
def blockOrStrongPoly (m n : Nat) (vars : List (Fin n)) : ZModMLPoly m n :=
  MultilinearPoly.compl (MultilinearPoly.prod01List
    (vars.map fun i => MultilinearPoly.compl (MultilinearPoly.var i)))

/-- `blockOrStrongPoly m n vars` has degree at most `vars.length`. -/
theorem degLe_blockOrStrongPoly (m n : Nat) (vars : List (Fin n)) :
    (blockOrStrongPoly m n vars).degLe vars.length := by
  dsimp only [blockOrStrongPoly]
  refine MultilinearPoly.degLe_compl ?_
  have h := MultilinearPoly.degLe_prod01List (R := ZMod m) (D := 1)
    (vars.map fun i => MultilinearPoly.compl (MultilinearPoly.var i)) (fun Q hQ => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hQ
      exact MultilinearPoly.degLe_compl (MultilinearPoly.degLe_var i))
  simpa [List.length_map] using h

/-- `blockOrStrongPoly m n vars` evaluates to `1` iff some `i ∈ vars` has `x i = true`, else `0`. -/
theorem evalBool_blockOrStrongPoly (m n : Nat) (vars : List (Fin n)) (x : Fin n → Bool) :
    (blockOrStrongPoly m n vars).evalBool x = if vars.any x then 1 else 0 := by
  dsimp only [ZModMLPoly.evalBool, blockOrStrongPoly]
  rw [MultilinearPoly.eval_compl,
    MultilinearPoly.eval_prod01List _ (MultilinearPoly.boolVecToRing_idempotent x),
    List.map_map]
  have hmap : (vars.map
      ((fun P => MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x)) ∘
        fun i => MultilinearPoly.compl (MultilinearPoly.var (R := ZMod m) i))) =
      vars.map (fun i => if x i then (0 : ZMod m) else 1) := by
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, MultilinearPoly.eval_compl, MultilinearPoly.eval_var,
      MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing]
    cases x i <;> simp
  rw [hmap]
  cases hany : vars.any x with
  | false =>
      have hall : ∀ i ∈ vars, x i = false := fun i hi => by
        cases hxi : x i with
        | false => rfl
        | true =>
            have ht : vars.any x = true := List.any_eq_true.mpr ⟨i, hi, hxi⟩
            rw [ht] at hany; cases hany
      have hprod : (vars.map (fun i => if x i then (0 : ZMod m) else 1)).prod = 1 :=
        List.prod_eq_one fun a ha => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
          simp [hall i hi]
      rw [hprod]; simp
  | true =>
      obtain ⟨i, hi, hxi⟩ := List.any_eq_true.mp hany
      have h0mem : (0 : ZMod m) ∈ vars.map (fun j => if x j then (0 : ZMod m) else 1) :=
        List.mem_map.mpr ⟨i, hi, by simp [hxi]⟩
      rw [List.prod_eq_zero h0mem]; simp

/-- **Tight Matching Prime-Modulus Weak-Degree Upper Bound (`or_weakRep_prime_deg_tight_upper_bound`):**
For every prime `p` and every `n : Nat`, partitioning the `n` inputs into `p - 1` blocks of size
`≤ ⌈n / (p - 1)⌉` yields a weak representing polynomial of `OR_n` over `ZMod p` of degree at most
`⌈n / (p - 1)⌉`, proving that the exact weak degree of `OR_n` modulo prime `p` is `⌈n / (p - 1)⌉`. -/
theorem or_weakRep_prime_deg_tight_upper_bound {p : Nat} [Fact p.Prime] (n : Nat) :
    ∃ P : ZModMLPoly p n, WeakRepMod p n (orFin n) P ∧ P.degree ≤ (n + (p - 2)) / (p - 1) := by
  have hp : p.Prime := Fact.out
  have hpm1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  let D := (n + (p - 2)) / (p - 1)
  have hcover : n ≤ (p - 1) * D := by
    have hrem : (n + (p - 2)) % (p - 1) < p - 1 := Nat.mod_lt _ hpm1
    have hdiv := Nat.div_add_mod (n + (p - 2)) (p - 1)
    dsimp only [D]
    omega
  let block : Fin (p - 1) → List (Fin n) := fun b =>
    (List.finRange n).filter fun i => decide (b.val * D ≤ i.val ∧ i.val < (b.val + 1) * D)
  have hblock_len : ∀ b : Fin (p - 1), (block b).length ≤ D := by
    intro b
    let f : Fin n → Nat := fun i => i.val - b.val * D
    have hsub : ((block b).map f).Nodup := by
      have hnd : (block b).Nodup := (List.nodup_finRange n).filter _
      refine List.Nodup.map_on ?_ hnd
      intro i hi j hj heq
      have hi' := of_decide_eq_true (List.mem_filter.mp hi).2
      have hj' := of_decide_eq_true (List.mem_filter.mp hj).2
      dsimp only [f] at heq
      exact Fin.ext (by omega)
    have hmem : ∀ y ∈ (block b).map f, y ∈ List.range D := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      have hi' := of_decide_eq_true (List.mem_filter.mp hi).2
      refine List.mem_range.mpr ?_
      dsimp only [f]
      have hmul : (b.val + 1) * D = b.val * D + D := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hle : ((block b).map f).length ≤ (List.range D).length := by
      rw [← List.toFinset_card_of_nodup hsub, ← List.toFinset_card_of_nodup List.nodup_range]
      exact Finset.card_le_card fun y hy =>
        List.mem_toFinset.mpr (hmem y (List.mem_toFinset.mp hy))
    simpa [List.length_map, List.length_range] using hle
  let P : ZModMLPoly p n :=
    MultilinearPoly.sumFin (Finset.univ : Finset (Fin (p - 1)))
      (fun b => blockOrStrongPoly p n (block b))
  refine ⟨P, ?_, P.degree_le_of_degLe ?_⟩
  · intro x
    dsimp only [ZModMLPoly.evalBool, P]
    rw [MultilinearPoly.eval_sumFin]
    have hsum : (∑ b : Fin (p - 1),
        (blockOrStrongPoly p n (block b)).eval (MultilinearPoly.boolVecToRing x)) =
        (((Finset.univ.filter fun b : Fin (p - 1) => (block b).any x = true).card : Nat) : ZMod p) := by
      have hterm : ∀ b : Fin (p - 1),
          (blockOrStrongPoly p n (block b)).eval (MultilinearPoly.boolVecToRing x) =
            if (block b).any x = true then (1 : ZMod p) else 0 := fun b => by
        exact evalBool_blockOrStrongPoly p n (block b) x
      simp_rw [hterm]
      rw [Finset.sum_boole]
    rw [hsum]
    set k := (Finset.univ.filter fun b : Fin (p - 1) => (block b).any x = true).card
    have hk_le : k ≤ p - 1 := by
      calc k ≤ (Finset.univ : Finset (Fin (p - 1))).card := Finset.card_filter_le _ _
        _ = p - 1 := Fintype.card_fin (p - 1)
    have hk_lt : k < p := by omega
    have hcast0 : (k : ZMod p) = 0 ↔ k = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact ⟨fun hdvd => Nat.eq_zero_of_dvd_of_lt hdvd hk_lt, fun h0 => h0 ▸ dvd_zero p⟩
    rw [hcast0, orFin_eq_false_iff]
    constructor
    · intro hk0 i
      cases hxi : x i with
      | false => rfl
      | true =>
          exfalso
          have hDpos : 0 < D := by
            by_contra hD0
            have hDz : D = 0 := Nat.eq_zero_of_not_pos hD0
            rw [hDz, Nat.mul_zero] at hcover
            have hi := i.isLt
            omega
          let bval := i.val / D
          have hb_lt : bval < p - 1 := by
            dsimp only [bval]
            rw [Nat.div_lt_iff_lt_mul hDpos]
            exact Nat.lt_of_lt_of_le i.isLt hcover
          let b : Fin (p - 1) := ⟨bval, hb_lt⟩
          have hib : i ∈ block b := by
            refine List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true ⟨?_, ?_⟩⟩
            · dsimp only [b, bval]
              rw [Nat.mul_comm]
              exact Nat.mul_div_le i.val D
            · dsimp only [b, bval]
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
              have hlt := Nat.lt_div_mul_add (a := i.val) (b := D) hDpos
              rw [Nat.mul_comm] at hlt
              exact hlt
          have hany : (block b).any x = true := List.any_eq_true.mpr ⟨i, hib, hxi⟩
          have hpos : 0 < k := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hany⟩⟩
          omega
    · intro hall
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b _ hany => ?_)
      obtain ⟨i, _, hxi⟩ := List.any_eq_true.mp hany
      rw [hall i] at hxi
      cases hxi
  · refine MultilinearPoly.degLe_sumFin _ _ fun b _ => ?_
    exact MultilinearPoly.degLe_mono (degLe_blockOrStrongPoly p n (block b)) (hblock_len b)

private def finSuccEmb (n : Nat) : Fin n ↪ Fin (n + 1) :=
  ⟨Fin.succ, Fin.succ_injective n⟩

private def allSubsetsList : (n : Nat) → List (Finset (Fin n))
  | 0 => [∅]
  | n + 1 =>
      (allSubsetsList n).map (Finset.map (finSuccEmb n)) ++
      (allSubsetsList n).map (fun S => insert 0 (S.map (finSuccEmb n)))

private theorem allSubsetsList_nodup : ∀ n : Nat, (allSubsetsList n).Nodup
  | 0 => by simp [allSubsetsList]
  | n + 1 => by
      have ih := allSubsetsList_nodup n
      dsimp only [allSubsetsList]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact List.Nodup.map (fun S₁ S₂ h => Finset.map_injective (finSuccEmb n) h) ih
      · refine List.Nodup.map (fun S₁ S₂ h => ?_) ih
        have h0_1 : (0 : Fin (n + 1)) ∉ S₁.map (finSuccEmb n) := by simp [finSuccEmb]
        have h0_2 : (0 : Fin (n + 1)) ∉ S₂.map (finSuccEmb n) := by simp [finSuccEmb]
        have he := congrArg (fun X => Finset.erase X 0) h
        rw [Finset.erase_insert h0_1, Finset.erase_insert h0_2] at he
        exact Finset.map_injective (finSuccEmb n) he
      · intro A hA B hB heq
        subst heq
        obtain ⟨S₁, _, h1⟩ := List.mem_map.mp hA
        obtain ⟨S₂, _, h2⟩ := List.mem_map.mp hB
        have h0mem : (0 : Fin (n + 1)) ∈ A := h2 ▸ Finset.mem_insert_self 0 _
        rw [← h1] at h0mem
        simp [finSuccEmb] at h0mem

private theorem mem_allSubsetsList : ∀ (n : Nat) (S : Finset (Fin n)), S ∈ allSubsetsList n
  | 0, S => by
      have hS : S = ∅ := by ext i; exact Fin.elim0 i
      subst hS; simp [allSubsetsList]
  | n + 1, S => by
      dsimp only [allSubsetsList]
      rw [List.mem_append]
      let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.succ ∈ S
      have hT : T ∈ allSubsetsList n := mem_allSubsetsList n T
      by_cases h0 : (0 : Fin (n + 1)) ∈ S
      · right
        refine List.mem_map.mpr ⟨T, hT, ?_⟩
        ext x
        refine Fin.cases ?_ (fun i => ?_) x
        · simp [h0]
        · simp [T, finSuccEmb]
      · left
        refine List.mem_map.mpr ⟨T, hT, ?_⟩
        ext x
        refine Fin.cases ?_ (fun i => ?_) x
        · simp [h0, finSuccEmb]
        · simp [T, finSuccEmb]

private theorem sum_allSubsetsList {n : Nat} (f : Finset (Fin n) → Nat) :
    ((allSubsetsList n).map f).sum = ∑ S : Finset (Fin n), f S := by
  have htoFinset : (allSubsetsList n).toFinset = Finset.univ := by
    ext S; simp [mem_allSubsetsList n S]
  rw [← htoFinset, List.sum_toFinset f (allSubsetsList_nodup n)]

private def expandPolyToMonoList {p k n : Nat} (P : ZModMLPoly (p ^ k) n) :
    List (MultilinearPoly (ZMod p) n) :=
  (allSubsetsList n).flatMap fun S =>
    List.replicate (P S).val (monoPoly (R := ZMod p) S)

private def expandPolyToBoolList {p k n : Nat} (P : ZModMLPoly (p ^ k) n)
    (x : Fin n → Bool) : List Bool :=
  (allSubsetsList n).flatMap fun S =>
    List.replicate (P S).val (decide (∀ i ∈ S, x i = true))

private theorem expandPoly_degLe {p k n : Nat} (P : ZModMLPoly (p ^ k) n) :
    ∀ Q ∈ expandPolyToMonoList P, Q.degLe P.degree := by
  intro Q hQ
  dsimp only [expandPolyToMonoList] at hQ
  obtain ⟨S, _, hrep⟩ := List.mem_flatMap.mp hQ
  have hPS_pos : 0 < (P S).val := by
    by_contra h0
    have hval0 : (P S).val = 0 := by omega
    rw [hval0, List.replicate_zero] at hrep
    cases hrep
  have hPS_ne : P S ≠ 0 := by
    intro h0
    rw [h0, ZMod.val_zero] at hPS_pos
    omega
  have hQ_eq : Q = monoPoly (R := ZMod p) S := List.eq_of_mem_replicate hrep
  subst hQ_eq
  exact MultilinearPoly.degLe_mono (degLe_monoPoly S) (P.card_le_degree_of_ne_zero hPS_ne)

private theorem expandPoly_length {p k n : Nat} (P : ZModMLPoly (p ^ k) n) (x : Fin n → Bool) :
    (expandPolyToBoolList P x).length = (expandPolyToMonoList P).length := by
  dsimp only [expandPolyToBoolList, expandPolyToMonoList]
  simp only [List.length_flatMap, List.length_replicate]

private theorem flatMap_replicate_match {α β : Type*} (f : α → Nat) (g₁ : α → β) (g₂ : α → Bool)
    (R : β → Bool → Prop) (hR : ∀ a, R (g₁ a) (g₂ a)) :
    ∀ (l : List α) (j : Nat)
      (hj1 : j < (l.flatMap fun a => List.replicate (f a) (g₁ a)).length)
      (hj2 : j < (l.flatMap fun a => List.replicate (f a) (g₂ a)).length),
      R (GetElem.getElem (l.flatMap fun a => List.replicate (f a) (g₁ a)) j hj1)
        (GetElem.getElem (l.flatMap fun a => List.replicate (f a) (g₂ a)) j hj2)
  | [], _, hj1, _ => by simp at hj1
  | a :: l, j, hj1, hj2 => by
      simp only [List.flatMap_cons]
      let l1 := l.flatMap fun b => List.replicate (f b) (g₁ b)
      let l2 := l.flatMap fun b => List.replicate (f b) (g₂ b)
      let r1 := List.replicate (f a) (g₁ a)
      let r2 := List.replicate (f a) (g₂ a)
      have hj1' : j < (r1 ++ l1).length := by simpa [r1, l1] using hj1
      have hj2' : j < (r2 ++ l2).length := by simpa [r2, l2] using hj2
      change R (GetElem.getElem (r1 ++ l1) j hj1') (GetElem.getElem (r2 ++ l2) j hj2')
      by_cases hj : j < f a
      · have hr1 : j < r1.length := by simpa [r1] using hj
        have hr2 : j < r2.length := by simpa [r2] using hj
        rw [List.getElem_append_left hr1, List.getElem_append_left hr2]
        simp only [r1, r2, List.getElem_replicate]
        exact hR a
      · have hge1 : r1.length ≤ j := by simp [r1]; omega
        have hge2 : r2.length ≤ j := by simp [r2]; omega
        rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
        simp only [r1, r2, List.length_replicate]
        exact flatMap_replicate_match f g₁ g₂ R hR l (j - f a) _ _

private theorem expandPoly_countP_cast {p k n : Nat} [Fact p.Prime] (P : ZModMLPoly (p ^ k) n)
    (x : Fin n → Bool) :
    (((expandPolyToBoolList P x).countP id : Nat) : ZMod (p ^ k)) = P.evalBool x := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos (Fact.out : p.Prime).pos)⟩
  have hcnt_flat : ∀ (l : List (Finset (Fin n))),
      ((l.flatMap fun S => List.replicate (P S).val (decide (∀ i ∈ S, x i = true))).countP id) =
        (l.map fun S => if (∀ i ∈ S, x i = true) then (P S).val else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons S ls ih =>
        simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]
        congr 1
        by_cases hS : ∀ i ∈ S, x i = true
        · rw [decide_eq_true hS, ite_eq_left_iff.mpr fun hc => absurd hS hc, List.countP_replicate]
          simp
        · rw [decide_eq_false hS, ite_eq_right_iff.mpr fun hc => absurd hc hS, List.countP_replicate]
          simp
  dsimp only [expandPolyToBoolList]
  rw [hcnt_flat, sum_allSubsetsList, Nat.cast_sum]
  dsimp only [ZModMLPoly.evalBool, MultilinearPoly.eval, MultilinearPoly.boolVecToRing]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : ∀ i ∈ S, x i = true
  · rw [ite_eq_left_iff.mpr fun hc => absurd hS hc, ZMod.natCast_zmod_val]
    have hprod : (∏ i ∈ S, MultilinearPoly.boolToRing (R := ZMod (p ^ k)) (x i)) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [MultilinearPoly.boolToRing, hS i hi]
    rw [hprod, mul_one]
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc hS, Nat.cast_zero]
    push Not at hS
    obtain ⟨i, hiS, hxi⟩ := hS
    have hxf : x i = false := Bool.eq_false_iff.mpr hxi
    have hprod : (∏ i ∈ S, MultilinearPoly.boolToRing (R := ZMod (p ^ k)) (x i)) = 0 :=
      Finset.prod_eq_zero hiS (by simp [MultilinearPoly.boolToRing, hxf])
    rw [hprod, mul_zero]

/-- **Prime-Power Linear Lower Bound (`or_weakRep_primePow_deg_linear`, BBR94 Theorem 2.1):**
For every prime `p`, exponent `k ≥ 1`, and `n : Nat`, any weak representing polynomial `P` of
`OR_n` over `ZMod (p ^ k)` has degree at least `n / (p ^ k - 1)`, i.e.
`n ≤ (p ^ k - 1) * P.degree`. -/
theorem or_weakRep_primePow_deg_linear {p k n : Nat} [Fact p.Prime] (hk : 1 ≤ k)
    {P : ZModMLPoly (p ^ k) n} (h : WeakRepMod (p ^ k) n (orFin n) P) :
    n ≤ (p ^ k - 1) * P.degree := by
  have hp : p.Prime := Fact.out
  let Ps : List (MultilinearPoly (ZMod p) n) :=
    expandPolyToMonoList P ++ List.replicate (p ^ k - 1) (MultilinearPoly.const 1)
  let Q : ZModMLPoly p n := MultilinearPoly.compl (elemSymPoly (p ^ k - 1) Ps)
  have hQ_deg : Q.degLe ((p ^ k - 1) * P.degree) := by
    refine MultilinearPoly.degLe_compl (degLe_elemSymPoly (p ^ k - 1) Ps fun M hM => ?_)
    rcases List.mem_append.mp hM with h1 | h2
    · exact expandPoly_degLe P M h1
    · rw [List.eq_of_mem_replicate h2]
      exact MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const 1) (Nat.zero_le _)
  have hQ_strong : StrongRepMod p n (orFin n) Q := by
    intro x
    let bs : List Bool := expandPolyToBoolList P x ++ List.replicate (p ^ k - 1) true
    have hlen : bs.length = Ps.length := by
      simp [bs, Ps, expandPoly_length]
    have hmatch : ∀ (j : Nat) (hj : j < Ps.length),
        (Ps[j]'hj).eval (MultilinearPoly.boolVecToRing x) =
          MultilinearPoly.boolToRing (bs[j]'(hlen.symm ▸ hj)) := by
      intro j hj
      dsimp only [Ps, bs]
      by_cases hj1 : j < (expandPolyToMonoList P).length
      · have hj2 : j < (expandPolyToBoolList P x).length := by
          rw [expandPoly_length]; exact hj1
        rw [List.getElem_append_left hj1, List.getElem_append_left hj2]
        exact flatMap_replicate_match (fun S => (P S).val)
          (fun S => monoPoly (R := ZMod p) S)
          (fun S => decide (∀ i ∈ S, x i = true))
          (fun M b => M.eval (MultilinearPoly.boolVecToRing x) = MultilinearPoly.boolToRing b)
          (fun S => eval_monoPoly_bool S x)
          (allSubsetsList n) j hj1 hj2
      · have hge1 : (expandPolyToMonoList P).length ≤ j := Nat.le_of_not_lt hj1
        have hge2 : (expandPolyToBoolList P x).length ≤ j := by
          rw [expandPoly_length]; exact hge1
        rw [List.getElem_append_right hge1, List.getElem_append_right hge2,
          List.getElem_replicate, List.getElem_replicate]
        simp [MultilinearPoly.boolToRing]
    have hev := eval_elemSymPoly_bool (R := ZMod p) x Ps bs (p ^ k - 1) hlen hmatch
    have hcnt : bs.countP id = (expandPolyToBoolList P x).countP id + (p ^ k - 1) := by
      dsimp only [bs]
      rw [List.countP_append, List.countP_replicate]
      simp
    rw [hcnt, lucas_choose_add_primePow_sub_one k] at hev
    have hdvd_iff : p ^ k ∣ (expandPolyToBoolList P x).countP id ↔ orFin n x = false := by
      rw [← ZMod.natCast_eq_zero_iff, expandPoly_countP_cast P x, h x]
    dsimp only [ZModMLPoly.evalBool, Q]
    rw [MultilinearPoly.eval_compl, hev]
    cases hor : orFin n x with
    | false =>
        have hd : p ^ k ∣ (expandPolyToBoolList P x).countP id := hdvd_iff.mpr hor
        simp [hd]
    | true =>
        have hndvd : ¬ p ^ k ∣ (expandPolyToBoolList P x).countP id := fun hd => by
          have hf := hdvd_iff.mp hd
          rw [hor] at hf; cases hf
        simp [hndvd]
  have hdeg_eq : Q.degree = n := strongRep_or_deg_eq_n hp.two_le hQ_strong
  have hdeg_le : Q.degree ≤ (p ^ k - 1) * P.degree := Q.degree_le_of_degLe hQ_deg
  have _ := hk
  omega

/-- Ceiling-division form of the prime-power linear lower bound:
`⌈n / (p ^ k - 1)⌉ ≤ P.degree`. -/
theorem or_weakRep_primePow_deg_ceil_lower_bound {p k n : Nat} [Fact p.Prime] (hk : 1 ≤ k)
    {P : ZModMLPoly (p ^ k) n} (h : WeakRepMod (p ^ k) n (orFin n) P) :
    (n + (p ^ k - 2)) / (p ^ k - 1) ≤ P.degree := by
  have hp : p.Prime := Fact.out
  have hpk2 : 2 ≤ p ^ k := by
    calc 2 ≤ p ^ 1 := by rw [pow_one]; exact hp.two_le
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hpos : 0 < p ^ k - 1 := by omega
  have hlb := or_weakRep_primePow_deg_linear hk h
  exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr (by omega)

/-- **Summary of Prime, Prime-Power, and Universal Strong Lower Bounds for `OR_n`:**
1. Strong representation modulo ANY `m ≥ 2` requires exact degree `n`.
2. Weak representation modulo `2` requires exact degree `n`.
3. Weak representation modulo any prime `p` has exact optimal degree `⌈n / (p - 1)⌉`.
4. Weak representation modulo any prime power `p ^ k` (`k ≥ 1`) requires linear degree
   `n ≤ (p ^ k - 1) * P.degree`. -/
theorem prime_and_primePow_or_degree_walls :
    (∀ (m n : Nat), 2 ≤ m → ∀ P : ZModMLPoly m n,
      StrongRepMod m n (orFin n) P → P.degree = n) ∧
    (∀ (n : Nat) (P : ZModMLPoly 2 n),
      WeakRepMod 2 n (orFin n) P → P.degree = n) ∧
    (∀ (p : Nat) [Fact p.Prime] (n : Nat),
      (∀ P : ZModMLPoly p n, WeakRepMod p n (orFin n) P → (n + (p - 2)) / (p - 1) ≤ P.degree) ∧
      (∃ P : ZModMLPoly p n, WeakRepMod p n (orFin n) P ∧ P.degree ≤ (n + (p - 2)) / (p - 1))) ∧
    (∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ (n : Nat) (P : ZModMLPoly (p ^ k) n),
      WeakRepMod (p ^ k) n (orFin n) P → n ≤ (p ^ k - 1) * P.degree) :=
  ⟨fun _ _ hm _ h => strongRep_or_deg_eq_n hm h,
   fun _ _ h => weakRep_or_mod2_deg_eq_n h,
   fun _ _ n => ⟨fun _ h => or_weakRep_prime_deg_ceil_lower_bound h,
     or_weakRep_prime_deg_tight_upper_bound n⟩,
   fun _ _ _ hk _ _ h => or_weakRep_primePow_deg_linear hk h⟩

end PNP.CompositeModulusPolynomialCore
