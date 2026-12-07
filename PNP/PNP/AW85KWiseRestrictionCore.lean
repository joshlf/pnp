/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NisanZuckermanExtractorCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `k`-Wise Independent Sample Spaces, Decision-Tree Fooling, and Pseudorandom Restrictions

This module builds the pseudorandom foundation for the Ajtai–Wigderson (`1985`) uniform
subexponential-time derandomization of `AC⁰` (Miklós Ajtai & Avi Wigderson, *Deterministic
simulation of probabilistic constant depth circuits*, *26th IEEE FOCS*, pp. 11–19, 1985,
`doi:10.1109/sfcs.1985.19`).

## Core Contents

1. **Exact `k`-Wise Uniform Distributions (`Section 1`):**
   - `IsKWiseUniformVal k D` on `Fin n → α` and Boolean specialization `IsKWiseUniform k D`
     packaged in `KWiseDist n k`.
   - Preservation under coordinatewise uniform-preserving projections
     (`isKWiseUniformVal_map_coord`), monotonicity in `k` (`IsKWiseUniformVal.mono`), and exact
     preservation under `B`-block bucket mixing (`isKWiseUniform_bucketMix`).
2. **Computable Prime-Field Polynomial Generator (`Section 2`):**
   - `nextPrime` and `polyKWiseGen n k q` over prime fields `ZMod q` (`q ≥ max n 2`), with
     seed length `k * Nat.clog 2 q` bits (`O(k log n)`) and exact `k`-wise uniformity
     (`polyKWiseGen_isKWiseUniform`) via Lagrange interpolation over `ZMod q`.
3. **Computable Binary Field `GF(2^r)` & Exact `k`-Wise Boolean/Block Generators (`Section 3`):**
   - Explicit computable `GF(2^r)` arithmetic on `Fin r → ZMod 2` modulo the lexicographically
     first irreducible monic degree-`r` polynomial over `ZMod 2` (`findIrredTail`), proved
     isomorphic to `AdjoinRoot` (a finite field) via `GaloisField 2 r` primitive elements.
   - `polyKWiseBoolGen n k`: computable exact `k`-wise uniform Boolean generator over `{0, 1}^n`
     using `k * max 1 (Nat.clog 2 n)` seed bits (`polyKWiseBoolGen_isKWiseUniform`).
   - `polyKWiseBlockHash n k b`: computable exact `k`-wise uniform hash `Fin n → Fin (2 ^ b)`
     using `k * max b (max 1 (Nat.clog 2 n))` seed bits (`polyKWiseBlockHash_isKWiseUniform`).
4. **Exact `k`-Wise Decision-Tree Fooling (`Section 4`):**
   - Binary decision trees `AWDT n` with exact path-indicator decomposition.
   - `kWise_expect_eq_of_dependsOn` and `kWise_fools_shallow_dt`: every `k`-wise uniform
     distribution has exact zero bias (`𝔼_D[T] = 𝔼_U[T]`) on every Boolean function depending on
     at most `k` coordinates and on every decision tree `T` of depth at most `k` (and analogously
     `kWiseVal_fools_shallow_dt` over arbitrary alphabets including `ZMod q`).
5. **Pseudorandom Restrictions & Block-Hybrid Composition (`Section 5`):**
   - Partial restrictions `AWRestrict n := Fin n → Option Bool`, composition `composeRestrict`,
     and `k`-wise `R_{1/B}` restriction distributions (`IsKWiseRestrict k B D`).
   - Exact `k`-wise `R_{1/B}` equivalence (`awBlockRestrict_isKWiseRestrict`) for the Ajtai–Wigderson
     `B`-block partition hybrid, and the modular one-step hybrid error bound
     (`awBlockPRG_hybrid_step`).
-/

set_option autoImplicit false

namespace PNP.AW85KWiseRestrictionCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Exact `k`-Wise Uniform Distributions -/

section KWiseDistributions

/-- Project a length-`n` vector onto `s` indexed coordinates `idx : Fin s → Fin n`. -/
def projCoords {n s : Nat} {α : Type} (idx : Fin s → Fin n) (x : Fin n → α) : Fin s → α :=
  fun i => x (idx i)

/-- A distribution `D` on `Fin n → α` is `k`-wise uniform if its projection onto any `s ≤ k`
distinct coordinates equals the exact uniform distribution on `Fin s → α`. -/
def IsKWiseUniformVal {n : Nat} {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    (k : Nat) (D : Dist (Fin n → α)) : Prop :=
  ∀ (s : Nat), s ≤ k → ∀ (idx : Fin s → Fin n), Function.Injective idx →
    mapDist (projCoords idx) D = unifDist (Fin s → α)

/-- Boolean specialization of `IsKWiseUniformVal`: exact `k`-wise uniformity over `{0, 1}^n`. -/
def IsKWiseUniform {n : Nat} (k : Nat) (D : Dist (Fin n → Bool)) : Prop :=
  IsKWiseUniformVal k D

/-- Bundled `k`-wise uniform Boolean distribution over `{0, 1}^n`. -/
structure KWiseDist (n k : Nat) where
  -- Underlying exact rational probability distribution on `Fin n → Bool`.
  dist : Dist (Fin n → Bool)
  -- Proof that `dist` is `k`-wise uniform.
  kWise : IsKWiseUniform k dist

/-- Monotonicity of `k`-wise uniformity in the independence parameter `k`. -/
theorem IsKWiseUniformVal.mono {n k₁ k₂ : Nat} {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    {D : Dist (Fin n → α)} (hD : IsKWiseUniformVal k₂ D) (hle : k₁ ≤ k₂) :
    IsKWiseUniformVal k₁ D :=
  fun s hs idx hinj => hD s (le_trans hs hle) idx hinj

/-- Pushing `unifDist (Fin s → α)` through a coordinatewise uniform-preserving map yields
`unifDist (Fin s → β)`. -/
theorem mapDist_coord_unif {s : Nat} {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [DecidableEq β]
    (g : α → β) (hg : mapDist g (unifDist α) = unifDist β) :
    mapDist (fun x : Fin s → α => fun i : Fin s => g (x i)) (unifDist (Fin s → α)) =
      unifDist (Fin s → β) := by
  have hfib : ∀ b : β,
      ((Finset.univ.filter (fun a : α => g a = b)).card : ℚ) * (Fintype.card α : ℚ)⁻¹ =
        (Fintype.card β : ℚ)⁻¹ := by
    intro b
    have heq : (mapDist g (unifDist α)).p b = (unifDist β).p b := congrArg (fun D => D.p b) hg
    simp only [mapDist, unifDist_apply] at heq
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at heq
    exact heq
  ext y
  simp only [mapDist, unifDist_apply]
  have hcard : (Fintype.card (Fin s → α) : ℚ) = (Fintype.card α : ℚ) ^ s := by
    simp [Fintype.card_pi]
  have hcardB : (Fintype.card (Fin s → β) : ℚ) = (Fintype.card β : ℚ) ^ s := by
    simp [Fintype.card_pi]
  rw [hcard, hcardB]
  have hprod :
      (∑ x : Fin s → α, if (fun i => g (x i)) = y then ((Fintype.card α : ℚ) ^ s)⁻¹ else 0) =
        ∏ i : Fin s,
          (∑ a : α, if g a = y i then (Fintype.card α : ℚ)⁻¹ else 0) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxy : (fun i => g (x i)) = y
    · have hpt : ∀ i : Fin s, g (x i) = y i := fun i => congrFun hxy i
      simp only [↓reduceIte, hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    · have hex : ∃ i : Fin s, g (x i) ≠ y i := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      simp only [hxy, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [hprod]
  have hterm : ∀ i : Fin s,
      (∑ a : α, if g a = y i then (Fintype.card α : ℚ)⁻¹ else 0) = (Fintype.card β : ℚ)⁻¹ := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact hfib (y i)
  simp_rw [hterm]
  simp [Finset.prod_const]

/-- Applying a uniform-preserving coordinatewise map `g : α → β` preserves `k`-wise uniformity. -/
theorem isKWiseUniformVal_map_coord {n k : Nat} {α β : Type}
    [Fintype α] [Nonempty α] [DecidableEq α] [Fintype β] [Nonempty β] [DecidableEq β]
    {D : Dist (Fin n → α)} (hD : IsKWiseUniformVal k D)
    (g : α → β) (hg : mapDist g (unifDist α) = unifDist β) :
    IsKWiseUniformVal k (mapDist (fun x i => g (x i)) D) := by
  intro s hs idx hinj
  have hcomp :
      mapDist (projCoords idx) (mapDist (fun x : Fin n → α => fun i : Fin n => g (x i)) D) =
        mapDist (fun y : Fin s → α => fun i : Fin s => g (y i)) (mapDist (projCoords idx) D) := by
    rw [mapDist_comp, mapDist_comp]
    rfl
  rw [hcomp, hD s hs idx hinj]
  exact mapDist_coord_unif g hg

/-- Uniform distribution on `Fin n → α` is `k`-wise uniform for every `k`. -/
theorem unifDist_isKWiseUniformVal {n k : Nat} {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] :
    IsKWiseUniformVal k (unifDist (Fin n → α)) := by
  intro s _ idx hinj
  let S : Finset (Fin n) := Finset.univ.image idx
  have hScard : S.card = s := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hfibCard : ∀ y : Fin s → α,
      (Finset.univ.filter (fun x : Fin n → α => projCoords idx x = y)).card =
        (Fintype.card α) ^ (n - s) := by
    intro y
    let e : {x : Fin n → α // projCoords idx x = y} ≃ ({i : Fin n // i ∉ S} → α) :=
      { toFun := fun ⟨x, _⟩ j => x j.1
        invFun := fun f =>
          ⟨fun i =>
            if h : i ∈ S then
              y (Classical.choose (Finset.mem_image.mp h))
            else
              f ⟨i, h⟩, by
            funext j
            have hmem : idx j ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ j)
            simp only [projCoords, hmem, ↓reduceDIte]
            have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
            rw [hinj hspec]⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          funext i
          by_cases h : i ∈ S
          · simp only [h, ↓reduceDIte]
            have hspec := (Classical.choose_spec (Finset.mem_image.mp h)).2
            have hxj := congrFun hx (Classical.choose (Finset.mem_image.mp h))
            dsimp only [projCoords] at hxj
            rw [hspec] at hxj
            exact hxj.symm
          · simp [h]
        right_inv := fun f => by
          funext ⟨i, hi⟩
          simp [hi] }
    have hcard1 :
        (Finset.univ.filter (fun x : Fin n → α => projCoords idx x = y)).card =
          Fintype.card {x : Fin n → α // projCoords idx x = y} := by
      rw [Fintype.card_subtype]
    rw [hcard1, Fintype.card_congr e, Fintype.card_fun]
    have hcompCard : Fintype.card {i : Fin n // i ∉ S} = n - s := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
    rw [hcompCard]
  exact mapDist_unif_of_regular (projCoords idx) ((Fintype.card α) ^ (n - s)) hfibCard

/-- Exact product distribution of `B` independent distributions `F b : Dist α`. -/
def piDist {B : Nat} {α : Type} [Fintype α] (F : Fin B → Dist α) : Dist (Fin B → α) where
  p xs := ∏ b : Fin B, (F b).p (xs b)
  nonneg xs := Finset.prod_nonneg fun b _ => (F b).nonneg (xs b)
  sum_one := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun b _ => (F b).sum_one

/-- Pushing a product distribution `piDist F` through coordinatewise maps `g b` yields
`piDist (fun b => mapDist (g b) (F b))`. -/
theorem mapDist_piDist {B : Nat} {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (F : Fin B → Dist α) (g : Fin B → α → β) :
    mapDist (fun xs : Fin B → α => fun b : Fin B => g b (xs b)) (piDist F) =
      piDist (fun b => mapDist (g b) (F b)) := by
  ext ys
  simp only [mapDist, piDist]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun xs _ => ?_
  by_cases h : (fun b => g b (xs b)) = ys
  · have hpt : ∀ b, g b (xs b) = ys b := fun b => congrFun h b
    simp [hpt]
  · have hex : ∃ b, g b (xs b) ≠ ys b := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨b₀, hb₀⟩ := hex
    simp only [h, ↓reduceIte]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])

/-- For any fixed bucket assignment `h : Fin n → Fin B`, mixing `B` independent `k`-wise uniform
distributions `F : Fin B → Dist (Fin n → α)` via `x_i = (xs (h i)) i` produces a `k`-wise uniform
distribution on `Fin n → α`. -/
theorem isKWiseUniformVal_fixedBucketMix {n B k : Nat} {α : Type}
    [Fintype α] [Nonempty α] [DecidableEq α]
    (h : Fin n → Fin B) (F : Fin B → Dist (Fin n → α))
    (hF : ∀ b : Fin B, IsKWiseUniformVal k (F b)) :
    IsKWiseUniformVal k
      (mapDist (fun xs : Fin B → Fin n → α => fun i : Fin n => xs (h i) i) (piDist F)) := by
  intro s hs idx hinj
  rw [mapDist_comp]
  ext y
  simp only [mapDist, unifDist_apply]
  have hcard : (Fintype.card (Fin s → α) : ℚ) = (Fintype.card α : ℚ) ^ s := by
    simp [Fintype.card_pi]
  rw [hcard]
  -- Partition `Fin s` into fibers `J b = {j : Fin s | h (idx j) = b}`.
  let J : Fin B → Finset (Fin s) := fun b => Finset.univ.filter (fun j : Fin s => h (idx j) = b)
  have hpred : ∀ xs : Fin B → Fin n → α,
      ((projCoords idx (fun i => xs (h i) i) = y)) ↔
        ∀ b : Fin B, ∀ j ∈ J b, xs b (idx j) = y j := by
    intro xs
    constructor
    · intro heq b j hj
      have hb : h (idx j) = b := (Finset.mem_filter.mp hj).2
      have hpt := congrFun heq j
      simpa [projCoords, hb] using hpt
    · intro hall
      funext j
      exact hall (h (idx j)) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
  have hfactor :
      (∑ xs : Fin B → Fin n → α,
          if projCoords idx (fun i => xs (h i) i) = y then (piDist F).p xs else 0) =
        ∏ b : Fin B,
          ∑ x : Fin n → α, if (∀ j ∈ J b, x (idx j) = y j) then (F b).p x else 0 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun xs _ => ?_
    by_cases heq : projCoords idx (fun i => xs (h i) i) = y
    · have hall := (hpred xs).mp heq
      simp only [heq, ↓reduceIte, piDist]
      refine Finset.prod_congr rfl fun b _ => ?_
      split_ifs with hb
      · rfl
      · exact absurd (hall b) hb
    · have hex : ∃ b : Fin B, ¬ (∀ j ∈ J b, xs b (idx j) = y j) := by
        by_contra hall
        push Not at hall
        exact heq ((hpred xs).mpr hall)
      obtain ⟨b₀, hb₀⟩ := hex
      simp only [heq, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])
  rw [hfactor]
  have hbucket : ∀ b : Fin B,
      (∑ x : Fin n → α, if (∀ j ∈ J b, x (idx j) = y j) then (F b).p x else 0) =
        ((Fintype.card α : ℚ) ^ (J b).card)⁻¹ := by
    intro b
    let l : List (Fin s) := (J b).sort (· ≤ ·)
    have hl_nodup : l.Nodup := (J b).sort_nodup (· ≤ ·)
    have hl_len : l.length = (J b).card := (J b).length_sort (· ≤ ·)
    have hl_le : l.length ≤ k := by
      rw [hl_len]
      calc
        (J b).card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_univ _
        _ = s := by simp
        _ ≤ k := hs
    let idxB : Fin l.length → Fin n := fun t => idx l[t]
    have hidxB_inj : Function.Injective idxB := by
      intro t₁ t₂ heq
      have hfin : l[t₁] = l[t₂] := hinj heq
      exact Fin.ext (hl_nodup.getElem_inj_iff.mp hfin)
    let yB : Fin l.length → α := fun t => y l[t]
    have hunif := congrArg (fun D => D.p yB) (hF b l.length hl_le idxB hidxB_inj)
    simp only [mapDist, unifDist_apply, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hl_len, Nat.cast_pow] at hunif
    rw [← hunif]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : (∀ j ∈ J b, x (idx j) = y j) ↔ projCoords idxB x = yB := by
      constructor
      · intro h1
        funext t
        have hmem : l[t] ∈ J b := ((J b).mem_sort (· ≤ ·)).mp (List.getElem_mem t.isLt)
        exact h1 l[t] hmem
      · intro h1 j hj
        have hmem : j ∈ l := ((J b).mem_sort (· ≤ ·)).mpr hj
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hmem
        exact congrFun h1 ⟨t, ht⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  simp_rw [hbucket]
  have hsumCards : ∑ b : Fin B, (J b).card = s := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin s => h (idx j))
      (s := (Finset.univ : Finset (Fin s))) (t := (Finset.univ : Finset (Fin B)))
      (fun _ _ => Finset.mem_univ _)
    simpa [J] using hpart.symm
  simp only [← inv_pow]
  rw [Finset.prod_pow_eq_pow_sum, hsumCards]

/-- Averaging `isKWiseUniformVal_fixedBucketMix` over ANY bucket distribution `H` preserves
`k`-wise uniformity! -/
theorem isKWiseUniformVal_bucketMix {n B k : Nat} {α : Type}
    [Fintype α] [Nonempty α] [DecidableEq α]
    (H : Dist (Fin n → Fin B)) (F : Fin B → Dist (Fin n → α))
    (hF : ∀ b : Fin B, IsKWiseUniformVal k (F b)) :
    IsKWiseUniformVal k
      (mapDist (fun pr : (Fin n → Fin B) × (Fin B → Fin n → α) =>
        fun i : Fin n => pr.2 (pr.1 i) i) (prodDist H (piDist F))) := by
  intro s hs idx hinj
  rw [mapDist_comp]
  ext y
  simp only [mapDist, prodDist, unifDist_apply]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ h : Fin n → Fin B,
      (∑ xs : Fin B → Fin n → α,
          if projCoords idx (fun i => xs (h i) i) = y then H.p h * (piDist F).p xs else 0) =
        H.p h * (Fintype.card (Fin s → α) : ℚ)⁻¹ := by
    intro h
    have hmix := isKWiseUniformVal_fixedBucketMix h F hF s hs idx hinj
    rw [mapDist_comp] at hmix
    have hmix_y := congrArg (fun D => D.p y) hmix
    simp only [mapDist, unifDist_apply] at hmix_y
    calc
      (∑ xs : Fin B → Fin n → α,
          if projCoords idx (fun i => xs (h i) i) = y then H.p h * (piDist F).p xs else 0)
          = H.p h * ∑ xs : Fin B → Fin n → α,
              if projCoords idx (fun i => xs (h i) i) = y then (piDist F).p xs else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun xs _ => ?_
            split_ifs <;> ring
      _ = H.p h * (Fintype.card (Fin s → α) : ℚ)⁻¹ := by rw [hmix_y]
  simp_rw [hinner, ← Finset.sum_mul, H.sum_one, one_mul]

end KWiseDistributions

/-! ## Section 2: Computable Prime-Field Polynomial `k`-Wise Generator (`polyKWiseGen`) -/

section PrimeFieldKWise

/-- Computable search for the smallest prime `q ≥ m`, backed by Euclid's theorem
(`Nat.exists_infinite_primes`). -/
def nextPrime (m : Nat) : Nat :=
  Nat.find (Nat.exists_infinite_primes m)

/-- `nextPrime m` is prime. -/
theorem nextPrime_prime (m : Nat) : (nextPrime m).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes m)).2

/-- `m ≤ nextPrime m`. -/
theorem le_nextPrime (m : Nat) : m ≤ nextPrime m :=
  (Nat.find_spec (Nat.exists_infinite_primes m)).1

/-- `Fact (nextPrime m).Prime` instance for `ZMod (nextPrime m)`. -/
instance instFactNextPrime (m : Nat) : Fact (nextPrime m).Prime :=
  ⟨nextPrime_prime m⟩

/-- Computable `k`-wise independent Reed–Solomon / polynomial evaluation generator over `ZMod q`:
evaluates the degree-`< k` polynomial `∑_{j < k} a_j x^j` at points `0, 1, ..., n - 1 ∈ ZMod q`. -/
def polyKWiseGen (n k q : Nat) (a : Fin k → ZMod q) : Fin n → ZMod q :=
  fun i => polyEvalZMod a (i.1 : ZMod q)

/-- Seed bit-length for `polyKWiseGen n k q`: `k * Nat.clog 2 q` bits (`O(k log q)`). -/
def polyKWiseSeedBits (k q : Nat) : Nat :=
  k * Nat.clog 2 q

/-- Output distribution of `polyKWiseGen n k q` under a uniformly random polynomial `a`. -/
def polyKWiseGenDist (n k q : Nat) [NeZero q] : Dist (Fin n → ZMod q) :=
  mapDist (polyKWiseGen n k q) (unifDist (Fin k → ZMod q))

/-- **Unconditional Exact `k`-Wise Uniformity of `polyKWiseGen`:**
For any prime `q ≥ n` (`[Fact q.Prime]`), `polyKWiseGen n k q` produces an exact `k`-wise uniform
distribution on `Fin n → ZMod q`. -/
theorem polyKWiseGen_isKWiseUniform {n k q : Nat} [Fact q.Prime] (hq : n ≤ q) :
    IsKWiseUniformVal k (polyKWiseGenDist n k q) := by
  intro s hs idx hinj
  unfold polyKWiseGenDist
  rw [mapDist_comp]
  let u : Fin s → ZMod q := fun j => ((idx j).1 : ZMod q)
  have hu : Function.Injective u := by
    intro j₁ j₂ heq
    have h1 : (idx j₁).1 < q := lt_of_lt_of_le (idx j₁).isLt hq
    have h2 : (idx j₂).1 < q := lt_of_lt_of_le (idx j₂).isLt hq
    have hv : (idx j₁).1 = (idx j₂).1 := by
      calc
        (idx j₁).1 = (u j₁).val := (ZMod.val_natCast_of_lt h1).symm
        _ = (u j₂).val := congrArg ZMod.val heq
        _ = (idx j₂).1 := ZMod.val_natCast_of_lt h2
    exact hinj (Fin.ext hv)
  exact kWisePolyHash_uniform_on_tuples hs u hu

end PrimeFieldKWise

/-! ## Section 3: Computable Binary Field `GF(2^r)` & Exact `k`-Wise Boolean/Block Generators -/

section BinaryFieldKWise

open Polynomial

/-- Lift a vector `v : Fin r → ZMod 2` to the polynomial `∑_{i < r} v_i X^i` over `ZMod 2`. -/
noncomputable def vecToPoly {r : Nat} (v : Fin r → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin r, C (v i) * X ^ i.1

/-- Monic degree-`r` polynomial `X^r + ∑_{i < r} tail_i X^i` over `ZMod 2`. -/
noncomputable def monicPoly {r : Nat} (tail : Fin r → ZMod 2) : Polynomial (ZMod 2) :=
  X ^ r + vecToPoly tail

/-- `coeff` of `vecToPoly v` at index `j`: equals `v ⟨j, hj⟩` for `j < r` and `0` for `j ≥ r`. -/
theorem coeff_vecToPoly {r : Nat} (v : Fin r → ZMod 2) (j : Nat) :
    (vecToPoly v).coeff j = if h : j < r then v ⟨j, h⟩ else 0 := by
  unfold vecToPoly
  rw [finsetSum_coeff]
  by_cases hj : j < r
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro i _ hne
      have hne' : i.1 ≠ j := fun h => hne (Fin.ext h)
      simp [coeff_C_mul, coeff_X_pow, hne'.symm]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · simp only [hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : j ≠ i.1 := fun h => hj (h ▸ i.isLt)
    simp [coeff_C_mul, coeff_X_pow, hne]

/-- `vecToPoly` is injective. -/
theorem vecToPoly_injective {r : Nat} : Function.Injective (vecToPoly (r := r)) := by
  intro v₁ v₂ heq
  funext i
  have hc := congrArg (fun p => p.coeff i.1) heq
  simpa [coeff_vecToPoly, i.isLt] using hc

/-- `vecToPoly` is additive. -/
theorem vecToPoly_add {r : Nat} (u v : Fin r → ZMod 2) :
    vecToPoly (u + v) = vecToPoly u + vecToPoly v := by
  ext j
  rw [coeff_add, coeff_vecToPoly, coeff_vecToPoly, coeff_vecToPoly]
  split_ifs <;> simp

/-- `vecToPoly 0 = 0`. -/
theorem vecToPoly_zero {r : Nat} : vecToPoly (0 : Fin r → ZMod 2) = 0 := by
  ext j
  simp [coeff_vecToPoly]

/-- Any polynomial over `ZMod 2` of `degree < r` (or `natDegree < r` and `r ≥ 1`) equals
`vecToPoly (fun i => p.coeff i.1)`. -/
theorem eq_vecToPoly_of_natDegree_lt {r : Nat} (p : Polynomial (ZMod 2))
    (hp : p = 0 ∨ p.natDegree < r) :
    p = vecToPoly (fun i : Fin r => p.coeff i.1) := by
  ext j
  rw [coeff_vecToPoly]
  by_cases hj : j < r
  · simp [hj]
  · simp only [hj, ↓reduceDIte]
    rcases hp with rfl | hdeg
    · simp
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- `monicPoly tail` has `natDegree = r`. -/
theorem monicPoly_natDegree {r : Nat} (tail : Fin r → ZMod 2) :
    (monicPoly tail).natDegree = r := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    unfold monicPoly
    rw [coeff_add, coeff_X_pow, coeff_vecToPoly]
    have hne : j ≠ r := by omega
    have hnot : ¬ (j < r) := by omega
    simp [hne, hnot]
  · refine le_natDegree_of_ne_zero ?_
    unfold monicPoly
    rw [coeff_add, coeff_X_pow, coeff_vecToPoly]
    simp

/-- `monicPoly tail` is monic. -/
theorem monicPoly_monic {r : Nat} (tail : Fin r → ZMod 2) :
    (monicPoly tail).Monic := by
  unfold Monic leadingCoeff
  rw [monicPoly_natDegree]
  unfold monicPoly
  rw [coeff_add, coeff_X_pow, coeff_vecToPoly]
  simp

/-- Every nonzero polynomial `p` over `ZMod 2` of degree `d` equals `monicPoly (fun i => p.coeff i)`. -/
theorem eq_monicPoly_of_natDegree {d : Nat} (p : Polynomial (ZMod 2))
    (hp0 : p ≠ 0) (hdeg : p.natDegree = d) :
    p = monicPoly (fun i : Fin d => p.coeff i.1) := by
  ext j
  unfold monicPoly
  rw [coeff_add, coeff_X_pow, coeff_vecToPoly]
  by_cases hlt : j < d
  · have hne : j ≠ d := by omega
    simp [hlt, hne]
  · by_cases heq : j = d
    · subst heq
      have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
      have hlc01 : p.leadingCoeff = 0 ∨ p.leadingCoeff = 1 := by
        have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact h p.leadingCoeff
      have hlc1 : p.leadingCoeff = 1 := hlc01.resolve_left hlc
      have hcd : p.coeff p.natDegree = 1 := hlc1
      rw [hdeg] at hcd
      simp [hcd]
    · have hgt : p.natDegree < j := by omega
      simp [hlt, heq, coeff_eq_zero_of_natDegree_lt hgt]

/-- Existence of an irreducible monic degree-`r` polynomial over `ZMod 2` for every `r ≥ 1`,
extracted as the minimal polynomial of a cyclic generator of `(GaloisField 2 r)ˣ`. -/
theorem exists_irred_monicPoly (r : Nat) (hr : 1 ≤ r) :
    ∃ tail : Fin r → ZMod 2, Irreducible (monicPoly tail) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hr0 : r ≠ 0 := by omega
  let K := GaloisField 2 r
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let α : K := (g : K)
  have hadj : IntermediateField.adjoin (ZMod 2) ({α} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · subst hx; exact IntermediateField.zero_mem _
    · let u : Kˣ := Units.mk0 x hx
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      have hxm : α ^ m = x := by
        have h1 : ((g ^ m : Kˣ) : K) = (u : K) := by rw [hm]
        simpa [α, u] using h1
      rw [← hxm]
      exact zpow_mem (IntermediateField.subset_adjoin (ZMod 2) {α} (Set.mem_singleton α)) m
  have hint : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  have hirr : Irreducible (minpoly (ZMod 2) α) := minpoly.irreducible hint
  have hfinrank : Module.finrank (ZMod 2) K = r := GaloisField.finrank 2 hr0
  have hdeg : (minpoly (ZMod 2) α).natDegree = r := by
    have h1 := IntermediateField.adjoin.finrank hint
    rw [hadj, IntermediateField.finrank_top'] at h1
    omega
  refine ⟨fun i : Fin r => (minpoly (ZMod 2) α).coeff i.1, ?_⟩
  have heq : monicPoly (fun i : Fin r => (minpoly (ZMod 2) α).coeff i.1) = minpoly (ZMod 2) α :=
    (eq_monicPoly_of_natDegree _ (minpoly.ne_zero hint) hdeg).symm
  rwa [heq]

/-- Computable encoding of a natural number `k < 2^r` as a bit vector `Fin r → ZMod 2`. -/
def natToZ2Vec (r k : Nat) : Fin r → ZMod 2 :=
  fun i => if k.testBit i.1 then 1 else 0

/-- Computable decoding of a bit vector `Fin r → ZMod 2` to a natural number `< 2^r`. -/
def z2VecToNat : {r : Nat} → (Fin r → ZMod 2) → Nat
  | 0, _ => 0
  | r + 1, v =>
      (if v 0 = 1 then 1 else 0) + 2 * z2VecToNat (fun i : Fin r => v i.succ)

/-- `z2VecToNat v < 2 ^ r`. -/
theorem z2VecToNat_lt : ∀ {r : Nat} (v : Fin r → ZMod 2), z2VecToNat v < 2 ^ r
  | 0, _ => by simp [z2VecToNat]
  | r + 1, v => by
      simp only [z2VecToNat, pow_succ]
      have ih := z2VecToNat_lt (fun i : Fin r => v i.succ)
      split_ifs <;> omega

/-- `natToZ2Vec r (z2VecToNat v) = v`. -/
theorem natToZ2Vec_z2VecToNat :
    ∀ {r : Nat} (v : Fin r → ZMod 2), natToZ2Vec r (z2VecToNat v) = v
  | 0, v => funext fun i => Fin.elim0 i
  | r + 1, v => by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [natToZ2Vec, z2VecToNat, Fin.val_zero, Nat.testBit_zero]
        have h01 : v 0 = 0 ∨ v 0 = 1 := by
          have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          exact h (v 0)
        rcases h01 with h | h <;> simp [h]
      · simp only [natToZ2Vec, z2VecToNat, Fin.val_succ, Nat.testBit_succ]
        have hdiv : ((if v 0 = 1 then 1 else 0) +
            2 * z2VecToNat (fun t : Fin r => v t.succ)) / 2 =
            z2VecToNat (fun t : Fin r => v t.succ) := by
          split_ifs <;> omega
        rw [hdiv]
        exact congrFun (natToZ2Vec_z2VecToNat (fun t : Fin r => v t.succ)) j

/-- `z2VecToNat (natToZ2Vec r k) = k` whenever `k < 2 ^ r`. -/
theorem z2VecToNat_natToZ2Vec :
    ∀ {r k : Nat}, k < 2 ^ r → z2VecToNat (natToZ2Vec r k) = k
  | 0, k, hk => by simp at hk; simp [z2VecToNat, hk]
  | r + 1, k, hk => by
      change (if (if k.testBit 0 then (1 : ZMod 2) else 0) = 1 then 1 else 0) +
          2 * z2VecToNat (fun i : Fin r => if k.testBit (i.1 + 1) then (1 : ZMod 2) else 0) = k
      have hdiv : k / 2 < 2 ^ r := by rw [pow_succ] at hk; omega
      have ih := z2VecToNat_natToZ2Vec hdiv
      have hsub : (fun i : Fin r => if k.testBit (i.1 + 1) then (1 : ZMod 2) else 0) =
          natToZ2Vec r (k / 2) := by
        funext i
        simp [natToZ2Vec, Nat.testBit_succ]
      rw [hsub, ih, Nat.testBit_zero]
      by_cases hm : k % 2 = 1
      · simp [hm]; omega
      · have hm0 : k % 2 = 0 := by omega
        simp [hm0]; omega

/-- Computable Cauchy product coefficient at degree `j` of two monic polynomials over `ZMod 2`
of degrees `d₁` and `d₂`. -/
def monicMulCoeff {d₁ d₂ : Nat} (t₁ : Fin d₁ → ZMod 2) (t₂ : Fin d₂ → ZMod 2) (j : Nat) : ZMod 2 :=
  let c₁ (a : Nat) : ZMod 2 := if h : a < d₁ then t₁ ⟨a, h⟩ else if a = d₁ then 1 else 0
  let c₂ (b : Nat) : ZMod 2 := if h : b < d₂ then t₂ ⟨b, h⟩ else if b = d₂ then 1 else 0
  ∑ a ∈ Finset.range (j + 1), c₁ a * c₂ (j - a)

/-- `monicMulCoeff t₁ t₂ j` equals the `j`-th coefficient of `monicPoly t₁ * monicPoly t₂`. -/
theorem monicMulCoeff_eq_coeff {d₁ d₂ : Nat} (t₁ : Fin d₁ → ZMod 2) (t₂ : Fin d₂ → ZMod 2)
    (j : Nat) :
    monicMulCoeff t₁ t₂ j = (monicPoly t₁ * monicPoly t₂).coeff j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    (monicPoly t₁).coeff a * (monicPoly t₂).coeff b) j]
  unfold monicMulCoeff
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc1 : ∀ (d : Nat) (t : Fin d → ZMod 2) (k : Nat),
      (monicPoly t).coeff k = if h : k < d then t ⟨k, h⟩ else if k = d then 1 else 0 := by
    intro d t k
    unfold monicPoly
    rw [coeff_add, coeff_X_pow, coeff_vecToPoly]
    by_cases hlt : k < d
    · have hne : k ≠ d := by omega
      simp [hlt, hne]
    · by_cases heq : k = d
      · simp [heq]
      · simp [hlt, heq]
  rw [hc1 d₁ t₁ a, hc1 d₂ t₂ (j - a)]

/-- Computable irreducibility test for a monic degree-`r` polynomial over `ZMod 2`: checks that no
pair of monic polynomials of degrees `1 ≤ d₁ < r` and `d₂ = r - d₁` multiplies to it. -/
def isIrredTail (r : Nat) (tail : Fin r → ZMod 2) : Bool :=
  (List.range r).all fun d₁ =>
    if d₁ = 0 then true
    else
      let d₂ := r - d₁
      (List.range (2 ^ d₁)).all fun k₁ =>
        (List.range (2 ^ d₂)).all fun k₂ =>
          !(List.finRange r).all fun j =>
            decide (monicMulCoeff (natToZ2Vec d₁ k₁) (natToZ2Vec d₂ k₂) j.1 = tail j)

/-- Exact equivalence between computable `isIrredTail r tail` and `Irreducible (monicPoly tail)`. -/
theorem isIrredTail_iff {r : Nat} (hr : 1 ≤ r) (tail : Fin r → ZMod 2) :
    isIrredTail r tail = true ↔ Irreducible (monicPoly tail) := by
  have hprod_eq : ∀ {d₁ d₂ : Nat} (hd : d₁ + d₂ = r)
      (t₁ : Fin d₁ → ZMod 2) (t₂ : Fin d₂ → ZMod 2),
      (∀ j : Fin r, monicMulCoeff t₁ t₂ j.1 = tail j) ↔
        monicPoly t₁ * monicPoly t₂ = monicPoly tail := by
    intro d₁ d₂ hd t₁ t₂
    constructor
    · intro hall
      ext j
      rw [← monicMulCoeff_eq_coeff]
      by_cases hlt : j < r
      · rw [hall ⟨j, hlt⟩]
        unfold monicPoly
        rw [coeff_add, coeff_X_pow, coeff_vecToPoly]
        have hne : j ≠ r := by omega
        simp [hlt, hne]
      · rw [monicMulCoeff_eq_coeff]
        have hm1 := monicPoly_monic t₁
        have hm2 := monicPoly_monic t₂
        have hprodM : (monicPoly t₁ * monicPoly t₂).Monic := hm1.mul hm2
        have hdegP : (monicPoly t₁ * monicPoly t₂).natDegree = r := by
          rw [hm1.natDegree_mul hm2, monicPoly_natDegree, monicPoly_natDegree, hd]
        by_cases heq : j = r
        · rw [heq]
          have h1 : (monicPoly t₁ * monicPoly t₂).coeff r = 1 := by
            rw [← hdegP]; exact hprodM.leadingCoeff
          have h2 : (monicPoly tail).coeff r = 1 := by
            unfold monicPoly
            rw [coeff_add, coeff_X_pow, coeff_vecToPoly]
            simp
          rw [h1, h2]
        · have hgt1 : (monicPoly t₁ * monicPoly t₂).natDegree < j := by omega
          have hgt2 : (monicPoly tail).natDegree < j := by rw [monicPoly_natDegree]; omega
          rw [coeff_eq_zero_of_natDegree_lt hgt1, coeff_eq_zero_of_natDegree_lt hgt2]
    · intro heq j
      rw [monicMulCoeff_eq_coeff, heq]
      unfold monicPoly
      rw [coeff_add, coeff_X_pow, coeff_vecToPoly]
      have hne : j.1 ≠ r := by omega
      simp [j.isLt, hne]
  constructor
  · intro htest
    have hnotu : ¬ IsUnit (monicPoly tail) := by
      intro hu
      have hdeg0 := natDegree_eq_zero_of_isUnit hu
      rw [monicPoly_natDegree] at hdeg0
      omega
    refine ⟨hnotu, fun a b hab => ?_⟩
    have ha0 : a ≠ 0 := by
      intro h; rw [h, zero_mul] at hab
      exact (monicPoly_monic tail).ne_zero hab
    have hb0 : b ≠ 0 := by
      intro h; rw [h, mul_zero] at hab
      exact (monicPoly_monic tail).ne_zero hab
    have hdeg_sum : a.natDegree + b.natDegree = r := by
      rw [← natDegree_mul ha0 hb0, ← hab, monicPoly_natDegree]
    by_cases ha_deg : a.natDegree = 0
    · left
      have ha1 : a = 1 := by
        have := eq_monicPoly_of_natDegree a ha0 ha_deg
        simpa [monicPoly, vecToPoly] using this
      rw [ha1]; exact isUnit_one
    · by_cases hb_deg : b.natDegree = 0
      · right
        have hb1 : b = 1 := by
          have := eq_monicPoly_of_natDegree b hb0 hb_deg
          simpa [monicPoly, vecToPoly] using this
        rw [hb1]; exact isUnit_one
      · exfalso
        have hd1_lt : a.natDegree < r := by omega
        have hd2_eq : b.natDegree = r - a.natDegree := by omega
        let t₁ : Fin a.natDegree → ZMod 2 := fun i => a.coeff i.1
        let t₂ : Fin (r - a.natDegree) → ZMod 2 := fun i => b.coeff i.1
        have ha_eq : a = monicPoly t₁ := eq_monicPoly_of_natDegree a ha0 rfl
        have hb_eq : b = monicPoly t₂ := eq_monicPoly_of_natDegree b hb0 hd2_eq
        have hall : ∀ j : Fin r, monicMulCoeff t₁ t₂ j.1 = tail j :=
          (hprod_eq (by omega) t₁ t₂).mpr (by rw [← ha_eq, ← hb_eq, ← hab])
        unfold isIrredTail at htest
        have h1 := List.all_eq_true.mp htest a.natDegree (List.mem_range.mpr hd1_lt)
        simp only [ha_deg, ↓reduceIte] at h1
        have h2 := List.all_eq_true.mp h1 (z2VecToNat t₁)
          (List.mem_range.mpr (z2VecToNat_lt t₁))
        have h3 := List.all_eq_true.mp h2 (z2VecToNat t₂)
          (List.mem_range.mpr (z2VecToNat_lt t₂))
        rw [natToZ2Vec_z2VecToNat, natToZ2Vec_z2VecToNat] at h3
        have htrue : ((List.finRange r).all fun j =>
            decide (monicMulCoeff t₁ t₂ j.1 = tail j)) = true :=
          List.all_eq_true.mpr fun j _ => decide_eq_true (hall j)
        rw [htrue] at h3
        simp at h3
  · intro hirr
    unfold isIrredTail
    refine List.all_eq_true.mpr fun d₁ hd₁ => ?_
    have hd1_lt : d₁ < r := List.mem_range.mp hd₁
    by_cases hd0 : d₁ = 0
    · simp [hd0]
    · simp only [hd0, ↓reduceIte]
      refine List.all_eq_true.mpr fun k₁ _ => ?_
      refine List.all_eq_true.mpr fun k₂ _ => ?_
      by_contra hfalse
      have htrue : ((List.finRange r).all fun j =>
          decide (monicMulCoeff (natToZ2Vec d₁ k₁) (natToZ2Vec (r - d₁) k₂) j.1 = tail j)) =
            true := by
        cases h : ((List.finRange r).all fun j =>
            decide (monicMulCoeff (natToZ2Vec d₁ k₁) (natToZ2Vec (r - d₁) k₂) j.1 = tail j))
        · simp [h] at hfalse
        · rfl
      have hall : ∀ j : Fin r,
          monicMulCoeff (natToZ2Vec d₁ k₁) (natToZ2Vec (r - d₁) k₂) j.1 = tail j := fun j =>
        of_decide_eq_true (List.all_eq_true.mp htrue j (List.mem_finRange j))
      have heq := (hprod_eq (by omega) (natToZ2Vec d₁ k₁) (natToZ2Vec (r - d₁) k₂)).mp hall
      rcases hirr.isUnit_or_isUnit heq.symm with hu₁ | hu₂
      · have h0 := natDegree_eq_zero_of_isUnit hu₁
        rw [monicPoly_natDegree] at h0
        omega
      · have h0 := natDegree_eq_zero_of_isUnit hu₂
        rw [monicPoly_natDegree] at h0
        omega

/-- Computable linear scan returning the first index `< m` whose bit vector passes `isIrredTail`. -/
def findIrredIdxAux (r : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | cur, fuel + 1 =>
      if isIrredTail r (natToZ2Vec r cur) then cur
      else findIrredIdxAux r (cur + 1) fuel

private theorem findIrredIdxAux_spec (r : Nat) :
    ∀ (fuel cur : Nat),
      (∃ k, cur ≤ k ∧ k < cur + fuel ∧ isIrredTail r (natToZ2Vec r k) = true) →
      isIrredTail r (natToZ2Vec r (findIrredIdxAux r cur fuel)) = true
  | 0, cur, ⟨k, h1, h2, _⟩ => by omega
  | fuel + 1, cur, ⟨k, h1, h2, hk⟩ => by
      unfold findIrredIdxAux
      by_cases hc : isIrredTail r (natToZ2Vec r cur) = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hne : k ≠ cur := fun he => hc (he ▸ hk)
        exact findIrredIdxAux_spec r fuel (cur + 1) ⟨k, by omega, by omega, hk⟩

/-- Computable lexicographically first irreducible monic degree-`r` polynomial tail over `ZMod 2`. -/
def findIrredTail (r : Nat) : Fin r → ZMod 2 :=
  natToZ2Vec r (findIrredIdxAux r 0 (2 ^ r))

/-- For every `r ≥ 1`, `monicPoly (findIrredTail r)` is irreducible over `ZMod 2`. -/
theorem monicPoly_findIrredTail_irreducible {r : Nat} (hr : 1 ≤ r) :
    Irreducible (monicPoly (findIrredTail r)) := by
  obtain ⟨tail, hirr⟩ := exists_irred_monicPoly r hr
  have htrue : isIrredTail r (natToZ2Vec r (z2VecToNat tail)) = true := by
    rw [natToZ2Vec_z2VecToNat]
    exact (isIrredTail_iff hr tail).mpr hirr
  have hfound := findIrredIdxAux_spec r (2 ^ r) 0
    ⟨z2VecToNat tail, Nat.zero_le _, by simpa using z2VecToNat_lt tail, htrue⟩
  exact (isIrredTail_iff hr (findIrredTail r)).mp hfound

/-- Computable element of the binary extension field `GF(2^r)` represented as `r` bits over
`ZMod 2`. -/
abbrev GF2 (r : Nat) := Fin r → ZMod 2

/-- Computable addition in `GF(2^r)` (bitwise XOR). -/
def gf2Add {r : Nat} (a b : GF2 r) : GF2 r :=
  fun i => a i + b i

/-- Computable multiplicative identity `1 ∈ GF(2^r)` (for `r ≥ 1`, bit `0` is `1`). -/
def gf2One (r : Nat) : GF2 r :=
  fun i => if i.1 = 0 then 1 else 0

/-- Computable multiplication by `X` modulo `X^r + ∑ tail_i X^i` in `GF(2^r)`. -/
def gf2MulX {r : Nat} (tail : Fin r → ZMod 2) (v : GF2 r) : GF2 r :=
  match r with
  | 0 => v
  | r' + 1 =>
      let top := v ⟨r', Nat.lt_succ_self r'⟩
      fun i =>
        let shifted : ZMod 2 := if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0
        shifted + top * tail i

/-- Computable multiplication in `GF(2^r)` modulo `X^r + ∑ tail_i X^i` via Horner reduction from
the top coefficient `a (r - 1)` down to `a 0`. -/
def gf2MulAux {r : Nat} (tail : Fin r → ZMod 2) (a b : GF2 r) : Nat → GF2 r
  | 0 => 0
  | j + 1 =>
      let prev := gf2MulX tail (gf2MulAux tail a b j)
      if h : j < r then
        let coeff := a ⟨r - 1 - j, by omega⟩
        fun i => prev i + coeff * b i
      else prev

/-- Computable multiplication in `GF(2^r)` using `findIrredTail r`. -/
def gf2Mul {r : Nat} (a b : GF2 r) : GF2 r :=
  gf2MulAux (findIrredTail r) a b r

/-- Computable exponentiation `x ^ e` in `GF(2^r)`. -/
def gf2Pow {r : Nat} (x : GF2 r) : Nat → GF2 r
  | 0 => gf2One r
  | e + 1 => gf2Mul x (gf2Pow x e)

/-- Computable degree-`< k` polynomial evaluation `∑_{j < k} a_j * x^j` in `GF(2^r)`. -/
def gf2PolyEval {r k : Nat} (a : Fin k → GF2 r) (x : GF2 r) : GF2 r :=
  (List.finRange k).foldr (fun j acc => gf2Add (gf2Mul (a j) (gf2Pow x j.1)) acc) 0

/-- Canonical projection from `GF2 r` to `AdjoinRoot (monicPoly (findIrredTail r))`. -/
noncomputable def toAdjoin {r : Nat} (v : GF2 r) : AdjoinRoot (monicPoly (findIrredTail r)) :=
  AdjoinRoot.mk (monicPoly (findIrredTail r)) (vecToPoly v)

/-- `vecToPoly (gf2MulX tail v) = X * vecToPoly v + C (top) * monicPoly tail` in characteristic `2`. -/
theorem vecToPoly_gf2MulX {r : Nat} (hr : 1 ≤ r) (tail : Fin r → ZMod 2) (v : GF2 r) :
    vecToPoly (gf2MulX tail v) =
      X * vecToPoly v + C (v ⟨r - 1, by omega⟩) * monicPoly tail := by
  cases r with
  | zero => omega
  | succ r' =>
      ext j
      rw [coeff_vecToPoly, coeff_add, coeff_C_mul]
      unfold monicPoly
      rw [coeff_add, coeff_X_pow, coeff_vecToPoly]
      simp only [gf2MulX, Nat.add_sub_cancel]
      cases j with
      | zero =>
          simp
      | succ j' =>
          rw [coeff_X_mul, coeff_vecToPoly]
          by_cases hj : j' + 1 < r' + 1
          · have hne : j' + 1 ≠ r' + 1 := by omega
            have hj' : j' < r' + 1 := by omega
            simp only [hj, ↓reduceDIte, Nat.zero_lt_succ, Nat.add_sub_cancel, hj', hne,
              ↓reduceIte, zero_add]
          · by_cases heq : j' + 1 = r' + 1
            · have hjeq : j' = r' := by omega
              subst hjeq
              simp only [hj, ↓reduceDIte, Nat.lt_succ_self, ↓reduceIte, add_zero, mul_one]
              have h2 : ∀ z : ZMod 2, z + z = 0 := by intro z; fin_cases z <;> rfl
              exact (h2 _).symm
            · have hnot : ¬ (j' < r' + 1) := by omega
              simp only [hj, ↓reduceDIte, hnot, heq, ↓reduceIte, add_zero, mul_zero]

/-- `toAdjoin` maps `gf2MulX` to multiplication by `AdjoinRoot.root`. -/
theorem toAdjoin_gf2MulX {r : Nat} (hr : 1 ≤ r) (v : GF2 r) :
    toAdjoin (gf2MulX (findIrredTail r) v) =
      AdjoinRoot.root (monicPoly (findIrredTail r)) * toAdjoin v := by
  unfold toAdjoin
  rw [vecToPoly_gf2MulX hr, map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero,
    AdjoinRoot.mk_X]

/-- `toAdjoin` preserves addition (`gf2Add`). -/
theorem toAdjoin_add {r : Nat} (a b : GF2 r) :
    toAdjoin (gf2Add a b) = toAdjoin a + toAdjoin b := by
  unfold toAdjoin gf2Add
  change AdjoinRoot.mk _ (vecToPoly (a + b)) = _
  rw [vecToPoly_add, map_add]

/-- `toAdjoin 0 = 0`. -/
theorem toAdjoin_zero {r : Nat} : toAdjoin (0 : GF2 r) = 0 := by
  unfold toAdjoin
  rw [vecToPoly_zero, map_zero]

/-- `toAdjoin (gf2One r) = 1` for `r ≥ 1`. -/
theorem toAdjoin_one {r : Nat} (hr : 1 ≤ r) : toAdjoin (gf2One r) = 1 := by
  unfold toAdjoin
  have h1 : vecToPoly (gf2One r) = 1 := by
    ext j
    rw [coeff_vecToPoly, coeff_one]
    by_cases hj : j = 0
    · subst hj
      have h0 : 0 < r := by omega
      simp [gf2One, h0]
    · by_cases hlt : j < r <;> simp [gf2One, hj, hlt]
  rw [h1, map_one]

/-- Inductive invariant for `gf2MulAux`: evaluates the partial Horner polynomial in `AdjoinRoot`. -/
private theorem toAdjoin_gf2MulAux {r : Nat} (hr : 1 ≤ r) (a b : GF2 r) :
    ∀ j ≤ r,
      toAdjoin (gf2MulAux (findIrredTail r) a b j) =
        (∑ t ∈ Finset.range j,
          if h : t < r then
            AdjoinRoot.of (monicPoly (findIrredTail r)) (a ⟨r - 1 - t, by omega⟩) *
              AdjoinRoot.root (monicPoly (findIrredTail r)) ^ (j - 1 - t)
          else 0) * toAdjoin b
  | 0, _ => by simp [gf2MulAux, toAdjoin_zero]
  | j + 1, hj => by
      have hjr : j < r := by omega
      have ih := toAdjoin_gf2MulAux hr a b j (by omega)
      simp only [gf2MulAux, hjr, ↓reduceDIte]
      have hscale : ∀ (c : ZMod 2) (u : GF2 r),
          toAdjoin (fun i => c * u i) =
            AdjoinRoot.of (monicPoly (findIrredTail r)) c * toAdjoin u := by
        intro c u
        unfold toAdjoin
        have hp : vecToPoly (fun i => c * u i) = C c * vecToPoly u := by
          ext t
          rw [coeff_vecToPoly, coeff_C_mul, coeff_vecToPoly]
          split_ifs <;> simp
        rw [hp, map_mul]
        rfl
      have hstep :
          toAdjoin (fun i =>
              gf2MulX (findIrredTail r) (gf2MulAux (findIrredTail r) a b j) i +
                a ⟨r - 1 - j, by omega⟩ * b i) =
            toAdjoin (gf2MulX (findIrredTail r) (gf2MulAux (findIrredTail r) a b j)) +
              toAdjoin (fun i => a ⟨r - 1 - j, by omega⟩ * b i) :=
        toAdjoin_add _ _
      rw [hstep, toAdjoin_gf2MulX hr, ih, hscale, Finset.sum_range_succ]
      simp only [hjr, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      rw [add_mul, ← mul_assoc, Finset.mul_sum]
      congr 1
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htj : t < j := Finset.mem_range.mp ht
      have htr : t < r := by omega
      simp only [htr, ↓reduceDIte]
      have hexp : j - t = (j - 1 - t) + 1 := by omega
      rw [hexp, pow_succ']
      ring

/-- `toAdjoin` preserves multiplication (`gf2Mul`). -/
theorem toAdjoin_mul {r : Nat} (hr : 1 ≤ r) (a b : GF2 r) :
    toAdjoin (gf2Mul a b) = toAdjoin a * toAdjoin b := by
  unfold gf2Mul
  rw [toAdjoin_gf2MulAux hr a b r le_rfl]
  congr 1
  have hrew : toAdjoin a =
      ∑ i : Fin r,
        AdjoinRoot.of (monicPoly (findIrredTail r)) (a i) *
          AdjoinRoot.root (monicPoly (findIrredTail r)) ^ i.1 := by
    unfold toAdjoin vecToPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_X]
    rfl
  rw [hrew]
  refine Finset.sum_bij (fun t ht => ⟨r - 1 - t, by have := Finset.mem_range.mp ht; omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 := Finset.mem_range.mp ht₁
    have h2 := Finset.mem_range.mp ht₂
    have hv : r - 1 - t₁ = r - 1 - t₂ := congrArg Fin.val heq
    omega
  · intro i _
    refine ⟨r - 1 - i.1, Finset.mem_range.mpr (by omega), ?_⟩
    apply Fin.ext
    dsimp only
    omega
  · intro t ht
    have htr : t < r := Finset.mem_range.mp ht
    simp [htr]

/-- `toAdjoin` preserves exponentiation (`gf2Pow`). -/
theorem toAdjoin_pow {r : Nat} (hr : 1 ≤ r) (x : GF2 r) :
    ∀ e : Nat, toAdjoin (gf2Pow x e) = (toAdjoin x) ^ e
  | 0 => by simp [gf2Pow, toAdjoin_one hr]
  | e + 1 => by simp [gf2Pow, toAdjoin_mul hr, toAdjoin_pow hr x e, pow_succ']

/-- `toAdjoin` maps `gf2PolyEval a x` to the exact field polynomial evaluation
`∑ j : Fin k, toAdjoin (a j) * (toAdjoin x) ^ j.1`. -/
theorem toAdjoin_polyEval {r k : Nat} (hr : 1 ≤ r) (a : Fin k → GF2 r) (x : GF2 r) :
    toAdjoin (gf2PolyEval a x) =
      ∑ j : Fin k, toAdjoin (a j) * (toAdjoin x) ^ j.1 := by
  have hfold : ∀ (l : List (Fin k)),
      toAdjoin (l.foldr (fun j acc => gf2Add (gf2Mul (a j) (gf2Pow x j.1)) acc) 0) =
        (l.map (fun j => toAdjoin (a j) * (toAdjoin x) ^ j.1)).sum := by
    intro l
    induction l with
    | nil => simp [toAdjoin_zero]
    | cons j js ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, toAdjoin_add,
          toAdjoin_mul hr, toAdjoin_pow hr, ih]
  have hsum : ∀ (m : Nat) (g : Fin m → AdjoinRoot (monicPoly (findIrredTail r))),
      ((List.finRange m).map g).sum = ∑ j : Fin m, g j := fun m => by
    induction m with
    | zero => intro g; simp
    | succ m ih =>
        intro g
        rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.map_map]
        exact congrArg (_ + ·) (ih (fun j => g j.succ))
  unfold gf2PolyEval
  rw [hfold, hsum]

/-- `toAdjoin` is injective for every `r`. -/
theorem toAdjoin_injective {r : Nat} :
    Function.Injective (toAdjoin (r := r)) := by
  intro u v heq
  have hsub : AdjoinRoot.mk (monicPoly (findIrredTail r)) (vecToPoly (u - v)) = 0 := by
    have hdiff : vecToPoly (u - v) = vecToPoly u - vecToPoly v := by
      ext j
      rw [coeff_sub, coeff_vecToPoly, coeff_vecToPoly, coeff_vecToPoly]
      split_ifs <;> simp
    rw [hdiff, map_sub, sub_eq_zero]
    exact heq
  have hdvd : monicPoly (findIrredTail r) ∣ vecToPoly (u - v) :=
    AdjoinRoot.mk_eq_zero.mp hsub
  by_contra hne
  have hnz : vecToPoly (u - v) ≠ 0 := by
    intro h0
    have hsub0 : u - v = 0 := vecToPoly_injective (by rwa [vecToPoly_zero])
    exact hne (sub_eq_zero.mp hsub0)
  have hle := Polynomial.natDegree_le_of_dvd hdvd hnz
  have hlt : (vecToPoly (u - v)).natDegree < r := by
    refine (Polynomial.natDegree_lt_iff_degree_lt hnz).mpr ?_
    refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun j hj => ?_
    rw [coeff_vecToPoly]
    have hnot : ¬ (j < r) := by omega
    simp [hnot]
  rw [monicPoly_natDegree] at hle
  omega

/-- `toAdjoin` is surjective for every `r`. -/
theorem toAdjoin_surjective {r : Nat} :
    Function.Surjective (toAdjoin (r := r)) := by
  intro y
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  let f := monicPoly (findIrredTail r)
  have hfM : f.Monic := monicPoly_monic _
  have hfdeg : f.natDegree = r := monicPoly_natDegree _
  let q := p %ₘ f
  have hq_lt : q = 0 ∨ q.natDegree < r := by
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      have hd : q.degree < f.degree := Polynomial.degree_modByMonic_lt p hfM
      rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hfM.ne_zero] at hd
      have hnat : q.natDegree < f.natDegree := WithBot.coe_lt_coe.mp hd
      omega
  refine ⟨fun i : Fin r => q.coeff i.1, ?_⟩
  unfold toAdjoin
  rw [← eq_vecToPoly_of_natDegree_lt q hq_lt]
  have hdiv := Polynomial.modByMonic_add_div p f
  have hmk : AdjoinRoot.mk f q + AdjoinRoot.mk f (f * (p /ₘ f)) = AdjoinRoot.mk f p := by
    rw [← map_add, hdiv]
  rw [map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
  exact hmk

/-- `toAdjoin` is bijective for every `r`. -/
theorem toAdjoin_bijective {r : Nat} :
    Function.Bijective (toAdjoin (r := r)) :=
  ⟨toAdjoin_injective, toAdjoin_surjective⟩

/-- Generic polynomial evaluation `∑ j : Fin k, a j * x ^ j.1` over an arbitrary field `F`. -/
def polyEvalField {F : Type} [Field F] {k : Nat} (a : Fin k → F) (x : F) : F :=
  ∑ j : Fin k, a j * x ^ j.1

private def evalPolyFieldList {F : Type} [Field F] : List F → F → F
  | [], _ => 0
  | c :: cs, x => c + x * evalPolyFieldList cs x

private def addPolyFieldList {F : Type} [Field F] : List F → List F → List F
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addPolyFieldList xs ys

private theorem evalPolyFieldList_add {F : Type} [Field F] (xs ys : List F) (x : F) :
    evalPolyFieldList (addPolyFieldList xs ys) x =
      evalPolyFieldList xs x + evalPolyFieldList ys x := by
  induction xs generalizing ys with
  | nil => simp [addPolyFieldList, evalPolyFieldList]
  | cons a as ih =>
      cases ys with
      | nil => simp [addPolyFieldList, evalPolyFieldList]
      | cons b bs =>
          simp only [addPolyFieldList, evalPolyFieldList, ih bs]
          ring

private theorem length_addPolyFieldList {F : Type} [Field F] (xs ys : List F) :
    (addPolyFieldList xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addPolyFieldList]
  | cons a as ih =>
      cases ys with
      | nil => simp [addPolyFieldList]
      | cons b bs =>
          simp only [addPolyFieldList, List.length_cons]
          have := ih bs
          omega

private def scalePolyFieldList {F : Type} [Field F] (s : F) (cs : List F) : List F :=
  cs.map (s * ·)

private theorem evalPolyFieldList_scale {F : Type} [Field F] (s : F) (cs : List F) (x : F) :
    evalPolyFieldList (scalePolyFieldList s cs) x = s * evalPolyFieldList cs x := by
  induction cs with
  | nil => simp [scalePolyFieldList, evalPolyFieldList]
  | cons c cs' ih =>
      simp only [scalePolyFieldList, List.map_cons, evalPolyFieldList]
      rw [show (cs'.map (s * ·)) = scalePolyFieldList s cs' from rfl, ih]
      ring

private def mulXSubFieldList {F : Type} [Field F] (r : F) (cs : List F) : List F :=
  addPolyFieldList (0 :: cs) (scalePolyFieldList (-r) cs)

private theorem evalPolyFieldList_mulXSub {F : Type} [Field F] (r : F) (cs : List F) (x : F) :
    evalPolyFieldList (mulXSubFieldList r cs) x = (x - r) * evalPolyFieldList cs x := by
  unfold mulXSubFieldList
  rw [evalPolyFieldList_add, evalPolyFieldList, evalPolyFieldList_scale]
  ring

private theorem length_mulXSubFieldList {F : Type} [Field F] (r : F) (cs : List F) :
    (mulXSubFieldList r cs).length ≤ cs.length + 1 := by
  unfold mulXSubFieldList
  have h1 := length_addPolyFieldList (0 :: cs) (scalePolyFieldList (-r) cs)
  have h2 : (scalePolyFieldList (-r) cs).length = cs.length := by simp [scalePolyFieldList]
  rw [List.length_cons, h2] at h1
  omega

private def polyProdFieldList {F : Type} [Field F] : List F → List F
  | [] => [1]
  | r :: rs => mulXSubFieldList r (polyProdFieldList rs)

private theorem length_polyProdFieldList {F : Type} [Field F] (rs : List F) :
    (polyProdFieldList rs).length ≤ rs.length + 1 := by
  induction rs with
  | nil => simp [polyProdFieldList]
  | cons r rs' ih =>
      dsimp only [polyProdFieldList]
      have h := length_mulXSubFieldList r (polyProdFieldList rs')
      simp only [List.length_cons]
      omega

private theorem evalPolyFieldList_polyProd {F : Type} [Field F] (rs : List F) (x : F) :
    evalPolyFieldList (polyProdFieldList rs) x = (rs.map (fun r => x - r)).prod := by
  induction rs with
  | nil => simp [polyProdFieldList, evalPolyFieldList]
  | cons r rs' ih =>
      simp only [polyProdFieldList, evalPolyFieldList_mulXSub, ih, List.map_cons, List.prod_cons]

private theorem evalPolyFieldList_eq_polyEvalField {F : Type} [Field F] {k : Nat} (cs : List F)
    (hlen : cs.length ≤ k) (x : F) :
    polyEvalField (fun j : Fin k => cs.getD j.1 0) x = evalPolyFieldList cs x := by
  induction cs generalizing k with
  | nil => simp [polyEvalField, evalPolyFieldList]
  | cons c cs' ih =>
      cases k with
      | zero => simp at hlen
      | succ k' =>
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
          unfold polyEvalField
          rw [Fin.sum_univ_succ]
          simp only [List.getD_cons_zero, Fin.val_zero, pow_zero, mul_one,
            Fin.val_succ, List.getD_cons_succ, pow_succ']
          have hfac : (∑ i : Fin k', cs'.getD i.1 0 * (x * x ^ i.1)) =
              x * polyEvalField (fun i : Fin k' => cs'.getD i.1 0) x := by
            unfold polyEvalField
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hfac, ih hlen]
          rfl

/-- Surjectivity of degree-`< k` polynomial evaluation over any field `F` on `s ≤ k` distinct
points via explicit Lagrange interpolation. -/
theorem polyEvalField_surjective_on_tuples {F : Type} [Field F] [DecidableEq F] {k s : Nat}
    (hs : s ≤ k) (u : Fin s → F) (hu : Function.Injective u) (v : Fin s → F) :
    ∃ a : Fin k → F, ∀ i : Fin s, polyEvalField a (u i) = v i := by
  let L : Fin s → List F := fun i =>
    let rs := ((List.finRange s).filter (fun j => decide (j ≠ i))).map u
    let prod := polyProdFieldList rs
    scalePolyFieldList (v i * (evalPolyFieldList prod (u i))⁻¹) prod
  have hL_len : ∀ i : Fin s, (L i).length ≤ s := by
    intro i
    dsimp only [L, scalePolyFieldList]
    rw [List.length_map]
    have hp := length_polyProdFieldList (((List.finRange s).filter (fun j => decide (j ≠ i))).map u)
    rw [List.length_map] at hp
    have hflt : ((List.finRange s).filter (fun j => decide (j ≠ i))).length < s := by
      have hmem : i ∈ List.finRange s := List.mem_finRange i
      have hsub := List.length_filter_le (fun j => decide (j ≠ i)) (List.finRange s)
      have hne : ((List.finRange s).filter (fun j => decide (j ≠ i))) ≠ List.finRange s := by
        intro heq
        have hi : i ∈ (List.finRange s).filter (fun j => decide (j ≠ i)) := by rw [heq]; exact hmem
        simp at hi
      have hlt : ((List.finRange s).filter (fun j => decide (j ≠ i))).length ≠
          (List.finRange s).length := by
        intro hlen
        exact hne (List.Sublist.eq_of_length List.filter_sublist hlen)
      rw [List.length_finRange] at hsub hlt
      omega
    omega
  have hL_eval : ∀ i j : Fin s, evalPolyFieldList (L i) (u j) = if j = i then v i else 0 := by
    intro i j
    dsimp only [L]
    rw [evalPolyFieldList_scale, evalPolyFieldList_polyProd]
    set rs := ((List.finRange s).filter (fun j' => decide (j' ≠ i))).map u
    have hnin : u i ∉ rs := by
      intro hm
      obtain ⟨j', hj', heq⟩ := List.mem_map.mp hm
      have hji : j' ≠ i := by simpa using (List.mem_filter.mp hj').2
      exact hji (hu heq)
    have hne0 : (rs.map (fun r => u i - r)).prod ≠ 0 := by
      intro h0
      obtain ⟨r, hr, hsub⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
      exact hnin (sub_eq_zero.mp hsub ▸ hr)
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, evalPolyFieldList_polyProd]
      rw [mul_assoc, inv_mul_cancel₀ hne0, mul_one]
    · have hjmem : u j ∈ rs :=
        List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hji]⟩, rfl⟩
      have hzero : (rs.map (fun r => u j - r)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨u j, hjmem, sub_self (u j)⟩)
      simp only [hji, ↓reduceIte, evalPolyFieldList_polyProd, hzero, mul_zero]
  let total : List F := (List.finRange s).foldr (fun i acc => addPolyFieldList (L i) acc) []
  have hsum_finRange : ∀ (m : Nat) (g : Fin m → F), ((List.finRange m).map g).sum = ∑ i : Fin m, g i :=
    fun m => by
      induction m with
      | zero => intro g; simp
      | succ m ih =>
          intro g
          rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.map_map]
          exact congrArg (_ + ·) (ih (fun i => g i.succ))
  have htotal_eval : ∀ x : F, evalPolyFieldList total x = ∑ i : Fin s, evalPolyFieldList (L i) x := by
    intro x
    have hgen : ∀ (xs : List (Fin s)),
        evalPolyFieldList (xs.foldr (fun i acc => addPolyFieldList (L i) acc) []) x =
          (xs.map (fun i => evalPolyFieldList (L i) x)).sum := fun xs => by
      induction xs with
      | nil => simp [evalPolyFieldList]
      | cons i xs ih =>
          simp only [List.foldr_cons, evalPolyFieldList_add, ih, List.map_cons, List.sum_cons]
    dsimp only [total]
    rw [hgen, hsum_finRange]
  have htotal_len : total.length ≤ s := by
    have hgen : ∀ (xs : List (Fin s)),
        (xs.foldr (fun i acc => addPolyFieldList (L i) acc) []).length ≤ s := fun xs => by
      induction xs with
      | nil => simp
      | cons i xs ih =>
          simp only [List.foldr_cons]
          exact le_trans (length_addPolyFieldList _ _) (max_le (hL_len i) ih)
    exact hgen (List.finRange s)
  refine ⟨fun j : Fin k => total.getD j.1 0, fun i => ?_⟩
  rw [evalPolyFieldList_eq_polyEvalField total (le_trans htotal_len hs), htotal_eval]
  have hterm : ∀ j : Fin s, evalPolyFieldList (L j) (u i) = if i = j then v j else 0 :=
    fun j => hL_eval j i
  simp_rw [hterm]
  rw [Finset.sum_ite_eq Finset.univ i v]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- **Exact `k`-Wise Uniformity of `gf2PolyEval` over `GF(2^r)`:**
For any `r ≥ 1` and `n ≤ 2 ^ r`, evaluating a uniformly random degree-`< k` polynomial over `GF2 r`
at the `n` distinct elements `natToZ2Vec r 0, ..., natToZ2Vec r (n - 1)` yields an exact `k`-wise
uniform distribution on `Fin n → GF2 r`. -/
theorem gf2PolyEval_kWiseUniform {n k r : Nat} (hr : 1 ≤ r) (hn : n ≤ 2 ^ r) :
    IsKWiseUniformVal k
      (mapDist (fun a : Fin k → GF2 r => fun i : Fin n => gf2PolyEval a (natToZ2Vec r i.1))
        (unifDist (Fin k → GF2 r))) := by
  intro s hs idx hinj
  rw [mapDist_comp]
  let f := monicPoly (findIrredTail r)
  have hirr : Irreducible f := monicPoly_findIrredTail_irreducible hr
  have : Fact (Irreducible f) := ⟨hirr⟩
  let e : GF2 r ≃ AdjoinRoot f := Equiv.ofBijective toAdjoin toAdjoin_bijective
  let φ : (Fin k → GF2 r) → (Fin s → GF2 r) :=
    fun a j => gf2PolyEval a (natToZ2Vec r (idx j).1)
  have hadd : ∀ a b : Fin k → GF2 r, φ (a + b) = φ a + φ b := by
    intro a b
    funext j
    apply toAdjoin_injective
    have h1 : toAdjoin ((φ a + φ b) j) = toAdjoin (φ a j) + toAdjoin (φ b j) := by
      change toAdjoin (gf2Add (φ a j) (φ b j)) = _
      exact toAdjoin_add _ _
    rw [h1]
    dsimp only [φ]
    rw [toAdjoin_polyEval hr, toAdjoin_polyEval hr, toAdjoin_polyEval hr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have ha : toAdjoin ((a + b) t) = toAdjoin (a t) + toAdjoin (b t) := by
      change toAdjoin (gf2Add (a t) (b t)) = _
      exact toAdjoin_add _ _
    rw [ha, add_mul]
  have hsurj : ∀ v : Fin s → GF2 r, ∃ a : Fin k → GF2 r, φ a = v := by
    intro v
    let u : Fin s → AdjoinRoot f := fun j => toAdjoin (natToZ2Vec r (idx j).1)
    have hu : Function.Injective u := by
      intro j₁ j₂ heq
      have hv := toAdjoin_injective heq
      have h1 : (idx j₁).1 < 2 ^ r := lt_of_lt_of_le (idx j₁).isLt hn
      have h2 : (idx j₂).1 < 2 ^ r := lt_of_lt_of_le (idx j₂).isLt hn
      have hval : (idx j₁).1 = (idx j₂).1 := by
        calc
          (idx j₁).1 = z2VecToNat (natToZ2Vec r (idx j₁).1) := (z2VecToNat_natToZ2Vec h1).symm
          _ = z2VecToNat (natToZ2Vec r (idx j₂).1) := congrArg z2VecToNat hv
          _ = (idx j₂).1 := z2VecToNat_natToZ2Vec h2
      exact hinj (Fin.ext hval)
    classical
    obtain ⟨a', ha'⟩ := polyEvalField_surjective_on_tuples hs u hu (fun j => toAdjoin (v j))
    refine ⟨fun t => e.symm (a' t), funext fun j => ?_⟩
    apply toAdjoin_injective
    rw [toAdjoin_polyEval hr]
    have hrew : (∑ t : Fin k, toAdjoin (e.symm (a' t)) * u j ^ t.1) = polyEvalField a' (u j) := by
      unfold polyEvalField
      refine Finset.sum_congr rfl fun t _ => ?_
      have he : toAdjoin (e.symm (a' t)) = a' t := e.apply_symm_apply (a' t)
      rw [he]
    exact hrew.trans (ha' j)
  let kerCard : Nat := (Finset.univ.filter (fun a : Fin k → GF2 r => φ a = 0)).card
  refine mapDist_unif_of_regular φ kerCard fun v => ?_
  obtain ⟨a₀, ha₀⟩ := hsurj v
  refine Finset.card_bij (fun a _ => a - a₀) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have hsub : φ (a - a₀) + φ a₀ = φ a := by rw [← hadd (a - a₀) a₀, sub_add_cancel]
    rw [ha, ha₀] at hsub
    exact add_right_cancel (by rwa [zero_add])
  · intro a₁ _ a₂ _ heq
    exact sub_left_inj.mp heq
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine ⟨a + a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right a a₀⟩
    rw [hadd, ha, ha₀, zero_add]

/-- Minimal binary field extension degree `r = max 1 (Nat.clog 2 n)` ensuring `1 ≤ r` and
`n ≤ 2 ^ r`. -/
def gf2FieldDeg (n : Nat) : Nat :=
  max 1 (Nat.clog 2 n)

/-- `1 ≤ gf2FieldDeg n`. -/
theorem one_le_gf2FieldDeg (n : Nat) : 1 ≤ gf2FieldDeg n :=
  le_max_left 1 _

/-- `n ≤ 2 ^ gf2FieldDeg n`. -/
theorem le_two_pow_gf2FieldDeg (n : Nat) : n ≤ 2 ^ gf2FieldDeg n := by
  calc
    n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
    _ ≤ 2 ^ gf2FieldDeg n := Nat.pow_le_pow_right (by omega) (le_max_right 1 _)

/-- Extract the constant-term bit of a `GF2 r` element (`r ≥ 1`) as a `Bool`. -/
def gf2Lsb {r : Nat} (hr : 1 ≤ r) (v : GF2 r) : Bool :=
  decide (v ⟨0, hr⟩ = 1)

/-- `gf2Lsb hr` pushes `unifDist (GF2 r)` onto exact `unifDist Bool`. -/
theorem mapDist_gf2Lsb_unif {r : Nat} (hr : 1 ≤ r) :
    mapDist (gf2Lsb hr) (unifDist (GF2 r)) = unifDist Bool := by
  refine mapDist_unif_of_regular (gf2Lsb hr) (2 ^ (r - 1)) fun b => ?_
  cases r with
  | zero => omega
  | succ r' =>
      let e : {v : GF2 (r' + 1) // gf2Lsb hr v = b} ≃ (Fin r' → ZMod 2) :=
        { toFun := fun ⟨v, _⟩ j => v j.succ
          invFun := fun w =>
            ⟨Fin.cons (α := fun _ => ZMod 2) (if b then 1 else 0) w, by
              cases b <;> simp [gf2Lsb]⟩
          left_inv := fun ⟨v, hv⟩ => by
            apply Subtype.ext
            funext i
            refine Fin.cases ?_ (fun _ => rfl) i
            dsimp only [Fin.cons_zero]
            have h01 : v 0 = 0 ∨ v 0 = 1 := by
              have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
              exact h (v 0)
            cases b <;> rcases h01 with h0 | h1
            · simp [h0]
            · simp [gf2Lsb, h1] at hv
            · simp [gf2Lsb, h0] at hv
            · simp [h1]
          right_inv := fun w => by funext j; rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card 2,
        Fintype.card_fin, Nat.add_sub_cancel]

/-- Extract the low `b` bits of a `GF2 r` element (`b ≤ r`) as an element of `Fin (2 ^ b)`. -/
def gf2PrefixFin {r b : Nat} (hb : b ≤ r) (v : GF2 r) : Fin (2 ^ b) :=
  ⟨z2VecToNat (fun j : Fin b => v ⟨j.1, lt_of_lt_of_le j.isLt hb⟩), z2VecToNat_lt _⟩

/-- `gf2PrefixFin hb` pushes `unifDist (GF2 r)` onto exact `unifDist (Fin (2 ^ b))`. -/
theorem mapDist_gf2PrefixFin_unif {r b : Nat} (hb : b ≤ r) :
    mapDist (gf2PrefixFin hb) (unifDist (GF2 r)) = unifDist (Fin (2 ^ b)) := by
  refine mapDist_unif_of_regular (gf2PrefixFin hb) (2 ^ (r - b)) fun y => ?_
  let e : {v : GF2 r // gf2PrefixFin hb v = y} ≃ (Fin (r - b) → ZMod 2) :=
    { toFun := fun ⟨v, _⟩ j => v ⟨b + j.1, by omega⟩
      invFun := fun w =>
        ⟨fun i =>
          if h : i.1 < b then natToZ2Vec b y.1 ⟨i.1, h⟩
          else w ⟨i.1 - b, by omega⟩, by
          apply Fin.ext
          dsimp only [gf2PrefixFin]
          have hfun : (fun j : Fin b =>
              if h : j.1 < b then natToZ2Vec b y.1 ⟨j.1, h⟩
              else w ⟨j.1 - b, by omega⟩) = natToZ2Vec b y.1 := by
            funext j
            simp [j.isLt]
          rw [hfun, z2VecToNat_natToZ2Vec y.isLt]⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        funext i
        by_cases h : i.1 < b
        · simp only [h, ↓reduceDIte]
          have hval : z2VecToNat (fun j : Fin b => v ⟨j.1, lt_of_lt_of_le j.isLt hb⟩) = y.1 :=
            congrArg Fin.val hv
          have hvec := natToZ2Vec_z2VecToNat (fun j : Fin b => v ⟨j.1, lt_of_lt_of_le j.isLt hb⟩)
          rw [hval] at hvec
          exact congrFun hvec ⟨i.1, h⟩
        · simp only [h, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp only
          omega
      right_inv := fun w => by
        funext j
        have hnot : ¬ (b + j.1 < b) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp only
        omega }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]

/-- Computable exact `k`-wise uniform Boolean generator over `{0, 1}^n` using `GF(2^r)` polynomial
evaluation (`r = gf2FieldDeg n = max 1 (Nat.clog 2 n)`), consuming `k * r` seed bits. -/
def polyKWiseBoolGen (n k : Nat) (a : Fin k → GF2 (gf2FieldDeg n)) : Fin n → Bool :=
  fun i => gf2Lsb (one_le_gf2FieldDeg n) (gf2PolyEval a (natToZ2Vec (gf2FieldDeg n) i.1))

/-- Output distribution of `polyKWiseBoolGen n k`. -/
def polyKWiseBoolDist (n k : Nat) : Dist (Fin n → Bool) :=
  mapDist (polyKWiseBoolGen n k) (unifDist (Fin k → GF2 (gf2FieldDeg n)))

/-- Exact `k`-wise uniformity of `polyKWiseBoolDist n k` over `{0, 1}^n` (zero error!). -/
theorem polyKWiseBoolGen_isKWiseUniform (n k : Nat) :
    IsKWiseUniform k (polyKWiseBoolDist n k) := by
  have hcomp :
      polyKWiseBoolDist n k =
        mapDist (fun x : Fin n → GF2 (gf2FieldDeg n) =>
            fun i : Fin n => gf2Lsb (one_le_gf2FieldDeg n) (x i))
          (mapDist (fun a : Fin k → GF2 (gf2FieldDeg n) =>
              fun i : Fin n => gf2PolyEval a (natToZ2Vec (gf2FieldDeg n) i.1))
            (unifDist (Fin k → GF2 (gf2FieldDeg n)))) := by
    rw [mapDist_comp]
    rfl
  rw [hcomp]
  exact isKWiseUniformVal_map_coord
    (gf2PolyEval_kWiseUniform (one_le_gf2FieldDeg n) (le_two_pow_gf2FieldDeg n))
    (gf2Lsb (one_le_gf2FieldDeg n))
    (mapDist_gf2Lsb_unif (one_le_gf2FieldDeg n))

/-- Bundled `KWiseDist n k` produced by `polyKWiseBoolGen n k`. -/
def polyKWiseBoolKWiseDist (n k : Nat) : KWiseDist n k :=
  ⟨polyKWiseBoolDist n k, polyKWiseBoolGen_isKWiseUniform n k⟩

/-- Field degree for `polyKWiseBlockHash n k b`: `max b (gf2FieldDeg n)`. -/
def blockHashDeg (n b : Nat) : Nat :=
  max b (gf2FieldDeg n)

/-- Computable exact `k`-wise uniform hash `Fin n → Fin (2 ^ b)` using `GF(2^r)` polynomial
evaluation (`r = max b (gf2FieldDeg n)`), consuming `k * r` seed bits. -/
def polyKWiseBlockHash (n k b : Nat) (a : Fin k → GF2 (blockHashDeg n b)) :
    Fin n → Fin (2 ^ b) :=
  fun i => gf2PrefixFin (le_max_left b (gf2FieldDeg n))
    (gf2PolyEval a (natToZ2Vec (blockHashDeg n b) i.1))

/-- Output distribution of `polyKWiseBlockHash n k b`. -/
def polyKWiseBlockHashDist (n k b : Nat) : Dist (Fin n → Fin (2 ^ b)) :=
  mapDist (polyKWiseBlockHash n k b) (unifDist (Fin k → GF2 (blockHashDeg n b)))

/-- Exact `k`-wise uniformity of `polyKWiseBlockHashDist n k b` on `Fin n → Fin (2 ^ b)`. -/
theorem polyKWiseBlockHash_isKWiseUniform (n k b : Nat) :
    IsKWiseUniformVal k (polyKWiseBlockHashDist n k b) := by
  have hr : 1 ≤ blockHashDeg n b := le_trans (one_le_gf2FieldDeg n) (le_max_right b _)
  have hn : n ≤ 2 ^ blockHashDeg n b :=
    le_trans (le_two_pow_gf2FieldDeg n)
      (Nat.pow_le_pow_right (by omega) (le_max_right b _))
  have hcomp :
      polyKWiseBlockHashDist n k b =
        mapDist (fun x : Fin n → GF2 (blockHashDeg n b) =>
            fun i : Fin n => gf2PrefixFin (le_max_left b (gf2FieldDeg n)) (x i))
          (mapDist (fun a : Fin k → GF2 (blockHashDeg n b) =>
              fun i : Fin n => gf2PolyEval a (natToZ2Vec (blockHashDeg n b) i.1))
            (unifDist (Fin k → GF2 (blockHashDeg n b)))) := by
    rw [mapDist_comp]
    rfl
  rw [hcomp]
  exact isKWiseUniformVal_map_coord
    (gf2PolyEval_kWiseUniform hr hn)
    (gf2PrefixFin (le_max_left b (gf2FieldDeg n)))
    (mapDist_gf2PrefixFin_unif (le_max_left b (gf2FieldDeg n)))

end BinaryFieldKWise

/-! ## Section 4: Decision Trees and Exact `k`-Wise Fooling Theorem -/

section DecisionTreeFooling

/-- Binary decision tree over `n` Boolean variables (`lo` = `false` branch, `hi` = `true` branch). -/
inductive AWDT (n : Nat) : Type
  | leaf (b : Bool) : AWDT n
  | branch (v : Fin n) (lo hi : AWDT n) : AWDT n
  deriving DecidableEq

/-- Evaluate an `AWDT n` on assignment `x : Fin n → Bool`. -/
def AWDT.eval {n : Nat} : AWDT n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .branch v lo hi, x => if x v then hi.eval x else lo.eval x

/-- Depth (maximum root-to-leaf query length) of an `AWDT n`. -/
def AWDT.depth {n : Nat} : AWDT n → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Negate all leaf outputs of an `AWDT n`. -/
def AWDT.neg {n : Nat} : AWDT n → AWDT n
  | .leaf b => .leaf (!b)
  | .branch v lo hi => .branch v lo.neg hi.neg

/-- `AWDT.neg` negates the evaluated Boolean output. -/
theorem AWDT.eval_neg {n : Nat} : ∀ (T : AWDT n) (x : Fin n → Bool),
    T.neg.eval x = !(T.eval x)
  | .leaf _, _ => rfl
  | .branch v lo hi, x => by
      simp only [AWDT.neg, AWDT.eval]
      cases x v <;> simp [AWDT.eval_neg]

/-- `AWDT.neg` preserves depth. -/
theorem AWDT.depth_neg {n : Nat} : ∀ T : AWDT n, T.neg.depth = T.depth
  | .leaf _ => rfl
  | .branch _ lo hi => by simp [AWDT.neg, AWDT.depth, AWDT.depth_neg lo, AWDT.depth_neg hi]

/-- Exact rational `{0, 1}` indicator of a `Bool`. -/
def boolToRat (b : Bool) : ℚ :=
  if b then 1 else 0

/-- Expectation of `boolToRat ∘ E` equals `probEvent D E`. -/
theorem expect_boolToRat_eq_probEvent {α : Type} [Fintype α] (D : Dist α) (E : α → Bool) :
    expect D (fun x => boolToRat (E x)) = probEvent D E := by
  unfold expect probEvent boolToRat
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : E x <;> simp [h]

/-- Linearity of `expect` under pointwise addition. -/
theorem expect_add {α : Type} [Fintype α] (D : Dist α) (f g : α → ℚ) :
    expect D (fun x => f x + g x) = expect D f + expect D g := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- **Exact `k`-Wise Expectation Equality for `k`-Juntas (Arbitrary Alphabet `α`):**
If `D` is `k`-wise uniform on `Fin n → α` and `f : (Fin n → α) → ℚ` depends only on a coordinate
subset `S` of cardinality `≤ k`, then `expect D f = expect (unifDist (Fin n → α)) f`. -/
theorem kWiseVal_expect_eq_of_dependsOn {n k : Nat} {α : Type}
    [Fintype α] [Nonempty α] [DecidableEq α]
    {D : Dist (Fin n → α)} (hD : IsKWiseUniformVal k D)
    (S : Finset (Fin n)) (hS : S.card ≤ k)
    (f : (Fin n → α) → ℚ)
    (hdep : ∀ x y : Fin n → α, (∀ i ∈ S, x i = y i) → f x = f y) :
    expect D f = expect (unifDist (Fin n → α)) f := by
  let l : List (Fin n) := S.sort (· ≤ ·)
  have hl_nodup : l.Nodup := S.sort_nodup (· ≤ ·)
  have hl_len : l.length = S.card := S.length_sort (· ≤ ·)
  have hl_le : l.length ≤ k := hl_len ▸ hS
  let idx : Fin l.length → Fin n := fun t => l[t]
  have hinj : Function.Injective idx := fun t₁ t₂ heq =>
    Fin.ext (hl_nodup.getElem_inj_iff.mp heq)
  let a₀ : α := Classical.arbitrary α
  let lift : (Fin l.length → α) → (Fin n → α) := fun y i =>
    if h : i ∈ S then
      let t := Classical.choose (List.mem_iff_getElem.mp ((S.mem_sort (· ≤ ·)).mpr h))
      y ⟨t, (Classical.choose_spec (List.mem_iff_getElem.mp ((S.mem_sort (· ≤ ·)).mpr h))).1⟩
    else a₀
  have hfac : ∀ x : Fin n → α, f x = f (lift (projCoords idx x)) := by
    intro x
    apply hdep
    intro i hi
    simp only [lift, hi, ↓reduceDIte, projCoords, idx]
    have hspec := (Classical.choose_spec (List.mem_iff_getElem.mp ((S.mem_sort (· ≤ ·)).mpr hi))).2
    exact congrArg x hspec.symm
  have hDproj := hD l.length hl_le idx hinj
  have hUproj := unifDist_isKWiseUniformVal (n := n) (k := k) (α := α) l.length hl_le idx hinj
  calc
    expect D f = expect D (fun x => f (lift (projCoords idx x))) := by
          unfold expect
          refine Finset.sum_congr rfl fun x _ => by rw [hfac x]
    _ = expect (mapDist (projCoords idx) D) (fun y => f (lift y)) :=
          (expect_mapDist (projCoords idx) D (fun y => f (lift y))).symm
    _ = expect (mapDist (projCoords idx) (unifDist (Fin n → α))) (fun y => f (lift y)) := by
          rw [hDproj, hUproj]
    _ = expect (unifDist (Fin n → α)) (fun x => f (lift (projCoords idx x))) :=
          expect_mapDist (projCoords idx) (unifDist (Fin n → α)) (fun y => f (lift y))
    _ = expect (unifDist (Fin n → α)) f := by
          unfold expect
          refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [← hfac x]

/-- Boolean specialization of `kWiseVal_expect_eq_of_dependsOn`. -/
theorem kWise_expect_eq_of_dependsOn {n k : Nat} {D : Dist (Fin n → Bool)}
    (hD : IsKWiseUniform k D) (S : Finset (Fin n)) (hS : S.card ≤ k)
    (f : (Fin n → Bool) → ℚ)
    (hdep : ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → f x = f y) :
    expect D f = expect (unifDist (Fin n → Bool)) f :=
  kWiseVal_expect_eq_of_dependsOn hD S hS f hdep

/-- Path constraint predicate: checks whether `z : Fin n → Bool` satisfies every `(v, b)` pair in
`ps`. -/
def pathMatches {n : Nat} (ps : List (Fin n × Bool)) (z : Fin n → Bool) : Bool :=
  ps.all (fun p => decide (z p.1 = p.2))

private theorem kWiseVal_fools_shallow_dt_aux {n k : Nat} {α : Type}
    [Fintype α] [Nonempty α] [DecidableEq α]
    {D : Dist (Fin n → α)} (hD : IsKWiseUniformVal k D) (g : α → Bool) :
    ∀ (T : AWDT n) (ps : List (Fin n × Bool)),
      ps.length + T.depth ≤ k →
      expect D (fun x => boolToRat (pathMatches ps (fun i => g (x i)) &&
          T.eval (fun i => g (x i)))) =
        expect (unifDist (Fin n → α)) (fun x => boolToRat (pathMatches ps (fun i => g (x i)) &&
          T.eval (fun i => g (x i))))
  | .leaf false, ps, _ => by
      simp [AWDT.eval, boolToRat, expect]
  | .leaf true, ps, hlen => by
      simp only [AWDT.depth, add_zero] at hlen
      simp only [AWDT.eval, Bool.and_true]
      let S : Finset (Fin n) := (ps.map Prod.fst).toFinset
      have hS : S.card ≤ k := by
        calc
          S.card ≤ (ps.map Prod.fst).length := List.toFinset_card_le _
          _ = ps.length := List.length_map _
          _ ≤ k := hlen
      refine kWiseVal_expect_eq_of_dependsOn hD S hS _ fun x y hxy => ?_
      congr 1
      unfold pathMatches
      have hall : ∀ p ∈ ps, decide (g (x p.1) = p.2) = decide (g (y p.1) = p.2) := by
        intro p hp
        have hmem : p.1 ∈ S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
        rw [hxy p.1 hmem]
      by_cases h1 : ps.all (fun p => decide (g (x p.1) = p.2)) = true
      · have h2 : ps.all (fun p => decide (g (y p.1) = p.2)) = true :=
          List.all_eq_true.mpr fun p hp => by rw [← hall p hp]; exact List.all_eq_true.mp h1 p hp
        rw [h1, h2]
      · have h1f : ps.all (fun p => decide (g (x p.1) = p.2)) = false :=
          Bool.eq_false_iff.mpr h1
        have h2f : ps.all (fun p => decide (g (y p.1) = p.2)) = false := by
          by_contra h2t
          have h2' : ps.all (fun p => decide (g (y p.1) = p.2)) = true := by
            cases h : ps.all (fun p => decide (g (y p.1) = p.2)) <;> simp_all
          have h1t : ps.all (fun p => decide (g (x p.1) = p.2)) = true :=
            List.all_eq_true.mpr fun p hp => by rw [hall p hp]; exact List.all_eq_true.mp h2' p hp
          exact h1 h1t
        rw [h1f, h2f]
  | .branch v lo hi, ps, hlen => by
      simp only [AWDT.depth] at hlen
      have hlo : ((v, false) :: ps).length + lo.depth ≤ k := by simp; omega
      have hhi : ((v, true) :: ps).length + hi.depth ≤ k := by simp; omega
      have hsplit : ∀ (z : Fin n → Bool),
          boolToRat (pathMatches ps z && (AWDT.branch v lo hi).eval z) =
            boolToRat (pathMatches ((v, false) :: ps) z && lo.eval z) +
              boolToRat (pathMatches ((v, true) :: ps) z && hi.eval z) := by
        intro z
        simp only [AWDT.eval, pathMatches, List.all_cons]
        cases hzv : z v <;> cases pathMatches ps z <;> cases lo.eval z <;> cases hi.eval z <;>
          simp [boolToRat]
      have h1 := kWiseVal_fools_shallow_dt_aux hD g lo ((v, false) :: ps) hlo
      have h2 := kWiseVal_fools_shallow_dt_aux hD g hi ((v, true) :: ps) hhi
      have hLHS :
          expect D (fun x => boolToRat (pathMatches ps (fun i => g (x i)) &&
              (AWDT.branch v lo hi).eval (fun i => g (x i)))) =
            expect D (fun x => boolToRat (pathMatches ((v, false) :: ps) (fun i => g (x i)) &&
                lo.eval (fun i => g (x i)))) +
              expect D (fun x => boolToRat (pathMatches ((v, true) :: ps) (fun i => g (x i)) &&
                hi.eval (fun i => g (x i)))) := by
        rw [← expect_add]
        unfold expect
        refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [hsplit]
      have hRHS :
          expect (unifDist (Fin n → α)) (fun x => boolToRat (pathMatches ps (fun i => g (x i)) &&
              (AWDT.branch v lo hi).eval (fun i => g (x i)))) =
            expect (unifDist (Fin n → α))
                (fun x => boolToRat (pathMatches ((v, false) :: ps) (fun i => g (x i)) &&
                  lo.eval (fun i => g (x i)))) +
              expect (unifDist (Fin n → α))
                (fun x => boolToRat (pathMatches ((v, true) :: ps) (fun i => g (x i)) &&
                  hi.eval (fun i => g (x i)))) := by
        rw [← expect_add]
        unfold expect
        refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [hsplit]
      rw [hLHS, hRHS, h1, h2]

/-- **Exact `k`-Wise Decision-Tree Fooling Theorem (Arbitrary Alphabet `α`):**
For any `k`-wise uniform `D` on `Fin n → α`, any coordinatewise Boolean map `g : α → Bool`, and
any decision tree `T : AWDT n` of depth `≤ k`, `D` fools `T ∘ (g ∘ ·)` with **EXACT ZERO ERROR**. -/
theorem kWiseVal_fools_shallow_dt {n k : Nat} {α : Type}
    [Fintype α] [Nonempty α] [DecidableEq α]
    {D : Dist (Fin n → α)} (hD : IsKWiseUniformVal k D) (g : α → Bool)
    (T : AWDT n) (hT : T.depth ≤ k) :
    probEvent D (fun x => T.eval (fun i => g (x i))) =
      probEvent (unifDist (Fin n → α)) (fun x => T.eval (fun i => g (x i))) := by
  have h := kWiseVal_fools_shallow_dt_aux hD g T [] (by simpa using hT)
  simp only [pathMatches, List.all_nil, Bool.true_and] at h
  rw [← expect_boolToRat_eq_probEvent, ← expect_boolToRat_eq_probEvent]
  exact h

/-- **Exact `k`-Wise Decision-Tree Fooling Theorem (`{0, 1}^n`):**
Every `k`-wise uniform Boolean distribution `D` on `{0, 1}^n` has exact zero bias
(`probEvent D T.eval = probEvent (unifDist (Fin n → Bool)) T.eval`) on every decision tree `T` of
depth `≤ k`. -/
theorem kWise_fools_shallow_dt {n k : Nat} {D : Dist (Fin n → Bool)}
    (hD : IsKWiseUniform k D) (T : AWDT n) (hT : T.depth ≤ k) :
    probEvent D T.eval = probEvent (unifDist (Fin n → Bool)) T.eval :=
  kWiseVal_fools_shallow_dt hD id T hT

end DecisionTreeFooling

/-! ## Section 5: Pseudorandom Restrictions and Block-Hybrid Composition -/

section PseudorandomRestrictions

/-- Partial restriction on `n` Boolean variables: `none` = live (`*`), `some b` = fixed to `b`. -/
abbrev AWRestrict (n : Nat) := Fin n → Option Bool

/-- Complete a partial restriction `ρ` with a full Boolean assignment `x` on live variables. -/
def applyRestrict {n : Nat} (ρ : AWRestrict n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => (ρ i).getD (x i)

/-- Compose two partial restrictions `ρ₁` followed by `ρ₂`. -/
def composeRestrict {n : Nat} (ρ₁ ρ₂ : AWRestrict n) : AWRestrict n :=
  fun i => match ρ₁ i with | some b => some b | none => ρ₂ i

/-- Applying `composeRestrict ρ₁ ρ₂` to `x` equals applying `ρ₁` to `applyRestrict ρ₂ x`. -/
theorem applyRestrict_composeRestrict {n : Nat} (ρ₁ ρ₂ : AWRestrict n) (x : Fin n → Bool) :
    applyRestrict (composeRestrict ρ₁ ρ₂) x = applyRestrict ρ₁ (applyRestrict ρ₂ x) := by
  funext i
  unfold applyRestrict composeRestrict
  cases ρ₁ i <;> rfl

/-- Single-coordinate `R_{1/B}` restriction distribution (`1 ≤ B`): `none` with probability `1/B`,
and each `some b` with probability `(B - 1) / (2 * B)`. -/
def restrictCoordDist (B : Nat) (hB : 1 ≤ B) : Dist (Option Bool) where
  p
    | none => (B : ℚ)⁻¹
    | some _ => ((B : ℚ) - 1) / (2 * (B : ℚ))
  nonneg o := by
    have hBq : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
    cases o with
    | none => positivity
    | some _ =>
        have hnum : (0 : ℚ) ≤ (B : ℚ) - 1 := by linarith
        have hden : (0 : ℚ) < 2 * (B : ℚ) := by linarith
        exact div_nonneg hnum (le_of_lt hden)
  sum_one := by
    have hBne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : (∑ o : Option Bool,
        match o with
        | none => (B : ℚ)⁻¹
        | some _ => ((B : ℚ) - 1) / (2 * (B : ℚ))) =
      (B : ℚ)⁻¹ + ((B : ℚ) - 1) / (2 * (B : ℚ)) + ((B : ℚ) - 1) / (2 * (B : ℚ)) := by
      simp [Fintype.sum_option]
      ring
    rw [hsum]
    field_simp [hBne]
    ring

/-- Exact `k`-wise `R_{1/B}` restriction distribution on `AWRestrict n`: on every `s ≤ k` distinct
coordinates, the joint projection equals the exact i.i.d. product `(restrictCoordDist B hB)^s`. -/
def IsKWiseRestrict {n : Nat} (k B : Nat) (hB : 1 ≤ B) (D : Dist (AWRestrict n)) : Prop :=
  ∀ (s : Nat), s ≤ k → ∀ (idx : Fin s → Fin n), Function.Injective idx →
    mapDist (projCoords idx) D = piDist (fun _ : Fin s => restrictCoordDist B hB)

/-- Hybrid restriction at block index `r : Fin B`: leaves bucket `r` live (`none`), fixes buckets
`< r` to `xs (h i) i`, and fixes buckets `> r` to `u i`. -/
def blockHybridRestrict {n B : Nat} (r : Fin B)
    (h : Fin n → Fin B) (xs : Fin B → Fin n → Bool) (u : Fin n → Bool) : AWRestrict n :=
  fun i =>
    if h i = r then none
    else if (h i).1 < r.1 then some (xs (h i) i)
    else some (u i)

/-- **Exact `k`-Wise `R_{1/B}` Equivalence for the Ajtai–Wigderson `B`-Block Hybrid:**
Given a `k`-wise uniform bucket hash `H` on `Fin n → Fin B`, `B` independent `k`-wise uniform fills
`F : Fin B → Dist (Fin n → Bool)`, and an independent uniform `U = unifDist (Fin n → Bool)`, the
hybrid restriction `blockHybridRestrict r` is an exact `k`-wise `R_{1/B}` restriction! -/
theorem awBlockRestrict_isKWiseRestrict {n B k : Nat} [NeZero B] (hB : 1 ≤ B) (r : Fin B)
    (H : Dist (Fin n → Fin B)) (hH : IsKWiseUniformVal k H)
    (F : Fin B → Dist (Fin n → Bool)) (hF : ∀ b : Fin B, IsKWiseUniform k (F b)) :
    IsKWiseRestrict k B hB
      (mapDist (fun t : (Fin n → Fin B) × ((Fin B → Fin n → Bool) × (Fin n → Bool)) =>
        blockHybridRestrict r t.1 t.2.1 t.2.2)
        (prodDist H (prodDist (piDist F) (unifDist (Fin n → Bool))))) := by
  intro s hs idx hinj
  rw [mapDist_comp]
  ext v
  simp only [mapDist, prodDist, piDist]
  rw [Fintype.sum_prod_type]
  -- For a fixed hash `h : Fin n → Fin B`, compute the exact inner probability over `(xs, u)`.
  have hinner : ∀ h : Fin n → Fin B,
      (∑ pr : (Fin B → Fin n → Bool) × (Fin n → Bool),
          if projCoords idx (blockHybridRestrict r h pr.1 pr.2) = v then
            H.p h * ((∏ b : Fin B, (F b).p (pr.1 b)) * (unifDist (Fin n → Bool)).p pr.2)
          else 0) =
        if (∀ j : Fin s, (h (idx j) = r) ↔ (v j = none)) then
          H.p h * ((1 / 2 : ℚ) ^ (Finset.univ.filter (fun j : Fin s => v j ≠ none)).card)
        else 0 := by
    intro h
    by_cases hcompat : ∀ j : Fin s, (h (idx j) = r) ↔ (v j = none)
    · rw [ite_eq_left_iff.mpr fun hnot => absurd hcompat hnot]
      -- Build an explicit `(B + 1)`-way bucket assignment combining `F` and `U`!
      let Fext : Fin (B + 1) → Dist (Fin n → Bool) := fun b =>
        if hb : b.1 < B then F ⟨b.1, hb⟩ else unifDist (Fin n → Bool)
      have hFext : ∀ b : Fin (B + 1), IsKWiseUniform k (Fext b) := by
        intro b
        dsimp only [Fext]
        split_ifs
        · exact hF _
        · exact unifDist_isKWiseUniformVal
      let hext : Fin n → Fin (B + 1) := fun i =>
        if (h i).1 < r.1 then ⟨(h i).1, Nat.lt_succ_of_lt (h i).isLt⟩ else ⟨B, Nat.lt_succ_self B⟩
      let eProd : (Fin B → Fin n → Bool) × (Fin n → Bool) ≃ (Fin (B + 1) → Fin n → Bool) :=
        { toFun := fun pr b => if hb : b.1 < B then pr.1 ⟨b.1, hb⟩ else pr.2
          invFun := fun z => (fun b => z ⟨b.1, Nat.lt_succ_of_lt b.isLt⟩, z ⟨B, Nat.lt_succ_self B⟩)
          left_inv := fun ⟨xs, u⟩ => by
            ext b i
            · simp [b.isLt]
            · simp
          right_inv := fun z => by
            funext b
            by_cases hb : b.1 < B
            · simp [hb]
            · have hblt : b.1 < B + 1 := b.isLt
              have hbeq : b.1 = B := by omega
              have hbe : b = ⟨B, Nat.lt_succ_self B⟩ := Fin.ext hbeq
              subst hbe
              simp }
      have hprob_e : ∀ pr : (Fin B → Fin n → Bool) × (Fin n → Bool),
          (∏ b : Fin B, (F b).p (pr.1 b)) * (unifDist (Fin n → Bool)).p pr.2 =
            (piDist Fext).p (eProd pr) := by
        intro ⟨xs, u⟩
        dsimp only [piDist, eProd, Fext]
        rw [Fin.prod_univ_castSucc]
        simp only [Equiv.coe_fn_mk, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last,
          lt_self_iff_false]
      -- Subset `L ⊆ Fin s` of fixed coordinates (`v j ≠ none`).
      let L : Finset (Fin s) := Finset.univ.filter (fun j : Fin s => v j ≠ none)
      let l : List (Fin s) := L.sort (· ≤ ·)
      have hl_nodup : l.Nodup := L.sort_nodup (· ≤ ·)
      have hl_len : l.length = L.card := L.length_sort (· ≤ ·)
      have hl_le : l.length ≤ k := by
        rw [hl_len]
        exact le_trans (Finset.card_le_univ _) (by simpa using hs)
      let idxL : Fin l.length → Fin n := fun t => idx l[t]
      have hinjL : Function.Injective idxL := fun t₁ t₂ heq =>
        Fin.ext (hl_nodup.getElem_inj_iff.mp (hinj heq))
      let targetL : Fin l.length → Bool := fun t => (v l[t]).getD false
      have hcond_iff : ∀ pr : (Fin B → Fin n → Bool) × (Fin n → Bool),
          (projCoords idx (blockHybridRestrict r h pr.1 pr.2) = v) ↔
            projCoords idxL (fun i => (eProd pr) (hext i) i) = targetL := by
        intro ⟨xs, u⟩
        constructor
        · intro heq
          funext t
          have hmem : l[t] ∈ L := (L.mem_sort (· ≤ ·)).mp (List.getElem_mem t.isLt)
          have hne_none : v l[t] ≠ none := (Finset.mem_filter.mp hmem).2
          have hhr : h (idx l[t]) ≠ r := fun hr_eq => hne_none ((hcompat l[t]).mp hr_eq)
          have hpt := congrFun heq l[t]
          dsimp only [projCoords, blockHybridRestrict, idxL, targetL, eProd, hext,
            Equiv.coe_fn_mk] at hpt ⊢
          simp only [hhr, ↓reduceIte] at hpt
          by_cases hlt : (h (idx l[t])).1 < r.1
          · simp only [hlt, ↓reduceIte] at hpt ⊢
            have hblt : (h (idx l[t])).1 < B := (h (idx l[t])).isLt
            simp only [hblt, ↓reduceDIte]
            rw [← hpt, Option.getD_some]
          · simp only [hlt, ↓reduceIte] at hpt ⊢
            simp only [lt_self_iff_false, ↓reduceDIte]
            rw [← hpt, Option.getD_some]
        · intro heq
          funext j
          dsimp only [projCoords, blockHybridRestrict]
          by_cases hhr : h (idx j) = r
          · simp only [hhr, ↓reduceIte]
            exact ((hcompat j).mp hhr).symm
          · have hne_none : v j ≠ none := fun hvn => hhr ((hcompat j).mpr hvn)
            have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_none⟩
            obtain ⟨t, ht, hlt_eq⟩ := List.mem_iff_getElem.mp ((L.mem_sort (· ≤ ·)).mpr hjL)
            have hpt := congrFun heq ⟨t, ht⟩
            dsimp only [projCoords, idxL, targetL] at hpt
            have hlt_eq' : l[(⟨t, ht⟩ : Fin l.length)] = j := hlt_eq
            rw [hlt_eq'] at hpt
            dsimp only [eProd, hext, Equiv.coe_fn_mk] at hpt
            cases hvj : v j with
            | none => exact absurd hvj hne_none
            | some b =>
                rw [hvj, Option.getD_some] at hpt
                simp only [hhr, ↓reduceIte]
                by_cases hlt : (h (idx j)).1 < r.1
                · simp only [hlt, ↓reduceIte] at hpt ⊢
                  have hblt : (h (idx j)).1 < B := (h (idx j)).isLt
                  simp only [hblt, ↓reduceDIte] at hpt
                  rw [hpt]
                · simp only [hlt, ↓reduceIte, lt_self_iff_false, ↓reduceDIte] at hpt ⊢
                  rw [hpt]
      have hmix0 := isKWiseUniformVal_fixedBucketMix hext Fext hFext l.length hl_le idxL hinjL
      rw [mapDist_comp] at hmix0
      have hmix := congrArg (fun D => D.p targetL) hmix0
      simp only [mapDist, unifDist_apply, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, hl_len, Nat.cast_pow, Nat.cast_ofNat] at hmix
      calc
        (∑ pr : (Fin B → Fin n → Bool) × (Fin n → Bool),
            if projCoords idx (blockHybridRestrict r h pr.1 pr.2) = v then
              H.p h * ((∏ b : Fin B, (F b).p (pr.1 b)) * (unifDist (Fin n → Bool)).p pr.2)
            else 0)
            = H.p h * ∑ pr : (Fin B → Fin n → Bool) × (Fin n → Bool),
                if projCoords idxL (fun i => (eProd pr) (hext i) i) = targetL then
                  (piDist Fext).p (eProd pr)
                else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun pr _ => ?_
              rw [hprob_e pr]
              by_cases hc : projCoords idx (blockHybridRestrict r h pr.1 pr.2) = v
              · simp [hc, (hcond_iff pr).mp hc]
              · have hc' : ¬ (projCoords idxL (fun i => (eProd pr) (hext i) i) = targetL) :=
                  fun h2 => hc ((hcond_iff pr).mpr h2)
                simp [hc, hc']
        _ = H.p h * ∑ z : Fin (B + 1) → Fin n → Bool,
              if projCoords idxL (fun i => z (hext i) i) = targetL then (piDist Fext).p z else 0 := by
              congr 1
              exact Equiv.sum_comp eProd (fun z =>
                if projCoords idxL (fun i => z (hext i) i) = targetL then (piDist Fext).p z else 0)
        _ = H.p h * ((2 : ℚ) ^ L.card)⁻¹ := by rw [hmix]
        _ = H.p h * (1 / 2 : ℚ) ^ L.card := by rw [one_div, inv_pow]
    · simp only [hcompat, ↓reduceIte]
      refine Finset.sum_eq_zero fun pr _ => ?_
      have hne : projCoords idx (blockHybridRestrict r h pr.1 pr.2) ≠ v := by
        intro heq
        apply hcompat
        intro j
        have hpt := congrFun heq j
        dsimp only [projCoords, blockHybridRestrict] at hpt
        by_cases hhr : h (idx j) = r
        · simp [hhr] at hpt ⊢
          exact hpt.symm
        · simp only [hhr, ↓reduceIte] at hpt
          constructor
          · intro hc; exact absurd hc hhr
          · intro hvn
            rw [hvn] at hpt
            split_ifs at hpt
      simp [hne]
  simp_rw [hinner]
  -- Now sum over `h : Fin n → Fin B` using `k`-wise uniformity of `H`!
  let L : Finset (Fin s) := Finset.univ.filter (fun j : Fin s => v j ≠ none)
  have hsumH :
      (∑ h : Fin n → Fin B,
          if (∀ j : Fin s, (h (idx j) = r) ↔ (v j = none)) then H.p h else 0) =
        ((B : ℚ) - 1) ^ L.card / (B : ℚ) ^ s := by
    have hproj := hH s hs idx hinj
    let E : (Fin s → Fin B) → Bool := fun w =>
      decide (∀ j : Fin s, (w j = r) ↔ (v j = none))
    have hpe : probEvent (mapDist (projCoords idx) H) E = probEvent (unifDist (Fin s → Fin B)) E :=
      congrArg (fun D => probEvent D E) hproj
    rw [probEvent_mapDist] at hpe
    have hLHS :
        (∑ h : Fin n → Fin B,
            if (∀ j : Fin s, (h (idx j) = r) ↔ (v j = none)) then H.p h else 0) =
          probEvent H (fun h => E (projCoords idx h)) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hc : ∀ j : Fin s, h (idx j) = r ↔ v j = none <;> simp [E, projCoords, hc]
    rw [hLHS, hpe]
    unfold probEvent
    simp only [unifDist_apply, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ, Nat.cast_pow]
    have hcard :
        (Finset.univ.filter (fun w : Fin s → Fin B => E w = true)).card = (B - 1) ^ L.card := by
      have hprod :
          (Finset.univ.filter (fun w : Fin s → Fin B => E w = true)).card =
            ∏ j : Fin s, (Finset.univ.filter (fun b : Fin B => (b = r) ↔ (v j = none))).card := by
        rw [← Fintype.card_piFinset]
        congr 1
        ext w
        simp [E, Fintype.mem_piFinset]
      rw [hprod]
      have hterm : ∀ j : Fin s,
          (Finset.univ.filter (fun b : Fin B => (b = r) ↔ (v j = none))).card =
            if v j = none then 1 else B - 1 := by
        intro j
        by_cases hvn : v j = none
        · simp only [hvn, iff_true, ↓reduceIte]
          have hsng : (Finset.univ.filter (fun b : Fin B => b = r)) = {r} := by ext b; simp
          rw [hsng, Finset.card_singleton]
        · simp only [hvn, iff_false, ↓reduceIte]
          have herase : (Finset.univ.filter (fun b : Fin B => b ≠ r)) = Finset.univ.erase r := by
            ext b; simp [ne_comm]
          rw [herase, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
            Fintype.card_fin]
      simp_rw [hterm]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow,
      Nat.cast_sub hB, Nat.cast_one, div_eq_mul_inv]
  have hpull :
      (∑ h : Fin n → Fin B,
          if (∀ j : Fin s, (h (idx j) = r) ↔ (v j = none)) then H.p h * (1 / 2 : ℚ) ^ L.card
          else 0) =
        (∑ h : Fin n → Fin B,
          if (∀ j : Fin s, (h (idx j) = r) ↔ (v j = none)) then H.p h else 0) *
          (1 / 2 : ℚ) ^ L.card := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs <;> ring
  rw [hpull, hsumH]
  -- Match the exact RHS product `∏ j : Fin s, (restrictCoordDist B hB).p (v j)`.
  have hRHS :
      (∏ j : Fin s, (restrictCoordDist B hB).p (v j)) =
        (((B : ℚ) - 1) ^ L.card / (B : ℚ) ^ s) * (1 / 2 : ℚ) ^ L.card := by
    have hsplit : ∀ j : Fin s,
        (restrictCoordDist B hB).p (v j) =
          (B : ℚ)⁻¹ * (if v j ≠ none then ((B : ℚ) - 1) * (1 / 2 : ℚ) else 1) := by
      intro j
      cases v j with
      | none => simp [restrictCoordDist]
      | some b =>
          simp only [restrictCoordDist, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
          have hBne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hBne]
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hBne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_pow, inv_pow, div_eq_mul_inv]
    ring
  exact hRHS.symm

/-- **Ajtai–Wigderson `B`-Block Hybrid Telescoping Step (`awBlockPRG_hybrid_step`):**
Let `G` be the `B`-block composition of a `k`-wise uniform bucket hash `H : Dist (Fin n → Fin B)`
with `B` independent copies of a `k`-wise uniform generator `F_sub : Dist (Fin n → Bool)`.
If for every `k`-wise `R_{1/B}` restriction `D_ρ`, a predicate `Good` fails with probability
`≤ ε_sw`, and whenever `Good ρ = true`, `F_sub` fools `C|_ρ` to additive error `≤ ε_sub`, then `G`
fools `C` to additive error `≤ B * (ε_sw + ε_sub)`. -/
theorem awBlockPRG_hybrid_step {n B k : Nat} [NeZero B] (hB : 1 ≤ B)
    (H : Dist (Fin n → Fin B)) (hH : IsKWiseUniformVal k H)
    (F_sub : Dist (Fin n → Bool)) (hF : IsKWiseUniform k F_sub)
    (C : (Fin n → Bool) → Bool) (Good : AWRestrict n → Bool)
    {ε_sw ε_sub : ℚ} (hε_sub : 0 ≤ ε_sub)
    (hGood : ∀ D_ρ : Dist (AWRestrict n), IsKWiseRestrict k B hB D_ρ →
      probEvent D_ρ (fun ρ => !Good ρ) ≤ ε_sw)
    (hFool : ∀ ρ : AWRestrict n, Good ρ = true →
      |probEvent F_sub (fun y => C (applyRestrict ρ y)) -
        probEvent (unifDist (Fin n → Bool)) (fun y => C (applyRestrict ρ y))| ≤ ε_sub) :
    let G : Dist (Fin n → Bool) :=
      mapDist (fun pr : (Fin n → Fin B) × (Fin B → Fin n → Bool) =>
        fun i : Fin n => pr.2 (pr.1 i) i)
        (prodDist H (piDist (fun _ : Fin B => F_sub)))
    |probEvent G C - probEvent (unifDist (Fin n → Bool)) C| ≤
      (B : ℚ) * (ε_sw + ε_sub) := by
  intro G
  let U := unifDist (Fin n → Bool)
  let base := prodDist H (prodDist (piDist (fun _ : Fin B => F_sub)) U)
  let hybFun (r : Nat) (t : (Fin n → Fin B) × ((Fin B → Fin n → Bool) × (Fin n → Bool))) :
      Fin n → Bool :=
    fun i => if (t.1 i).1 < r then t.2.1 (t.1 i) i else t.2.2 i
  let hyb (r : Nat) : Dist (Fin n → Bool) := mapDist (hybFun r) base
  -- Endpoint 0: `hyb 0 = U`.
  have hhyb0 : probEvent (hyb 0) C = probEvent U C := by
    dsimp only [hyb, base, hybFun]
    rw [probEvent_mapDist]
    unfold probEvent
    simp only [prodDist, Nat.not_lt_zero, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ h : Fin n → Fin B,
        (∑ pr : (Fin B → Fin n → Bool) × (Fin n → Bool),
            if C (fun i => pr.2 i) = true then
              H.p h * ((piDist (fun _ : Fin B => F_sub)).p pr.1 * U.p pr.2)
            else 0) =
          H.p h * probEvent U C := by
      intro h
      rw [Fintype.sum_prod_type]
      have h2 : ∀ xs : Fin B → Fin n → Bool,
          (∑ u : Fin n → Bool,
              if C u = true then H.p h * ((piDist (fun _ : Fin B => F_sub)).p xs * U.p u) else 0) =
            H.p h * (piDist (fun _ : Fin B => F_sub)).p xs * probEvent U C := by
        intro xs
        unfold probEvent
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> ring
      simp_rw [h2, ← Finset.sum_mul, ← Finset.mul_sum, (piDist (fun _ : Fin B => F_sub)).sum_one,
        mul_one]
    simp_rw [h1, ← Finset.sum_mul, H.sum_one, one_mul]
    rfl
  -- Endpoint `B`: `hyb B = G`.
  have hhybB : probEvent (hyb B) C = probEvent G C := by
    dsimp only [hyb, base, G, hybFun]
    rw [probEvent_mapDist, probEvent_mapDist]
    unfold probEvent
    simp only [prodDist, Fin.is_lt, ↓reduceIte]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xs _ => ?_
    by_cases hC : C (fun i => xs (h i) i) = true
    · simp only [hC, ↓reduceIte, ← Finset.mul_sum, U.sum_one, mul_one]
    · simp [hC]
  -- Step `r → r + 1` for `r < B`.
  have hstep : ∀ (r : Nat) (hr : r < B),
      |probEvent (hyb (r + 1)) C - probEvent (hyb r) C| ≤ ε_sw + ε_sub := by
    intro r hr
    let rFin : Fin B := ⟨r, hr⟩
    let D_ρ : Dist (AWRestrict n) :=
      mapDist (fun t : (Fin n → Fin B) × ((Fin B → Fin n → Bool) × (Fin n → Bool)) =>
        blockHybridRestrict rFin t.1 t.2.1 t.2.2) base
    have hDρ_kwise : IsKWiseRestrict k B hB D_ρ :=
      awBlockRestrict_isKWiseRestrict hB rFin H hH (fun _ => F_sub) (fun _ => hF)
    -- Express `probEvent (hyb (r + 1)) C` via `(ρ ∼ D_ρ, y ∼ F_sub)` and `probEvent (hyb r) C` via
    -- `(ρ ∼ D_ρ, y ∼ U)`.
    have hsplit_F :
        probEvent (hyb (r + 1)) C =
          expect D_ρ (fun ρ => probEvent F_sub (fun y => C (applyRestrict ρ y))) := by
      dsimp only [D_ρ, hyb, base]
      rw [expect_mapDist, probEvent_mapDist]
      -- Swap `xs rFin` out of `piDist` using independence of bucket `rFin` from all other buckets!
      let eSwap : (Fin B → Fin n → Bool) ≃
          (Fin n → Bool) × ({b : Fin B // b ≠ rFin} → Fin n → Bool) :=
        { toFun := fun xs => (xs rFin, fun b => xs b.1)
          invFun := fun pr b => if h : b = rFin then pr.1 else pr.2 ⟨b, h⟩
          left_inv := fun xs => by
            funext b; by_cases h : b = rFin <;> simp [h]
          right_inv := fun ⟨y, rest⟩ => by
            ext
            · simp
            · rename_i b i; simp [b.2] }
      have hpi_factor : ∀ xs : Fin B → Fin n → Bool,
          (piDist (fun _ : Fin B => F_sub)).p xs =
            F_sub.p (xs rFin) * ∏ b ∈ Finset.univ.erase rFin, F_sub.p (xs b) := by
        intro xs
        dsimp only [piDist]
        exact (Finset.mul_prod_erase Finset.univ (fun b => F_sub.p (xs b)) (Finset.mem_univ rFin)).symm
      have hhyb_eq : ∀ (h : Fin n → Fin B) (xs : Fin B → Fin n → Bool) (u : Fin n → Bool),
          hybFun (r + 1) (h, xs, u) =
            applyRestrict (blockHybridRestrict rFin h xs u) (xs rFin) := by
        intro h xs u
        funext i
        unfold hybFun applyRestrict blockHybridRestrict
        by_cases heq : h i = rFin
        · simp only [heq, ↓reduceIte, Option.getD_none]
          dsimp only [rFin]
          simp
        · have hne : (h i).1 ≠ r := fun h1 => heq (Fin.ext h1)
          by_cases hlt : (h i).1 < r
          · have hlt1 : (h i).1 < r + 1 := by omega
            simp [heq, hlt1, show (h i).1 < rFin.1 from hlt]
          · have hnot1 : ¬ ((h i).1 < r + 1) := by omega
            have hnotr : ¬ ((h i).1 < rFin.1) := hlt
            simp [heq, hnot1, hnotr]
      -- Now evaluate both sides by summing over `(h, u, rest, y)`!
      conv_lhs => unfold probEvent
      unfold expect
      simp only [prodDist]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      conv_lhs => rw [← Equiv.sum_comp eSwap.symm, Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [← Equiv.sum_comp eSwap.symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun rest _ => ?_
      -- Both sides only depend on `rest` (not on the dummy `y'` inside `blockHybridRestrict`), so
      -- `∑ y', F_sub.p y' = 1` collapses the extra copy of `F_sub` on the RHS!
      have hρ_const : ∀ y₁ y₂ : Fin n → Bool,
          blockHybridRestrict rFin h (eSwap.symm (y₁, rest)) u =
            blockHybridRestrict rFin h (eSwap.symm (y₂, rest)) u := by
        intro y₁ y₂
        funext i
        unfold blockHybridRestrict eSwap
        by_cases heq : h i = rFin <;> simp [heq]
      let ρ₀ := blockHybridRestrict rFin h (eSwap.symm (fun _ => false, rest)) u
      have hpi_symm : ∀ y : Fin n → Bool,
          (piDist (fun _ : Fin B => F_sub)).p (eSwap.symm (y, rest)) =
            F_sub.p y * ∏ b ∈ Finset.univ.erase rFin, F_sub.p (eSwap.symm (fun _ => false, rest) b) := by
        intro y
        rw [hpi_factor]
        have h0 : eSwap.symm (y, rest) rFin = y := by simp [eSwap]
        rw [h0]
        congr 1
        refine Finset.prod_congr rfl fun b hb => ?_
        have hne : b ≠ rFin := (Finset.mem_erase.mp hb).1
        simp [eSwap, hne]
      set W : ℚ := ∏ b ∈ Finset.univ.erase rFin, F_sub.p (eSwap.symm (fun _ => false, rest) b)
      have hL :
          (∑ y : Fin n → Bool,
              if C (hybFun (r + 1) (h, eSwap.symm (y, rest), u)) = true then
                H.p h * ((piDist (fun _ : Fin B => F_sub)).p (eSwap.symm (y, rest)) * U.p u)
              else 0) =
            H.p h * (W * U.p u) * probEvent F_sub (fun y => C (applyRestrict ρ₀ y)) := by
        unfold probEvent
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hhyb_eq, hρ_const y (fun _ => false), hpi_symm y]
        have h0 : eSwap.symm (y, rest) rFin = y := by simp [eSwap]
        rw [h0]
        split_ifs <;> ring
      have hR :
          (∑ y : Fin n → Bool,
              H.p h * ((piDist (fun _ : Fin B => F_sub)).p (eSwap.symm (y, rest)) * U.p u) *
                probEvent F_sub
                  (fun z => C (applyRestrict (blockHybridRestrict rFin h (eSwap.symm (y, rest)) u) z))) =
            H.p h * (W * U.p u) * probEvent F_sub (fun z => C (applyRestrict ρ₀ z)) := by
        have hrew : ∀ y : Fin n → Bool,
            H.p h * ((piDist (fun _ : Fin B => F_sub)).p (eSwap.symm (y, rest)) * U.p u) *
              probEvent F_sub
                (fun z => C (applyRestrict (blockHybridRestrict rFin h (eSwap.symm (y, rest)) u) z)) =
              F_sub.p y * (H.p h * (W * U.p u) *
                probEvent F_sub (fun z => C (applyRestrict ρ₀ z))) := by
          intro y
          rw [hρ_const y (fun _ => false), hpi_symm y]
          ring
        simp_rw [hrew, ← Finset.sum_mul, F_sub.sum_one, one_mul]
      rw [hL, hR]
    -- Symmetrically, express `probEvent (hyb r) C` via `(ρ ∼ D_ρ, y ∼ U)`!
    have hsplit_U :
        probEvent (hyb r) C =
          expect D_ρ (fun ρ => probEvent U (fun y => C (applyRestrict ρ y))) := by
      dsimp only [D_ρ, hyb, base]
      rw [expect_mapDist, probEvent_mapDist]
      unfold probEvent expect
      simp only [prodDist]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xs _ => ?_
      -- Split `u : Fin n → Bool` along `{i | h i = rFin}` vs `{i | h i ≠ rFin}`!
      let eU : (Fin n → Bool) ≃ ({i : Fin n // h i = rFin} → Bool) × ({i : Fin n // h i ≠ rFin} → Bool) :=
        { toFun := fun u => (fun i => u i.1, fun i => u i.1)
          invFun := fun pr i => if hc : h i = rFin then pr.1 ⟨i, hc⟩ else pr.2 ⟨i, hc⟩
          left_inv := fun u => by funext i; by_cases hc : h i = rFin <;> simp [hc]
          right_inv := fun ⟨u₁, u₂⟩ => by
            ext
            · rename_i i; simp [i.2]
            · rename_i i; simp [i.2] }
      have hhyb_u : ∀ u : Fin n → Bool,
          hybFun r (h, xs, u) = applyRestrict (blockHybridRestrict rFin h xs u) u := by
        intro u
        funext i
        unfold hybFun applyRestrict blockHybridRestrict
        by_cases heq : h i = rFin
        · simp only [heq, ↓reduceIte, Option.getD_none]
          dsimp only [rFin]
          simp
        · by_cases hlt : (h i).1 < r
          · simp [heq, hlt, show (h i).1 < rFin.1 from hlt]
          · have hnotr : ¬ ((h i).1 < rFin.1) := hlt
            simp [heq, hlt, hnotr]
      have hρ_u : ∀ (u₁ u₁' : {i : Fin n // h i = rFin} → Bool)
          (u₂ : {i : Fin n // h i ≠ rFin} → Bool),
          blockHybridRestrict rFin h xs (eU.symm (u₁, u₂)) =
            blockHybridRestrict rFin h xs (eU.symm (u₁', u₂)) := by
        intro u₁ u₁' u₂
        funext i
        unfold blockHybridRestrict eU
        by_cases heq : h i = rFin <;> simp [heq]
      have happly_u : ∀ (u₁ y₁ : {i : Fin n // h i = rFin} → Bool)
          (u₂ y₂ : {i : Fin n // h i ≠ rFin} → Bool),
          applyRestrict (blockHybridRestrict rFin h xs (eU.symm (u₁, u₂))) (eU.symm (y₁, y₂)) =
            applyRestrict (blockHybridRestrict rFin h xs (eU.symm (u₁, u₂))) (eU.symm (y₁, u₂)) := by
        intro u₁ y₁ u₂ y₂
        funext i
        unfold applyRestrict blockHybridRestrict eU
        by_cases heq : h i = rFin
        · simp [heq]
        · by_cases hlt : (h i).1 < rFin.1 <;> simp [heq, hlt]
      -- Uniform probability is constant `cU = (Fintype.card (Fin n → Bool) : ℚ)⁻¹`.
      set cU : ℚ := (Fintype.card (Fin n → Bool) : ℚ)⁻¹
      have hUp : ∀ u : Fin n → Bool, U.p u = cU := fun _ => rfl
      have hcard_split :
          (Fintype.card ({i : Fin n // h i = rFin} → Bool) : ℚ) *
            (Fintype.card ({i : Fin n // h i ≠ rFin} → Bool) : ℚ) =
            (Fintype.card (Fin n → Bool) : ℚ) := by
        rw [← Nat.cast_mul, ← Fintype.card_prod]
        exact_mod_cast (Fintype.card_congr eU).symm
      have hcU_ne : (Fintype.card (Fin n → Bool) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hL :
          (∑ u : Fin n → Bool,
              if C (hybFun r (h, xs, u)) = true then
                H.p h * ((piDist (fun _ : Fin B => F_sub)).p xs * U.p u)
              else 0) =
            H.p h * (piDist (fun _ : Fin B => F_sub)).p xs * cU *
              ∑ u₂ : {i : Fin n // h i ≠ rFin} → Bool,
                ∑ u₁ : {i : Fin n // h i = rFin} → Bool,
                  if C (applyRestrict (blockHybridRestrict rFin h xs (eU.symm (u₁, u₂)))
                    (eU.symm (u₁, u₂))) = true then (1 : ℚ) else 0 := by
        rw [← Equiv.sum_comp eU.symm, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [hhyb_u, hUp]
        split_ifs <;> ring
      have hR :
          (∑ u : Fin n → Bool,
              H.p h * ((piDist (fun _ : Fin B => F_sub)).p xs * U.p u) *
                (∑ y : Fin n → Bool,
                  if C (applyRestrict (blockHybridRestrict rFin h xs u) y) = true then U.p y
                  else 0)) =
            H.p h * (piDist (fun _ : Fin B => F_sub)).p xs * cU *
              ∑ u₂ : {i : Fin n // h i ≠ rFin} → Bool,
                ∑ u₁ : {i : Fin n // h i = rFin} → Bool,
                  if C (applyRestrict (blockHybridRestrict rFin h xs (eU.symm (u₁, u₂)))
                    (eU.symm (u₁, u₂))) = true then (1 : ℚ) else 0 := by
        rw [← Equiv.sum_comp eU.symm, Fintype.sum_prod_type, Finset.sum_comm]
        have hterm : ∀ u₂ : {i : Fin n // h i ≠ rFin} → Bool,
            (∑ u₁ : {i : Fin n // h i = rFin} → Bool,
                H.p h * ((piDist (fun _ : Fin B => F_sub)).p xs * U.p (eU.symm (u₁, u₂))) *
                  (∑ y : Fin n → Bool,
                    if C (applyRestrict (blockHybridRestrict rFin h xs (eU.symm (u₁, u₂))) y) = true
                    then U.p y else 0)) =
              H.p h * (piDist (fun _ : Fin B => F_sub)).p xs * cU *
                ∑ y₁ : {i : Fin n // h i = rFin} → Bool,
                  if C (applyRestrict (blockHybridRestrict rFin h xs (eU.symm (y₁, u₂)))
                    (eU.symm (y₁, u₂))) = true then (1 : ℚ) else 0 := by
          intro u₂
          have hinnerY : ∀ u₁ : {i : Fin n // h i = rFin} → Bool,
              (∑ y : Fin n → Bool,
                  if C (applyRestrict (blockHybridRestrict rFin h xs (eU.symm (u₁, u₂))) y) = true
                  then U.p y else 0) =
                cU * (Fintype.card ({i : Fin n // h i ≠ rFin} → Bool) : ℚ) *
                  ∑ y₁ : {i : Fin n // h i = rFin} → Bool,
                    if C (applyRestrict (blockHybridRestrict rFin h xs (eU.symm (y₁, u₂)))
                      (eU.symm (y₁, u₂))) = true then (1 : ℚ) else 0 := by
            intro u₁
            rw [← Equiv.sum_comp eU.symm, Fintype.sum_prod_type]
            have hconstY2 : ∀ y₁ : {i : Fin n // h i = rFin} → Bool,
                (∑ y₂ : {i : Fin n // h i ≠ rFin} → Bool,
                    if C (applyRestrict (blockHybridRestrict rFin h xs (eU.symm (u₁, u₂)))
                      (eU.symm (y₁, y₂))) = true then U.p (eU.symm (y₁, y₂)) else 0) =
                  (Fintype.card ({i : Fin n // h i ≠ rFin} → Bool) : ℚ) *
                    (if C (applyRestrict (blockHybridRestrict rFin h xs (eU.symm (y₁, u₂)))
                      (eU.symm (y₁, u₂))) = true then cU else 0) := by
              intro y₁
              have hcongr : ∀ y₂ : {i : Fin n // h i ≠ rFin} → Bool,
                  (if C (applyRestrict (blockHybridRestrict rFin h xs (eU.symm (u₁, u₂)))
                      (eU.symm (y₁, y₂))) = true then U.p (eU.symm (y₁, y₂)) else 0) =
                    (if C (applyRestrict (blockHybridRestrict rFin h xs (eU.symm (y₁, u₂)))
                      (eU.symm (y₁, u₂))) = true then cU else 0) := by
                intro y₂
                rw [happly_u u₁ y₁ u₂ y₂, hρ_u u₁ y₁ u₂, hUp]
              simp_rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            simp_rw [hconstY2, ← Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            split_ifs <;> ring
          simp_rw [hinnerY, hUp]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcancel :
              (Fintype.card ({i : Fin n // h i = rFin} → Bool) : ℚ) *
                (cU * (Fintype.card ({i : Fin n // h i ≠ rFin} → Bool) : ℚ)) = 1 := by
            dsimp only [cU]
            calc
              (Fintype.card ({i : Fin n // h i = rFin} → Bool) : ℚ) *
                  ((Fintype.card (Fin n → Bool) : ℚ)⁻¹ *
                    (Fintype.card ({i : Fin n // h i ≠ rFin} → Bool) : ℚ))
                  = ((Fintype.card ({i : Fin n // h i = rFin} → Bool) : ℚ) *
                      (Fintype.card ({i : Fin n // h i ≠ rFin} → Bool) : ℚ)) *
                      (Fintype.card (Fin n → Bool) : ℚ)⁻¹ := by ring
              _ = (Fintype.card (Fin n → Bool) : ℚ) * (Fintype.card (Fin n → Bool) : ℚ)⁻¹ := by
                    rw [hcard_split]
              _ = 1 := mul_inv_cancel₀ hcU_ne
          calc
            (Fintype.card ({i : Fin n // h i = rFin} → Bool) : ℚ) *
                (H.p h * ((piDist (fun _ : Fin B => F_sub)).p xs * cU) *
                  (cU * (Fintype.card ({i : Fin n // h i ≠ rFin} → Bool) : ℚ) *
                    ∑ y₁ : {i : Fin n // h i = rFin} → Bool,
                      if C (applyRestrict (blockHybridRestrict rFin h xs (eU.symm (y₁, u₂)))
                        (eU.symm (y₁, u₂))) = true then (1 : ℚ) else 0))
                = ((Fintype.card ({i : Fin n // h i = rFin} → Bool) : ℚ) *
                    (cU * (Fintype.card ({i : Fin n // h i ≠ rFin} → Bool) : ℚ))) *
                  (H.p h * (piDist (fun _ : Fin B => F_sub)).p xs * cU *
                    ∑ y₁ : {i : Fin n // h i = rFin} → Bool,
                      if C (applyRestrict (blockHybridRestrict rFin h xs (eU.symm (y₁, u₂)))
                        (eU.symm (y₁, u₂))) = true then (1 : ℚ) else 0) := by ring
            _ = _ := by rw [hcancel, one_mul]
        simp_rw [hterm, ← Finset.mul_sum]
      rw [hL, hR]
    -- Now bound `|expect D_ρ f - expect D_ρ g|` by splitting on `Good ρ`!
    rw [hsplit_F, hsplit_U]
    unfold expect
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ ρ : AWRestrict n,
          (D_ρ.p ρ * probEvent F_sub (fun y => C (applyRestrict ρ y)) -
            D_ρ.p ρ * probEvent U (fun y => C (applyRestrict ρ y)))|
          ≤ ∑ ρ : AWRestrict n,
              |D_ρ.p ρ * (probEvent F_sub (fun y => C (applyRestrict ρ y)) -
                probEvent U (fun y => C (applyRestrict ρ y)))| := by
            have hrew : ∀ ρ : AWRestrict n,
                D_ρ.p ρ * probEvent F_sub (fun y => C (applyRestrict ρ y)) -
                  D_ρ.p ρ * probEvent U (fun y => C (applyRestrict ρ y)) =
                D_ρ.p ρ * (probEvent F_sub (fun y => C (applyRestrict ρ y)) -
                  probEvent U (fun y => C (applyRestrict ρ y))) := fun _ => by ring
            simp_rw [hrew]
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ : AWRestrict n,
            ((if (!Good ρ) = true then D_ρ.p ρ else 0) + D_ρ.p ρ * ε_sub) := by
            refine Finset.sum_le_sum fun ρ _ => ?_
            rw [abs_mul, abs_of_nonneg (D_ρ.nonneg ρ)]
            cases hG : Good ρ with
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
                exact mul_le_mul_of_nonneg_left (hFool ρ hG) (D_ρ.nonneg ρ)
            | false =>
                simp only [Bool.not_false, ↓reduceIte]
                have hdiff : |probEvent F_sub (fun y => C (applyRestrict ρ y)) -
                    probEvent U (fun y => C (applyRestrict ρ y))| ≤ 1 := by
                  have h1 := probEvent_nonneg F_sub (fun y => C (applyRestrict ρ y))
                  have h2 := probEvent_le_one F_sub (fun y => C (applyRestrict ρ y))
                  have h3 := probEvent_nonneg U (fun y => C (applyRestrict ρ y))
                  have h4 := probEvent_le_one U (fun y => C (applyRestrict ρ y))
                  exact abs_le.mpr ⟨by linarith, by linarith⟩
                have hle1 : D_ρ.p ρ * |probEvent F_sub (fun y => C (applyRestrict ρ y)) -
                    probEvent U (fun y => C (applyRestrict ρ y))| ≤ D_ρ.p ρ * 1 :=
                  mul_le_mul_of_nonneg_left hdiff (D_ρ.nonneg ρ)
                have hnn : 0 ≤ D_ρ.p ρ * ε_sub := mul_nonneg (D_ρ.nonneg ρ) hε_sub
                linarith
      _ = probEvent D_ρ (fun ρ => !Good ρ) + ε_sub := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, D_ρ.sum_one, one_mul]
            rfl
      _ ≤ ε_sw + ε_sub := by linarith [hGood D_ρ hDρ_kwise]
  -- Telescope `r = 0, ..., B - 1` by induction on `m ≤ B`!
  have htelesc : ∀ m ≤ B, |probEvent (hyb m) C - probEvent (hyb 0) C| ≤ (m : ℚ) * (ε_sw + ε_sub) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        have h1 := ih (by omega)
        have h2 := hstep m (by omega)
        have htri : |probEvent (hyb (m + 1)) C - probEvent (hyb 0) C| ≤
            |probEvent (hyb (m + 1)) C - probEvent (hyb m) C| +
              |probEvent (hyb m) C - probEvent (hyb 0) C| := by
          have heq : probEvent (hyb (m + 1)) C - probEvent (hyb 0) C =
              (probEvent (hyb (m + 1)) C - probEvent (hyb m) C) +
                (probEvent (hyb m) C - probEvent (hyb 0) C) := by ring
          rw [heq]
          exact abs_add_le _ _
        push_cast
        linarith
  have hfinal := htelesc B le_rfl
  rwa [hhyb0, hhybB] at hfinal

end PseudorandomRestrictions

/-! ## Section 6: Computable Seed Bijections and Elementary Decay Inequalities -/

section AuxiliaryUtilities

/-- Computable bijection `Bool ≃ ZMod 2`. -/
def equivBoolZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by
    have h01 : z = 0 ∨ z = 1 := by revert z; decide
    rcases h01 with rfl | rfl <;> decide

/-- Computable bijection splitting `(Fin (a + b) → α)` into `(Fin a → α) × (Fin b → α)`. -/
def equivFinAdd (a b : Nat) {α : Type} : (Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α) where
  toFun f := (fun i => f ⟨i.1, by omega⟩, fun j => f ⟨a + j.1, by omega⟩)
  invFun pr i := if h : i.1 < a then pr.1 ⟨i.1, h⟩ else pr.2 ⟨i.1 - a, by omega⟩
  left_inv f := by
    funext i
    by_cases h : i.1 < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact congrArg f (Fin.ext (by dsimp only; omega))
  right_inv pr := by
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (a + i.1 < a) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg pr.2 (Fin.ext (by dsimp only; omega))

/-- Computable bijection reshaping `(Fin (a * b) → α)` into `(Fin a → Fin b → α)`. -/
def equivFinMul (a b : Nat) {α : Type} : (Fin (a * b) → α) ≃ (Fin a → Fin b → α) where
  toFun f i j := f ⟨i.1 * b + j.1, by
    have hi : i.1 + 1 ≤ a := i.isLt
    have h1 : (i.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
    have h2 : i.1 * b + b = (i.1 + 1) * b := by ring
    omega⟩
  invFun g t :=
    have hb : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      subst hb0
      exact absurd t.isLt (by simp)
    g ⟨t.1 / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq t.isLt (Nat.mul_comm a b))⟩
      ⟨t.1 % b, Nat.mod_lt t.1 hb⟩
  left_inv f := by
    funext t
    dsimp only
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm (t.1 / b) b]
    exact Nat.div_add_mod t.1 b
  right_inv g := by
    funext i j
    dsimp only
    have hb : 0 < b := Nat.pos_of_ne_zero (by intro h0; have := j.isLt; omega)
    have hdiv : (i.1 * b + j.1) / b = i.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt j.isLt, zero_add]
    have hmod : (i.1 * b + j.1) % b = j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    congr 1 <;> apply Fin.ext <;> simp [hdiv, hmod]

/-- Computable bijection `(Fin (k * r) → Bool) ≃ (Fin k → GF2 r)`. -/
def equivBitsToGF2Vec (k r : Nat) : (Fin (k * r) → Bool) ≃ (Fin k → GF2 r) :=
  (equivFinMul k r).trans (Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => equivBoolZMod2)

/-- Product of `B` copies of `unifDist α` equals `unifDist (Fin B → α)`. -/
theorem piDist_unif {B : Nat} {α : Type} [Fintype α] [Nonempty α] :
    piDist (fun _ : Fin B => unifDist α) = unifDist (Fin B → α) := by
  ext xs
  simp [piDist, unifDist_apply, Fintype.card_pi, Finset.prod_const]

/-- Elementary Bernoulli inequality over `ℚ`: `(1 + x)^M ≥ 1 + M * x` for `0 ≤ x`. -/
theorem bernoulli_rat {x : ℚ} (hx : 0 ≤ x) :
    ∀ M : Nat, 1 + (M : ℚ) * x ≤ (1 + x) ^ M
  | 0 => by simp
  | M + 1 => by
      have ih := bernoulli_rat hx M
      have h1 : (1 + (M : ℚ) * x) * (1 + x) ≤ (1 + x) ^ M * (1 + x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hsq : 0 ≤ (M : ℚ) * x ^ 2 := by positivity
      rw [pow_succ]
      push_cast
      nlinarith

/-- Elementary rational decay `(1 - 1 / M) ^ M ≤ 1 / 2` for every `M ≥ 2`. -/
theorem one_sub_inv_pow_le_half {M : Nat} (hM : 2 ≤ M) :
    (1 - (M : ℚ)⁻¹) ^ M ≤ 1 / 2 := by
  have hMq : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have hM1pos : (0 : ℚ) < (M : ℚ) - 1 := by linarith
  have hMpos : (0 : ℚ) < (M : ℚ) := by linarith
  have hber := bernoulli_rat (x := ((M : ℚ) - 1)⁻¹) (by positivity) M
  have hge2 : (2 : ℚ) ≤ (1 + ((M : ℚ) - 1)⁻¹) ^ M := by
    have hfrac : (1 : ℚ) ≤ (M : ℚ) * ((M : ℚ) - 1)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hM1pos]; linarith
    linarith
  have hinv_eq : 1 - (M : ℚ)⁻¹ = (1 + ((M : ℚ) - 1)⁻¹)⁻¹ := by
    field_simp [hMpos.ne', hM1pos.ne']; ring
  rw [hinv_eq, inv_pow]
  simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℚ) < 2) hge2

/-- Elementary exponential dominance: for any `A, p : Nat`, `A * (s + 2) ^ p ≤ 2 ^ s` for all
sufficiently large `s`. -/
theorem poly_le_two_pow_eventually (A p : Nat) :
    ∃ S₀ : Nat, ∀ s ≥ S₀, A * (s + 2) ^ p ≤ 2 ^ s := by
  have hsq : ∀ u : Nat, 6 ≤ u → (u + 1) * (u + 1) ≤ 2 ^ u := by
    intro u hu
    induction u with
    | zero => omega
    | succ u ih =>
        by_cases h6 : 6 ≤ u
        · have h1 := ih h6
          have h2 : (u + 1 + 1) * (u + 1 + 1) ≤ 2 * ((u + 1) * (u + 1)) := by nlinarith
          calc
            (u + 1 + 1) * (u + 1 + 1) ≤ 2 * ((u + 1) * (u + 1)) := h2
            _ ≤ 2 * 2 ^ u := Nat.mul_le_mul_left 2 h1
            _ = 2 ^ (u + 1) := by rw [pow_succ, Nat.mul_comm]
        · have hu5 : u = 5 := by omega
          subst hu5; norm_num
  have hstep : ∃ T : Nat, ∀ s ≥ T, s + 2 ≤ 2 ^ (s / (p + 1)) := by
    let U := max 6 (p + 2)
    refine ⟨(p + 1) * U, fun s hs => ?_⟩
    set u := s / (p + 1)
    have hu : U ≤ u := (Nat.le_div_iff_mul_le (Nat.succ_pos p)).mpr (by rw [Nat.mul_comm]; exact hs)
    have h6 : 6 ≤ u := le_trans (le_max_left _ _) hu
    have hM : p + 2 ≤ u := le_trans (le_max_right _ _) hu
    have h1 : (p + 1) * (u + 1) + 2 ≤ (u + 1) * (u + 1) := by nlinarith
    have h2 : s ≤ (p + 1) * (u + 1) := by
      have hmod : (p + 1) * u + s % (p + 1) = s := Nat.div_add_mod s (p + 1)
      have hlt : s % (p + 1) < p + 1 := Nat.mod_lt s (Nat.succ_pos p)
      have hmul : (p + 1) * (u + 1) = (p + 1) * u + (p + 1) := by ring
      omega
    exact le_trans (Nat.add_le_add_right h2 2) (le_trans h1 (hsq u h6))
  obtain ⟨T, hT⟩ := hstep
  refine ⟨max T ((p + 1) * (A + 1)), fun s hs => ?_⟩
  have h1 : (s + 2) ^ p ≤ (2 ^ (s / (p + 1))) ^ p :=
    Nat.pow_le_pow_left (hT s (le_trans (le_max_left _ _) hs)) p
  have hA : A ≤ 2 ^ (s / (p + 1)) := by
    have hdiv : A + 1 ≤ s / (p + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos p)).mpr
        (by rw [Nat.mul_comm]; exact le_trans (le_max_right _ _) hs)
    exact le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    A * (s + 2) ^ p ≤ 2 ^ (s / (p + 1)) * (2 ^ (s / (p + 1))) ^ p := Nat.mul_le_mul hA h1
    _ = 2 ^ ((p + 1) * (s / (p + 1))) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (Nat.mul_div_le s (p + 1))

end AuxiliaryUtilities

/-! ## Section 7: Boolean Literals, Conjunction Terms, and Signed DNFs Under Restriction -/

section LiteralsTermsAndDNF

/-- Boolean literal over `Fin n`: `pos = true` means `x_var`, `pos = false` means `¬x_var`. -/
structure AWLit (n : Nat) where
  -- Variable index in `Fin n`.
  var : Fin n
  -- Polarity (`true` for positive literal `x_v`, `false` for negated literal `¬x_v`).
  pos : Bool
  deriving DecidableEq

/-- Evaluate a literal `l : AWLit n` on assignment `x : Fin n → Bool`. -/
def AWLit.eval {n : Nat} (x : Fin n → Bool) (l : AWLit n) : Bool :=
  if l.pos then x l.var else !(x l.var)

/-- Negate a literal `l : AWLit n`. -/
def AWLit.neg {n : Nat} (l : AWLit n) : AWLit n :=
  ⟨l.var, !l.pos⟩

/-- Restrict a literal `l` under `ρ : AWRestrict n`: returns `some true` if satisfied,
`some false` if falsified, and `none` if `l.var` remains live. -/
def AWLit.restrict {n : Nat} (ρ : AWRestrict n) (l : AWLit n) : Option Bool :=
  match ρ l.var with
  | none => none
  | some b => some (if l.pos then b else !b)

/-- Conjunction term (list of literals). -/
abbrev AWTerm (n : Nat) := List (AWLit n)

/-- Evaluate a term `t : AWTerm n` on `x : Fin n → Bool`. -/
def AWTerm.eval {n : Nat} (x : Fin n → Bool) (t : AWTerm n) : Bool :=
  t.all (AWLit.eval x)

/-- Restrict a term `t` under `ρ : AWRestrict n`: returns `none` if any literal is falsified,
otherwise `some t'` containing the surviving live literals. -/
def restrictTerm {n : Nat} (ρ : AWRestrict n) : AWTerm n → Option (AWTerm n)
  | [] => some []
  | l :: ls =>
      match l.restrict ρ with
      | some false => none
      | some true => restrictTerm ρ ls
      | none => (restrictTerm ρ ls).map (l :: ·)

/-- Restriction semantics for `restrictTerm`. -/
theorem eval_restrictTerm {n : Nat} (ρ : AWRestrict n) (x : Fin n → Bool) :
    ∀ t : AWTerm n,
      (match restrictTerm ρ t with | none => false | some t' => t'.eval x) =
        t.eval (applyRestrict ρ x)
  | [] => rfl
  | l :: ls => by
      simp only [restrictTerm, AWTerm.eval, List.all_cons, AWLit.restrict, AWLit.eval,
        applyRestrict]
      cases hρ : ρ l.var with
      | none =>
          simp only [Option.getD_none]
          have ih := eval_restrictTerm ρ x ls
          cases hrec : restrictTerm ρ ls with
          | none =>
              rw [hrec] at ih
              dsimp only at ih
              simp only [Option.map_none]
              change false = ((if l.pos then x l.var else !(x l.var)) &&
                ls.all (AWLit.eval (applyRestrict ρ x)))
              have hls : ls.all (AWLit.eval (applyRestrict ρ x)) = false := ih.symm
              rw [hls, Bool.and_false]
          | some ls' =>
              rw [hrec] at ih
              dsimp only at ih
              simp only [Option.map_some, List.all_cons, AWLit.eval]
              change ((if l.pos then x l.var else !(x l.var)) && AWTerm.eval x ls') = _
              rw [ih]
              rfl
      | some b =>
          simp only [Option.getD_some]
          cases hb : (if l.pos then b else !b) with
          | false => simp
          | true =>
              simp only [Bool.true_and]
              exact eval_restrictTerm ρ x ls

/-- `restrictTerm` never increases term length. -/
theorem length_restrictTerm_le {n : Nat} (ρ : AWRestrict n) :
    ∀ (t t' : AWTerm n), restrictTerm ρ t = some t' → t'.length ≤ t.length
  | [], t', h => by simp [restrictTerm] at h; subst h; exact le_rfl
  | l :: ls, t', h => by
      simp only [restrictTerm] at h
      cases hlr : l.restrict ρ with
      | none =>
          rw [hlr] at h
          cases hrec : restrictTerm ρ ls with
          | none => rw [hrec] at h; simp at h
          | some ls' =>
              rw [hrec] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              have ih := length_restrictTerm_le ρ ls ls' hrec
              simp only [List.length_cons]
              omega
      | some b =>
          rw [hlr] at h
          cases b with
          | false => simp at h
          | true =>
              have ih := length_restrictTerm_le ρ ls t' h
              simp only [List.length_cons]
              omega

/-- If a term `t` contains a literal whose variable is fixed by `ρ` (`ρ v ≠ none`), then any
surviving restriction `t'` has strictly smaller length `t'.length + 1 ≤ t.length`. -/
theorem length_restrictTerm_lt_of_fixed {n : Nat} (ρ : AWRestrict n) :
    ∀ (t t' : AWTerm n), restrictTerm ρ t = some t' →
      (∃ l ∈ t, ρ l.var ≠ none) → t'.length + 1 ≤ t.length
  | [], _, _, ⟨_, hm, _⟩ => by cases hm
  | l :: ls, t', h, ⟨l₀, hl₀, hfix⟩ => by
      simp only [restrictTerm] at h
      rcases List.mem_cons.mp hl₀ with heq | hl₀'
      · subst heq
        cases hρ : ρ l₀.var with
        | none => exact absurd hρ hfix
        | some b =>
            have hlr : l₀.restrict ρ = some (if l₀.pos then b else !b) := by
              simp [AWLit.restrict, hρ]
            rw [hlr] at h
            cases hval : (if l₀.pos then b else !b) with
            | false => rw [hval] at h; simp at h
            | true =>
                rw [hval] at h
                have ih := length_restrictTerm_le ρ ls t' h
                simp only [List.length_cons]
                omega
      · cases hlr : l.restrict ρ with
        | none =>
            rw [hlr] at h
            cases hrec : restrictTerm ρ ls with
            | none => rw [hrec] at h; simp at h
            | some ls' =>
                rw [hrec] at h
                simp only [Option.map_some, Option.some.injEq] at h
                subst h
                have ih := length_restrictTerm_lt_of_fixed ρ ls ls' hrec ⟨l₀, hl₀', hfix⟩
                simp only [List.length_cons]
                omega
        | some b =>
            rw [hlr] at h
            cases b with
            | false => simp at h
            | true =>
                have ih := length_restrictTerm_le ρ ls t' h
                simp only [List.length_cons]
                omega

/-- Disjunctive normal form (list of conjunction terms). -/
abbrev AWDNF (n : Nat) := List (AWTerm n)

/-- Evaluate an `AWDNF n` on assignment `x : Fin n → Bool`. -/
def AWDNF.eval {n : Nat} (x : Fin n → Bool) (φ : AWDNF n) : Bool :=
  φ.any (AWTerm.eval x)

/-- Maximum term width (length) of an `AWDNF n`. -/
def AWDNF.width {n : Nat} (φ : AWDNF n) : Nat :=
  φ.foldr (fun t acc => max t.length acc) 0

/-- Every term in `φ` has length at most `φ.width`. -/
theorem AWDNF.length_le_width {n : Nat} :
    ∀ (φ : AWDNF n) {t : AWTerm n}, t ∈ φ → t.length ≤ φ.width
  | [], _, h => by cases h
  | a :: as, t, h => by
      simp only [AWDNF.width, List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · exact le_max_left _ _
      · exact le_trans (AWDNF.length_le_width as h') (le_max_right _ _)

/-- `φ.width ≤ w` iff every term `t ∈ φ` has `t.length ≤ w`. -/
theorem AWDNF.width_le_iff {n : Nat} (φ : AWDNF n) (w : Nat) :
    φ.width ≤ w ↔ ∀ t ∈ φ, t.length ≤ w := by
  induction φ with
  | nil => simp [AWDNF.width]
  | cons a as ih =>
      simp only [AWDNF.width, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

/-- Restrict an `AWDNF n` by `ρ : AWRestrict n`. -/
def restrictDNF {n : Nat} (ρ : AWRestrict n) (φ : AWDNF n) : AWDNF n :=
  φ.filterMap (restrictTerm ρ)

/-- Restriction semantics for `restrictDNF`. -/
theorem eval_restrictDNF {n : Nat} (ρ : AWRestrict n) (x : Fin n → Bool) (φ : AWDNF n) :
    (restrictDNF ρ φ).eval x = φ.eval (applyRestrict ρ x) := by
  induction φ with
  | nil => rfl
  | cons t ts ih =>
      simp only [restrictDNF, List.filterMap_cons, AWDNF.eval, List.any_cons]
      have ht := eval_restrictTerm ρ x t
      cases hrt : restrictTerm ρ t with
      | none =>
          rw [hrt] at ht
          simp only [← ht, Bool.false_or]
          exact ih
      | some t' =>
          rw [hrt] at ht
          dsimp only at ht
          simp only [List.any_cons]
          rw [ht]
          exact congrArg (t.eval (applyRestrict ρ x) || ·) ih

/-- `restrictDNF` never increases DNF width. -/
theorem width_restrictDNF_le {n : Nat} (ρ : AWRestrict n) (φ : AWDNF n) :
    (restrictDNF ρ φ).width ≤ φ.width := by
  rw [AWDNF.width_le_iff]
  intro t' ht'
  obtain ⟨t, ht, hrt⟩ := List.mem_filterMap.mp ht'
  exact le_trans (length_restrictTerm_le ρ t t' hrt) (AWDNF.length_le_width φ ht)

/-- Width-`0` DNF evaluates to the constant `decide (φ ≠ [])`. -/
theorem eval_dnf_width_zero {n : Nat} {φ : AWDNF n} (hw : φ.width = 0) (x : Fin n → Bool) :
    φ.eval x = !φ.isEmpty := by
  cases φ with
  | nil => rfl
  | cons t ts =>
      have ht0 : t.length = 0 := by
        have hle := AWDNF.length_le_width (t :: ts) (List.mem_cons_self)
        omega
      have htnil : t = [] := List.eq_nil_of_length_eq_zero ht0
      subst htnil
      simp [AWDNF.eval, AWTerm.eval]

/-- Signed DNF unifying both DNFs (`negated = false`) and CNFs (`negated = true` via De Morgan
duality). -/
structure SignedDNF (n : Nat) where
  -- Whether to negate the underlying DNF output.
  negated : Bool
  -- Underlying disjunctive normal form.
  dnf : AWDNF n
  deriving DecidableEq

/-- Evaluate a `SignedDNF n` on assignment `x`. -/
def SignedDNF.eval {n : Nat} (x : Fin n → Bool) (s : SignedDNF n) : Bool :=
  xor s.negated (s.dnf.eval x)

/-- Restrict a `SignedDNF n` under `ρ : AWRestrict n`. -/
def restrictSignedDNF {n : Nat} (ρ : AWRestrict n) (s : SignedDNF n) : SignedDNF n :=
  ⟨s.negated, restrictDNF ρ s.dnf⟩

/-- Restriction semantics for `restrictSignedDNF`. -/
theorem eval_restrictSignedDNF {n : Nat} (ρ : AWRestrict n) (x : Fin n → Bool) (s : SignedDNF n) :
    (restrictSignedDNF ρ s).eval x = s.eval (applyRestrict ρ x) := by
  simp [SignedDNF.eval, restrictSignedDNF, eval_restrictDNF]

end LiteralsTermsAndDNF

end PNP.AW85KWiseRestrictionCore
