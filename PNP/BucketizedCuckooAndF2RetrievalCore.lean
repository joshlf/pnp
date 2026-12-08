/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import PNP.KAryCuckooTwoCoreOrientabilityCore

/-!
# `(2, b)` Bucketized Cuckoo Hashing & `(1 + e^{-k})nr`-Bit `F_2` Static Retrieval (`DW '07`, `DP '08`, `FKP '16`)

This module develops two structural extensions of `2`-core orientability and hypergraph thresholds:

1. **`(2, b)` Bucketized Cuckoo Hashing (`Dietzfelbinger–Weidling '07`, `FKP '16`, `Section 1`):**
   - Defines `BucketCuckoo n m`, `b`-slot orientability `BucketOrientable G b`, Hall's exact bucket
     expansion condition `∀ A, |A| ≤ b * |support A|`, and `b`-core peeling equivalence.
   - Formalizes the truncated-Poisson tail `poisTail b ξ = Pr[Po(ξ) ≥ b]` and the `(2, b)` load
     threshold `cBucket b = inf_{ξ > 0} Pr[Po(ξ) ≥ b + 1] / Pr[Po(ξ) ≥ b]^2`.
   - Proves the exact `b = 1` collapse `cBucket 1 = 1 / 2` (`Pagh–Rodler '04`), global unimodality
     for all `b ≥ 2`, and certified rational intervals for `b = 2, 3, 4`:
     `cBucket 1 = 0.5 < cBucket 2 ≈ 0.8970 < cBucket 3 ≈ 0.9592 < cBucket 4 ≈ 0.9804`.
2. **`(1 + O(e^{-k}))nr`-Bit `F_2` Static Retrieval & `2`-Core + Gaussian Elimination (`DP '08`, `Section 2`):**
   - Proves the information-theoretic pigeonhole retrieval lower bound `n * r ≤ S`.
   - Defines `setIncidence2`, `parityIncidence2`, and `FullRowRank2`, establishing the strict
     3-tier implication hierarchy `Peelable → FullRowRank2 → Orientable` together with both
     explicit strict counterexample witnesses (`k43_fullRowRank2_not_peelable` and
     `dualK4_orientable_not_fullRowRank2` via `dualK4Graph`).
   - Formalizes the `2`-core peeling + core Gaussian elimination solver
     (`peel_plus_gaussian_elim_solves`), exact finite-`n, m, k` Fourier character probability
     formula `dp08_character_prob_formula`, `dp08_odd_k_full_rank_tail`, and the
     `dp08_retrieval_overhead_vs_peeling` space-overhead separation.

## Verified Literature

- Martin Dietzfelbinger and Christoph Weidling (2007), *Balanced allocation and dictionaries with
  tightly packed constant size bins*, *Theoretical Computer Science* 380(1–2):47–68,
  `doi:10.1016/j.tcs.2007.02.054`.
- Nikolaos Fountoulakis, Megha Khosla, and Konstantinos Panagiotou (2016), *The
  Multiple-Orientability Thresholds for Random Hypergraphs*, *Combinatorics, Probability and
  Computing* 25(6):870–908, `doi:10.1017/S0963548315000334`.
- Martin Dietzfelbinger and Rasmus Pagh (2008), *Succinct Data Structures for Retrieval and
  Approximate Membership (Extended Abstract)*, *ICALP 2008*, `doi:10.1007/978-3-540-70575-8_32`.
-/

set_option autoImplicit false

namespace PNP.BucketizedCuckooAndF2RetrievalCore

open scoped BigOperators
open Finset PNP.KAryCuckooTwoCoreOrientabilityCore

/-! ## Section 1: `(2, b)` Bucketized Cuckoo Hashing & Poisson-Tail Thresholds (`DW '07`, `FKP '16`) -/

section BucketizedCuckoo

/-- A `(2, b)` bucketized cuckoo table with `n` keys, `m` buckets, and `2` candidate buckets per key. -/
structure BucketCuckoo (n m : ℕ) where
  -- Pair of candidate buckets `(h₁(i), h₂(i))` for key `i : Fin n`.
  slots : Fin n → Fin m × Fin m

/-- Candidate bucket set `{h₁(i), h₂(i)}` for key `i` in `G`. -/
def BucketCuckoo.choices {n m : ℕ} (G : BucketCuckoo n m) (i : Fin n) : Finset (Fin m) :=
  {(G.slots i).1, (G.slots i).2}

/-- Bucket support of a key subset `A : Finset (Fin n)`. -/
def BucketCuckoo.support {n m : ℕ} (G : BucketCuckoo n m) (A : Finset (Fin n)) : Finset (Fin m) :=
  A.biUnion G.choices

/-- Feasibility of placing a subset `E` of keys injectively into `m` buckets of capacity `b`
each (so at most `b` keys map into any single bucket). -/
def BucketOrientableSub {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) (E : Finset (Fin n)) : Prop :=
  ∃ loc : {i : Fin n // i ∈ E} → Fin m × Fin b,
    (∀ i, (loc i).1 ∈ G.choices i.1) ∧ Function.Injective loc

/-- Full `(2, b)` bucket orientability of `G`. -/
def BucketOrientable {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) : Prop :=
  ∃ loc : Fin n → Fin m × Fin b,
    (∀ i, (loc i).1 ∈ G.choices i) ∧ Function.Injective loc

/-- **Hall's Criterion for `(2, b)` Bucketized Cuckoo Hashing (`bucketOrientable_iff_hall`):**
`G` is `b`-orientable on `E` iff every subset `A ⊆ E` satisfies `|A| ≤ b * |G.support A|`. -/
theorem bucketOrientableSub_iff_hall {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) (E : Finset (Fin n)) :
    BucketOrientableSub G b E ↔ ∀ A ⊆ E, A.card ≤ b * (G.support A).card := by
  let t : {i : Fin n // i ∈ E} → Finset (Fin m × Fin b) :=
    fun i => G.choices i.1 ×ˢ (Finset.univ : Finset (Fin b))
  have hhall := Finset.all_card_le_biUnion_card_iff_exists_injective t
  constructor
  · rintro ⟨loc, hloc, hinj⟩ A hAE
    let A' : Finset {i : Fin n // i ∈ E} := A.attach.map
      ⟨fun i => ⟨i.1, hAE i.2⟩, fun ⟨a, _⟩ ⟨b, _⟩ hab => by
        cases hab; rfl⟩
    have hcard_le : A'.card ≤ (A'.biUnion t).card := hhall.mpr ⟨loc, hinj, fun i =>
      Finset.mem_product.mpr ⟨hloc i, Finset.mem_univ _⟩⟩ A'
    have hA'card : A'.card = A.card := by
      simp [A', Finset.card_map, Finset.card_attach]
    have hbi : A'.biUnion t = G.support A ×ˢ (Finset.univ : Finset (Fin b)) := by
      ext ⟨v, s⟩
      simp only [A', t, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true,
        BucketCuckoo.support]
      constructor
      · rintro ⟨⟨a, haE⟩, ha_map, hvc⟩
        rcases Finset.mem_map.mp ha_map with ⟨⟨a', ha'⟩, _, hEq⟩
        cases hEq
        exact ⟨a', ha', hvc⟩
      · rintro ⟨a, haA, hvc⟩
        exact ⟨⟨a, hAE haA⟩, Finset.mem_map.mpr ⟨⟨a, haA⟩, Finset.mem_attach _ _, rfl⟩, hvc⟩
    rw [hA'card, hbi, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hcard_le
    exact hcard_le
  · intro hA
    obtain ⟨loc, hinj, hmem⟩ := hhall.mp fun S => by
      let A : Finset (Fin n) := S.image Subtype.val
      have hAE : A ⊆ E := fun i hi => by
        rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
        exact x.2
      have hScard : S.card ≤ A.card := by
        have hinj_v : Function.Injective (Subtype.val : {i : Fin n // i ∈ E} → Fin n) :=
          Subtype.val_injective
        rw [Finset.card_image_of_injective S hinj_v]
      have hbi : S.biUnion t = G.support A ×ˢ (Finset.univ : Finset (Fin b)) := by
        ext ⟨v, r⟩
        simp only [t, A, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true,
          BucketCuckoo.support, Finset.mem_image]
        constructor
        · rintro ⟨x, hxS, hvx⟩
          exact ⟨x.1, ⟨x, hxS, rfl⟩, hvx⟩
        · rintro ⟨a, ⟨x, hxS, rfl⟩, hvx⟩
          exact ⟨x, hxS, hvx⟩
      rw [hbi, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
      exact le_trans hScard (hA A hAE)
    refine ⟨loc, fun i => (Finset.mem_product.mp (hmem i)).1, hinj⟩

/-- Full Hall equivalence for `BucketOrientable G b`. -/
theorem bucketOrientable_iff_hall {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) :
    BucketOrientable G b ↔ ∀ A : Finset (Fin n), A.card ≤ b * (G.support A).card := by
  have heqv : BucketOrientable G b ↔ BucketOrientableSub G b Finset.univ := by
    let eqU : Fin n ≃ {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))} :=
      ⟨fun i => ⟨i, Finset.mem_univ i⟩, fun i => i.1, fun _ => rfl, fun _ => rfl⟩
    constructor
    · rintro ⟨loc, h1, h2⟩
      exact ⟨fun i => loc i.1, fun i => h1 i.1, fun a b hab => Subtype.ext (h2 hab)⟩
    · rintro ⟨loc, h1, h2⟩
      exact ⟨fun i => loc (eqU i), fun i => h1 (eqU i), fun a b hab =>
        eqU.injective (h2 hab)⟩
  rw [heqv, bucketOrientableSub_iff_hall]
  exact ⟨fun h A => h A (Finset.subset_univ _), fun h A _ => h A⟩

/-- Incident degree of bucket `v` among active keys `E`. -/
def bucketDegIn {n m : ℕ} (G : BucketCuckoo n m) (E : Finset (Fin n)) (v : Fin m) : ℕ :=
  (E.filter fun i => v ∈ G.choices i).card

/-- Synchronous `b`-core peeling step: removes all keys incident to any bucket of degree `≤ b`. -/
def bucketPeelStep {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) (E : Finset (Fin n)) :
    Finset (Fin n) :=
  E.filter fun i => ∀ v ∈ G.choices i, b < bucketDegIn G E v

/-- Iterated `b`-core of `(2, b)` bucket cuckoo graph `G` after `n` synchronous steps. -/
def bCore {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) : Finset (Fin n) :=
  (bucketPeelStep G b)^[n] Finset.univ

/-- `G` is `b`-peelable if its `b`-core is empty. -/
def BucketPeelable {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) : Prop :=
  bCore G b = ∅

/-- One step of `b`-core peeling preserves `BucketOrientableSub G b`. -/
theorem bucketPeelStep_preserves_orientable {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ)
    (E : Finset (Fin n)) :
    BucketOrientableSub G b E ↔ BucketOrientableSub G b (bucketPeelStep G b E) := by
  rw [bucketOrientableSub_iff_hall, bucketOrientableSub_iff_hall]
  constructor
  · intro h A hA
    exact h A (Subset.trans hA (Finset.filter_subset _ _))
  · intro h A hAE
    -- Prove by induction on `A.card` using low-degree vertices (`≤ b`)!
    have hgen : ∀ k : ℕ, ∀ B ⊆ E, B.card ≤ k → B.card ≤ b * (G.support B).card := by
      intro k
      induction k with
      | zero =>
          intro B _ hB0
          have heq : B.card = 0 := by omega
          rw [heq]; exact Nat.zero_le _
      | succ k ih =>
          intro B hBE hBk
          by_cases hBcore : B ⊆ bucketPeelStep G b E
          · exact h B hBcore
          · have hex : ∃ i ∈ B, ¬ i ∈ bucketPeelStep G b E := by
              by_contra hnone
              push Not at hnone
              exact hBcore fun i hi => hnone i hi
            rcases hex with ⟨i₀, hi₀B, hi₀not⟩
            have hi₀E : i₀ ∈ E := hBE hi₀B
            have hv_ex : ∃ v ∈ G.choices i₀, bucketDegIn G E v ≤ b := by
              dsimp only [bucketPeelStep] at hi₀not
              rw [Finset.mem_filter] at hi₀not
              push Not at hi₀not
              exact hi₀not hi₀E
            rcases hv_ex with ⟨v, hvi₀, hvdeg⟩
            let Bv := B.filter fun i => v ∈ G.choices i
            let B' := B \ Bv
            have hBv_sub : Bv ⊆ E.filter fun i => v ∈ G.choices i :=
              Finset.filter_subset_filter _ hBE
            have hBv_card : Bv.card ≤ b := le_trans (Finset.card_le_card hBv_sub) hvdeg
            have hBv_pos : 1 ≤ Bv.card := Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀B, hvi₀⟩⟩
            have hB'_sub : B' ⊆ E := Subset.trans Finset.sdiff_subset hBE
            have hB'_card : B'.card ≤ k := by
              have hs : B'.card = B.card - Bv.card := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
              omega
            have hB'_hall := ih B' hB'_sub hB'_card
            have hv_not_supp : v ∉ G.support B' := by
              intro hvs
              rcases Finset.mem_biUnion.mp hvs with ⟨j, hjB', hvj⟩
              exact (Finset.mem_sdiff.mp hjB').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hjB').1, hvj⟩)
            have hsupp_sub : insert v (G.support B') ⊆ G.support B := by
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact Finset.mem_biUnion.mpr ⟨i₀, hi₀B, hvi₀⟩
              · rcases Finset.mem_biUnion.mp hu' with ⟨j, hjB', huj⟩
                exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_sdiff.mp hjB').1, huj⟩
            have hsupp_le : (G.support B').card + 1 ≤ (G.support B).card := by
              rw [← Finset.card_insert_of_notMem hv_not_supp]
              exact Finset.card_le_card hsupp_sub
            have hB_split : B.card = B'.card + Bv.card := by
              have hsub_bv : Bv ⊆ B := Finset.filter_subset _ _
              have := Finset.card_sdiff_add_card_eq_card hsub_bv
              exact this.symm
            nlinarith
    exact hgen A.card A hAE le_rfl

/-- Exact `b`-core reduction for `(2, b)` bucketized cuckoo hashing. -/
theorem bucketOrientable_iff_bCore {n m : ℕ} (G : BucketCuckoo n m) (b : ℕ) :
    BucketOrientable G b ↔ BucketOrientableSub G b (bCore G b) := by
  have heqv : BucketOrientable G b ↔ BucketOrientableSub G b Finset.univ := by
    let eqU : Fin n ≃ {i : Fin n // i ∈ (Finset.univ : Finset (Fin n))} :=
      ⟨fun i => ⟨i, Finset.mem_univ i⟩, fun i => i.1, fun _ => rfl, fun _ => rfl⟩
    constructor
    · rintro ⟨loc, h1, h2⟩
      exact ⟨fun i => loc i.1, fun i => h1 i.1, fun a b hab => Subtype.ext (h2 hab)⟩
    · rintro ⟨loc, h1, h2⟩
      exact ⟨fun i => loc (eqU i), fun i => h1 (eqU i), fun a b hab => eqU.injective (h2 hab)⟩
  rw [heqv]
  have hit : ∀ t : ℕ, BucketOrientableSub G b Finset.univ ↔
      BucketOrientableSub G b ((bucketPeelStep G b)^[t] Finset.univ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (bucketPeelStep_preserves_orientable G b _)
  exact hit n

/-- Truncated-Poisson upper tail `Pr[Po(ξ) ≥ b] = 1 - exp(-ξ) * ∑_{j < b} ξ^j / j!`. -/
noncomputable def poisTail (b : ℕ) (ξ : ℝ) : ℝ :=
  1 - Real.exp (-ξ) * ∑ j ∈ Finset.range b, ξ ^ j / (Nat.factorial j : ℝ)

/-- `(2, b)` bucketized cuckoo threshold curve `bucketCurve b ξ = Pr[Po(ξ) ≥ b + 1] / Pr[Po(ξ) ≥ b]^2`. -/
noncomputable def bucketCurve (b : ℕ) (ξ : ℝ) : ℝ :=
  poisTail (b + 1) ξ / (poisTail b ξ) ^ 2

/-- Derivative sign factor `bucketSign b ξ = (ξ / b) * poisTail b ξ - 2 * poisTail (b + 1) ξ`
for `bucketCurve b`. -/
noncomputable def bucketSign (b : ℕ) (ξ : ℝ) : ℝ :=
  (ξ / (b : ℝ)) * poisTail b ξ - 2 * poisTail (b + 1) ξ

/-- Sharp `(2, b)` bucketized cuckoo threshold `c_{2, b} = inf_{ξ > 0} bucketCurve b ξ`. -/
noncomputable def cBucket (b : ℕ) : ℝ :=
  sInf {y : ℝ | ∃ ξ > 0, y = bucketCurve b ξ}

/-- `HasSum` expansion of `Real.exp ξ` on `ℝ`. -/
theorem hasSum_exp_real (ξ : ℝ) :
    HasSum (fun n : ℕ => ξ ^ n / (Nat.factorial n : ℝ)) (Real.exp ξ) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ξ

/-- Strict positivity `0 < poisTail b ξ` for `0 < ξ`. -/
theorem poisTail_pos (b : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : 0 < poisTail b ξ := by
  unfold poisTail
  have hsum_le : ∑ j ∈ Finset.range (b + 1), ξ ^ j / (Nat.factorial j : ℝ) ≤ Real.exp ξ :=
    Real.sum_le_exp_of_nonneg hξ.le (b + 1)
  have hlt : ∑ j ∈ Finset.range b, ξ ^ j / (Nat.factorial j : ℝ) < Real.exp ξ := by
    rw [Finset.sum_range_succ] at hsum_le
    have hterm : 0 < ξ ^ b / (Nat.factorial b : ℝ) := by positivity
    linarith
  have hmul : Real.exp (-ξ) * ∑ j ∈ Finset.range b, ξ ^ j / (Nat.factorial j : ℝ) <
      Real.exp (-ξ) * Real.exp ξ := mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

/-- Derivative `HasDerivAt (poisTail b) (exp(-ξ) * ξ^(b - 1) / (b - 1)!) ξ` for `1 ≤ b`. -/
theorem hasDerivAt_poisTail {b : ℕ} (hb : 1 ≤ b) (ξ : ℝ) :
    HasDerivAt (poisTail b)
      (Real.exp (-ξ) * ξ ^ (b - 1) / (Nat.factorial (b - 1) : ℝ)) ξ := by
  let S : ℕ → ℝ → ℝ := fun m x => ∑ j ∈ Finset.range m, x ^ j / (Nat.factorial j : ℝ)
  have hS_der : ∀ m : ℕ, 1 ≤ m → HasDerivAt (S m) (S (m - 1) ξ) ξ := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [Nat.add_sub_cancel]
    have hsum : ∀ x : ℝ, S (m' + 1) x = 1 + ∑ j ∈ Finset.range m',
        x ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := fun x => by
      simp only [S, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      ring
    have hder_term : ∀ j ∈ Finset.range m',
        HasDerivAt (fun x : ℝ => x ^ (j + 1) / (Nat.factorial (j + 1) : ℝ))
          (ξ ^ j / (Nat.factorial j : ℝ)) ξ := fun j _ => by
      have hp := (hasDerivAt_pow (j + 1) ξ).div_const (Nat.factorial (j + 1) : ℝ)
      convert hp using 1
      have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac]
      have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial j : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel]
      field_simp [hne1, hne2]
    have htot := (hasDerivAt_const ξ (1 : ℝ)).fun_add (HasDerivAt.sum hder_term)
    have hfun : (fun x : ℝ => (1 : ℝ) + ∑ j ∈ Finset.range m',
        x ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) = S (m' + 1) := by
      ext x; exact (hsum x).symm
    have htot' : HasDerivAt (fun x : ℝ => (1 : ℝ) + ∑ j ∈ Finset.range m',
        x ^ (j + 1) / (Nat.factorial (j + 1) : ℝ))
        (0 + ∑ j ∈ Finset.range m', ξ ^ j / (Nat.factorial j : ℝ)) ξ := by
      simpa only [Finset.sum_apply] using htot
    rw [hfun] at htot'
    convert htot' using 1
    simp [S]
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-ξ)) ξ := by
    have h0 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-ξ) * -1) ξ :=
      (hasDerivAt_id ξ).fun_neg.exp
    convert h0 using 1; ring
  have hprod := he.fun_mul (hS_der b hb)
  have hsub := (hasDerivAt_const ξ (1 : ℝ)).fun_sub hprod
  change HasDerivAt (poisTail b) _ ξ at hsub
  convert hsub using 1
  have hb_split : S b ξ = S (b - 1) ξ + ξ ^ (b - 1) / (Nat.factorial (b - 1) : ℝ) := by
    have hb_eq : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hb_eq]
    simp [S, Finset.sum_range_succ]
  rw [hb_split]
  ring

/-- Derivative of `bucketCurve b` on `ξ > 0` for `1 ≤ b`. -/
theorem hasDerivAt_bucketCurve {b : ℕ} (hb : 1 ≤ b) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (bucketCurve b)
      (Real.exp (-ξ) * ξ ^ (b - 1) / (Nat.factorial (b - 1) : ℝ) *
        bucketSign b ξ / (poisTail b ξ) ^ 3) ξ := by
  have hpb_pos : 0 < poisTail b ξ := poisTail_pos b hξ
  have hnum_der := hasDerivAt_poisTail (by omega : 1 ≤ b + 1) ξ
  have hden_der := (hasDerivAt_poisTail hb ξ).fun_pow 2
  have hden_ne : (poisTail b ξ) ^ 2 ≠ 0 := pow_ne_zero 2 hpb_pos.ne'
  have hq := hnum_der.fun_div hden_der hden_ne
  change HasDerivAt (bucketCurve b) _ ξ at hq
  convert hq using 1
  have hb_fac : (Nat.factorial b : ℝ) = (b : ℝ) * (Nat.factorial (b - 1) : ℝ) := by
    have hb_eq : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hb_eq, Nat.factorial_succ]
    push_cast
    have : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
      rw [← Nat.cast_add_one, ← hb_eq]
    rw [this]
  have hxp : ξ ^ b = ξ * ξ ^ (b - 1) := by
    have hb_eq : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hb_eq, pow_succ']
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hfac0 : (Nat.factorial (b - 1) : ℝ) ≠ 0 := by positivity
  have hpb0 : poisTail b ξ ≠ 0 := hpb_pos.ne'
  unfold bucketSign
  simp only [Nat.add_sub_cancel]
  rw [hb_fac, hxp]
  field_simp [hb0, hfac0, hpb0]
  ring

/-- **`b = 1` Exact Collapse (`cBucket_one_eq_half`, `Pagh–Rodler '04`):**
For bucket size `b = 1`, `bucketCurve 1 ξ > 1 / 2` for every `ξ > 0` and `cBucket 1 = 1 / 2`. -/
theorem cBucket_one_eq_half : cBucket 1 = 1 / 2 := by
  have hlower : ∀ ξ : ℝ, 0 < ξ → (1 / 2 : ℝ) < bucketCurve 1 ξ := by
    intro ξ hξ
    have hp1 : poisTail 1 ξ = 1 - Real.exp (-ξ) := by simp [poisTail]
    have hp2 : poisTail 2 ξ = 1 - (1 + ξ) * Real.exp (-ξ) := by
      simp only [poisTail, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
      ring
    have hden_pos : 0 < (1 - Real.exp (-ξ)) ^ 2 := by
      have : Real.exp (-ξ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      positivity
    let f : ℝ → ℝ := fun x => Real.exp (2 * x) - 1 - 2 * x * Real.exp x
    have hf_der : ∀ x : ℝ, HasDerivAt f (2 * Real.exp x * (Real.exp x - 1 - x)) x := fun x => by
      have h1 : HasDerivAt (fun t => Real.exp (2 * t)) (Real.exp (2 * x) * 2) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).exp
      have h2 : HasDerivAt (fun t => 2 * t * Real.exp t)
          ((2 * 1) * Real.exp x + 2 * x * Real.exp x) x :=
        ((hasDerivAt_id x).const_mul (2 : ℝ)).fun_mul (Real.hasDerivAt_exp x)
      have h3 := (h1.fun_sub (hasDerivAt_const x (1 : ℝ))).fun_sub h2
      change HasDerivAt f _ x at h3
      convert h3 using 1
      rw [show (2 : ℝ) * x = x + x by ring, Real.exp_add]
      ring
    have hf_mono : StrictMonoOn f (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ => (hf_der x).continuousAt.continuousWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      rw [(hf_der x).deriv]
      have hlt : 0 < Real.exp x - 1 - x := by linarith [Real.add_one_lt_exp hx.ne']
      exact mul_pos (mul_pos (by norm_num) (Real.exp_pos x)) hlt
    have hf_pos : 0 < f ξ := by
      have := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hξ.le) hξ
      simpa [f] using this
    have hexp_pos : 0 < Real.exp (2 * ξ) := Real.exp_pos _
    have hexp_neg_lt : Real.exp (-2 * ξ) + 2 * ξ * Real.exp (-ξ) < 1 := by
      have hmul : Real.exp (-2 * ξ) * (Real.exp (2 * ξ) - 1 - 2 * ξ * Real.exp ξ) > 0 :=
        mul_pos (Real.exp_pos _) hf_pos
      have he1 : Real.exp (-2 * ξ) * Real.exp (2 * ξ) = 1 := by
        rw [← Real.exp_add, show -2 * ξ + 2 * ξ = 0 by ring, Real.exp_zero]
      have he2 : Real.exp (-2 * ξ) * (2 * ξ * Real.exp ξ) = 2 * ξ * Real.exp (-ξ) := by
        rw [mul_left_comm, ← Real.exp_add, show -2 * ξ + ξ = -ξ by ring]
      linarith
    have hcross : (1 - Real.exp (-ξ)) ^ 2 < 2 * (1 - (1 + ξ) * Real.exp (-ξ)) := by
      have hsq : Real.exp (-ξ) ^ 2 = Real.exp (-2 * ξ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linarith
    unfold bucketCurve
    rw [hp1, hp2, lt_div_iff₀ hden_pos]
    linarith
  have hge : 1 / 2 ≤ cBucket 1 := by
    unfold cBucket
    refine le_csInf ⟨bucketCurve 1 1, 1, zero_lt_one, rfl⟩ ?_
    rintro y ⟨ξ, hξ, rfl⟩
    exact (hlower ξ hξ).le
  have hle : cBucket 1 ≤ 1 / 2 := by
    by_contra hgt
    push Not at hgt
    let ε : ℝ := cBucket 1 - 1 / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let ξ : ℝ := min (1 / 4) (ε / 8)
    have hξ : 0 < ξ := lt_min (by norm_num) (by positivity)
    have hξ_le_qtr : ξ ≤ 1 / 4 := min_le_left _ _
    have hξ_le_eps : ξ ≤ ε / 8 := min_le_right _ _
    have hp1 : poisTail 1 ξ = 1 - Real.exp (-ξ) := by simp [poisTail]
    have hp2 : poisTail 2 ξ = 1 - (1 + ξ) * Real.exp (-ξ) := by
      simp only [poisTail, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
      ring
    have hlow1 : ξ - ξ ^ 2 / 2 ≤ 1 - Real.exp (-ξ) := by
      let g : ℝ → ℝ := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2)
      have hg_der : ∀ x : ℝ, HasDerivAt g (1 - x - Real.exp (-x)) x := fun x => by
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          have h0 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
            (hasDerivAt_id x).fun_neg.exp
          convert h0 using 1; ring
        have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (0 - 1 + x) x := by
          have h0 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2)
              (0 - 1 + (2 : ℕ) * x ^ (2 - 1) / 2) x :=
            ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).fun_add
              ((hasDerivAt_pow 2 x).div_const 2)
          convert h0 using 1; norm_num
        have h3 := h1.fun_sub h2
        change HasDerivAt g _ x at h3
        convert h3 using 1; ring
      have hg_anti : AntitoneOn g (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ => (hg_der x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_der x).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rw [interior_Ici] at hx
        rw [(hg_der x).deriv]
        have hadd := Real.add_one_le_exp (-x)
        linarith
      have hge0 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hξ.le) hξ.le
      simp only [g, neg_zero, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, add_zero] at hge0
      linarith
    have hupp2 : 1 - (1 + ξ) * Real.exp (-ξ) ≤ ξ ^ 2 / 2 + ξ ^ 3 := by
      have hexp := Real.exp_bound' hξ.le (by linarith : ξ ≤ 1) (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.cast_one, div_one, pow_one, Nat.cast_ofNat, Nat.factorial] at hexp
      have he1 : Real.exp ξ * Real.exp (-ξ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hel1 : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1_sub : 1 - (1 + ξ) * Real.exp (-ξ) = (Real.exp ξ - (1 + ξ)) * Real.exp (-ξ) := by
        rw [sub_mul, he1]
      have hbound : (Real.exp ξ - (1 + ξ)) ≤ ξ ^ 2 / 2 + ξ ^ 3 := by nlinarith
      exact h1_sub.symm ▸ le_trans (mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-ξ)).le)
        (mul_le_of_le_one_right (by positivity) hel1)
    have hden_ge : ξ ^ 2 * (1 - ξ) ≤ (1 - Real.exp (-ξ)) ^ 2 := by
      have h1 : 0 ≤ ξ * (1 - ξ / 2) := mul_nonneg hξ.le (by linarith)
      have h2 : (ξ * (1 - ξ / 2)) ^ 2 ≤ (1 - Real.exp (-ξ)) ^ 2 :=
        pow_le_pow_left₀ h1 (by linarith) 2
      have h3 : ξ ^ 2 * (1 - ξ) ≤ (ξ * (1 - ξ / 2)) ^ 2 := by nlinarith
      linarith
    have hcurve_le : bucketCurve 1 ξ ≤ (1 / 2 + ξ) / (1 - ξ) := by
      unfold bucketCurve
      rw [hp1, hp2]
      have hden_pos : 0 < ξ ^ 2 * (1 - ξ) := mul_pos (pow_pos hξ 2) (by linarith)
      have h1 : (1 - (1 + ξ) * Real.exp (-ξ)) / (1 - Real.exp (-ξ)) ^ 2 ≤
          (ξ ^ 2 * (1 / 2 + ξ)) / (ξ ^ 2 * (1 - ξ)) := by
        refine div_le_div₀ (by positivity) (by nlinarith) hden_pos hden_ge
      have hxi0 : ξ ≠ 0 := hξ.ne'
      have h2 : (ξ ^ 2 * (1 / 2 + ξ)) / (ξ ^ 2 * (1 - ξ)) = (1 / 2 + ξ) / (1 - ξ) := by
        field_simp [hxi0]
      linarith
    have hless : (1 / 2 + ξ) / (1 - ξ) < cBucket 1 := by
      rw [div_lt_iff₀ (by linarith : 0 < 1 - ξ)]
      dsimp only [ε] at hξ_le_eps
      nlinarith
    have hle_c : cBucket 1 ≤ bucketCurve 1 ξ := by
      apply csInf_le ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact div_nonneg (poisTail_pos 2 ht).le (sq_nonneg _)⟩
      exact ⟨ξ, hξ, rfl⟩
    linarith
  exact le_antisymm hle hge

/-- Increasing `b` strictly decreases `poisTail b ξ`. -/
theorem poisTail_antitone_b (b : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    poisTail (b + 1) ξ ≤ poisTail b ξ := by
  unfold poisTail
  rw [Finset.sum_range_succ]
  have hterm : 0 ≤ Real.exp (-ξ) * (ξ ^ b / (Nat.factorial b : ℝ)) := by positivity
  linarith

/-- For `1 ≤ b`, `poisTail b` is strictly increasing on `[0, ∞)`. -/
theorem poisTail_strictMonoOn {b : ℕ} (hb : 1 ≤ b) : StrictMonoOn (poisTail b) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ => (hasDerivAt_poisTail hb x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_poisTail hb x).deriv]
  have hx0 : 0 < x := hx
  positivity

/-- Normalized sign function `exp(ξ) * bucketSign b ξ / ξ^(2b)` used for global unimodality. -/
noncomputable def bucketSignNorm (b : ℕ) (ξ : ℝ) : ℝ :=
  Real.exp ξ * bucketSign b ξ / ξ ^ (2 * b)

/-- Truncated exponential polynomial `∑_{j < m} x^j / j!`. -/
noncomputable def expTailPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, x ^ j / (Nat.factorial j : ℝ)

/-- The derivative of the truncated exponential polynomial `expTailPoly (m + 1)` is `expTailPoly m`. -/
theorem hasDerivAt_expTailPoly {m : ℕ} (hm : 1 ≤ m) (ξ : ℝ) :
    HasDerivAt (expTailPoly m) (expTailPoly (m - 1) ξ) ξ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  have hsum : ∀ x : ℝ, expTailPoly (m' + 1) x = 1 + ∑ j ∈ Finset.range m',
      x ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := fun x => by
    simp only [expTailPoly, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  have hder : ∀ j ∈ Finset.range m',
      HasDerivAt (fun x : ℝ => x ^ (j + 1) / (Nat.factorial (j + 1) : ℝ))
        (ξ ^ j / (Nat.factorial j : ℝ)) ξ := fun j _ => by
    have hp := (hasDerivAt_pow (j + 1) ξ).div_const (Nat.factorial (j + 1) : ℝ)
    convert hp using 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    field_simp [h1, h2]
  have htot := (hasDerivAt_const ξ (1 : ℝ)).fun_add (HasDerivAt.sum hder)
  have hfun : (fun x : ℝ => (1 : ℝ) + ∑ j ∈ Finset.range m',
      x ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) = expTailPoly (m' + 1) := by
    ext x; exact (hsum x).symm
  have htot' : HasDerivAt (fun x : ℝ => (1 : ℝ) + ∑ j ∈ Finset.range m',
      x ^ (j + 1) / (Nat.factorial (j + 1) : ℝ))
      (0 + ∑ j ∈ Finset.range m', ξ ^ j / (Nat.factorial j : ℝ)) ξ := by
    simpa only [Finset.sum_apply] using htot
  rw [hfun] at htot'
  convert htot' using 1
  simp [expTailPoly]

/-- Algebraic expansion of `exp x * bucketSign b x` using `expTailPoly`. -/
private theorem exp_mul_bucketSign_eq {b : ℕ} (x : ℝ) :
    Real.exp x * bucketSign b x =
      (x / (b : ℝ) - 2) * Real.exp x - (x / (b : ℝ)) * expTailPoly b x +
        2 * expTailPoly (b + 1) x := by
  have hee : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold bucketSign poisTail expTailPoly
  calc
    Real.exp x * (x / (b : ℝ) * (1 - Real.exp (-x) * ∑ j ∈ Finset.range b, x ^ j / (Nat.factorial j : ℝ)) -
        2 * (1 - Real.exp (-x) * ∑ j ∈ Finset.range (b + 1), x ^ j / (Nat.factorial j : ℝ)))
        = (x / (b : ℝ)) * (Real.exp x - (Real.exp x * Real.exp (-x)) *
            ∑ j ∈ Finset.range b, x ^ j / (Nat.factorial j : ℝ)) -
          2 * (Real.exp x - (Real.exp x * Real.exp (-x)) *
            ∑ j ∈ Finset.range (b + 1), x ^ j / (Nat.factorial j : ℝ)) := by ring
    _ = (x / (b : ℝ) - 2) * Real.exp x - (x / (b : ℝ)) * ∑ j ∈ Finset.range b, x ^ j / (Nat.factorial j : ℝ) +
          2 * ∑ j ∈ Finset.range (b + 1), x ^ j / (Nat.factorial j : ℝ) := by
        rw [hee]; ring

/-- Global strict monotonicity of `bucketSignNorm b` on `(0, ∞)` for all `b ≥ 2`. -/
theorem bucketSignNorm_strictMonoOn {b : ℕ} (hb : 2 ≤ b) :
    StrictMonoOn (bucketSignNorm b) (Set.Ioi 0) := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  let H : ℝ → ℝ := fun x => Real.exp x * bucketSign b x
  have hH_eq : H = fun x : ℝ =>
      (x / (b : ℝ) - 2) * Real.exp x - (x / (b : ℝ)) * expTailPoly b x +
        2 * expTailPoly (b + 1) x := funext exp_mul_bucketSign_eq
  let H' : ℝ → ℝ := fun x =>
    (1 / (b : ℝ) + x / (b : ℝ) - 2) * Real.exp x - (1 / (b : ℝ)) * expTailPoly b x -
      (x / (b : ℝ)) * expTailPoly (b - 1) x + 2 * expTailPoly b x
  have hH_der : ∀ x : ℝ, HasDerivAt H (H' x) x := fun x => by
    rw [hH_eq]
    have h1 := ((hasDerivAt_id x).div_const (b : ℝ) |>.fun_sub (hasDerivAt_const x (2 : ℝ))).fun_mul
      (Real.hasDerivAt_exp x)
    have h2 := ((hasDerivAt_id x).div_const (b : ℝ)).fun_mul (hasDerivAt_expTailPoly (by omega : 1 ≤ b) x)
    have h3 := (hasDerivAt_expTailPoly (by omega : 1 ≤ b + 1) x).const_mul (2 : ℝ)
    convert (h1.fun_sub h2).fun_add h3 using 1
    · funext t; simp [id]
    · simp only [H', id_eq, Nat.add_sub_cancel]; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => ((hH_der x).fun_div (hasDerivAt_pow (2 * b) x)
      (pow_ne_zero (2 * b) (Set.mem_Ioi.mp hx).ne')).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioi] at hx
  have hx0 : 0 < x := hx
  have hdiv_der : HasDerivAt (bucketSignNorm b)
      ((x * H' x - (2 * (b : ℝ)) * H x) / x ^ (2 * b + 1)) x := by
    have hd := (hH_der x).fun_div (hasDerivAt_pow (2 * b) x) (pow_ne_zero (2 * b) hx0.ne')
    change HasDerivAt (bucketSignNorm b) _ x at hd
    convert hd using 1
    have h2b1 : x ^ (2 * b) = x * x ^ (2 * b - 1) := by
      rw [← pow_succ', show 2 * b - 1 + 1 = 2 * b by omega]
    have hpow2 : (x ^ (2 * b)) ^ 2 = x ^ (2 * b - 1) * x ^ (2 * b + 1) := by
      rw [← pow_mul, ← pow_add, show 2 * b - 1 + (2 * b + 1) = 2 * b * 2 by omega]
    rw [hpow2, h2b1]
    have hne1 : x ^ (2 * b - 1) ≠ 0 := pow_ne_zero _ hx0.ne'
    have hne2 : x ^ (2 * b + 1) ≠ 0 := pow_ne_zero _ hx0.ne'
    push_cast
    field_simp [hx0.ne', hne1, hne2]
  rw [hdiv_der.deriv]
  refine div_pos ?_ (pow_pos hx0 (2 * b + 1))
  let f : ℕ → ℝ := fun n => ((n : ℝ) * ((n : ℝ) - 1) / (b : ℝ)) * (x ^ n / (Nat.factorial n : ℝ))
  let g : ℕ → ℝ := fun n => (((1 - 4 * (b : ℝ)) * (n : ℝ)) / (b : ℝ)) * (x ^ n / (Nat.factorial n : ℝ))
  let h : ℕ → ℝ := fun n => ((4 * (b : ℝ) ^ 2) / (b : ℝ)) * (x ^ n / (Nat.factorial n : ℝ))
  have hf_sum : HasSum f ((x ^ 2 / (b : ℝ)) * Real.exp x) := by
    have h0 : HasSum (fun m : ℕ => f (m + 2)) ((x ^ 2 / (b : ℝ)) * Real.exp x) := by
      refine ((hasSum_exp_real x).mul_left (x ^ 2 / (b : ℝ))).congr_fun fun m => ?_
      dsimp only [f]
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (Nat.factorial m : ℝ) ≠ 0 := by positivity
      field_simp [hb0, hm1, hm2, hmf]; ring
    refine (hasSum_nat_add_iff' 2 (f := f)).mp ?_
    have h0sum : ∑ i ∈ Finset.range 2, f i = 0 := by simp [f, Finset.sum_range_succ]
    rw [h0sum, sub_zero]; exact h0
  have hg_sum : HasSum g ((((1 - 4 * (b : ℝ)) * x) / (b : ℝ)) * Real.exp x) := by
    have h0 : HasSum (fun m : ℕ => g (m + 1)) ((((1 - 4 * (b : ℝ)) * x) / (b : ℝ)) * Real.exp x) := by
      refine ((hasSum_exp_real x).mul_left (((1 - 4 * (b : ℝ)) * x) / (b : ℝ))).congr_fun fun m => ?_
      dsimp only [g]
      rw [Nat.factorial_succ]; push_cast
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (Nat.factorial m : ℝ) ≠ 0 := by positivity
      field_simp [hb0, hm1, hmf]; ring
    refine (hasSum_nat_add_iff' 1 (f := g)).mp ?_
    have h0sum : ∑ i ∈ Finset.range 1, g i = 0 := by simp [g]
    rw [h0sum, sub_zero]; exact h0
  have hh_sum : HasSum h (((4 * (b : ℝ) ^ 2) / (b : ℝ)) * Real.exp x) :=
    (hasSum_exp_real x).mul_left ((4 * (b : ℝ) ^ 2) / (b : ℝ))
  let term : ℕ → ℝ := fun n => (((n : ℝ) - 2 * (b : ℝ)) ^ 2 / (b : ℝ)) * (x ^ n / (Nat.factorial n : ℝ))
  have hterm_eq : ∀ n : ℕ, f n + g n + h n = term n := fun n => by
    dsimp only [f, g, h, term]; ring
  have htot_sum : HasSum term
      (((x ^ 2 + (1 - 4 * (b : ℝ)) * x + 4 * (b : ℝ) ^ 2) / (b : ℝ)) * Real.exp x) := by
    have ha := (hf_sum.add hg_sum).add hh_sum
    have hlim : (x ^ 2 / (b : ℝ)) * Real.exp x + (((1 - 4 * (b : ℝ)) * x) / (b : ℝ)) * Real.exp x +
        ((4 * (b : ℝ) ^ 2) / (b : ℝ)) * Real.exp x =
        ((x ^ 2 + (1 - 4 * (b : ℝ)) * x + 4 * (b : ℝ) ^ 2) / (b : ℝ)) * Real.exp x := by ring
    rw [hlim] at ha
    exact ha.congr_fun fun n => (hterm_eq n).symm
  have htail_sum := (hasSum_nat_add_iff' (b + 1) (f := term)).mpr htot_sum
  have hpoly_f : ∑ n ∈ Finset.range (b + 1), f n = (x ^ 2 / (b : ℝ)) * expTailPoly (b - 1) x := by
    rw [show b + 1 = (b - 1) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = 0 := by simp [f]
    simp only [hf0, hf1, add_zero, expTailPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [f]
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmf : (Nat.factorial m : ℝ) ≠ 0 := by positivity
    field_simp [hb0, hm1, hm2, hmf]; ring
  have hpoly_g : ∑ n ∈ Finset.range (b + 1), g n = (((1 - 4 * (b : ℝ)) * x) / (b : ℝ)) * expTailPoly b x := by
    rw [Finset.sum_range_succ']
    have hg0 : g 0 = 0 := by simp [g]
    simp only [hg0, add_zero, expTailPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [g]
    rw [Nat.factorial_succ]; push_cast
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmf : (Nat.factorial m : ℝ) ≠ 0 := by positivity
    field_simp [hb0, hm1, hmf]; ring
  have hpoly_h : ∑ n ∈ Finset.range (b + 1), h n = ((4 * (b : ℝ) ^ 2) / (b : ℝ)) * expTailPoly (b + 1) x := by
    simp only [h, expTailPoly, Finset.mul_sum]
  have hpoly_tot : ∑ n ∈ Finset.range (b + 1), term n =
      (x ^ 2 / (b : ℝ)) * expTailPoly (b - 1) x +
      (((1 - 4 * (b : ℝ)) * x) / (b : ℝ)) * expTailPoly b x +
      ((4 * (b : ℝ) ^ 2) / (b : ℝ)) * expTailPoly (b + 1) x := by
    rw [← hpoly_f, ← hpoly_g, ← hpoly_h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => (hterm_eq n).symm
  have hnum_eq : x * H' x - 2 * (b : ℝ) * H x =
      ((x ^ 2 + (1 - 4 * (b : ℝ)) * x + 4 * (b : ℝ) ^ 2) / (b : ℝ)) * Real.exp x -
        ∑ n ∈ Finset.range (b + 1), term n := by
    rw [hH_eq, hpoly_tot]; dsimp only [H']; field_simp [hb0]; ring
  rw [hnum_eq, ← htail_sum.tsum_eq]
  have hterm0 : 0 < term (0 + (b + 1)) := by
    dsimp only [term]
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hsq : 0 < (((0 + (b + 1) : ℕ) : ℝ) - 2 * (b : ℝ)) ^ 2 := by
      have : ((0 + (b + 1) : ℕ) : ℝ) - 2 * (b : ℝ) ≤ -1 := by push_cast; linarith
      nlinarith
    positivity
  exact lt_of_lt_of_le hterm0 (htail_sum.summable.le_tsum 0 fun m _ => by
    dsimp only [term]; positivity)

/-- Negativity `bucketSign b (1 / 4) < 0` for all `b ≥ 2`. -/
theorem bucketSign_neg_quarter {b : ℕ} (hb : 2 ≤ b) : bucketSign b (1 / 4) < 0 := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  let x : ℝ := 1 / 4
  have hx0 : 0 < x := by dsimp only [x]; norm_num
  have hx1 : x ≤ 1 := by dsimp only [x]; norm_num
  have hH_eq := exp_mul_bucketSign_eq (b := b) x
  let f : ℕ → ℝ := fun n => ((n : ℝ) / (b : ℝ)) * (x ^ n / (Nat.factorial n : ℝ))
  let g : ℕ → ℝ := fun n => (2 : ℝ) * (x ^ n / (Nat.factorial n : ℝ))
  have hf_sum : HasSum f ((x / (b : ℝ)) * Real.exp x) := by
    have h0 : HasSum (fun m : ℕ => f (m + 1)) ((x / (b : ℝ)) * Real.exp x) := by
      refine ((hasSum_exp_real x).mul_left (x / (b : ℝ))).congr_fun fun m => ?_
      dsimp only [f]
      rw [Nat.factorial_succ]; push_cast
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (Nat.factorial m : ℝ) ≠ 0 := by positivity
      field_simp [hb0, hm1, hmf]; ring
    refine (hasSum_nat_add_iff' 1 (f := f)).mp ?_
    have h0sum : ∑ i ∈ Finset.range 1, f i = 0 := by simp [f]
    rw [h0sum, sub_zero]; exact h0
  have hg_sum : HasSum g (2 * Real.exp x) := (hasSum_exp_real x).mul_left 2
  let u : ℕ → ℝ := fun n => (((n : ℝ) - 2 * (b : ℝ)) / (b : ℝ)) * (x ^ n / (Nat.factorial n : ℝ))
  have hu_eq : ∀ n : ℕ, f n - g n = u n := fun n => by
    dsimp only [f, g, u]; field_simp [hb0]
  have htot := (hf_sum.sub hg_sum).congr_fun fun n => (hu_eq n).symm
  have hlim_eq : (x / (b : ℝ)) * Real.exp x - 2 * Real.exp x = (x / (b : ℝ) - 2) * Real.exp x := by ring
  rw [hlim_eq] at htot
  have hpoly_f : ∑ n ∈ Finset.range (b + 1), f n = (x / (b : ℝ)) * expTailPoly b x := by
    rw [Finset.sum_range_succ']
    have hf0 : f 0 = 0 := by simp [f]
    simp only [hf0, add_zero, expTailPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [f]; rw [Nat.factorial_succ]; push_cast
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmf : (Nat.factorial m : ℝ) ≠ 0 := by positivity
    field_simp [hb0, hm1, hmf]; ring
  have hpoly_g : ∑ n ∈ Finset.range (b + 1), g n = 2 * expTailPoly (b + 1) x := by
    simp only [g, expTailPoly, Finset.mul_sum]
  have hsum_poly : (x / (b : ℝ) - 2) * Real.exp x - ∑ n ∈ Finset.range (b + 1), u n =
      Real.exp x * bucketSign b x := by
    rw [hH_eq]
    have hsplit : ∑ n ∈ Finset.range (b + 1), u n =
        ∑ n ∈ Finset.range (b + 1), f n - ∑ n ∈ Finset.range (b + 1), g n := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => (hu_eq n).symm
    rw [hsplit, hpoly_f, hpoly_g]; ring
  have htail_2 := (hasSum_nat_add_iff' (2 * b + 1) (f := u)).mpr htot
  have htail_2b : Real.exp x * bucketSign b x =
      (∑ j ∈ Finset.range b, u (b + 1 + j)) + ∑' m : ℕ, u (m + (2 * b + 1)) := by
    have hsplit_sum : ∑ i ∈ Finset.range (2 * b + 1), u i =
        ∑ i ∈ Finset.range (b + 1), u i + ∑ j ∈ Finset.range b, u (b + 1 + j) := by
      rw [show 2 * b + 1 = (b + 1) + b by omega, Finset.sum_range_add]
    have hts := htail_2.tsum_eq
    rw [hsplit_sum] at hts
    linarith [hsum_poly]
  have hneg_pref : ∑ j ∈ Finset.range b, u (b + 1 + j) ≤ u (b + 1) := by
    have h0_mem : 0 ∈ Finset.range b := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hrest_nonpos : ∑ j ∈ (Finset.range b).erase 0, u (b + 1 + j) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      have hjb : j < b := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      dsimp only [u]
      refine mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg ?_ hb_pos.le) (by positivity)
      have : ((b + 1 + j : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : b + 1 + j ≤ 2 * b)
      linarith
    simp only [add_zero]; linarith
  have hu_b1 : u (b + 1) ≤ -(1 / (b : ℝ)) * (x ^ (b + 1) / (Nat.factorial (b + 1) : ℝ)) := by
    dsimp only [u]
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hnum : ((b + 1 : ℕ) : ℝ) - 2 * (b : ℝ) ≤ -1 := by push_cast; linarith
    have hdiv : (((b + 1 : ℕ) : ℝ) - 2 * (b : ℝ)) / (b : ℝ) ≤ -(1 / (b : ℝ)) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right hnum hb_pos.le
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hpos_tail : ∑' m : ℕ, u (m + (2 * b + 1)) ≤
      (x / (b : ℝ)) * (x ^ (2 * b) * ((2 * (b : ℝ) + 1) / ((Nat.factorial (2 * b) : ℝ) * (2 * (b : ℝ))))) := by
    have hle_f : ∀ m : ℕ, u (m + (2 * b + 1)) ≤ f (m + (2 * b + 1)) := fun m => by
      dsimp only [u, f]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hb_pos.le) (by positivity)
    have hsum_f_tail := (hasSum_nat_add_iff' (2 * b + 1) (f := f)).mpr hf_sum
    have hsum_u_tail : HasSum (fun m => u (m + (2 * b + 1))) (∑' m : ℕ, u (m + (2 * b + 1))) :=
      ((hasSum_nat_add_iff' (2 * b + 1) (f := u)).mpr htot).summable.hasSum
    have hle_tsum : ∑' m : ℕ, u (m + (2 * b + 1)) ≤ ∑' m : ℕ, f (m + (2 * b + 1)) :=
      Summable.tsum_le_tsum hle_f hsum_u_tail.summable hsum_f_tail.summable
    have hexp_tail := (hasSum_nat_add_iff' (2 * b) (f := fun n => x ^ n / (Nat.factorial n : ℝ))).mpr
      (hasSum_exp_real x)
    have hf_eq : (fun m : ℕ => f (m + (2 * b + 1))) =
        fun m : ℕ => (x / (b : ℝ)) * (x ^ (m + 2 * b) / (Nat.factorial (m + 2 * b) : ℝ)) := by
      funext m; dsimp only [f]
      rw [show m + (2 * b + 1) = (m + 2 * b) + 1 by omega, Nat.factorial_succ]; push_cast
      have hm1 : ((m + 2 * b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (Nat.factorial (m + 2 * b) : ℝ) ≠ 0 := by positivity
      field_simp [hb0, hm1, hmf]; ring
    have hf_tsum_eq : ∑' m : ℕ, f (m + (2 * b + 1)) =
        (x / (b : ℝ)) * (Real.exp x - expTailPoly (2 * b) x) := by
      unfold expTailPoly; rw [hf_eq, tsum_mul_left, hexp_tail.tsum_eq]
    have hexp_bd := Real.exp_bound' hx0.le hx1 (show 0 < 2 * b by omega)
    have hdiff_le : Real.exp x - expTailPoly (2 * b) x ≤
        x ^ (2 * b) * (((2 * b : ℕ) : ℝ) + 1) / ((Nat.factorial (2 * b) : ℝ) * (2 * b : ℕ)) := by
      unfold expTailPoly at *; linarith
    have hdiff_le' : Real.exp x - expTailPoly (2 * b) x ≤
        x ^ (2 * b) * ((2 * (b : ℝ) + 1) / ((Nat.factorial (2 * b) : ℝ) * (2 * (b : ℝ)))) := by
      push_cast at hdiff_le; convert hdiff_le using 1; ring
    exact le_trans hle_tsum (hf_tsum_eq ▸ mul_le_mul_of_nonneg_left hdiff_le' (by positivity))
  have hlt_0 : -(1 / (b : ℝ)) * (x ^ (b + 1) / (Nat.factorial (b + 1) : ℝ)) +
      (x / (b : ℝ)) * (x ^ (2 * b) * ((2 * (b : ℝ) + 1) / ((Nat.factorial (2 * b) : ℝ) * (2 * (b : ℝ))))) < 0 := by
    have h2b_facR : (Nat.factorial (b + 1) : ℝ) * ((b : ℝ) + 2) ≤ (Nat.factorial (2 * b) : ℝ) := by
      have h2b_fac : Nat.factorial (b + 1) * (b + 2) ≤ Nat.factorial (2 * b) := by
        calc Nat.factorial (b + 1) * (b + 2) = Nat.factorial ((b + 1) + 1) := by
              rw [Nat.factorial_succ, Nat.mul_comm]; rfl
          _ ≤ Nat.factorial (2 * b) := Nat.factorial_le (by omega)
      exact_mod_cast h2b_fac
    have hx_pow : x ^ (2 * b) ≤ x ^ (b + 2) :=
      pow_le_pow_of_le_one hx0.le hx1 (by omega : b + 2 ≤ 2 * b)
    have h2b1_ratio : (2 * (b : ℝ) + 1) / (2 * (b : ℝ)) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
    have hb2_ge : (4 : ℝ) ≤ (b : ℝ) + 2 := by
      have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
    have hbound1 : (x / (b : ℝ)) * (x ^ (2 * b) * ((2 * (b : ℝ) + 1) / ((Nat.factorial (2 * b) : ℝ) * (2 * (b : ℝ))))) ≤
        (x / (b : ℝ)) * ((x ^ (b + 1) * x) * ((3 / 2) / ((Nat.factorial (b + 1) : ℝ) * 4))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity)
      · rw [← pow_succ]; exact hx_pow
      · rw [show (2 * (b : ℝ) + 1) / ((Nat.factorial (2 * b) : ℝ) * (2 * (b : ℝ))) =
            ((2 * (b : ℝ) + 1) / (2 * (b : ℝ))) / (Nat.factorial (2 * b) : ℝ) by ring]
        exact div_le_div₀ (by norm_num) h2b1_ratio (by positivity)
          (le_trans (mul_le_mul_of_nonneg_left hb2_ge (by positivity)) h2b_facR)
    have hcoef : (x ^ 2 * (3 / 2 / 4)) < 1 := by dsimp only [x]; norm_num
    have hpos_factor : 0 < (1 / (b : ℝ)) * (x ^ (b + 1) / (Nat.factorial (b + 1) : ℝ)) := by positivity
    have hbound2 : (x / (b : ℝ)) * ((x ^ (b + 1) * x) * ((3 / 2) / ((Nat.factorial (b + 1) : ℝ) * 4))) =
        (x ^ 2 * (3 / 2 / 4)) * ((1 / (b : ℝ)) * (x ^ (b + 1) / (Nat.factorial (b + 1) : ℝ))) := by ring
    linarith [mul_lt_mul_of_pos_right hcoef hpos_factor]
  have hH_neg : Real.exp x * bucketSign b x < 0 := by linarith
  exact ((mul_neg_iff.mp hH_neg).resolve_right (fun ⟨h1, _⟩ => lt_asymm (Real.exp_pos x) h1)).2

/-- Positivity `0 < bucketSign b (2 * b)` via `bucketSign b (2 * b) = 2 * exp(-2b) * (2b)^b / b!`. -/
theorem bucketSign_pos_two_b {b : ℕ} (hb : 1 ≤ b) : 0 < bucketSign b (2 * (b : ℝ)) := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have heq : bucketSign b (2 * (b : ℝ)) =
      2 * (Real.exp (-(2 * (b : ℝ))) * ((2 * (b : ℝ)) ^ b / (Nat.factorial b : ℝ))) := by
    unfold bucketSign poisTail
    rw [show 2 * (b : ℝ) / (b : ℝ) = 2 by field_simp [hb0], Finset.sum_range_succ]
    ring
  rw [heq]
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  positivity

/-- Uniform upper bound `cBucket b < 1` for all bucket sizes `b ≥ 1`. -/
theorem cBucket_lt_one {b : ℕ} (hb : 1 ≤ b) : cBucket b < 1 := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · rw [cBucket_one_eq_half]; norm_num
  · have hpos : (0 : ℝ) < 2 * (b : ℝ) := by positivity
    have hle : cBucket b ≤ bucketCurve b (2 * (b : ℝ)) :=
      csInf_le ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact div_nonneg (poisTail_pos (b + 1) ht).le (sq_nonneg _)⟩
        ⟨2 * (b : ℝ), hpos, rfl⟩
    let ξ : ℝ := 2 * (b : ℝ)
    have hstep_m : ∀ m : ℕ, m < b →
        ξ ^ m / (Nat.factorial m : ℝ) ≤
          (1 / 2 : ℝ) * (ξ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
      intro m hm
      rw [Nat.factorial_succ, pow_succ']; push_cast
      have hfac0 : (Nat.factorial m : ℝ) ≠ 0 := by positivity
      have hb_pos : (0 : ℝ) < b := by positivity
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hm
      have hdiv : (((m : ℝ) + 1) / (2 * (b : ℝ))) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast at hm1_le; linarith
      calc
        ξ ^ m / (Nat.factorial m : ℝ)
            = (((m : ℝ) + 1) / (2 * (b : ℝ))) *
                (ξ * ξ ^ m / (((m : ℝ) + 1) * (Nat.factorial m : ℝ))) := by
              dsimp only [ξ]; field_simp [hb_pos.ne', hfac0]
        _ ≤ (1 / 2 : ℝ) * (ξ * ξ ^ m / (((m : ℝ) + 1) * (Nat.factorial m : ℝ))) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
    have hterm_k : ∀ k : ℕ, k ≤ b → ∀ j : ℕ, j + k = b →
        ξ ^ j / (Nat.factorial j : ℝ) ≤ (1 / 2 : ℝ) ^ k * (ξ ^ b / (Nat.factorial b : ℝ)) := by
      intro k
      induction k with
      | zero => intro _ j hj; simp [show j = b by omega]
      | succ k ih =>
          intro hkb j hjk
          have hj_lt : j < b := by omega
          calc
            ξ ^ j / (Nat.factorial j : ℝ)
                ≤ (1 / 2 : ℝ) * (ξ ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) := hstep_m j hj_lt
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (ξ ^ b / (Nat.factorial b : ℝ))) :=
                mul_le_mul_of_nonneg_left (ih (by omega) (j + 1) (by omega)) (by norm_num)
            _ = (1 / 2 : ℝ) ^ (k + 1) * (ξ ^ b / (Nat.factorial b : ℝ)) := by rw [pow_succ']; ring
    have hhalf_sum : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
    have hpoly_le : expTailPoly b ξ ≤ (1 - (1 / 2 : ℝ) ^ b) * (ξ ^ b / (Nat.factorial b : ℝ)) := by
      calc
        expTailPoly b ξ
            = ∑ j ∈ Finset.range b, ξ ^ j / (Nat.factorial j : ℝ) := rfl
        _ ≤ ∑ j ∈ Finset.range b, (1 / 2 : ℝ) ^ (b - j) * (ξ ^ b / (Nat.factorial b : ℝ)) :=
            Finset.sum_le_sum fun j hj => hterm_k (b - j) (Nat.sub_le _ _) j
              (Nat.add_sub_of_le (Finset.mem_range.mp hj).le)
        _ = (∑ j ∈ Finset.range b, (1 / 2 : ℝ) ^ (b - j)) * (ξ ^ b / (Nat.factorial b : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
        _ = (∑ i ∈ Finset.range b, (1 / 2 : ℝ) ^ (i + 1)) * (ξ ^ b / (Nat.factorial b : ℝ)) := by
            congr 1
            rw [← Finset.sum_range_reflect (fun i => (1 / 2 : ℝ) ^ (i + 1)) b]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjb : j < b := Finset.mem_range.mp hj
            rw [show b - 1 - j + 1 = b - j by omega]
        _ = (1 - (1 / 2 : ℝ) ^ b) * (ξ ^ b / (Nat.factorial b : ℝ)) := by rw [hhalf_sum]
    have hpoly_lt : expTailPoly b ξ < ξ ^ b / (Nat.factorial b : ℝ) := by
      have hterm_pos : 0 < ξ ^ b / (Nat.factorial b : ℝ) := by positivity
      have hlt1 : 1 - (1 / 2 : ℝ) ^ b < 1 := by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) b]
      nlinarith
    let u := Real.exp (-ξ) * expTailPoly b ξ
    let d := Real.exp (-ξ) * (ξ ^ b / (Nat.factorial b : ℝ))
    have hu_lt_d : u < d := mul_lt_mul_of_pos_left hpoly_lt (Real.exp_pos (-ξ))
    have hp_pos : 0 < poisTail b ξ := poisTail_pos b hpos
    have hu_nn : 0 ≤ u :=
      mul_nonneg (Real.exp_pos (-ξ)).le (Finset.sum_nonneg fun j _ => by positivity)
    have hpb_eq : poisTail b ξ = 1 - u := rfl
    have hpb1_eq : poisTail (b + 1) ξ = 1 - u - d := by
      unfold poisTail; rw [Finset.sum_range_succ]; dsimp only [u, d, expTailPoly]; ring
    have h1u_pos : 0 < 1 - u := hpb_eq ▸ hp_pos
    have h1u_le1 : 1 - u ≤ 1 := by linarith
    have hnum_lt_den : 1 - u - d < (1 - u) ^ 2 := by nlinarith
    have hcurve_lt1 : bucketCurve b ξ < 1 := by
      unfold bucketCurve
      rw [div_lt_one (pow_pos hp_pos 2), hpb1_eq, hpb_eq]
      exact hnum_lt_den
    exact lt_of_le_of_lt hle hcurve_lt1

/-- Existence and global minimality of the unique `bucketSign b` root `ξ_* ∈ (1/4, 2b)` for
every `b ≥ 2`, giving `cBucket b = bucketCurve b ξ_*`. -/
theorem cBucket_attained_by_sign_root {b : ℕ} (hb : 2 ≤ b) :
    ∃ ξstar ∈ Set.Ioo ((1 / 4 : ℝ)) (2 * (b : ℝ)),
      bucketSign b ξstar = 0 ∧
      cBucket b = bucketCurve b ξstar ∧
      (∀ ξ : ℝ, 0 < ξ → bucketCurve b ξstar ≤ bucketCurve b ξ) := by
  have hb1 : 1 ≤ b := by omega
  have hneg : bucketSign b (1 / 4) < 0 := bucketSign_neg_quarter hb
  have hpos : 0 < bucketSign b (2 * (b : ℝ)) := bucketSign_pos_two_b hb1
  have hab : (1 / 4 : ℝ) ≤ 2 * (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hcont : ContinuousOn (bucketSign b) (Set.Icc (1 / 4 : ℝ) (2 * (b : ℝ))) := fun x _ => by
    unfold bucketSign
    have h1 := ((hasDerivAt_id x).div_const (b : ℝ)).fun_mul (hasDerivAt_poisTail hb1 x)
    have h2 := (hasDerivAt_poisTail (by omega : 1 ≤ b + 1) x).const_mul (2 : ℝ)
    exact (h1.fun_sub h2).continuousAt.continuousWithinAt
  obtain ⟨ξstar, hmem, hroot⟩ := intermediate_value_Icc hab hcont ⟨hneg.le, hpos.le⟩
  have hξ_gt : (1 / 4 : ℝ) < ξstar :=
    lt_of_le_of_ne hmem.1 fun heq => by rw [← heq] at hroot; linarith
  have hξ_lt : ξstar < 2 * (b : ℝ) :=
    lt_of_le_of_ne hmem.2 fun heq => by rw [heq] at hroot; linarith
  have hξ_pos : 0 < ξstar := by linarith
  have hmono := bucketSignNorm_strictMonoOn hb
  have hnorm0 : bucketSignNorm b ξstar = 0 := by
    unfold bucketSignNorm; rw [hroot, mul_zero, zero_div]
  have hsign_neg : ∀ ξ ∈ Set.Ioo (0 : ℝ) ξstar, bucketSign b ξ < 0 := fun ξ hξ => by
    have hlt := hmono hξ.1 hξ_pos hξ.2
    rw [hnorm0] at hlt
    by_contra hge; push Not at hge
    have hnn : 0 ≤ bucketSignNorm b ξ :=
      div_nonneg (mul_nonneg (Real.exp_pos ξ).le hge) (pow_nonneg hξ.1.le _)
    linarith
  have hsign_pos : ∀ ξ ∈ Set.Ioi ξstar, 0 < bucketSign b ξ := fun ξ hξ => by
    have hlt := hmono hξ_pos (lt_trans hξ_pos hξ) hξ
    rw [hnorm0] at hlt
    by_contra hle; push Not at hle
    have hnp : bucketSignNorm b ξ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ξ).le hle)
        (pow_nonneg (lt_trans hξ_pos hξ).le _)
    linarith
  have hanti_left : AntitoneOn (bucketCurve b) (Set.Ioc 0 ξstar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 ξstar)
      (fun x hx => (hasDerivAt_bucketCurve hb1 hx.1).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioc] at hx
        exact (hasDerivAt_bucketCurve hb1 hx.1).differentiableAt.differentiableWithinAt)
      ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_bucketCurve hb1 hx.1).deriv]
    have hx_pos := hx.1
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg hx_pos.le _)) (Nat.cast_nonneg _)) (hsign_neg x hx).le)
      (pow_pos (poisTail_pos b hx_pos) 3).le
  have hmono_right : MonotoneOn (bucketCurve b) (Set.Ici ξstar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici ξstar)
      (fun x hx => (hasDerivAt_bucketCurve hb1 (lt_of_lt_of_le hξ_pos hx)).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        exact (hasDerivAt_bucketCurve hb1 (lt_trans hξ_pos hx)).differentiableAt.differentiableWithinAt)
      ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans hξ_pos hx
    rw [(hasDerivAt_bucketCurve hb1 hx0).deriv]
    exact div_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg hx0.le _)) (Nat.cast_nonneg _)) (hsign_pos x hx).le)
      (pow_pos (poisTail_pos b hx0) 3).le
  have hmin_all : ∀ ξ : ℝ, 0 < ξ → bucketCurve b ξstar ≤ bucketCurve b ξ := fun ξ hξ => by
    rcases le_or_gt ξ ξstar with hle | hgt
    · exact hanti_left ⟨hξ, hle⟩ ⟨hξ_pos, le_rfl⟩ hle
    · exact hmono_right (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt.le
  have hc_eq : cBucket b = bucketCurve b ξstar := by
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact div_nonneg (poisTail_pos (b + 1) ht).le (sq_nonneg _)⟩
        ⟨ξstar, hξ_pos, rfl⟩
    · unfold cBucket
      exact le_csInf ⟨bucketCurve b ξstar, ⟨ξstar, hξ_pos, rfl⟩⟩ fun _ ⟨ξ, hξ, hy⟩ =>
        hy ▸ hmin_all ξ hξ
  exact ⟨ξstar, ⟨hξ_gt, hξ_lt⟩, hroot, hc_eq, hmin_all⟩

/-- Bracket certificate polynomial for `expTailPoly`. -/
def expTailPolyQ (m : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range m, x ^ j / (Nat.factorial j : ℚ)

/-- Rational bracket check proving `lo < cBucket b < hi` when `b ≥ 2`. -/
def checkCBucketInterval (b M N : ℕ) (x_lo x_hi lo hi : ℚ) : Prop :=
  let elo1 := expNegLoQ x_lo M N
  let ehi1 := expNegHiQ x_lo M N
  let elo2 := expNegLoQ x_hi M N
  let ehi2 := expNegHiQ x_hi M N
  let p_b_lo1 := 1 - ehi1 * expTailPolyQ b x_lo
  let p_b_hi1 := 1 - elo1 * expTailPolyQ b x_lo
  let p_b_lo2 := 1 - ehi2 * expTailPolyQ b x_hi
  let p_b_hi2 := 1 - elo2 * expTailPolyQ b x_hi
  let p_b1_lo1 := 1 - ehi1 * expTailPolyQ (b + 1) x_lo
  let p_b1_hi1 := 1 - elo1 * expTailPolyQ (b + 1) x_lo
  let p_b1_hi2 := 1 - elo2 * expTailPolyQ (b + 1) x_hi
  (0 < x_lo) ∧ (x_lo ≤ x_hi) ∧ (x_hi ≤ M) ∧
  (0 < p_b_lo1) ∧ (0 < p_b1_lo1) ∧
  ((x_lo / (b : ℚ)) * p_b_hi1 - 2 * p_b1_lo1 ≤ 0) ∧
  (0 ≤ (x_hi / (b : ℚ)) * p_b_lo2 - 2 * p_b1_hi2) ∧
  (lo < p_b1_lo1 / p_b_hi2 ^ 2) ∧
  (p_b1_hi1 / p_b_lo1 ^ 2 < hi)

/-- Helper bounding `poisTail m x` from rational bounds `[lo, hi]` on `exp(-x)`. -/
private theorem poisTail_bounds_of_expNeg {lo hi x : ℝ} (hx : 0 ≤ x)
    (hlo : lo ≤ Real.exp (-x)) (hhi : Real.exp (-x) ≤ hi) (m : ℕ) :
    1 - hi * expTailPoly m x ≤ poisTail m x ∧ poisTail m x ≤ 1 - lo * expTailPoly m x := by
  have hp_nn : 0 ≤ expTailPoly m x :=
    Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg hx j) (Nat.cast_nonneg _)
  change 1 - hi * expTailPoly m x ≤ 1 - Real.exp (-x) * expTailPoly m x ∧
    1 - Real.exp (-x) * expTailPoly m x ≤ 1 - lo * expTailPoly m x
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hlo hp_nn, mul_le_mul_of_nonneg_right hhi hp_nn]

/-- Soundness of `checkCBucketInterval` for any `b ≥ 2`, `M > 0`, `N > 0`. -/
theorem cBucket_interval_of_check {b M N : ℕ} (hb : 2 ≤ b) (hM : 0 < M) (hN : 0 < N)
    {x_lo x_hi lo hi : ℚ} (hcheck : checkCBucketInterval b M N x_lo x_hi lo hi) :
    (lo : ℝ) < cBucket b ∧ cBucket b < (hi : ℝ) := by
  rcases hcheck with ⟨hxlo_pos, hxlohi, hxhiM, hpblo_pos, hpb1lo_pos, hs1, hs2, hlo, hhi⟩
  have hb1 : 1 ≤ b := by omega
  have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have h1 := expNeg_bounds (by linarith : 0 ≤ x_lo) hM (by linarith) hN
  have h2 := expNeg_bounds (by linarith : 0 ≤ x_hi) hM hxhiM hN
  have hxlo_nn : (0 : ℝ) ≤ (x_lo : ℝ) := by exact_mod_cast hxlo_pos.le
  have hxhi_nn : (0 : ℝ) ≤ (x_hi : ℝ) := by exact_mod_cast (le_trans hxlo_pos.le hxlohi)
  have hxlo_posR : (0 : ℝ) < (x_lo : ℝ) := by exact_mod_cast hxlo_pos
  have hxhi_posR : (0 : ℝ) < (x_hi : ℝ) := lt_of_lt_of_le hxlo_posR (by exact_mod_cast hxlohi)
  have hcastPoly : ∀ (m : ℕ) (x : ℚ), (expTailPolyQ m x : ℝ) = expTailPoly m (x : ℝ) := fun m x => by
    unfold expTailPolyQ expTailPoly; push_cast; rfl
  have hb1_1 := poisTail_bounds_of_expNeg hxlo_nn h1.1 h1.2 b
  have hbb1_1 := poisTail_bounds_of_expNeg hxlo_nn h1.1 h1.2 (b + 1)
  have hb1_2 := poisTail_bounds_of_expNeg hxhi_nn h2.1 h2.2 b
  have hbb1_2 := poisTail_bounds_of_expNeg hxhi_nn h2.1 h2.2 (b + 1)
  have hs1R : bucketSign b (x_lo : ℝ) ≤ 0 := by
    have hq : ((x_lo : ℝ) / (b : ℝ)) * (1 - (expNegLoQ x_lo M N : ℝ) * expTailPoly b (x_lo : ℝ)) -
        2 * (1 - (expNegHiQ x_lo M N : ℝ) * expTailPoly (b + 1) (x_lo : ℝ)) ≤ 0 := by
      rw [← hcastPoly b x_lo, ← hcastPoly (b + 1) x_lo]; exact_mod_cast hs1
    unfold bucketSign
    have hm1 := mul_le_mul_of_nonneg_left hb1_1.2 (div_nonneg hxlo_nn hb_posR.le)
    linarith [hbb1_1.1]
  have hs2R : 0 ≤ bucketSign b (x_hi : ℝ) := by
    have hq : 0 ≤ ((x_hi : ℝ) / (b : ℝ)) * (1 - (expNegHiQ x_hi M N : ℝ) * expTailPoly b (x_hi : ℝ)) -
        2 * (1 - (expNegLoQ x_hi M N : ℝ) * expTailPoly (b + 1) (x_hi : ℝ)) := by
      rw [← hcastPoly b x_hi, ← hcastPoly (b + 1) x_hi]; exact_mod_cast hs2
    unfold bucketSign
    have hm2 := mul_le_mul_of_nonneg_left hb1_2.1 (div_nonneg hxhi_nn hb_posR.le)
    linarith [hbb1_2.2]
  obtain ⟨ξstar, hξmem, hroot, hc_eq, hmin⟩ := cBucket_attained_by_sign_root hb
  have hξ_pos : 0 < ξstar := lt_trans (by norm_num) hξmem.1
  have hmono := bucketSignNorm_strictMonoOn hb
  have hxlo_le_ξ : (x_lo : ℝ) ≤ ξstar := by
    by_contra hlt; push Not at hlt
    have hsm := hmono hξ_pos hxlo_posR hlt
    rw [show bucketSignNorm b ξstar = 0 by unfold bucketSignNorm; rw [hroot, mul_zero, zero_div]] at hsm
    have hnp : bucketSignNorm b (x_lo : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hs1R)
        (pow_nonneg hxlo_nn _)
    linarith
  have hξ_le_xhi : ξstar ≤ (x_hi : ℝ) := by
    by_contra hlt; push Not at hlt
    have hsm := hmono hxhi_posR hξ_pos hlt
    rw [show bucketSignNorm b ξstar = 0 by unfold bucketSignNorm; rw [hroot, mul_zero, zero_div]] at hsm
    have hnn : 0 ≤ bucketSignNorm b (x_hi : ℝ) :=
      div_nonneg (mul_nonneg (Real.exp_pos _).le hs2R) (pow_nonneg hxhi_nn _)
    linarith
  have hup_c : cBucket b ≤ bucketCurve b (x_lo : ℝ) := hc_eq ▸ hmin (x_lo : ℝ) hxlo_posR
  have hpblo_posR : 0 < 1 - (expNegHiQ x_lo M N : ℝ) * expTailPoly b (x_lo : ℝ) := by
    rw [← hcastPoly b x_lo]; exact_mod_cast hpblo_pos
  have hloR : (lo : ℝ) < (1 - (expNegHiQ x_lo M N : ℝ) * expTailPoly (b + 1) (x_lo : ℝ)) /
      (1 - (expNegLoQ x_hi M N : ℝ) * expTailPoly b (x_hi : ℝ)) ^ 2 := by
    rw [← hcastPoly (b + 1) x_lo, ← hcastPoly b x_hi]; exact_mod_cast hlo
  have hhiR : (1 - (expNegLoQ x_lo M N : ℝ) * expTailPoly (b + 1) (x_lo : ℝ)) /
      (1 - (expNegHiQ x_lo M N : ℝ) * expTailPoly b (x_lo : ℝ)) ^ 2 < (hi : ℝ) := by
    rw [← hcastPoly (b + 1) x_lo, ← hcastPoly b x_lo]; exact_mod_cast hhi
  have hp_star_pos : 0 < poisTail b ξstar := poisTail_pos b hξ_pos
  have hmono_b1 : poisTail (b + 1) (x_lo : ℝ) ≤ poisTail (b + 1) ξstar :=
    (poisTail_strictMonoOn (by omega : 1 ≤ b + 1)).monotoneOn hxlo_nn hξ_pos.le hxlo_le_ξ
  have hmono_b : poisTail b ξstar ≤ poisTail b (x_hi : ℝ) :=
    (poisTail_strictMonoOn hb1).monotoneOn hξ_pos.le hxhi_nn hξ_le_xhi
  have hlo_bound : (1 - (expNegHiQ x_lo M N : ℝ) * expTailPoly (b + 1) (x_lo : ℝ)) /
      (1 - (expNegLoQ x_hi M N : ℝ) * expTailPoly b (x_hi : ℝ)) ^ 2 ≤ cBucket b := by
    rw [hc_eq, bucketCurve]
    exact div_le_div₀ (poisTail_pos (b + 1) hξ_pos).le (le_trans hbb1_1.1 hmono_b1)
      (pow_pos hp_star_pos 2) (pow_le_pow_left₀ hp_star_pos.le (le_trans hmono_b hb1_2.2) 2)
  have hhi_bound : cBucket b ≤ (1 - (expNegLoQ x_lo M N : ℝ) * expTailPoly (b + 1) (x_lo : ℝ)) /
      (1 - (expNegHiQ x_lo M N : ℝ) * expTailPoly b (x_lo : ℝ)) ^ 2 := by
    refine le_trans hup_c ?_
    unfold bucketCurve
    exact div_le_div₀ (le_trans (poisTail_pos (b + 1) hxlo_posR).le hbb1_1.2) hbb1_1.2
      (pow_pos hpblo_posR 2) (pow_le_pow_left₀ hpblo_posR.le hb1_1.1 2)
  exact ⟨lt_of_lt_of_le hloR hlo_bound, lt_of_le_of_lt hhi_bound hhiR⟩

/-- **`DW '07` / `FKP '16` Certified `(2, b)` Threshold Intervals (`cBucket_b2_to_b4_intervals`):**
`cBucket 2 ∈ (0.8969, 0.8971)`, `cBucket 3 ∈ (0.9591, 0.9593)`, `cBucket 4 ∈ (0.9803, 0.9805)`. -/
theorem cBucket_b2_to_b4_intervals :
    ((8969 / 10000 : ℝ) < cBucket 2 ∧ cBucket 2 < 8971 / 10000) ∧
    ((9591 / 10000 : ℝ) < cBucket 3 ∧ cBucket 3 < 9593 / 10000) ∧
    ((9803 / 10000 : ℝ) < cBucket 4 ∧ cBucket 4 < 9805 / 10000) := by
  have h2 : checkCBucketInterval 2 16 8 (26879 / 10000) (26881 / 10000) (8969 / 10000) (8971 / 10000) := by
    norm_num [checkCBucketInterval, expNegLoQ, expNegHiQ, expUnitLoQ, expUnitHiQ, expTailPolyQ,
      Finset.sum_range_succ, Nat.factorial]
  have h3 : checkCBucketInterval 3 16 8 (50714 / 10000) (50716 / 10000) (9591 / 10000) (9593 / 10000) := by
    norm_num [checkCBucketInterval, expNegLoQ, expNegHiQ, expUnitLoQ, expUnitHiQ, expTailPolyQ,
      Finset.sum_range_succ, Nat.factorial]
  have h4 : checkCBucketInterval 4 16 8 (73216 / 10000) (73218 / 10000) (9803 / 10000) (9805 / 10000) := by
    norm_num [checkCBucketInterval, expNegLoQ, expNegHiQ, expUnitLoQ, expUnitHiQ, expTailPolyQ,
      Finset.sum_range_succ, Nat.factorial]
  refine ⟨?_, ?_, ?_⟩
  · simpa using cBucket_interval_of_check (by norm_num) (by norm_num) (by norm_num) h2
  · simpa using cBucket_interval_of_check (by norm_num) (by norm_num) (by norm_num) h3
  · simpa using cBucket_interval_of_check (by norm_num) (by norm_num) (by norm_num) h4

/-- **`(2, b)` Threshold Strict Ladder for `b = 1..4` (`cBucket_strictMono_four`):**
`1 / 2 = cBucket 1 < cBucket 2 < cBucket 3 < cBucket 4 < 1`. -/
theorem cBucket_strictMono_four :
    (1 / 2 : ℝ) = cBucket 1 ∧ cBucket 1 < cBucket 2 ∧ cBucket 2 < cBucket 3 ∧
      cBucket 3 < cBucket 4 ∧ cBucket 4 < 1 := by
  have h1 := cBucket_one_eq_half
  obtain ⟨⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h4l, h4u⟩⟩ := cBucket_b2_to_b4_intervals
  exact ⟨h1.symm, by linarith, by linarith, by linarith, by linarith⟩

end BucketizedCuckoo

/-! ## Section 2: `(1 + e^{-k})nr`-Bit `F_2` Static Retrieval (`Dietzfelbinger–Pagh '08`) -/

section F2StaticRetrievalDP08

open PNP.KAryCuckooTwoCoreOrientabilityCore Matrix

/-- Information-theoretic pigeonhole lower bound: any `S`-bit static retrieval data structure
representing all maps `Fin n → (Fin r → ZMod 2)` requires `n * r ≤ S`. -/
theorem retrieval_space_pigeonhole_lb {n r S : ℕ}
    (decode : (Fin S → ZMod 2) → (Fin n → Fin r → ZMod 2))
    (hcov : ∀ f : Fin n → Fin r → ZMod 2, ∃ mem : Fin S → ZMod 2, decode mem = f) :
    n * r ≤ S := by
  choose enc henc using hcov
  have hinj : Function.Injective enc := fun f g hfg => by
    have := congrArg decode hfg
    simpa only [henc] using this
  have hcard := Fintype.card_le_of_injective enc hinj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  rw [← pow_mul, mul_comm r n] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

/-- Support `F_2` incidence matrix of `H : KHypergraph n m k`: entry `(i, v)` is `1` iff
`v ∈ H.choices i`. -/
def setIncidence2 {n m k : ℕ} (H : KHypergraph n m k) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun i v => if v ∈ H.choices i then 1 else 0

/-- Parity `F_2` incidence matrix of `H : KHypergraph n m k`: entry `(i, v)` counts the parity of
multiplicity of `v` among `H.endpoints i`. -/
def parityIncidence2 {n m k : ℕ} (H : KHypergraph n m k) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun i v => ∑ j : Fin k, if H.endpoints i j = v then 1 else 0

/-- Full row rank over `F_2`: the rows of `M : Matrix (Fin n) (Fin m) (ZMod 2)` are linearly
independent over `ZMod 2`. -/
def FullRowRank2 {n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) M.row

/-- Equivalence `FullRowRank2 M ↔ M.rank = n`. -/
theorem fullRowRank2_iff_rank_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod 2)) :
    FullRowRank2 M ↔ M.rank = n := by
  unfold FullRowRank2
  constructor
  · intro h
    exact h.rank_matrix.trans (Fintype.card_fin n)
  · intro hr
    rw [Matrix.rank_eq_finrank_span_row] at hr
    exact linearIndependent_iff_card_eq_finrank_span.mpr ((Fintype.card_fin n).trans hr.symm)

/-- Every element of `ZMod 2` is `0` or `1`. -/
private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Combinatorial characterization of `F_2` full row rank: `FullRowRank2 M` holds iff no nonempty
subset of rows sums to the zero vector mod 2. -/
theorem fullRowRank2_iff_no_nonempty_zero_sum {n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod 2)) :
    FullRowRank2 M ↔ ∀ A : Finset (Fin n), A.Nonempty → ∃ v : Fin m, ∑ i ∈ A, M i v ≠ 0 := by
  unfold FullRowRank2
  rw [linearIndependent_iff']
  constructor
  · intro h A ⟨i₀, hi₀⟩
    by_contra hall
    push Not at hall
    have hzero : ∑ i ∈ A, (1 : ZMod 2) • M.row i = 0 := by
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
      exact hall v
    exact one_ne_zero (h A (fun _ => 1) hzero i₀ hi₀)
  · intro hno s g hsum i hi
    by_contra hgi
    let A : Finset (Fin n) := s.filter fun j => g j ≠ 0
    have hAne : A.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    obtain ⟨v, hv⟩ := hno A hAne
    apply hv
    have hrow := congrFun hsum v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
    have hsplit : ∑ j ∈ s, g j * M.row j v = ∑ j ∈ A, M j v := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun j => g j ≠ 0)]
      have hz : ∑ j ∈ s.filter (fun j => ¬ g j ≠ 0), g j * M.row j v = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hg0 : g j = 0 := by simpa using (Finset.mem_filter.mp hj).2
          simp [hg0]
      have h1 : ∑ j ∈ A, g j * M.row j v = ∑ j ∈ A, M j v :=
        Finset.sum_congr rfl fun j hj => by
          have hne := (Finset.mem_filter.mp hj).2
          rcases zmod2_cases (g j) with h0 | h1'
          · exact absurd h0 hne
          · rw [h1', one_mul]; rfl
      rw [hz, add_zero]; exact h1
    exact hsplit ▸ hrow

/-- Row vector-combination form: `FullRowRank2 M` iff `c ᵥ* M = 0 → c = 0`. -/
theorem fullRowRank2_iff_vecMul_eq_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod 2)) :
    FullRowRank2 M ↔ ∀ c : Fin n → ZMod 2, c ᵥ* M = 0 → c = 0 := by
  unfold FullRowRank2
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc
    ext i
    have hc' : ∑ j : Fin n, c j • M.row j = 0 := by
      ext v
      have := congrFun hc v
      simpa [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    exact h c hc' i
  · intro h c hc i
    have hc' : c ᵥ* M = 0 := by
      ext v
      have := congrFun hc v
      simpa [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    exact congrFun (h c hc') i

/-- Helper: any `M` whose nonzero entries lie inside `H.choices` and has `FullRowRank2 M` satisfies
`Orientable H`. -/
private theorem fullRowRank2_imp_orientable_of_support {n m k : ℕ} (H : KHypergraph n m k)
    (M : Matrix (Fin n) (Fin m) (ZMod 2))
    (hsupp : ∀ i v, M i v ≠ 0 → v ∈ H.choices i)
    (hfr : FullRowRank2 M) : Orientable H := by
  rw [orientable_iff_orientableSub_univ, orientableSub_iff_hall]
  intro A _
  let MA : Matrix {i : Fin n // i ∈ A} {v : Fin m // v ∈ H.support A} (ZMod 2) :=
    fun i v => M i.1 v.1
  have hliA : LinearIndependent (ZMod 2) MA.row := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hzero : ∑ j ∈ s, g j • M.row j.1 = 0 := by
      ext v
      by_cases hv : v ∈ H.support A
      · have := congrFun hsum ⟨v, hv⟩
        simpa [MA, Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hM0 : M j.1 v = 0 := by
          by_contra hne
          exact hv (Finset.mem_biUnion.mpr ⟨j.1, j.2, hsupp j.1 v hne⟩)
        change g j * M j.1 v = 0
        rw [hM0, mul_zero]
    have hsub := hfr.comp (Subtype.val : {i : Fin n // i ∈ A} → Fin n) Subtype.val_injective
    exact (linearIndependent_iff'.mp hsub) s g hzero i hi
  have hrank := hliA.rank_matrix
  have hle := Matrix.rank_le_card_width MA
  rw [hrank, Fintype.card_coe, Fintype.card_coe] at hle
  exact hle

/-- Helper: any subset of rows `A` of `setIncidence2 H` summing to `0` mod 2 lies in `twoCore H`. -/
private theorem zero_row_sum_subset_twoCore {n m k : ℕ} (H : KHypergraph n m k)
    {A : Finset (Fin n)} (hzero : ∀ v : Fin m, ∑ j ∈ A, setIncidence2 H j v = 0) :
    A ⊆ twoCore H := by
  have hsub_step : A ⊆ peelStep H A := by
    intro i hiA
    refine Finset.mem_filter.mpr ⟨hiA, ?_⟩
    intro v hv
    have hvsum := hzero v
    have hcnt_cast : (((A.filter fun j => v ∈ H.choices j).card : ℕ) : ZMod 2) = 0 := by
      unfold setIncidence2 at hvsum
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one] at hvsum
      exact hvsum
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ 2).mp hcnt_cast
    have hpos : 0 < (A.filter fun j => v ∈ H.choices j).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiA, hv⟩⟩
    unfold degIn; omega
  have hmono : ∀ {E₁ E₂ : Finset (Fin n)}, E₁ ⊆ E₂ → peelStep H E₁ ⊆ peelStep H E₂ := fun h12 i hi =>
    Finset.mem_filter.mpr ⟨h12 (Finset.mem_filter.mp hi).1, fun v hv =>
      le_trans ((Finset.mem_filter.mp hi).2 v hv) (Finset.card_le_card (Finset.filter_subset_filter _ h12))⟩
  have hsub_iter : ∀ t : ℕ, A ⊆ twoCoreIter H t := fun t => by
    induction t with
    | zero => exact Finset.subset_univ A
    | succ t ih =>
        rw [twoCoreIter, Function.iterate_succ_apply']
        exact Subset.trans hsub_step (hmono ih)
  exact hsub_iter n

/-- Every greedy-peelable hypergraph (`twoCore H = ∅`) has full `F_2` row rank (`setIncidence2 H`). -/
theorem peelable_imp_fullRowRank2 {n m k : ℕ} (H : KHypergraph n m k) (hp : Peelable H) :
    FullRowRank2 (setIncidence2 H) := by
  rw [fullRowRank2_iff_no_nonempty_zero_sum]
  intro A hAne
  by_contra hzero; push Not at hzero
  have hsub_core := zero_row_sum_subset_twoCore H hzero
  rw [hp] at hsub_core
  exact hAne.ne_empty (Finset.subset_empty.mp hsub_core)

/-- Full `F_2` row rank (for either `setIncidence2 H` or `parityIncidence2 H`) implies `Orientable H`. -/
theorem fullRowRank2_imp_orientable {n m k : ℕ} (H : KHypergraph n m k) :
    (FullRowRank2 (setIncidence2 H) → Orientable H) ∧
    (FullRowRank2 (parityIncidence2 H) → Orientable H) := by
  constructor
  · refine fullRowRank2_imp_orientable_of_support H (setIncidence2 H) fun i v hv => ?_
    by_contra hnv
    exact hv (by simp [setIncidence2, hnv])
  · refine fullRowRank2_imp_orientable_of_support H (parityIncidence2 H) fun i v hv => ?_
    by_contra hnv
    apply hv
    unfold parityIncidence2
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : H.endpoints i j ≠ v := fun he => hnv (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    simp [hne]

/-- Strict gap `Peelable ⊂ FullRowRank2`: `k43Hypergraph` (`K_4^{(3)}`) has full `F_2` row rank
despite stalling greedy `2`-core peeling (`twoCore = univ`). -/
theorem k43_fullRowRank2_not_peelable :
    FullRowRank2 (setIncidence2 k43Hypergraph) ∧ ¬ Peelable k43Hypergraph := by
  constructor
  · rw [fullRowRank2_iff_no_nonempty_zero_sum]
    decide
  · exact k43_twoCore_stalled_yet_orientable.2.1

/-- `4`-cycle `C_4 ⊂ K_4` (`k = 2`) witnessing `FullRowRank2 ⊂ Orientable`: orientable (`i ↦ i`)
yet all 4 rows sum to `0` over `F_2`. -/
def dualK4Graph : KHypergraph 4 4 2 where
  endpoints := fun i j =>
    match i.1, j.1 with
    | 0, 0 => 0 | 0, _ => 1
    | 1, 0 => 1 | 1, _ => 2
    | 2, 0 => 2 | 2, _ => 3
    | _, 0 => 3 | _, _ => 0

/-- `dualK4Graph` is `Orientable` (`i ↦ i`) yet does not have `FullRowRank2`. -/
theorem dualK4_orientable_not_fullRowRank2 :
    Orientable dualK4Graph ∧ ¬ FullRowRank2 (setIncidence2 dualK4Graph) := by
  constructor
  · refine ⟨fun i => i, fun _ _ h => h, fun i => ?_⟩
    fin_cases i <;> decide
  · rw [fullRowRank2_iff_no_nonempty_zero_sum]
    push Not
    refine ⟨Finset.univ, Finset.univ_nonempty, fun v => ?_⟩
    fin_cases v <;> decide

/-- Hybrid peeling + Gaussian elimination reduction: if the `twoCore H` rows of `setIncidence2 H` are
linearly independent over `F_2`, then the full `n × m` system has `FullRowRank2` (`rank = n`) and
every `rhs : Fin n → ZMod 2` admits an exact solution `x : Fin m → ZMod 2` (`(setIncidence2 H) *ᵥ x = rhs`). -/
theorem peel_plus_gaussian_elim_solves {n m k : ℕ} (H : KHypergraph n m k)
    (hcore : LinearIndependent (ZMod 2) fun i : {i : Fin n // i ∈ twoCore H} => (setIncidence2 H).row i.1) :
    FullRowRank2 (setIncidence2 H) ∧
      ∀ rhs : Fin n → ZMod 2, ∃ x : Fin m → ZMod 2, (setIncidence2 H) *ᵥ x = rhs := by
  have hfr : FullRowRank2 (setIncidence2 H) := by
    rw [fullRowRank2_iff_no_nonempty_zero_sum]
    intro A hAne
    by_contra hzero; push Not at hzero
    have hsub_core := zero_row_sum_subset_twoCore H hzero
    obtain ⟨i₀, hi₀⟩ := hAne
    let f : {i : Fin n // i ∈ A} → {i : Fin n // i ∈ twoCore H} := fun i => ⟨i.1, hsub_core i.2⟩
    have hf_inj : Function.Injective f := fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)
    let s : Finset {i : Fin n // i ∈ twoCore H} := A.attach.map ⟨f, hf_inj⟩
    have hs_sum : ∑ j ∈ s, (1 : ZMod 2) • (setIncidence2 H).row j.1 = 0 := by
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply, s, Finset.sum_map]
      have : ∑ x ∈ A.attach, (setIncidence2 H).row (f x).1 v = ∑ x ∈ A, setIncidence2 H x v := by
        simpa [f] using Finset.sum_attach A (fun x => setIncidence2 H x v)
      exact this.trans (hzero v)
    have h1eq0 := (linearIndependent_iff'.mp hcore) s (fun _ => 1) hs_sum
      ⟨i₀, hsub_core hi₀⟩ (Finset.mem_map.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_attach _ _, rfl⟩)
    exact one_ne_zero h1eq0
  refine ⟨hfr, fun rhs => ?_⟩
  have hrank : (setIncidence2 H).rank = n := (fullRowRank2_iff_rank_eq _).mp hfr
  rw [Matrix.rank] at hrank
  have hfin : Fintype.card (Fin n) = Module.finrank (ZMod 2) (Fin n → ZMod 2) :=
    (Module.finrank_pi (ZMod 2)).symm
  have htop := Submodule.eq_top_of_finrank_eq (hrank.trans ((Fintype.card_fin n).symm.trans hfin))
  exact LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top)

open Classical in
/-- Uniform probability over a finite type `Ω` (internal to Section 2). -/
noncomputable def dp08UnifProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

private theorem dp08UnifProb_eq_card_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop)
    [DecidablePred P] :
    dp08UnifProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold dp08UnifProb; rw [Finset.filter_congr_decidable]

open Classical in
/-- Uniform expectation over a finite type `Ω` (internal to Section 2). -/
noncomputable def dp08UnifExpect {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

/-- Additive character `chi2 : ZMod 2 → ℝ` (`0 ↦ 1`, `1 ↦ -1`). -/
def chi2 (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

/-- Value of the `GF(2)` character `chi2` at `0`. -/
@[simp] theorem chi2_zero : chi2 0 = 1 := by simp [chi2]
/-- Value of the `GF(2)` character `chi2` at `1`. -/
@[simp] theorem chi2_one : chi2 1 = -1 := by simp [chi2]

/-- Multiplicativity of the additive `GF(2)` character `chi2`. -/
theorem chi2_add (a b : ZMod 2) : chi2 (a + b) = chi2 a * chi2 b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [chi2_zero, chi2_one, zero_add, add_zero, mul_one, mul_neg, neg_neg]
  · simp [show (1 + 1 : ZMod 2) = 0 by decide]

/-- Character identity `chi2 (∑ i ∈ s, f i) = ∏ i ∈ s, chi2 (f i)`. -/
theorem chi2_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod 2) :
    chi2 (∑ i ∈ s, f i) = ∏ i ∈ s, chi2 (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chi2_add, ih]

/-- Walsh–Hadamard orthogonality on `(Fin m → ZMod 2)`: `∑ y, chi2 (u ⬝ᵥ y) = 2^m` iff `u = 0`. -/
theorem sum_chi2_dotProduct {m : ℕ} (u : Fin m → ZMod 2) :
    ∑ y : Fin m → ZMod 2, chi2 (u ⬝ᵥ y) = if u = 0 then (2 : ℝ) ^ m else 0 := by
  have heq : ∑ y : Fin m → ZMod 2, chi2 (u ⬝ᵥ y) =
      ∑ y : Fin m → ZMod 2, ∏ v : Fin m, chi2 (u v * y v) :=
    Finset.sum_congr rfl fun y _ => chi2_sum Finset.univ (fun v => u v * y v)
  rw [heq, ← Fintype.prod_sum (fun v (b : ZMod 2) => chi2 (u v * b))]
  by_cases hu : u = 0
  · subst hu
    have hsum2 : ∀ _ : Fin m, ∑ b : ZMod 2, chi2 ((0 : ZMod 2) * b) = (2 : ℝ) := fun _ => by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp; norm_num
    simp only [↓reduceIte, Pi.zero_apply]
    calc ∏ v : Fin m, ∑ b : ZMod 2, chi2 ((0 : ZMod 2) * b)
        = ∏ _v : Fin m, (2 : ℝ) := Finset.prod_congr rfl fun v _ => hsum2 v
      _ = (2 : ℝ) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hu, ↓reduceIte]
    have hne : ∃ v₀ : Fin m, u v₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    rcases hne with ⟨v₀, hv₀⟩
    have hv1 : u v₀ = 1 := (zmod2_cases (u v₀)).resolve_left hv₀
    refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
    rw [hv1, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp

/-- Expectation of `chi2 ((c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y)` for fixed `c` and `y`. -/
theorem expect_chi2_parityIncidence2 {n m k : ℕ} (hm : 0 < m)
    (c : Fin n → ZMod 2) (y : Fin m → ZMod 2) :
    dp08UnifExpect (fun h : Fin n → Fin k → Fin m =>
        chi2 ((c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y)) =
      (1 - 2 * ((Finset.univ.filter fun v : Fin m => y v = 1).card : ℝ) / (m : ℝ)) ^
        (k * (Finset.univ.filter fun i : Fin n => c i = 1).card) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i => c i = 1
  let W : Finset (Fin m) := Finset.univ.filter fun v => y v = 1
  have h1y : ∑ v : Fin m, chi2 (y v) = (m : ℝ) - 2 * (W.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin m => y v = 1)]
    have hneg : ∑ v ∈ W, chi2 (y v) = -(W.card : ℝ) := by
      calc ∑ v ∈ W, chi2 (y v)
          = ∑ _v ∈ W, (-1 : ℝ) := Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_filter.mp hv).2]
        _ = -(W.card : ℝ) := by simp
    have hpos : ∑ v ∈ Finset.univ.filter (fun v : Fin m => ¬ y v = 1), chi2 (y v) =
        ((m - W.card : ℕ) : ℝ) := by
      have hf : Finset.univ.filter (fun v : Fin m => ¬ y v = 1) = Finset.univ \ W := by ext v; simp [W]
      rw [hf]
      calc ∑ v ∈ Finset.univ \ W, chi2 (y v)
          = ∑ _v ∈ Finset.univ \ W, (1 : ℝ) := Finset.sum_congr rfl fun v hv => by
            have hy0 : y v = 0 := (zmod2_cases (y v)).resolve_right fun h1 =>
              (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            simp [hy0]
        _ = ((m - W.card : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff,
              Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hWm : W.card ≤ m := (Finset.card_le_univ W).trans_eq (Fintype.card_fin m)
    change ∑ v ∈ W, chi2 (y v) + ∑ v ∈ Finset.univ.filter (fun v : Fin m => ¬ y v = 1), chi2 (y v) = _
    rw [hneg, hpos, Nat.cast_sub hWm]; ring
  have hdot : ∀ h : Fin n → Fin k → Fin m,
      (c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y = ∑ i ∈ S, ∑ j : Fin k, y (h i j) := by
    intro h
    unfold dotProduct vecMul parityIncidence2
    have h1 : ∀ i : Fin n,
        ∑ v : Fin m, c i * (∑ j : Fin k, if h i j = v then (1 : ZMod 2) else 0) * y v =
          c i * ∑ j : Fin k, y (h i j) := fun i => by
      have hm1 : ∀ v : Fin m,
          c i * (∑ j : Fin k, if h i j = v then (1 : ZMod 2) else 0) * y v =
            c i * ∑ j : Fin k, (if h i j = v then y v else 0) := fun v => by
        rw [mul_assoc, Finset.sum_mul]
        refine congrArg (c i * ·) (Finset.sum_congr rfl fun j _ => ?_)
        split_ifs <;> simp
      simp_rw [hm1, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      exact congrArg (c i * ·) (Finset.sum_congr rfl fun j _ => by simp)
    calc
      ∑ v : Fin m, (∑ i : Fin n, c i * (∑ j : Fin k, if h i j = v then 1 else 0)) * y v
          = ∑ v : Fin m, ∑ i : Fin n,
              c i * (∑ j : Fin k, if h i j = v then 1 else 0) * y v :=
            Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
      _ = ∑ i : Fin n, ∑ v : Fin m,
            c i * (∑ j : Fin k, if h i j = v then 1 else 0) * y v := Finset.sum_comm
      _ = ∑ i : Fin n, c i * ∑ j : Fin k, y (h i j) := Finset.sum_congr rfl fun i _ => h1 i
      _ = ∑ i ∈ S, ∑ j : Fin k, y (h i j) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => c i = 1)]
            have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ c i = 1),
                c i * ∑ j : Fin k, y (h i j) = 0 := Finset.sum_eq_zero fun i hi => by
              have hc0 : c i = 0 := (zmod2_cases (c i)).resolve_right (Finset.mem_filter.mp hi).2
              simp [hc0]
            have hones : ∑ i ∈ S, c i * ∑ j : Fin k, y (h i j) =
                ∑ i ∈ S, ∑ j : Fin k, y (h i j) := Finset.sum_congr rfl fun i hi => by
              rw [(Finset.mem_filter.mp hi).2, one_mul]
            exact congrArg₂ (· + ·) hones hz |>.trans (add_zero _)
  let eqH : (Fin n → Fin k → Fin m) ≃ (Fin n × Fin k → Fin m) :=
    { toFun := fun h p => h p.1 p.2, invFun := fun g i j => g (i, j),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let term : Fin n × Fin k → Fin m → ℝ := fun e v => if e.1 ∈ S then chi2 (y v) else 1
  have hsum_h : ∑ h : Fin n → Fin k → Fin m,
      chi2 ((c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y) =
      ((m : ℝ) - 2 * (W.card : ℝ)) ^ (k * S.card) * (m : ℝ) ^ (k * (n - S.card)) := by
    have hch : ∑ h : Fin n → Fin k → Fin m, chi2 ((c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y) =
        ∑ p : Fin n × Fin k → Fin m, ∏ e : Fin n × Fin k, term e (p e) := by
      refine Fintype.sum_equiv eqH _ _ fun h => ?_
      rw [hdot h, chi2_sum, Fintype.prod_prod_type]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
      have hflt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext; simp
      rw [hflt]
      have h1 : ∏ i ∈ S, (∏ j : Fin k, term (i, j) (eqH h (i, j))) =
          ∏ i ∈ S, chi2 (∑ j : Fin k, y (h i j)) :=
        Finset.prod_congr rfl fun i hi => by
          rw [chi2_sum]; exact Finset.prod_congr rfl fun j _ => by simp [term, hi, eqH]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ S),
          (∏ j : Fin k, term (i, j) (eqH h (i, j))) = 1 :=
        Finset.prod_eq_one fun i hi => Finset.prod_eq_one fun j _ => by
          simp [term, (Finset.mem_filter.mp hi).2, eqH]
      rw [h1, h2, mul_one]
    rw [hch, ← Fintype.prod_sum term, Fintype.prod_prod_type]
    have hprod_i : ∀ i : Fin n,
        (∏ j : Fin k, ∑ v : Fin m, term (i, j) v) =
          if i ∈ S then ((m : ℝ) - 2 * (W.card : ℝ)) ^ k else (m : ℝ) ^ k := fun i => by
      by_cases hi : i ∈ S <;>
        simp [term, hi, h1y, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hprod_i]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
    have hfltS : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext; simp
    rw [hfltS]
    have hp1 : ∏ i ∈ S, (if i ∈ S then ((m : ℝ) - 2 * (W.card : ℝ)) ^ k else (m : ℝ) ^ k) =
        ((m : ℝ) - 2 * (W.card : ℝ)) ^ (k * S.card) := by
      calc ∏ i ∈ S, (if i ∈ S then ((m : ℝ) - 2 * (W.card : ℝ)) ^ k else (m : ℝ) ^ k)
          = ∏ _i ∈ S, ((m : ℝ) - 2 * (W.card : ℝ)) ^ k := Finset.prod_congr rfl fun i hi => by simp [hi]
        _ = (((m : ℝ) - 2 * (W.card : ℝ)) ^ k) ^ S.card := Finset.prod_const _
        _ = ((m : ℝ) - 2 * (W.card : ℝ)) ^ (k * S.card) := by rw [← pow_mul, mul_comm]
    have hp2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S),
        (if i ∈ S then ((m : ℝ) - 2 * (W.card : ℝ)) ^ k else (m : ℝ) ^ k) =
        (m : ℝ) ^ (k * (n - S.card)) := by
      have hf : Finset.univ.filter (fun i : Fin n => i ∉ S) = Finset.univ \ S := by ext; simp
      rw [hf]
      calc ∏ i ∈ Finset.univ \ S, (if i ∈ S then ((m : ℝ) - 2 * (W.card : ℝ)) ^ k else (m : ℝ) ^ k)
          = ∏ _i ∈ Finset.univ \ S, (m : ℝ) ^ k := Finset.prod_congr rfl fun i hi => by
              simp [(Finset.mem_sdiff.mp hi).2]
        _ = ((m : ℝ) ^ k) ^ (n - S.card) := by
            rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]
        _ = (m : ℝ) ^ (k * (n - S.card)) := by rw [← pow_mul, mul_comm]
    rw [hp1, hp2]
  unfold dp08UnifExpect
  simp only [hsum_h, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  push_cast
  have hSn : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hsplit_pow : (m : ℝ) ^ (k * n) = (m : ℝ) ^ (k * S.card) * (m : ℝ) ^ (k * (n - S.card)) := by
    rw [← pow_add, ← mul_add, Nat.add_sub_of_le hSn]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [hsplit_pow, mul_div_mul_right _ _ (by positivity), ← div_pow]
  congr 1
  dsimp only [W]
  field_simp [hm_pos.ne']

/-- Union bound over finite `I` for `dp08UnifProb`. -/
private theorem dp08UnifProb_exists_le_sum {Ω ι : Type*} [Fintype Ω] (I : Finset ι)
    (P : ι → Ω → Prop) :
    dp08UnifProb (fun ω => ∃ i ∈ I, P i ω) ≤ ∑ i ∈ I, dp08UnifProb (P i) := by
  classical
  have hcard : (Finset.univ.filter fun ω => ∃ i ∈ I, P i ω).card ≤
      ∑ i ∈ I, (Finset.univ.filter fun ω => P i ω).card := by
    refine le_trans (Finset.card_le_card (t := I.biUnion fun i => Finset.univ.filter (P i)) ?_)
      Finset.card_biUnion_le
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨i, hi, hP⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩
  rw [dp08UnifProb_eq_card_div]
  simp_rw [dp08UnifProb_eq_card_div, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hcard

/-- Helper summing `x ^ wt c` over vectors `c : Fin n → ZMod 2` of Hamming weight `≥ 2`. -/
private theorem dp08_sum_weight_ge_two (n : ℕ) (x : ℝ) :
    ∑ c ∈ Finset.univ.filter (fun c : Fin n → ZMod 2 =>
        2 ≤ (Finset.univ.filter fun i : Fin n => c i = 1).card),
      x ^ (Finset.univ.filter fun i : Fin n => c i = 1).card =
      (1 + x) ^ n - 1 - (n : ℝ) * x := by
  classical
  let wtN : (Fin n → ZMod 2) → ℕ := fun c => (Finset.univ.filter fun i : Fin n => c i = 1).card
  let eqN : (Fin n → ZMod 2) ≃ Finset (Fin n) :=
    { toFun := fun c => Finset.univ.filter fun i => c i = 1
      invFun := fun A i => if i ∈ A then 1 else 0
      left_inv := fun c => funext fun i => by rcases zmod2_cases (c i) with h | h <;> simp [h]
      right_inv := fun A => by ext i; simp }
  have htot_c : ∑ c : Fin n → ZMod 2, x ^ wtN c = (1 + x) ^ n := by
    have hs : ∑ c : Fin n → ZMod 2, x ^ wtN c = ∑ A : Finset (Fin n), x ^ A.card :=
      Fintype.sum_equiv eqN _ _ fun c => rfl
    rw [hs, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
      (g := Finset.card) (fun A _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ A).trans_eq (Fintype.card_fin n))))]
    have hgr : ∑ t ∈ Finset.range (n + 1),
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = t), x ^ A.card =
        ∑ t ∈ Finset.range (n + 1), x ^ t * (1 : ℝ) ^ (n - t) * (Nat.choose n t : ℝ) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hfib : (Finset.univ.filter fun A : Finset (Fin n) => A.card = t) =
          Finset.powersetCard t (Finset.univ : Finset (Fin n)) := by ext A; simp [Finset.mem_powersetCard]
      rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2],
        Finset.sum_const, hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, one_pow, mul_one, mul_comm]
    rw [hgr, ← add_pow x 1 n, add_comm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin n → ZMod 2 => 2 ≤ wtN c)] at htot_c
  let unitVec : Fin n ↪ (Fin n → ZMod 2) :=
    { toFun := fun i j => if j = i then 1 else 0
      inj' := fun i₁ i₂ h => by
        have h1 : (if i₁ = i₁ then (1 : ZMod 2) else 0) =
            if i₁ = i₂ then (1 : ZMod 2) else 0 := congrFun h i₁
        by_contra hne
        simp only [ite_true, hne, ite_false] at h1
        exact absurd h1 (by decide) }
  have unitVec_apply : ∀ i j : Fin n, unitVec i j = if j = i then 1 else 0 := fun _ _ => rfl
  have hlt2 : ∑ c ∈ Finset.univ.filter (fun c : Fin n → ZMod 2 => ¬ 2 ≤ wtN c), x ^ wtN c =
      1 + (n : ℝ) * x := by
    have h01 : Finset.univ.filter (fun c : Fin n → ZMod 2 => ¬ 2 ≤ wtN c) =
        {0} ∪ Finset.univ.map unitVec := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_map]
      constructor
      · intro hlt
        rcases (by omega : wtN c = 0 ∨ wtN c = 1) with hw0 | hw1
        · left; ext i
          by_contra hci
          have hc1 := (zmod2_cases (c i)).resolve_left hci
          have : 0 < wtN c := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩⟩
          omega
        · right
          rw [Finset.card_eq_one] at hw1
          rcases hw1 with ⟨i, hi⟩
          refine ⟨i, ?_⟩
          ext j
          have hj := Finset.ext_iff.mp hi j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj
          rw [unitVec_apply]
          by_cases hji : j = i
          · subst hji; simp only [ite_true]; exact (hj.mpr rfl).symm
          · simp only [hji, ite_false]
            exact ((zmod2_cases (c j)).resolve_right fun h1 => hji (hj.mp h1)).symm
      · rintro (rfl | ⟨i, _, rfl⟩)
        · simp [wtN]
        · have hfe : (Finset.univ.filter fun j : Fin n => unitVec i j = 1) = {i} := by
            ext j; simp [unitVec_apply, eq_comm]
          change ¬ 2 ≤ (Finset.univ.filter fun j : Fin n => unitVec i j = 1).card
          rw [hfe, Finset.card_singleton]; decide
    rw [h01, Finset.sum_union]
    · have hs0 : wtN 0 = 0 := by simp [wtN]
      have hw1 : ∀ i : Fin n, wtN (unitVec i) = 1 := fun i => by
        have hfe : (Finset.univ.filter fun j : Fin n => unitVec i j = 1) = {i} := by
          ext j; simp [unitVec_apply, eq_comm]
        simp [wtN, hfe]
      rw [Finset.sum_singleton, hs0, pow_zero, Finset.sum_map]
      simp_rw [hw1, pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [Finset.disjoint_singleton_left, Finset.mem_map]
      rintro ⟨i, _, hi⟩
      have hci : (1 : ZMod 2) = 0 := by
        simpa [unitVec_apply] using congrFun hi i
      exact absurd hci (by decide)
  have : ∑ x_1 ∈ Finset.univ.filter (fun c : Fin n → ZMod 2 => 2 ≤ wtN c), x ^ wtN x_1 =
      (1 + x) ^ n - 1 - (n : ℝ) * x := by linarith
  exact this

/-- **`Dietzfelbinger–Pagh '08` Swapped `F_2` Character Bound (`dp08_character_prob_formula`):**
For any `0 < m`, `Odd k`, and uniform random `h : Fin n → Fin k → Fin m`,
`Pr[¬ FullRowRank2 (parityIncidence2 ⟨h⟩)]` is at most
`2^{-m} ∑_{w=0}^m (m choose w) ((1 + (1 - 2w/m)^k)^n - 1 - n (1 - 2w/m)^k)`. -/
theorem dp08_character_prob_formula {n m k : ℕ} (hm : 0 < m) (hk : Odd k) :
    dp08UnifProb (fun h : Fin n → Fin k → Fin m =>
        ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)) ≤
      (1 / (2 : ℝ) ^ m) * ∑ w ∈ Finset.range (m + 1), (Nat.choose m w : ℝ) *
        ((1 + (1 - 2 * (w : ℝ) / (m : ℝ)) ^ k) ^ n - 1 -
          (n : ℝ) * (1 - 2 * (w : ℝ) / (m : ℝ)) ^ k) := by
  classical
  let wtN : (Fin n → ZMod 2) → ℕ := fun c => (Finset.univ.filter fun i : Fin n => c i = 1).card
  let wtM : (Fin m → ZMod 2) → ℕ := fun y => (Finset.univ.filter fun v : Fin m => y v = 1).card
  let ge2C : Finset (Fin n → ZMod 2) := Finset.univ.filter fun c => 2 ≤ wtN c
  have hsub : dp08UnifProb (fun h : Fin n → Fin k → Fin m => ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)) ≤
      dp08UnifProb (fun h : Fin n → Fin k → Fin m => ∃ c ∈ ge2C, c ᵥ* parityIncidence2 ⟨h⟩ = 0) := by
    have hcard : (Finset.univ.filter fun h : Fin n → Fin k → Fin m =>
          ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)).card ≤
        (Finset.univ.filter fun h : Fin n → Fin k → Fin m =>
          ∃ c ∈ ge2C, c ᵥ* parityIncidence2 ⟨h⟩ = 0).card := by
      refine Finset.card_le_card fun h hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hnot := (Finset.mem_filter.mp hh).2
      rw [fullRowRank2_iff_vecMul_eq_zero] at hnot
      push Not at hnot
      rcases hnot with ⟨c, hc0, hcne⟩
      have hwt_pos : 1 ≤ wtN c := by
        by_contra hlt
        apply hcne; ext i; by_contra hci
        have hc1 := (zmod2_cases (c i)).resolve_left hci
        have : 0 < wtN c := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩⟩
        omega
      have hwt_ne1 : wtN c ≠ 1 := by
        intro hw1
        rw [Finset.card_eq_one] at hw1
        rcases hw1 with ⟨i₀, hi₀⟩
        have hsum_v : ∑ v : Fin m, (c ᵥ* parityIncidence2 ⟨h⟩) v = (k : ZMod 2) := by
          have hc_filt : ∀ i : Fin n, c i = if i = i₀ then (1 : ZMod 2) else 0 := fun i => by
            have hmem : i ∈ Finset.univ.filter (fun j : Fin n => c j = 1) ↔ i = i₀ := by
              rw [hi₀, Finset.mem_singleton]
            by_cases hii : i = i₀
            · subst hii; simp [(Finset.mem_filter.mp (hmem.mpr rfl)).2]
            · simp [hii]
              exact (zmod2_cases (c i)).resolve_right fun h1 =>
                hii (hmem.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
          calc
            ∑ v : Fin m, (c ᵥ* parityIncidence2 ⟨h⟩) v
                = ∑ v : Fin m, ∑ i : Fin n, c i * ∑ j : Fin k, (if h i j = v then (1 : ZMod 2) else 0) := rfl
            _ = ∑ v : Fin m, ∑ j : Fin k, (if h i₀ j = v then (1 : ZMod 2) else 0) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.sum_eq_single i₀]
                · simp [hc_filt i₀]
                · intro i _ hne; simp [hc_filt i, hne]
                · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
            _ = ∑ j : Fin k, ∑ v : Fin m, (if h i₀ j = v then (1 : ZMod 2) else 0) := Finset.sum_comm
            _ = ∑ _j : Fin k, (1 : ZMod 2) := Finset.sum_congr rfl fun j _ => by simp
            _ = (k : ZMod 2) := by simp
        rw [hc0] at hsum_v
        simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum_v
        have hke : 2 ∣ k := (ZMod.natCast_eq_zero_iff k 2).mp hsum_v.symm
        obtain ⟨q, hq⟩ := hk
        omega
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hc0⟩
    rw [dp08UnifProb_eq_card_div, dp08UnifProb_eq_card_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hunion := le_trans hsub (dp08UnifProb_exists_le_sum ge2C
    (fun c (h : Fin n → Fin k → Fin m) => c ᵥ* parityIncidence2 ⟨h⟩ = 0))
  have hprob_c : ∀ c : Fin n → ZMod 2,
      dp08UnifProb (fun h : Fin n → Fin k → Fin m => c ᵥ* parityIncidence2 ⟨h⟩ = 0) =
        (1 / (2 : ℝ) ^ m) * ∑ w ∈ Finset.range (m + 1), (Nat.choose m w : ℝ) *
          ((1 - 2 * (w : ℝ) / (m : ℝ)) ^ k) ^ (wtN c) := fun c => by
    have hortho : dp08UnifProb (fun h : Fin n → Fin k → Fin m => c ᵥ* parityIncidence2 ⟨h⟩ = 0) =
        (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → ZMod 2,
          dp08UnifExpect (fun h : Fin n → Fin k → Fin m =>
            chi2 ((c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y)) := by
      rw [dp08UnifProb_eq_card_div (P := fun h => c ᵥ* parityIncidence2 ⟨h⟩ = 0)]
      unfold dp08UnifExpect
      rw [← Finset.sum_div, Finset.sum_comm]
      have hcard_eq : (2 : ℝ) ^ m * ((Finset.univ.filter fun h : Fin n → Fin k → Fin m =>
            c ᵥ* parityIncidence2 ⟨h⟩ = 0).card : ℝ) =
          ∑ h : Fin n → Fin k → Fin m, ∑ y : Fin m → ZMod 2,
            chi2 ((c ᵥ* parityIncidence2 ⟨h⟩) ⬝ᵥ y) := by
        simp_rw [sum_chi2_dotProduct]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [← hcard_eq]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    rw [hortho]
    congr 1
    simp_rw [expect_chi2_parityIncidence2 hm, pow_mul]
    let eqM : (Fin m → ZMod 2) ≃ Finset (Fin m) :=
      { toFun := fun y => Finset.univ.filter fun v => y v = 1
        invFun := fun W v => if v ∈ W then 1 else 0
        left_inv := fun y => funext fun v => by rcases zmod2_cases (y v) with h | h <;> simp [h]
        right_inv := fun W => by ext v; simp }
    have hsum_set : ∑ y : Fin m → ZMod 2,
          ((1 - 2 * (wtM y : ℝ) / (m : ℝ)) ^ k) ^ wtN c =
        ∑ W : Finset (Fin m),
          ((1 - 2 * (W.card : ℝ) / (m : ℝ)) ^ k) ^ wtN c :=
      Fintype.sum_equiv eqM _ _ fun y => rfl
    rw [hsum_set, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (m + 1))
      (g := Finset.card) (fun W _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ W).trans_eq (Fintype.card_fin m))))]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hfib : (Finset.univ.filter fun W : Finset (Fin m) => W.card = w) =
        Finset.powersetCard w (Finset.univ : Finset (Fin m)) := by ext W; simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl fun W hW => by rw [(Finset.mem_filter.mp hW).2],
      Finset.sum_const, hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_trans hunion (le_of_eq ?_)
  calc
    ∑ c ∈ ge2C, dp08UnifProb (fun h => c ᵥ* parityIncidence2 ⟨h⟩ = 0)
        = ∑ c ∈ ge2C, (1 / (2 : ℝ) ^ m) * ∑ w ∈ Finset.range (m + 1), (Nat.choose m w : ℝ) *
            ((1 - 2 * (w : ℝ) / (m : ℝ)) ^ k) ^ (wtN c) :=
          Finset.sum_congr rfl fun c _ => hprob_c c
    _ = (1 / (2 : ℝ) ^ m) * ∑ w ∈ Finset.range (m + 1), (Nat.choose m w : ℝ) *
          ∑ c ∈ ge2C, ((1 - 2 * (w : ℝ) / (m : ℝ)) ^ k) ^ (wtN c) := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = (1 / (2 : ℝ) ^ m) * ∑ w ∈ Finset.range (m + 1), (Nat.choose m w : ℝ) *
          ((1 + (1 - 2 * (w : ℝ) / (m : ℝ)) ^ k) ^ n - 1 -
            (n : ℝ) * (1 - 2 * (w : ℝ) / (m : ℝ)) ^ k) := by
          congr 1; refine Finset.sum_congr rfl fun w _ => ?_; congr 1
          exact dp08_sum_weight_ge_two n _

/-- Binary entropy function `H2 p = -(p log p + (1 - p) log (1 - p))` on `(0, 1)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Binomial entropy bound `(m choose w : ℝ) ≤ exp (m * H2 (w / m))` for `0 < w < m`. -/
private theorem choose_le_exp_entropy {m w : ℕ} (hw0 : 0 < w) (hwm : w < m) :
    (Nat.choose m w : ℝ) ≤ Real.exp ((m : ℝ) * binaryEntropy ((w : ℝ) / (m : ℝ))) := by
  let p : ℝ := (w : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast lt_trans hw0 hwm
  have hp0 : 0 < p := div_pos (by positivity) hm_pos
  have hp1 : p < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hwm)
  have h1p0 : 0 < 1 - p := by linarith
  have hterm : (Nat.choose m w : ℝ) * p ^ w * (1 - p) ^ (m - w) ≤ 1 := by
    have hbin : ∑ j ∈ Finset.range (m + 1), p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ) = 1 := by
      rw [← add_pow p (1 - p) m]; simp
    have hle := Finset.single_le_sum (f := fun j => p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hwm))
    linarith [hle.trans_eq hbin]
  have hpow_pos : 0 < p ^ w * (1 - p) ^ (m - w) := mul_pos (pow_pos hp0 w) (pow_pos h1p0 (m - w))
  have hdiv : (Nat.choose m w : ℝ) ≤ (p ^ w * (1 - p) ^ (m - w))⁻¹ := by
    rw [← one_div, le_div_iff₀ hpow_pos]; linarith
  have hexp_eq : (p ^ w * (1 - p) ^ (m - w))⁻¹ = Real.exp ((m : ℝ) * binaryEntropy p) := by
    have hp_e : p ^ w = Real.exp ((w : ℝ) * Real.log p) := by
      rw [← Real.exp_log (pow_pos hp0 w), Real.log_pow]
    have h1p_e : (1 - p) ^ (m - w) = Real.exp (((m - w : ℕ) : ℝ) * Real.log (1 - p)) := by
      rw [← Real.exp_log (pow_pos h1p0 (m - w)), Real.log_pow]
    rw [hp_e, h1p_e, ← Real.exp_add, ← Real.exp_neg]
    congr 1; unfold binaryEntropy; rw [Nat.cast_sub hwm.le]
    dsimp only [p]; field_simp [hm_pos.ne']
  exact hdiv.trans_eq hexp_eq

/-- Elementary `cosh x ≤ exp (x^2 / 2)` bound for all `x : ℝ`. -/
private theorem half_exp_add_neg_le_exp_sq_half (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  suffices h : ∀ t : ℝ, 0 ≤ t → (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa [add_comm, neg_neg, neg_sq] using h (-x) (neg_nonneg.mpr hx)
  intro t ht
  let g : ℝ → ℝ := fun a => Real.exp (-(a ^ 2 / 2)) * ((Real.exp a + Real.exp (-a)) / 2)
  have hg_der : ∀ a : ℝ, HasDerivAt g
      (Real.exp (-(a ^ 2 / 2)) * (((1 - a) * Real.exp a - (1 + a) * Real.exp (-a)) / 2)) a := fun a => by
    have h1 : HasDerivAt (fun s => Real.exp (-(s ^ 2 / 2))) (Real.exp (-(a ^ 2 / 2)) * (-a)) a := by
      convert ((hasDerivAt_pow 2 a).div_const 2).fun_neg.exp using 1; ring
    have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-a)) a := by
      convert (hasDerivAt_neg a).exp using 1; ring
    have h2 : HasDerivAt (fun s => (Real.exp s + Real.exp (-s)) / 2)
        ((Real.exp a - Real.exp (-a)) / 2) a := by
      convert ((Real.hasDerivAt_exp a).fun_add he).div_const 2 using 1
    have h3 := h1.fun_mul h2
    change HasDerivAt g _ a at h3
    convert h3 using 1; ring
  have hk_nonpos : ∀ a : ℝ, 0 ≤ a → (1 - a) * Real.exp a - (1 + a) * Real.exp (-a) ≤ 0 := by
    let k : ℝ → ℝ := fun a => (1 - a) * Real.exp a - (1 + a) * Real.exp (-a)
    have hk_der : ∀ a : ℝ, HasDerivAt k (-a * (Real.exp a - Real.exp (-a))) a := fun a => by
      have h1 := ((hasDerivAt_const a (1 : ℝ)).fun_sub (hasDerivAt_id a)).fun_mul (Real.hasDerivAt_exp a)
      have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-a)) a := by
        convert (hasDerivAt_neg a).exp using 1; ring
      have h2 := ((hasDerivAt_const a (1 : ℝ)).fun_add (hasDerivAt_id a)).fun_mul he
      have h3 := h1.fun_sub h2
      change HasDerivAt k _ a at h3
      convert h3 using 1; simp [id]; ring
    have hk_anti : AntitoneOn k (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun a _ => (hk_der a).continuousAt.continuousWithinAt)
        (fun a _ => (hk_der a).differentiableAt.differentiableWithinAt) ?_
      intro a ha
      rw [interior_Ici] at ha
      have ha0 : 0 < a := ha
      rw [(hk_der a).deriv]
      have hexp_ge : Real.exp (-a) ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha0.le) (sub_nonneg.mpr hexp_ge)
    intro a ha
    simpa [k] using hk_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun a _ => (hg_der a).continuousAt.continuousWithinAt)
      (fun a _ => (hg_der a).differentiableAt.differentiableWithinAt) ?_
    intro a ha
    rw [interior_Ici] at ha
    rw [(hg_der a).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (div_nonpos_of_nonpos_of_nonneg (hk_nonpos a ha.le) (by norm_num))
  have hg_le1 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hg_le1
  have hmul := mul_le_mul_of_nonneg_left hg_le1 (Real.exp_pos (t ^ 2 / 2)).le
  dsimp only [g] at hmul
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- Sixth-moment bound for symmetric `Bin(m, 1/2)` weights:
`(1 / 2^m) ∑_{w=0}^m (m choose w) (1 - 2w/m)^6 ≤ (1440 * exp(1/2)) / m^3` for `1 ≤ m`. -/
private theorem binom_sixth_moment_le {m : ℕ} (hm : 1 ≤ m) :
    (1 / (2 : ℝ) ^ m) * ∑ w ∈ Finset.range (m + 1),
        (Nat.choose m w : ℝ) * (1 - 2 * (w : ℝ) / (m : ℝ)) ^ 6 ≤
      (1440 * Real.exp (1 / 2)) / (m : ℝ) ^ 3 := by
  let wtM : (Fin m → ZMod 2) → ℕ := fun y => (Finset.univ.filter fun v : Fin m => y v = 1).card
  let S : (Fin m → ZMod 2) → ℝ := fun y => ∑ v : Fin m, chi2 (y v)
  have hS_eq : ∀ y : Fin m → ZMod 2, S y / (m : ℝ) = 1 - 2 * (wtM y : ℝ) / (m : ℝ) := fun y => by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hsum : S y = (m : ℝ) - 2 * (wtM y : ℝ) := by
      dsimp only [S]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin m => y v = 1)]
      have hn : ∑ v ∈ Finset.univ.filter (fun v : Fin m => y v = 1), chi2 (y v) = -(wtM y : ℝ) := by
        calc ∑ v ∈ Finset.univ.filter (fun v : Fin m => y v = 1), chi2 (y v)
            = ∑ _v ∈ Finset.univ.filter (fun v : Fin m => y v = 1), (-1 : ℝ) :=
              Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_filter.mp hv).2]
          _ = -(wtM y : ℝ) := by simp [wtM]
      have hp : ∑ v ∈ Finset.univ.filter (fun v : Fin m => ¬ y v = 1), chi2 (y v) =
          ((m - wtM y : ℕ) : ℝ) := by
        have hf : Finset.univ.filter (fun v : Fin m => ¬ y v = 1) =
            Finset.univ \ Finset.univ.filter (fun v : Fin m => y v = 1) := by ext v; simp
        rw [hf]
        calc ∑ v ∈ Finset.univ \ Finset.univ.filter (fun v : Fin m => y v = 1), chi2 (y v)
            = ∑ _v ∈ Finset.univ \ Finset.univ.filter (fun v : Fin m => y v = 1), (1 : ℝ) :=
              Finset.sum_congr rfl fun v hv => by
                have hy0 : y v = 0 := (zmod2_cases (y v)).resolve_right fun h1 =>
                  (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
                simp [hy0]
          _ = ((m - wtM y : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff,
                Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hwm : wtM y ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      rw [hn, hp, Nat.cast_sub hwm]; ring
    rw [hsum]; field_simp [hm_pos.ne']
  have hsum_y : ∑ w ∈ Finset.range (m + 1), (Nat.choose m w : ℝ) * (1 - 2 * (w : ℝ) / (m : ℝ)) ^ 6 =
      ∑ y : Fin m → ZMod 2, (S y / (m : ℝ)) ^ 6 := by
    let eqM : (Fin m → ZMod 2) ≃ Finset (Fin m) :=
      { toFun := fun y => Finset.univ.filter fun v => y v = 1
        invFun := fun W v => if v ∈ W then 1 else 0
        left_inv := fun y => funext fun v => by rcases zmod2_cases (y v) with h | h <;> simp [h]
        right_inv := fun W => by ext v; simp }
    have h1 : ∑ y : Fin m → ZMod 2, (S y / (m : ℝ)) ^ 6 =
        ∑ W : Finset (Fin m), (1 - 2 * (W.card : ℝ) / (m : ℝ)) ^ 6 := by
      calc ∑ y : Fin m → ZMod 2, (S y / (m : ℝ)) ^ 6
          = ∑ y : Fin m → ZMod 2, (1 - 2 * (wtM y : ℝ) / (m : ℝ)) ^ 6 :=
            Finset.sum_congr rfl fun y _ => by rw [hS_eq y]
        _ = ∑ W : Finset (Fin m), (1 - 2 * (W.card : ℝ) / (m : ℝ)) ^ 6 := Fintype.sum_equiv eqM _ _ fun _ => rfl
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (m + 1))
      (g := Finset.card) (fun W _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ W).trans_eq (Fintype.card_fin m))))]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hfib : (Finset.univ.filter fun W : Finset (Fin m) => W.card = w) =
        Finset.powersetCard w (Finset.univ : Finset (Fin m)) := by ext W; simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl fun W hW => by rw [(Finset.mem_filter.mp hW).2],
      Finset.sum_const, hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let θ : ℝ := 1 / Real.sqrt (m : ℝ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ_pos : 0 < θ := div_pos zero_lt_one (Real.sqrt_pos.mpr hm_pos)
  have hexp_pt : ∀ y : Fin m → ZMod 2,
      (θ * S y) ^ 6 / 720 ≤ Real.exp (θ * S y) + Real.exp (-(θ * S y)) := fun y => by
    have h6 : (|θ * S y|) ^ 6 / (Nat.factorial 6 : ℝ) ≤ Real.exp (|θ * S y|) := by
      have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg (θ * S y)) 7
      have hmem : 6 ∈ Finset.range 7 := Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.single_le_sum (f := fun j => (|θ * S y|) ^ j / (Nat.factorial j : ℝ))
        (fun j _ => by positivity) hmem) hsum
    have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    have habs6 : (|θ * S y|) ^ 6 = (θ * S y) ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    rw [hfac6, habs6] at h6
    rcases le_total 0 (θ * S y) with hs | hs
    · rw [abs_of_nonneg hs] at h6
      linarith [Real.exp_pos (-(θ * S y))]
    · rw [abs_of_nonpos hs] at h6
      linarith [Real.exp_pos (θ * S y)]
  have hexp_avg : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → ZMod 2, Real.exp (σ * θ * S y) ≤ Real.exp (1 / 2) := by
    intro σ hσ
    have hprod : ∑ y : Fin m → ZMod 2, Real.exp (σ * θ * S y) =
        (Real.exp (σ * θ) + Real.exp (-(σ * θ))) ^ m := by
      have hch : ∑ y : Fin m → ZMod 2, Real.exp (σ * θ * S y) =
          ∑ y : Fin m → ZMod 2, ∏ v : Fin m, Real.exp (σ * θ * chi2 (y v)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [S]
        rw [Finset.mul_sum, Real.exp_sum]
      rw [hch, ← Fintype.prod_sum (fun (_ : Fin m) (b : ZMod 2) => Real.exp (σ * θ * chi2 b)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hz2 : ∑ b : ZMod 2, Real.exp (σ * θ * chi2 b) =
          Real.exp (σ * θ) + Real.exp (-(σ * θ)) := by
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
        simp [chi2]
      exact hz2
    rw [hprod, one_div, ← inv_pow, ← mul_pow]
    have hle1 : (2 : ℝ)⁻¹ * (Real.exp (σ * θ) + Real.exp (-(σ * θ))) ≤ Real.exp ((σ * θ) ^ 2 / 2) := by
      simpa [div_eq_mul_inv, mul_comm] using half_exp_add_neg_le_exp_sq_half (σ * θ)
    have hpow := pow_le_pow_left₀ (by positivity) hle1 m
    rw [← Real.exp_nat_mul] at hpow
    have hsq : (m : ℝ) * ((σ * θ) ^ 2 / 2) = 1 / 2 := by
      have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hθ2 : θ ^ 2 = 1 / (m : ℝ) := by
        dsimp only [θ]; rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le]
      calc (m : ℝ) * ((σ * θ) ^ 2 / 2) = (m : ℝ) * (σ ^ 2 * θ ^ 2 / 2) := by ring
        _ = (m : ℝ) * (1 * (1 / (m : ℝ)) / 2) := by rw [hσ2, hθ2]
        _ = 1 / 2 := by field_simp [hm_pos.ne']
    exact hpow.trans_eq (by rw [hsq])
  have h1 := hexp_avg 1 (Or.inl rfl)
  have h2 := hexp_avg (-1) (Or.inr rfl)
  have hsum_pt : (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → ZMod 2, (θ * S y) ^ 6 / 720 ≤ 2 * Real.exp (1 / 2) := by
    have hle := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hexp_pt y
    rw [Finset.sum_add_distrib] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m)
    rw [mul_add] at hmul
    simp only [one_mul, neg_mul] at h1 h2
    linarith
  have hpow6 : (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → ZMod 2, (S y / (m : ℝ)) ^ 6 =
      (720 / (m : ℝ) ^ 3) * ((1 / (2 : ℝ) ^ m) * ∑ y : Fin m → ZMod 2, (θ * S y) ^ 6 / 720) := by
    have hterm : ∀ y : Fin m → ZMod 2, (S y / (m : ℝ)) ^ 6 =
        (720 / (m : ℝ) ^ 3) * ((θ * S y) ^ 6 / 720) := fun y => by
      have hθ6 : θ ^ 6 = 1 / (m : ℝ) ^ 3 := by
        dsimp only [θ]
        rw [div_pow, one_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt hm_pos.le]
      rw [mul_pow, hθ6]
      field_simp [hm_pos.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rw [hsum_y, hpow6]
  calc
    (720 / (m : ℝ) ^ 3) * ((1 / (2 : ℝ) ^ m) * ∑ y : Fin m → ZMod 2, (θ * S y) ^ 6 / 720)
        ≤ (720 / (m : ℝ) ^ 3) * (2 * Real.exp (1 / 2)) :=
          mul_le_mul_of_nonneg_left hsum_pt (by positivity)
    _ = (1440 * Real.exp (1 / 2)) / (m : ℝ) ^ 3 := by ring

/-- Helper: `-(1 - p) * log (1 - p) ≤ p - p^2 / 2` for `p ∈ [0, 1)`. -/
private theorem one_sub_mul_neg_log_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    -(1 - p) * Real.log (1 - p) ≤ p - p ^ 2 / 2 := by
  let h : ℝ → ℝ := fun x => x - x ^ 2 / 2 + (1 - x) * Real.log (1 - x)
  have hh_der : ∀ x : ℝ, x < 1 → HasDerivAt h (-x - Real.log (1 - x)) x := fun x hx1 => by
    have h1 : HasDerivAt (fun t => t - t ^ 2 / 2) (1 - x) x := by
      convert (hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
    have h2 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t)) (-Real.log (1 - x) - 1) x := by
      have hlin := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have hlog : HasDerivAt (fun t => Real.log (1 - t)) ((1 - x)⁻¹ * (0 - 1)) x :=
        (Real.hasDerivAt_log (by linarith : 1 - x ≠ 0)).comp x hlin
      convert hlin.fun_mul hlog using 1
      have hne : 1 - x ≠ 0 := by linarith
      field_simp [hne]; ring
    have htot := h1.fun_add h2
    change HasDerivAt h _ x at htot
    convert htot using 1; ring
  have hh_mono : MonotoneOn h (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx => (hh_der x hx.2).continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Ico] at hx; exact (hh_der x hx.2).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ico] at hx
    rw [(hh_der x hx.2).deriv]
    linarith [Real.log_le_sub_one_of_pos (by linarith [hx.2] : 0 < 1 - x)]
  have hge0 := hh_mono ⟨le_rfl, zero_lt_one⟩ ⟨hp0, hp1⟩ hp0
  simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    Real.log_one, mul_zero, add_zero] at hge0
  linarith

/-- Helper: Taylor lower bound `log 2 - binaryEntropy (1/2 - u/2) ≥ u^2/2 + u^4/12 + u^6/30 + u^8/56 + u^{10}/90`
for all `u ∈ [0, 1)`. -/
private theorem kl_half_lb5 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u ^ 2 / 2 + u ^ 4 / 12 + u ^ 6 / 30 + u ^ 8 / 56 + u ^ 10 / 90 ≤
      Real.log 2 - binaryEntropy ((1 - u) / 2) := by
  let f : ℝ → ℝ := fun t =>
    (Real.log 2 - ((1 + t) / 2 * (-Real.log ((1 + t) / 2)) + (1 - t) / 2 * (-Real.log ((1 - t) / 2)))) -
      (t ^ 2 / 2 + t ^ 4 / 12 + t ^ 6 / 30 + t ^ 8 / 56 + t ^ 10 / 90)
  let f' : ℝ → ℝ := fun t =>
    (Real.log (1 + t) - Real.log (1 - t)) / 2 -
      (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)
  have hf_eq : ∀ t : ℝ, t ∈ Set.Ico 0 1 →
      Real.log 2 - binaryEntropy ((1 - t) / 2) -
        (t ^ 2 / 2 + t ^ 4 / 12 + t ^ 6 / 30 + t ^ 8 / 56 + t ^ 10 / 90) = f t := fun t _ => by
    unfold binaryEntropy
    have h1 : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
    dsimp only [f]; rw [h1]; ring
  have hf_der : ∀ t : ℝ, t ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt f (f' t) t := fun t ht => by
    have h1t : 0 < (1 + t) / 2 := by linarith [ht.1]
    have h2t : 0 < (1 - t) / 2 := by linarith [ht.2]
    have hlog1 : HasDerivAt (fun s => (1 + s) / 2 * Real.log ((1 + s) / 2))
        (Real.log ((1 + t) / 2) / 2 + 1 / 2) t := by
      have ha : HasDerivAt (fun s => (1 + s) / 2) (1 / 2) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).div_const 2 using 1; ring
      have hl : HasDerivAt (fun s => Real.log ((1 + s) / 2)) ((1 / 2) / ((1 + t) / 2)) t :=
        ha.log h1t.ne'
      have h1pn : 1 + t ≠ 0 := by linarith
      convert ha.fun_mul hl using 1
      field_simp [h1t.ne', h1pn]
    have hlog2 : HasDerivAt (fun s => (1 - s) / 2 * Real.log ((1 - s) / 2))
        (-Real.log ((1 - t) / 2) / 2 - 1 / 2) t := by
      have ha : HasDerivAt (fun s => (1 - s) / 2) (-1 / 2) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).div_const 2 using 1; ring
      have hl : HasDerivAt (fun s => Real.log ((1 - s) / 2)) ((-1 / 2) / ((1 - t) / 2)) t :=
        ha.log h2t.ne'
      have h1mn : 1 - t ≠ 0 := by linarith
      convert ha.fun_mul hl using 1
      field_simp [h2t.ne', h1mn]; ring
    have hpoly : HasDerivAt (fun s => s ^ 2 / 2 + s ^ 4 / 12 + s ^ 6 / 30 + s ^ 8 / 56 + s ^ 10 / 90)
        (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) t := by
      convert ((((hasDerivAt_pow 2 t |>.div_const 2).fun_add
        (hasDerivAt_pow 4 t |>.div_const 12)).fun_add
        (hasDerivAt_pow 6 t |>.div_const 30)).fun_add
        (hasDerivAt_pow 8 t |>.div_const 56)).fun_add
        (hasDerivAt_pow 10 t |>.div_const 90) using 1; ring
    have hpart1 : HasDerivAt (fun s => Real.log 2 + (1 + s) / 2 * Real.log ((1 + s) / 2) +
          (1 - s) / 2 * Real.log ((1 - s) / 2))
        ((Real.log ((1 + t) / 2) - Real.log ((1 - t) / 2)) / 2) t := by
      convert ((hasDerivAt_const t (Real.log 2)).fun_add hlog1).fun_add hlog2 using 1; ring
    have hf_alt : (fun s => Real.log 2 + (1 + s) / 2 * Real.log ((1 + s) / 2) +
          (1 - s) / 2 * Real.log ((1 - s) / 2) -
          (s ^ 2 / 2 + s ^ 4 / 12 + s ^ 6 / 30 + s ^ 8 / 56 + s ^ 10 / 90)) = f := by
      ext s; dsimp only [f]; ring
    have htot := hpart1.fun_sub hpoly
    rw [hf_alt] at htot
    convert htot using 1
    dsimp only [f']
    rw [Real.log_div (by linarith [ht.1]) (by norm_num),
      Real.log_div (by linarith [ht.2]) (by norm_num)]
    ring
  have hf'_der : ∀ t : ℝ, t ∈ Set.Ico 0 1 →
      HasDerivAt f' (1 / (1 - t ^ 2) - (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8)) t := fun t ht => by
    have h1p : (1 + t) ≠ 0 := by linarith [ht.1]
    have h1m : (1 - t) ≠ 0 := by linarith [ht.2]
    have hlog1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have hc := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log h1p
      convert hc using 1; ring
    have hlog2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hc := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log h1m
      convert hc using 1; ring
    have hlogs : HasDerivAt (fun s => (Real.log (1 + s) - Real.log (1 - s)) / 2)
        ((1 / (1 + t) - -1 / (1 - t)) / 2) t := (hlog1.fun_sub hlog2).div_const 2
    have hpoly : HasDerivAt (fun s => s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7 + s ^ 9 / 9)
        (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) t := by
      convert ((((hasDerivAt_id' t).fun_add (hasDerivAt_pow 3 t |>.div_const 3)).fun_add
        (hasDerivAt_pow 5 t |>.div_const 5)).fun_add
        (hasDerivAt_pow 7 t |>.div_const 7)).fun_add
        (hasDerivAt_pow 9 t |>.div_const 9) using 1; ring
    have htot := hlogs.fun_sub hpoly
    change HasDerivAt f' _ t at htot
    convert htot using 1
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [h1p, h1m, hsq]; ring
  have hf'_mono : MonotoneOn f' (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun t ht => (hf'_der t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ico] at ht
        exact (hf'_der t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt)
      ?_
    intro t ht
    rw [interior_Ico] at ht
    rw [(hf'_der t ⟨ht.1.le, ht.2⟩).deriv]
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [sub_nonneg, le_div_iff₀ hpos]
    have h10 : (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) * (1 - t ^ 2) = 1 - t ^ 10 := by ring
    rw [h10]
    linarith [pow_nonneg ht.1.le 10]
  have hf_mono : MonotoneOn f (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun t ht => (hf_der t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ico] at ht
        exact (hf_der t ⟨by linarith [ht.1], ht.2⟩).differentiableAt.differentiableWithinAt)
      ?_
    intro t ht
    rw [interior_Ico] at ht
    rw [(hf_der t ⟨by linarith [ht.1], ht.2⟩).deriv]
    exact (by simpa [f'] using hf'_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1.le)
  have hge0 := hf_mono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    have hhl : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    norm_num; rw [hhl]; ring
  rw [hf0] at hge0
  have hfe := hf_eq u ⟨hu0, hu1⟩
  linarith

/-- Certified upper bound helper for `exp(-(x : ℝ))` on `[0, 8]` with `M = 8, N = 6`. -/
private theorem expNeg_hi_of_check {x hi : ℚ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8)
    (hq : expNegHiQ x 8 6 ≤ hi) : Real.exp (-(x : ℝ)) ≤ (hi : ℝ) :=
  le_trans (expNeg_bounds hx0 (M := 8) (by norm_num) hx8 (N := 6) (by norm_num)).2
    (by exact_mod_cast hq)

/-- Certified lower bound helper for `exp(-(x : ℝ))` on `[0, 8]` with `M = 8, N = 6`. -/
private theorem expNeg_lo_of_check {x lo : ℚ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8)
    (hq : lo ≤ expNegLoQ x 8 6) : (lo : ℝ) ≤ Real.exp (-(x : ℝ)) :=
  le_trans (by exact_mod_cast hq)
    (expNeg_bounds hx0 (M := 8) (by norm_num) hx8 (N := 6) (by norm_num)).1

private theorem dp08_k5_seg1_lo_q :
    expNegHiQ (47 / 10) 8 6 + 0 * (47 / 10) - 3 * (1 / 149) * (69 / 100) -
      (9796 / 10000 / 2) * (1 - expNegHiQ (10 * 0) 8 6) ≤ -(1 / 500) := by
  norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial]

private theorem dp08_k5_seg1_hi_q :
    expNegHiQ (47 / 10) 8 6 + (3 / 200) * (47 / 10) - 3 * (1 / 149) * (69 / 100) -
      (9796 / 10000 / 2) * (1 - expNegHiQ (10 * (3 / 200)) 8 6) ≤ -(1 / 500) := by
  norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial]

private theorem dp08_k5_seg2_lo_q :
    expNegHiQ (77 / 20) 8 6 + (3 / 200) * (77 / 20) - 3 * (1 / 149) * (69 / 100) -
      (9796 / 10000 / 2) * (1 - expNegHiQ (10 * (3 / 200)) 8 6) ≤ -(1 / 500) := by
  norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial]

private theorem dp08_k5_seg2_hi_q :
    expNegHiQ (77 / 20) 8 6 + (3 / 100) * (77 / 20) - 3 * (1 / 149) * (69 / 100) -
      (9796 / 10000 / 2) * (1 - expNegHiQ (10 * (3 / 100)) 8 6) ≤ -(1 / 500) := by
  norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial]

private theorem dp08_k5_seg3_lo_q :
    expNegHiQ (13 / 4) 8 6 + (3 / 100) * (13 / 4) - 3 * (1 / 149) * (69 / 100) -
      (9796 / 10000 / 2) * (1 - expNegHiQ (10 * (3 / 100)) 8 6) ≤ -(1 / 500) := by
  norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial]

private theorem dp08_k5_seg3_hi_q :
    expNegHiQ (13 / 4) 8 6 + (1 / 20) * (13 / 4) - 3 * (1 / 149) * (69 / 100) -
      (9796 / 10000 / 2) * (1 - expNegHiQ (10 * (1 / 20)) 8 6) ≤ -(1 / 500) := by
  norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial]

private theorem dp08_e5_bounds :
    (1 / 149 : ℝ) ≤ Real.exp (-5) ∧ Real.exp (-5) ≤ (68 / 10000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa using expNeg_lo_of_check (x := 5) (lo := 1 / 149) (by norm_num) (by norm_num)
      (by norm_num [expNegLoQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])
  · simpa using expNeg_hi_of_check (x := 5) (hi := 68 / 10000) (by norm_num) (by norm_num)
      (by norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])

private theorem dp08_e6_bounds :
    (247 / 100000 : ℝ) ≤ Real.exp (-6) ∧ Real.exp (-6) ≤ (250 / 100000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa using expNeg_lo_of_check (x := 6) (lo := 247 / 100000) (by norm_num) (by norm_num)
      (by norm_num [expNegLoQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])
  · simpa using expNeg_hi_of_check (x := 6) (hi := 250 / 100000) (by norm_num) (by norm_num)
      (by norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])

private theorem dp08_k6_aux_exps :
    Real.exp (-(111 / 20 : ℝ)) ≤ (39 / 10000 : ℝ) ∧
    Real.exp (-12 * (1 / 100 : ℝ)) ≤ (887 / 1000 : ℝ) ∧
    Real.exp (-(41 / 10 : ℝ)) ≤ (166 / 10000 : ℝ) ∧
    Real.exp (-12 * (1 / 40 : ℝ)) ≤ (741 / 1000 : ℝ) ∧
    Real.exp (-(33 / 10 : ℝ)) ≤ (370 / 10000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using expNeg_hi_of_check (x := 111 / 20) (hi := 39 / 10000) (by norm_num) (by norm_num)
      (by norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])
  · have h := expNeg_hi_of_check (x := 12 / 100) (hi := 887 / 1000) (by norm_num) (by norm_num)
      (by norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])
    rw [show -12 * (1 / 100 : ℝ) = -((12 / 100 : ℚ) : ℝ) by norm_num]
    simpa using h
  · simpa using expNeg_hi_of_check (x := 41 / 10) (hi := 166 / 10000) (by norm_num) (by norm_num)
      (by norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])
  · have h := expNeg_hi_of_check (x := 3 / 10) (hi := 741 / 1000) (by norm_num) (by norm_num)
      (by norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])
    rw [show -12 * (1 / 40 : ℝ) = -((3 / 10 : ℚ) : ℝ) by norm_num]
    simpa using h
  · simpa using expNeg_hi_of_check (x := 33 / 10) (hi := 370 / 10000) (by norm_num) (by norm_num)
      (by norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])

private theorem dp08_e3_lt_20 : Real.exp (-3 : ℝ) < (1 / 20 : ℝ) := by
  have hb := expNeg_bounds (x := 3) (by norm_num) (M := 8) (by norm_num) (N := 6) (by norm_num)
  have hq : (expNegHiQ 3 8 6 : ℝ) < (1 / 20 : ℝ) := by
    have h := (by norm_num [expNegLoQ, expNegHiQ, expUnitHiQ, expUnitLoQ,
      Finset.sum_range_succ, Nat.factorial] : expNegHiQ 3 8 6 < (1 / 20 : ℚ))
    have hR : ((expNegHiQ 3 8 6 : ℚ) : ℝ) < ((1 / 20 : ℚ) : ℝ) := by exact_mod_cast h
    simpa using hR
  exact lt_of_le_of_lt (by simpa using (hb (by norm_num)).2) hq

private theorem dp08_sub_binom_quad {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) :
    (1 - y) ^ N - 1 + (N : ℝ) * y ≤ ((N : ℝ) ^ 2 / 2) * y ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hbg : 0 ≤ (1 - y) ^ N - 1 + (N : ℝ) * y := by
        have hpow := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -y) N
        rw [← sub_eq_add_neg] at hpow; linarith
      have hid : (1 - y) ^ (N + 1) - 1 + ((N + 1 : ℕ) : ℝ) * y =
          (1 - y) * ((1 - y) ^ N - 1 + (N : ℝ) * y) + (N : ℝ) * y ^ 2 := by
        push_cast; rw [pow_succ]; ring
      rw [hid]
      have hmul := mul_le_of_le_one_left hbg (by linarith : 1 - y ≤ 1)
      have hquad : (N : ℝ) ^ 2 / 2 + (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 / 2 := by
        push_cast; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) by norm_num]
      have hq2 := mul_le_mul_of_nonneg_right hquad (sq_nonneg y)
      linarith

private theorem dp08_k3_to_k6_exp_lo :
    (49 / 1000 : ℝ) ≤ Real.exp (-3 : ℝ) ∧
    (18 / 1000 : ℝ) ≤ Real.exp (-4 : ℝ) ∧
    (67 / 10000 : ℝ) ≤ Real.exp (-5 : ℝ) ∧
    (247 / 100000 : ℝ) ≤ Real.exp (-6 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using expNeg_lo_of_check (x := 3) (lo := 49 / 1000) (by norm_num) (by norm_num)
      (by norm_num [expNegLoQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])
  · simpa using expNeg_lo_of_check (x := 4) (lo := 18 / 1000) (by norm_num) (by norm_num)
      (by norm_num [expNegLoQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])
  · simpa using expNeg_lo_of_check (x := 5) (lo := 67 / 10000) (by norm_num) (by norm_num)
      (by norm_num [expNegLoQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])
  · exact dp08_e6_bounds.1

private theorem dp08_sinh_ineq {t : ℝ} (ht : 0 ≤ t) :
    t * Real.exp (-t / 2) ≤ 1 - Real.exp (-t) := by
  have hm : MonotoneOn (fun s : ℝ => Real.exp (s / 2) - Real.exp (-s / 2) - s) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (((hasDerivAt_id' s).div_const 2).exp.fun_sub
        ((hasDerivAt_neg s).div_const 2).exp).fun_sub
        (hasDerivAt_id' s) |>.continuousAt.continuousWithinAt)
      (fun s _ => (((hasDerivAt_id' s).div_const 2).exp.fun_sub
        ((hasDerivAt_neg s).div_const 2).exp).fun_sub
        (hasDerivAt_id' s) |>.differentiableAt.differentiableWithinAt) ?_
    intro s hs; rw [interior_Ici] at hs
    have h1 : HasDerivAt (fun x => Real.exp (x / 2)) (Real.exp (s / 2) / 2) s := by
      convert ((hasDerivAt_id' s).div_const 2).exp using 1; ring
    have h2 : HasDerivAt (fun x => Real.exp (-x / 2)) (-Real.exp (-s / 2) / 2) s := by
      convert ((hasDerivAt_neg s).div_const 2).exp using 1; ring
    rw [((h1.fun_sub h2).fun_sub (hasDerivAt_id' s)).deriv]
    linarith [Real.add_one_le_exp (s / 2), Real.add_one_le_exp (-s / 2)]
  have hge0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [zero_div, Real.exp_zero, neg_zero, sub_self] at hge0
  have hmul := mul_le_mul_of_nonneg_right hge0 (Real.exp_pos (-t / 2)).le
  have he1 : (Real.exp (t / 2) - Real.exp (-t / 2) - t) * Real.exp (-t / 2) =
      1 - Real.exp (-t) - t * Real.exp (-t / 2) := by
    rw [sub_mul, sub_mul, ← Real.exp_add, ← Real.exp_add]
    simp [show t / 2 + (-t / 2) = 0 by ring, show -t / 2 + (-t / 2) = -t by ring]
  linarith [he1, hmul]

private theorem dp08_small_p_k7 {k : ℕ} (hk7 : 7 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp20 : p ≤ 1 / 20)
    (htan : ∀ {a : ℝ}, 0 < a → p * (1 - Real.log p) ≤ a - p * Real.log a)
    (hlog2_ge : (69 / 100 : ℝ) ≤ Real.log 2)
    (hhexp_quad : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2) :
    p * (1 - Real.log p) - 3 * Real.exp (-(k : ℝ)) * Real.log 2 -
      ((1 - 3 * Real.exp (-(k : ℝ))) / 2) * (1 - Real.exp (-2 * (k : ℝ) * p)) ≤
        -Real.exp (-(k : ℝ)) / 20 := by
  let c : ℝ := 1 - 3 * Real.exp (-(k : ℝ))
  have hkR : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs8 : ∑ j ∈ Finset.range 8, (k : ℝ) ^ j / (Nat.factorial j : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg hk_pos.le 8
  let s7 : ℝ := (k : ℝ) - 7
  have hs0 : 0 ≤ s7 := by dsimp only [s7]; linarith
  have hk_eq : (k : ℝ) = s7 + 7 := by dsimp only [s7]; ring
  have hpoly_k : (3 * (k : ℝ) + 4 * (k : ℝ) ^ 2) * Real.exp (-(k : ℝ)) ≤ 38 / 100 := by
    have hp : 3 * (s7 + 7) + 4 * (s7 + 7) ^ 2 ≤
        (38 / 100 : ℝ) * ∑ j ∈ Finset.range 8, (s7 + 7) ^ j / (Nat.factorial j : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.factorial]
      have hs2 : 0 ≤ s7 ^ 2 := sq_nonneg s7; have hs3 : 0 ≤ s7 ^ 3 := pow_nonneg hs0 3
      have hs4 : 0 ≤ s7 ^ 4 := pow_nonneg hs0 4; have hs5 : 0 ≤ s7 ^ 5 := pow_nonneg hs0 5
      have hs6 : 0 ≤ s7 ^ 6 := pow_nonneg hs0 6; have hs7 : 0 ≤ s7 ^ 7 := pow_nonneg hs0 7
      linarith
    rw [← hk_eq] at hp
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  have he_k1 : Real.exp (-(k : ℝ)) ≤ 1 / 1000 := by
    have h7 : (1000 : ℝ) ≤ Real.exp (7 : ℝ) := by
      have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      have h7p := pow_le_pow_left₀ (by norm_num) he1 7
      rw [← Real.exp_nat_mul, mul_one] at h7p
      exact le_trans (by norm_num) h7p
    have hk_e : (1000 : ℝ) ≤ Real.exp (k : ℝ) := le_trans h7 (Real.exp_le_exp.mpr hkR)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hc_lo7 : (997 / 1000 : ℝ) ≤ c := by dsimp only [c]; linarith [he_k1]
  have hc_pos : 0 < c := by linarith
  have hc_le1 : c ≤ 1 := by dsimp only [c]; linarith [Real.exp_pos (-(k : ℝ))]
  change p * (1 - Real.log p) - 3 * Real.exp (-(k : ℝ)) * Real.log 2 -
    (c / 2) * (1 - Real.exp (-2 * (k : ℝ) * p)) ≤ -Real.exp (-(k : ℝ)) / 20
  rcases le_or_gt p (4 * Real.exp (-(k : ℝ))) with hp_sm | hp_lg
  · have htan_a := htan (a := 2 * Real.exp (-(k : ℝ))) (by positivity)
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at htan_a
    have hquad := hhexp_quad (2 * (k : ℝ) * p) (by positivity)
    rw [show -(2 * (k : ℝ) * p) = -2 * (k : ℝ) * p by ring] at hquad
    have h1e : 2 * (k : ℝ) * p - 2 * (k : ℝ) ^ 2 * p ^ 2 ≤ 1 - Real.exp (-2 * (k : ℝ) * p) := by linarith
    have hcm := mul_le_mul_of_nonneg_left h1e (by linarith [hc_pos] : 0 ≤ c / 2)
    have hcm_eq : (c / 2) * (2 * (k : ℝ) * p - 2 * (k : ℝ) ^ 2 * p ^ 2) =
        c * (k : ℝ) * p - c * (k : ℝ) ^ 2 * p ^ 2 := by ring
    have hmul_p : p * ((k : ℝ) - Real.log 2 - c * (k : ℝ) + c * (k : ℝ) ^ 2 * p) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos hp0.le ?_
      have hck : (k : ℝ) - c * (k : ℝ) = 3 * (k : ℝ) * Real.exp (-(k : ℝ)) := by dsimp only [c]; ring
      have hk2_nn : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
      have hckp : c * (k : ℝ) ^ 2 * p ≤ 4 * (k : ℝ) ^ 2 * Real.exp (-(k : ℝ)) := by
        have h1 : c * (k : ℝ) ^ 2 * p ≤ (k : ℝ) ^ 2 * p :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hk2_nn hc_le1) hp0.le
        have h2 : (k : ℝ) ^ 2 * p ≤ (k : ℝ) ^ 2 * (4 * Real.exp (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left hp_sm hk2_nn
        linarith
      have hlog2_nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith [hpoly_k, hck, hckp, hlog2_nn]
    have hexp_p_eq : p * ((k : ℝ) - Real.log 2 - c * (k : ℝ) + c * (k : ℝ) ^ 2 * p) =
        (k : ℝ) * p - p * Real.log 2 - (c * (k : ℝ) * p - c * (k : ℝ) ^ 2 * p ^ 2) := by ring
    have hhead : 2 * Real.exp (-(k : ℝ)) - 3 * Real.exp (-(k : ℝ)) * Real.log 2 ≤
        -Real.exp (-(k : ℝ)) / 20 := by
      have hm := mul_le_mul_of_nonneg_left hlog2_ge (by positivity : 0 ≤ 3 * Real.exp (-(k : ℝ)))
      linarith
    linarith [htan_a, hcm, hcm_eq, hmul_p, hexp_p_eq, hhead]
  · rcases le_or_gt 1 (2 * (k : ℝ) * p) with ht1 | ht1
    · have hexp_le1 : Real.exp (-2 * (k : ℝ) * p) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith [ht1])
      have he1_ub : Real.exp (-1 : ℝ) ≤ 37 / 100 := by
        have he1 : (271 / 100 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]; linarith [he1]
      have hlog20 : -Real.log (1 / 20 : ℝ) < 3 := by
        rw [neg_lt, ← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact dp08_e3_lt_20
      have hp_log : p * (1 - Real.log p) ≤ (1 / 5 : ℝ) := by
        have hht := htan (a := 1 / 20) (by norm_num)
        have h3 : p * (-Real.log (1 / 20 : ℝ)) ≤ (1 / 20 : ℝ) * 3 :=
          mul_le_mul hp20 hlog20.le (neg_nonneg.mpr (Real.log_nonpos (by norm_num) (by norm_num))) (by norm_num)
        linarith [hht, h3]
      have h1e_lb : (63 / 100 : ℝ) ≤ 1 - Real.exp (-2 * (k : ℝ) * p) := by linarith [hexp_le1, he1_ub]
      have hce : (997 / 2000 : ℝ) * (63 / 100 : ℝ) ≤ (c / 2) * (1 - Real.exp (-2 * (k : ℝ) * p)) :=
        mul_le_mul (by linarith [hc_lo7]) h1e_lb (by norm_num) (by positivity)
      have h3e : (0 : ℝ) ≤ 3 * Real.exp (-(k : ℝ)) * Real.log 2 := by positivity
      linarith [hp_log, hce, h3e, he_k1]
    · let t : ℝ := 2 * (k : ℝ) * p
      let t₁ : ℝ := 8 * (k : ℝ) * Real.exp (-(k : ℝ))
      let t₂ : ℝ := min 1 ((k : ℝ) / 10)
      have ht_pos : 0 < t := by positivity
      have ht₁_pos : 0 < t₁ := by positivity
      have ht₁_le_t : t₁ ≤ t := by dsimp only [t₁, t]; nlinarith [hk_pos, hp_lg]
      have ht_le_t₂ : t ≤ t₂ := le_min ht1.le (by dsimp only [t]; nlinarith [hk_pos, hp20])
      let f : ℝ → ℝ := fun s => (1 + Real.log (2 * (k : ℝ)) - Real.log s) / (k : ℝ) - c * Real.exp (-s / 2)
      have hf_der : ∀ s : ℝ, 0 < s → HasDerivAt f
          (((c / 2) * s * Real.exp (-s / 2) - 1 / (k : ℝ)) / s) s := fun s hs => by
        have h1 : HasDerivAt (fun x => (1 + Real.log (2 * (k : ℝ)) - Real.log x) / (k : ℝ))
            (-(1 / s) / (k : ℝ)) s := by
          convert ((hasDerivAt_const s (1 + Real.log (2 * (k : ℝ)))).fun_sub
            (Real.hasDerivAt_log hs.ne')).div_const (k : ℝ) using 1
          simp [one_div]
        have h2 : HasDerivAt (fun x => c * Real.exp (-x / 2)) (c * (Real.exp (-s / 2) * (-1 / 2))) s := by
          convert ((hasDerivAt_neg s).div_const 2).exp.const_mul c using 1
        have h3 := h1.fun_sub h2; change HasDerivAt f _ s at h3
        convert h3 using 1; field_simp [hs.ne', hk_pos.ne']; ring
      let g : ℝ → ℝ := fun s => (c / 2) * s * Real.exp (-s / 2) - 1 / (k : ℝ)
      have hg_der : ∀ s : ℝ, HasDerivAt g ((c / 2) * (1 - s / 2) * Real.exp (-s / 2)) s := fun s => by
        have h1 := ((hasDerivAt_id' s).const_mul (c / 2)).fun_mul (((hasDerivAt_neg s).div_const 2).exp)
        have h2 := h1.fun_sub (hasDerivAt_const s (1 / (k : ℝ)))
        change HasDerivAt g _ s at h2; convert h2 using 1; ring
      have hstep_strictMono : StrictMonoOn g (Set.Icc 0 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
          (fun s _ => (hg_der s).continuousAt.continuousWithinAt) ?_
        intro s hs; rw [interior_Icc] at hs; rw [(hg_der s).deriv]
        have h1s : 0 < 1 - s / 2 := by linarith [hs.2]
        positivity
      have hf_max : f t ≤ max (f t₁) (f t₂) := by
        by_cases hsign : ∃ s₀ ∈ Set.Icc t₁ t₂, g s₀ = 0
        · rcases hsign with ⟨s₀, hs₀, hg0⟩
          have ht1_0 : (0 : ℝ) ≤ t₁ := ht₁_pos.le
          have ht2_1 : t₂ ≤ 1 := min_le_left _ _
          have hanti : AntitoneOn f (Set.Icc t₁ s₀) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ s₀)
              (fun s hs => (hf_der s (lt_of_lt_of_le ht₁_pos hs.1)).continuousAt.continuousWithinAt)
              (fun s hs => by
                rw [interior_Icc] at hs
                exact (hf_der s (lt_trans ht₁_pos hs.1)).differentiableAt.differentiableWithinAt) ?_
            intro s hs; rw [interior_Icc] at hs; have hs_pos := lt_trans ht₁_pos hs.1
            rw [(hf_der s hs_pos).deriv]
            exact div_nonpos_of_nonpos_of_nonneg (hg0 ▸ (hstep_strictMono
              ⟨le_trans ht1_0 hs.1.le, le_trans hs.2.le (le_trans hs₀.2 ht2_1)⟩
              ⟨le_trans ht1_0 hs₀.1, le_trans hs₀.2 ht2_1⟩ hs.2).le) hs_pos.le
          have hmono : MonotoneOn f (Set.Icc s₀ t₂) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ t₂)
              (fun s hs => (hf_der s
                (lt_of_lt_of_le (lt_of_lt_of_le ht₁_pos hs₀.1) hs.1)).continuousAt.continuousWithinAt)
              (fun s hs => by
                rw [interior_Icc] at hs
                exact (hf_der s
                  (lt_trans (lt_of_lt_of_le ht₁_pos hs₀.1) hs.1)).differentiableAt.differentiableWithinAt) ?_
            intro s hs; rw [interior_Icc] at hs
            have hs_pos := lt_trans (lt_of_lt_of_le ht₁_pos hs₀.1) hs.1
            rw [(hf_der s hs_pos).deriv]
            exact div_nonneg (hg0 ▸ (hstep_strictMono ⟨le_trans ht1_0 hs₀.1, le_trans hs₀.2 ht2_1⟩
              ⟨le_trans ht1_0 (le_trans hs₀.1 hs.1.le), le_trans hs.2.le ht2_1⟩ hs.1).le) hs_pos.le
          rcases le_or_gt t s₀ with hts | hts
          · exact le_trans (hanti (Set.left_mem_Icc.mpr hs₀.1) ⟨ht₁_le_t, hts⟩ ht₁_le_t) (le_max_left _ _)
          · exact le_trans (hmono ⟨hts.le, ht_le_t₂⟩ (Set.right_mem_Icc.mpr hs₀.2) ht_le_t₂) (le_max_right _ _)
        · push Not at hsign
          have hcont_g : ContinuousOn g (Set.Icc t₁ t₂) := fun s _ => (hg_der s).continuousAt.continuousWithinAt
          have ht1_le_t2 : t₁ ≤ t₂ := le_trans ht₁_le_t ht_le_t₂
          rcases lt_or_gt_of_ne (hsign t₁ (Set.left_mem_Icc.mpr ht1_le_t2)) with hneg1 | hpos1
          · have hall_neg : ∀ s ∈ Set.Icc t₁ t₂, g s ≤ 0 := fun s hs => by
              by_contra hgt0; push Not at hgt0
              obtain ⟨s₀, hs₀, hg0⟩ := intermediate_value_Icc hs.1 (hcont_g.mono (Set.Icc_subset_Icc_right hs.2))
                ⟨hneg1.le, hgt0.le⟩
              exact hsign s₀ ⟨hs₀.1, le_trans hs₀.2 hs.2⟩ hg0
            have hanti : AntitoneOn f (Set.Icc t₁ t₂) := by
              refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂)
                (fun s hs => (hf_der s (lt_of_lt_of_le ht₁_pos hs.1)).continuousAt.continuousWithinAt)
                (fun s hs => by
                  rw [interior_Icc] at hs
                  exact (hf_der s (lt_trans ht₁_pos hs.1)).differentiableAt.differentiableWithinAt) ?_
              intro s hs; rw [interior_Icc] at hs; rw [(hf_der s (lt_trans ht₁_pos hs.1)).deriv]
              exact div_nonpos_of_nonpos_of_nonneg (hall_neg s ⟨hs.1.le, hs.2.le⟩) (lt_trans ht₁_pos hs.1).le
            exact le_trans (hanti (Set.left_mem_Icc.mpr ht1_le_t2) ⟨ht₁_le_t, ht_le_t₂⟩ ht₁_le_t) (le_max_left _ _)
          · have hall_pos : ∀ s ∈ Set.Icc t₁ t₂, 0 ≤ g s := fun s hs => by
              have := hstep_strictMono.monotoneOn ⟨ht₁_pos.le, le_trans ht1_le_t2 (min_le_left _ _)⟩
                ⟨le_trans ht₁_pos.le hs.1, le_trans hs.2 (min_le_left _ _)⟩ hs.1
              linarith
            have hmono : MonotoneOn f (Set.Icc t₁ t₂) := by
              refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
                (fun s hs => (hf_der s (lt_of_lt_of_le ht₁_pos hs.1)).continuousAt.continuousWithinAt)
                (fun s hs => by
                  rw [interior_Icc] at hs
                  exact (hf_der s (lt_trans ht₁_pos hs.1)).differentiableAt.differentiableWithinAt) ?_
              intro s hs; rw [interior_Icc] at hs; rw [(hf_der s (lt_trans ht₁_pos hs.1)).deriv]
              exact div_nonneg (hall_pos s ⟨hs.1.le, hs.2.le⟩) (lt_trans ht₁_pos hs.1).le
            exact le_trans (hmono ⟨ht₁_le_t, ht_le_t₂⟩ (Set.right_mem_Icc.mpr ht1_le_t2) ht_le_t₂) (le_max_right _ _)
      have hft1 : f t₁ ≤ 0 := by
        have hlog_t1 : Real.log (2 * (k : ℝ)) - Real.log t₁ = (k : ℝ) - Real.log 4 := by
          have heq : 2 * (k : ℝ) / t₁ = Real.exp (k : ℝ) / 4 := by
            dsimp only [t₁]; rw [Real.exp_neg]; field_simp [hk_pos.ne']; ring
          rw [← Real.log_div (by positivity) ht₁_pos.ne', heq,
            Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
        have hlog4 : (138 / 100 : ℝ) ≤ Real.log 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [hlog2_ge]
        have hce : 1 - (3 + 4 * (k : ℝ)) * Real.exp (-(k : ℝ)) ≤ c * Real.exp (-t₁ / 2) := by
          have he2 : 1 - t₁ / 2 ≤ Real.exp (-t₁ / 2) := by linarith [Real.add_one_le_exp (-t₁ / 2)]
          have ht1_half : t₁ / 2 = 4 * (k : ℝ) * Real.exp (-(k : ℝ)) := by dsimp only [t₁]; ring
          have h4k : 4 * (k : ℝ) * Real.exp (-(k : ℝ)) ≤ (3 * (k : ℝ) + 4 * (k : ℝ) ^ 2) * Real.exp (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_right (by nlinarith [hkR]) (Real.exp_pos _).le
          have hm := mul_le_mul hc_pos.le he2 (by linarith : 0 ≤ 1 - t₁ / 2) (by positivity)
          dsimp only [c] at hm; rw [ht1_half] at hm
          have hnn : 0 ≤ 12 * (k : ℝ) * (Real.exp (-(k : ℝ))) ^ 2 := by positivity
          nlinarith
        dsimp only [f]
        rw [show 1 + Real.log (2 * (k : ℝ)) - Real.log t₁ = 1 + (Real.log (2 * (k : ℝ)) - Real.log t₁) by ring,
          hlog_t1, sub_nonpos, div_le_iff₀ hk_pos]
        nlinarith [hce, hpoly_k, hlog4, mul_le_mul_of_nonneg_left hce hk_pos.le]
      have hft2 : f t₂ ≤ 0 := by
        have hlog20 : Real.log 20 ≤ 3 := by
          have h20 : (20 : ℝ) < Real.exp 3 := by
            have h := dp08_e3_lt_20
            rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 3) (by norm_num)] at h
            linarith
          exact le_of_lt ((Real.log_lt_iff_lt_exp (by norm_num)).mpr h20)
        have he_half : (60 / 100 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          simpa using expNeg_lo_of_check (x := 1 / 2) (lo := 60 / 100) (by norm_num) (by norm_num)
            (by norm_num [expNegLoQ, expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial])
        rcases le_or_gt ((k : ℝ) / 10) 1 with hk10 | hk10
        · have ht2_eq : t₂ = (k : ℝ) / 10 := min_eq_right hk10
          have hexp_half' : (60 / 100 : ℝ) ≤ Real.exp (-t₂ / 2) :=
            le_trans he_half (Real.exp_le_exp.mpr (by rw [ht2_eq]; linarith))
          have hlog_t2 : Real.log (2 * (k : ℝ)) - Real.log t₂ = Real.log 20 := by
            rw [← Real.log_div (by positivity) (by rw [ht2_eq]; positivity), ht2_eq]
            congr 1; field_simp [hk_pos.ne']; ring
          dsimp only [f]
          rw [show 1 + Real.log (2 * (k : ℝ)) - Real.log t₂ = 1 + (Real.log (2 * (k : ℝ)) - Real.log t₂) by ring,
            hlog_t2, sub_nonpos, div_le_iff₀ hk_pos]
          nlinarith [hc_lo7, hexp_half', hlog20, hkR]
        · have ht2_eq : t₂ = 1 := min_eq_left hk10.le
          have hk_ge10 : (10 : ℝ) ≤ (k : ℝ) := by linarith
          have hexp_half : (60 / 100 : ℝ) ≤ Real.exp (-t₂ / 2) := by
            rw [ht2_eq]; simpa [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring] using he_half
          have hlog_k : Real.log (2 * (k : ℝ)) ≤ (3 / 10 : ℝ) * (k : ℝ) := by
            have hderiv : ∀ x ∈ Set.Ici (10 : ℝ),
                HasDerivAt (fun s => (3 / 10 : ℝ) * s - Real.log (2 * s)) (3 / 10 - 1 / x) x := fun x hx => by
              have hx_pos : 0 < x := by linarith [Set.mem_Ici.mp hx]
              have h1 : HasDerivAt (fun s => (3 / 10 : ℝ) * s) (3 / 10) x := by
                simpa using (hasDerivAt_id' x).const_mul (3 / 10 : ℝ)
              have h2 : HasDerivAt (fun s => Real.log (2 * s)) (1 / x) x := by
                have hc := ((hasDerivAt_id' x).const_mul 2).log (by positivity : 2 * x ≠ 0)
                convert hc using 1; field_simp [hx_pos.ne']
              exact h1.fun_sub h2
            have hm : MonotoneOn (fun s => (3 / 10 : ℝ) * s - Real.log (2 * s)) (Set.Ici 10) := by
              refine monotoneOn_of_deriv_nonneg (convex_Ici 10)
                (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
                (fun x hx => by
                  rw [interior_Ici] at hx
                  exact (hderiv x (Set.mem_Ici.mpr hx.le)).differentiableAt.differentiableWithinAt) ?_
              intro x hx
              rw [interior_Ici] at hx
              have hx10 : (10 : ℝ) < x := Set.mem_Ioi.mp hx
              rw [(hderiv x (Set.mem_Ici.mpr hx10.le)).deriv, sub_nonneg,
                div_le_iff₀ (by linarith only [hx10] : 0 < x)]
              linarith only [hx10]
            have hge := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk_ge10) hk_ge10
            have h20eq : (3 / 10 : ℝ) * 10 - Real.log (2 * 10) = 3 - Real.log 20 := by norm_num
            linarith only [hge, h20eq, hlog20]
          dsimp only [f]
          have hlog_t2 : Real.log t₂ = 0 := by rw [ht2_eq, Real.log_one]
          rw [hlog_t2, sub_zero, sub_nonpos, div_le_iff₀ hk_pos]
          calc 1 + Real.log (2 * (k : ℝ)) ≤ (4 / 10 : ℝ) * (k : ℝ) := by linarith only [hlog_k, hk_ge10]
            _ ≤ (997 / 1000 : ℝ) * (60 / 100 : ℝ) * (k : ℝ) := by linarith only [hk_ge10]
            _ ≤ c * Real.exp (-t₂ / 2) * (k : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hc_lo7 hexp_half (by norm_num) (by linarith only [hc_lo7])) hk_pos.le
      have hf_nonpos : f t ≤ 0 := le_trans hf_max (max_le hft1 hft2)
      have hpart : p * (1 - Real.log p) - (c / 2) * (1 - Real.exp (-2 * (k : ℝ) * p)) ≤ (t / 2) * f t := by
        have hp_eq : p = t / (2 * (k : ℝ)) := by dsimp only [t]; field_simp [hk_pos.ne']
        have hlog_p : 1 - Real.log p = 1 + Real.log (2 * (k : ℝ)) - Real.log t := by
          rw [hp_eq, Real.log_div ht_pos.ne' (by positivity)]; ring
        have hs := mul_le_mul_of_nonneg_left (dp08_sinh_ineq ht_pos.le) (by linarith only [hc_pos] : 0 ≤ c / 2)
        have htexp : Real.exp (-t) = Real.exp (-2 * (k : ℝ) * p) := by
          dsimp only [t]; congr 1; ring
        have hmul_eq : p * (1 - Real.log p) - (c / 2) * (t * Real.exp (-t / 2)) = (t / 2) * f t := by
          rw [hlog_p, hp_eq]; dsimp only [f]; field_simp [hk_pos.ne']
        rw [htexp] at hs; linarith only [hs, hmul_eq]
      have htf : (t / 2) * f t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hf_nonpos
      have he_log : -3 * Real.exp (-(k : ℝ)) * Real.log 2 ≤ -Real.exp (-(k : ℝ)) / 20 := by
        nlinarith only [Real.exp_pos (-(k : ℝ)), hlog2_ge]
      linarith only [hpart, htf, he_log]

/-- Uniform exponent bound on `p ∈ (0, 0.05]` for `k ≥ 5` and `c = 1 - 3 * exp(-k)`:
`binaryEntropy p - log 2 + c * log (1 + (1 - 2*p)^k) ≤ -δ_small` for an explicit `δ_small > 0`. -/
private theorem dp08_small_p_exponent_le {k : ℕ} (hk : 5 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℝ, 0 < p → p ≤ 1 / 20 →
        binaryEntropy p - Real.log 2 +
          (1 - 3 * Real.exp (-(k : ℝ))) * Real.log (1 + (1 - 2 * p) ^ k) ≤ -δ := by
  let c : ℝ := 1 - 3 * Real.exp (-(k : ℝ))
  have hc_pos : 0 < c := by
    have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hexp_le : Real.exp (-(k : ℝ)) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by linarith)
    have he5 : Real.exp 5 ≥ 1 + 5 + 25 / 2 + 125 / 6 := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hexp5 : Real.exp (-5 : ℝ) < 1 / 20 := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 5) (by norm_num)]; linarith
    dsimp only [c]; linarith
  have hc_le1 : c ≤ 1 := by dsimp only [c]; linarith [Real.exp_pos (-(k : ℝ))]
  have hreduce : ∀ p : ℝ, 0 < p → p ≤ 1 / 20 →
      binaryEntropy p - Real.log 2 + c * Real.log (1 + (1 - 2 * p) ^ k) ≤
        p * (1 - Real.log p) - p ^ 2 / 2 - 3 * Real.exp (-(k : ℝ)) * Real.log 2 -
          (c / 2) * (1 - Real.exp (-2 * (k : ℝ) * p)) := by
    intro p hp0 hp20
    have hH2 : binaryEntropy p ≤ p * (1 - Real.log p) - p ^ 2 / 2 := by
      unfold binaryEntropy; linarith [one_sub_mul_neg_log_le hp0.le (by linarith : p < 1)]
    have hu_exp : (1 - 2 * p) ^ k ≤ Real.exp (-2 * (k : ℝ) * p) := by
      have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - 2 * p)
        (by linarith [Real.add_one_le_exp (-2 * p)] : 1 - 2 * p ≤ Real.exp (-2 * p)) k
      rw [← Real.exp_nat_mul] at hp; convert hp using 2; ring
    have h12p : 0 ≤ 1 - 2 * p := by linarith
    have hlog_bd : Real.log ((1 + (1 - 2 * p) ^ k) / 2) ≤ -(1 - Real.exp (-2 * (k : ℝ) * p)) / 2 := by
      have hpos : 0 < (1 + (1 - 2 * p) ^ k) / 2 := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    rw [show Real.log (1 + (1 - 2 * p) ^ k) =
        Real.log ((1 + (1 - 2 * p) ^ k) / 2) + Real.log 2 by
      rw [Real.log_div (by positivity) (by norm_num)]; ring]
    have hcm := mul_le_mul_of_nonneg_left hlog_bd hc_pos.le
    dsimp only [c] at hcm ⊢; linarith
  have htan : ∀ {a p : ℝ}, 0 < a → 0 < p → p * (1 - Real.log p) ≤ a - p * Real.log a := fun ha hp => by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hp)
    rw [Real.log_div ha.ne' hp.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hp.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at h2; linarith
  have hlog2_ge : (69 / 100 : ℝ) ≤ Real.log 2 := by
    have hb := expUnit_bounds (y := 69 / 100) (by norm_num) (by norm_num) (N := 6) (by norm_num)
    have hlt2 : (expUnitHiQ (69 / 100) 6 : ℝ) < 2 := by
      exact_mod_cast (by norm_num [expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial] :
        expUnitHiQ (69 / 100) 6 < 2)
    have hb2 : Real.exp (69 / 100 : ℝ) ≤ (expUnitHiQ (69 / 100) 6 : ℝ) := by simpa using hb.2
    exact le_of_lt ((Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_le_of_lt hb2 hlt2))
  have hhexp_quad : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := fun t ht => by
    let g : ℝ → ℝ := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2)
    have hg_der : ∀ x : ℝ, HasDerivAt g (1 - x - Real.exp (-x)) x := fun x => by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-x)) x := by
        convert (hasDerivAt_neg x).exp using 1; ring
      have h2 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (0 - 1 + x) x := by
        convert ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).fun_add
          ((hasDerivAt_pow 2 x).div_const 2) using 1; norm_num
      change HasDerivAt g _ x
      convert h1.fun_sub h2 using 1; ring
    have hg_anti : AntitoneOn g (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ => (hg_der x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_der x).differentiableAt.differentiableWithinAt) ?_
      intro x hx; rw [interior_Ici] at hx; rw [(hg_der x).deriv]; linarith [Real.add_one_le_exp (-x)]
    have h0 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [g, neg_zero, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero] at h0
    linarith
  have hk_cases : k = 5 ∨ k = 6 ∨ 7 ≤ k := by omega
  rcases hk_cases with rfl | rfl | hk7
  · obtain ⟨he5_lo, he5_hi⟩ := dp08_e5_bounds
    have hc_lo5 : (9796 / 10000 : ℝ) ≤ c := by dsimp only [c]; linarith
    have hseg : ∀ (lo hi q : ℚ), lo ≤ hi → 0 < q → q ≤ 8 →
        ((expNegHiQ q 8 6 + lo * q - 3 * (1 / 149) * (69 / 100) -
            (9796 / 10000 / 2) * (1 - expNegHiQ (10 * lo) 8 6) : ℚ) ≤ -(1 / 500 : ℚ)) →
        ((expNegHiQ q 8 6 + hi * q - 3 * (1 / 149) * (69 / 100) -
            (9796 / 10000 / 2) * (1 - expNegHiQ (10 * hi) 8 6) : ℚ) ≤ -(1 / 500 : ℚ)) →
        10 * lo ≤ 8 → 10 * hi ≤ 8 → 0 ≤ lo →
        ∀ p : ℝ, (lo : ℝ) ≤ p → p ≤ (hi : ℝ) → 0 < p →
          p * (1 - Real.log p) - 3 * Real.exp (-5 : ℝ) * Real.log 2 -
            (c / 2) * (1 - Real.exp (-2 * (5 : ℝ) * p)) ≤ -(1 / 500 : ℝ) := by
      intro lo hi q hlohi hq0 hqM hclo hchi h10lo h10hi hlo0 p hplo hphi hp0
      have hq_exp := (expNeg_bounds hq0.le (M := 8) (by norm_num) hqM (N := 6) (by norm_num)).2
      have hlo_exp := (expNeg_bounds (by linarith : 0 ≤ 10 * lo) (M := 8) (by norm_num) h10lo
        (N := 6) (by norm_num)).2
      have hhi_exp := (expNeg_bounds (by linarith : 0 ≤ 10 * hi) (M := 8) (by norm_num) h10hi
        (N := 6) (by norm_num)).2
      have htan_q := htan (a := Real.exp (-(q : ℝ))) (Real.exp_pos _) hp0
      rw [Real.log_exp] at htan_q
      have hpt : ∀ (x : ℚ), 0 ≤ x →
          Real.exp (-10 * (x : ℝ)) ≤ (expNegHiQ (10 * x) 8 6 : ℝ) →
          ((expNegHiQ q 8 6 + x * q - 3 * (1 / 149) * (69 / 100) -
              (9796 / 10000 / 2) * (1 - expNegHiQ (10 * x) 8 6) : ℚ) ≤ -(1 / 500 : ℚ)) →
          Real.exp (-(q : ℝ)) + (x : ℝ) * (q : ℝ) - 3 * Real.exp (-5 : ℝ) * Real.log 2 -
            (c / 2) * (1 - Real.exp (-10 * (x : ℝ))) ≤ -(1 / 500 : ℝ) := by
        intro x hx0 hxe hxq
        have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
        have h1e : 0 ≤ 1 - Real.exp (-10 * (x : ℝ)) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        have hcrR : (expNegHiQ q 8 6 : ℝ) + (x : ℝ) * (q : ℝ) - 3 * (1 / 149 : ℝ) * (69 / 100) -
            ((9796 / 10000 : ℝ) / 2) * (1 - (expNegHiQ (10 * x) 8 6 : ℝ)) ≤ -(1 / 500 : ℝ) := by
          have hqR : ((expNegHiQ q 8 6 + x * q - 3 * (1 / 149) * (69 / 100) -
              (9796 / 10000 / 2) * (1 - expNegHiQ (10 * x) 8 6) : ℚ) : ℝ) ≤
              (-(1 / 500 : ℚ) : ℝ) := by exact_mod_cast hxq
          push_cast at hqR; exact hqR
        have hm1 : 3 * (1 / 149 : ℝ) * (69 / 100) ≤ 3 * Real.exp (-5 : ℝ) * Real.log 2 :=
          mul_le_mul (by linarith [he5_lo]) hlog2_ge (by norm_num) (by positivity)
        have hm2a : ((9796 / 10000 : ℝ) / 2) * (1 - (expNegHiQ (10 * x) 8 6 : ℝ)) ≤
            ((9796 / 10000 : ℝ) / 2) * (1 - Real.exp (-10 * (x : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith [hxe]) (by norm_num)
        have hm2b : ((9796 / 10000 : ℝ) / 2) * (1 - Real.exp (-10 * (x : ℝ))) ≤
            (c / 2) * (1 - Real.exp (-10 * (x : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith [hc_lo5]) h1e
        linarith [hq_exp, hcrR, hm1, hm2a, hm2b]
      have hlo_e2 : Real.exp (-10 * (lo : ℝ)) ≤ (expNegHiQ (10 * lo) 8 6 : ℝ) := by
        simpa [show (-(10 * lo : ℚ) : ℝ) = -10 * (lo : ℝ) by push_cast; ring] using hlo_exp
      have hhi_e2 : Real.exp (-10 * (hi : ℝ)) ≤ (expNegHiQ (10 * hi) 8 6 : ℝ) := by
        simpa [show (-(10 * hi : ℚ) : ℝ) = -10 * (hi : ℝ) by push_cast; ring] using hhi_exp
      have hlo_pt := hpt lo hlo0 hlo_e2 hclo
      have hhi_pt := hpt hi (le_trans hlo0 hlohi) hhi_e2 hchi
      have htop : p * (1 - Real.log p) - 3 * Real.exp (-5 : ℝ) * Real.log 2 -
          (c / 2) * (1 - Real.exp (-2 * (5 : ℝ) * p)) ≤
          Real.exp (-(q : ℝ)) + p * (q : ℝ) - 3 * Real.exp (-5 : ℝ) * Real.log 2 -
            (c / 2) * (1 - Real.exp (-10 * p)) := by
        rw [show -2 * (5 : ℝ) * p = -10 * p by ring]; linarith
      refine le_trans htop ?_
      by_cases heq : lo = hi
      · have hp_eq : p = (lo : ℝ) := by linarith [show (lo : ℝ) = (hi : ℝ) from congrArg ((↑) : ℚ → ℝ) heq]
        simpa [hp_eq] using hlo_pt
      · have hltR : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast lt_of_le_of_ne hlohi heq
        have hden : 0 < (hi : ℝ) - (lo : ℝ) := sub_pos.mpr hltR
        let α := ((hi : ℝ) - p) / ((hi : ℝ) - (lo : ℝ))
        let β := (p - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ))
        have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hphi) hden.le
        have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hplo) hden.le
        have hsum1 : α + β = 1 := by dsimp only [α, β]; field_simp [hden.ne']; ring
        have hp_comb : α * (lo : ℝ) + β * (hi : ℝ) = p := by
          dsimp only [α, β]; field_simp [hden.ne']; ring
        have hconv : Real.exp (-10 * p) ≤
            α * Real.exp (-10 * (lo : ℝ)) + β * Real.exp (-10 * (hi : ℝ)) := by
          have hlin : α * (-10 * (lo : ℝ)) + β * (-10 * (hi : ℝ)) = -10 * p := by
            dsimp only [α, β]; field_simp [hden.ne']; ring
          have hc := convexOn_exp.2 (Set.mem_univ (-10 * (lo : ℝ)))
            (Set.mem_univ (-10 * (hi : ℝ))) hα hβ hsum1
          rw [smul_eq_mul, smul_eq_mul, hlin] at hc
          exact hc
        have hlin1 : α * Real.exp (-(q : ℝ)) + β * Real.exp (-(q : ℝ)) = Real.exp (-(q : ℝ)) := by
          rw [← add_mul, hsum1, one_mul]
        have hlin2 : α * (3 * Real.exp (-5 : ℝ) * Real.log 2) + β * (3 * Real.exp (-5 : ℝ) * Real.log 2) =
            3 * Real.exp (-5 : ℝ) * Real.log 2 := by rw [← add_mul, hsum1, one_mul]
        have hlin3 : α * (c / 2) + β * (c / 2) = c / 2 := by rw [← add_mul, hsum1, one_mul]
        have hpq_lin : α * ((lo : ℝ) * (q : ℝ)) + β * ((hi : ℝ) * (q : ℝ)) = p * (q : ℝ) := by
          rw [← mul_assoc, ← mul_assoc, ← add_mul, hp_comb]
        have h1 : Real.exp (-(q : ℝ)) + p * (q : ℝ) - 3 * Real.exp (-5 : ℝ) * Real.log 2 -
            (c / 2) * (1 - Real.exp (-10 * p)) ≤
            α * (Real.exp (-(q : ℝ)) + (lo : ℝ) * (q : ℝ) - 3 * Real.exp (-5 : ℝ) * Real.log 2 -
              (c / 2) * (1 - Real.exp (-10 * (lo : ℝ)))) +
            β * (Real.exp (-(q : ℝ)) + (hi : ℝ) * (q : ℝ) - 3 * Real.exp (-5 : ℝ) * Real.log 2 -
              (c / 2) * (1 - Real.exp (-10 * (hi : ℝ)))) := by
          have hm := mul_le_mul_of_nonneg_left hconv (by linarith : 0 ≤ c / 2)
          linarith [hm, hlin1, hlin2, hlin3, hpq_lin]
        have h2 := add_le_add (mul_le_mul_of_nonneg_left hlo_pt hα) (mul_le_mul_of_nonneg_left hhi_pt hβ)
        have h3 : α * (-(1 / 500 : ℝ)) + β * (-(1 / 500 : ℝ)) = -(1 / 500 : ℝ) := by
          rw [← add_mul, hsum1, one_mul]
        linarith
    refine ⟨1 / 500, by norm_num, fun p hp0 hp20 => ?_⟩
    refine le_trans (hreduce p hp0 hp20) ?_
    have hnn : 0 ≤ p ^ 2 / 2 := by positivity
    suffices hsuff : p * (1 - Real.log p) - 3 * Real.exp (-5 : ℝ) * Real.log 2 -
        (c / 2) * (1 - Real.exp (-2 * (5 : ℝ) * p)) ≤ -(1 / 500 : ℝ) by linarith
    rcases le_or_gt p (3 / 200 : ℝ) with hp1 | hp1
    · exact hseg 0 (3 / 200) (47 / 10) (by norm_num) (by norm_num) (by norm_num)
        dp08_k5_seg1_lo_q dp08_k5_seg1_hi_q
        (by norm_num) (by norm_num) (by norm_num) p (by push_cast; linarith) (by push_cast; linarith) hp0
    · rcases le_or_gt p (3 / 100 : ℝ) with hp2 | hp2
      · exact hseg (3 / 200) (3 / 100) (77 / 20) (by norm_num) (by norm_num) (by norm_num)
          dp08_k5_seg2_lo_q dp08_k5_seg2_hi_q
          (by norm_num) (by norm_num) (by norm_num) p (by push_cast; linarith) (by push_cast; linarith) hp0
      · exact hseg (3 / 100) (1 / 20) (13 / 4) (by norm_num) (by norm_num) (by norm_num)
          dp08_k5_seg3_lo_q dp08_k5_seg3_hi_q
          (by norm_num) (by norm_num) (by norm_num) p (by push_cast; linarith) (by push_cast; linarith) hp0
  · obtain ⟨he6_lo, he6_hi⟩ := dp08_e6_bounds
    have hc_lo6 : (992 / 1000 : ℝ) ≤ c := by dsimp only [c]; linarith
    have hm6 : 3 * (247 / 100000 : ℝ) * (69 / 100) ≤ 3 * Real.exp (-6 : ℝ) * Real.log 2 :=
      mul_le_mul (by linarith [he6_lo]) hlog2_ge (by norm_num) (by positivity)
    obtain ⟨hq111, he12, hq41, he30, hq33⟩ := dp08_k6_aux_exps
    refine ⟨1 / 2000, by norm_num, fun p hp0 hp20 => le_trans (hreduce p hp0 hp20) ?_⟩
    have htan0 : p * (1 - Real.log p) - 3 * Real.exp (-6 : ℝ) * Real.log 2 -
        (c / 2) * (1 - Real.exp (-2 * (6 : ℝ) * p)) ≤ -(1 / 2000 : ℝ) := by
      rw [show -2 * (6 : ℝ) * p = -12 * p by ring]
      rcases le_or_gt p (1 / 100 : ℝ) with hp1 | hp1
      · have htan_q := htan (a := Real.exp (-(111 / 20 : ℝ))) (Real.exp_pos _) hp0
        rw [Real.log_exp] at htan_q
        have h12 := hhexp_quad (12 * p) (by positivity)
        rw [show -(12 * p) = -12 * p by ring] at h12
        have h12_mul : 12 * p - 72 * p ^ 2 ≤ 1 - Real.exp (-12 * p) := by linarith
        have hp_sq : p ^ 2 ≤ (1 / 100 : ℝ) * p := by nlinarith
        have h1e : 0 ≤ 1 - Real.exp (-12 * p) := by rw [sub_nonneg, Real.exp_le_one_iff]; linarith
        have hm2a : (992 / 1000 / 2 : ℝ) * (12 * p - 72 * ((1 / 100 : ℝ) * p)) ≤
            (992 / 1000 / 2 : ℝ) * (1 - Real.exp (-12 * p)) :=
          mul_le_mul_of_nonneg_left (by linarith [h12_mul, hp_sq]) (by norm_num)
        have hm2b : (992 / 1000 / 2 : ℝ) * (1 - Real.exp (-12 * p)) ≤ (c / 2) * (1 - Real.exp (-12 * p)) :=
          mul_le_mul_of_nonneg_right (by linarith [hc_lo6]) h1e
        linarith [htan_q, hq111, hm6, hm2a, hm2b]
      · have hshift : ∀ (lo hi q e_lo e_q : ℚ), (lo : ℝ) ≤ p → p ≤ (hi : ℝ) →
            Real.exp (-12 * (lo : ℝ)) ≤ (e_lo : ℝ) →
            Real.exp (-(q : ℝ)) ≤ (e_q : ℝ) →
            0 ≤ 12 * (p - (lo : ℝ)) →
            (p - (lo : ℝ)) ^ 2 ≤ ((hi : ℝ) - (lo : ℝ)) * (p - (lo : ℝ)) →
            p * (1 - Real.log p) - 3 * Real.exp (-6 : ℝ) * Real.log 2 - (c / 2) * (1 - Real.exp (-12 * p)) ≤
              (e_q : ℝ) + p * (q : ℝ) - 3 * (247 / 100000 : ℝ) * (69 / 100) -
                (992 / 1000 / 2) * (1 - (e_lo : ℝ) * (1 - 12 * (p - (lo : ℝ)) +
                  72 * ((hi : ℝ) - (lo : ℝ)) * (p - (lo : ℝ)))) := by
          intro lo hi q e_lo e_q hplo hphi helo heq hdiff hsq
          have htan_q := htan (a := Real.exp (-(q : ℝ))) (Real.exp_pos _) hp0
          rw [Real.log_exp] at htan_q
          have hq_diff := hhexp_quad (12 * (p - (lo : ℝ))) hdiff
          rw [show -(12 * (p - (lo : ℝ))) = -12 * (p - (lo : ℝ)) by ring] at hq_diff
          have hmul_e : Real.exp (-12 * p) = Real.exp (-12 * (lo : ℝ)) * Real.exp (-12 * (p - (lo : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
          have helo_nn : (0 : ℝ) ≤ (e_lo : ℝ) := le_trans (Real.exp_pos _).le helo
          have h72eq : (12 * (p - (lo : ℝ))) ^ 2 / 2 = 72 * (p - (lo : ℝ)) ^ 2 := by ring
          have h72le : 72 * (p - (lo : ℝ)) ^ 2 ≤ 72 * (((hi : ℝ) - (lo : ℝ)) * (p - (lo : ℝ))) := by linarith
          have hbound_e : Real.exp (-12 * p) ≤ (e_lo : ℝ) * (1 - 12 * (p - (lo : ℝ)) +
              72 * ((hi : ℝ) - (lo : ℝ)) * (p - (lo : ℝ))) := by
            rw [hmul_e]
            exact mul_le_mul helo (by linarith) (Real.exp_pos _).le helo_nn
          have h1e : 0 ≤ 1 - Real.exp (-12 * p) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
          have hm2a : (992 / 1000 / 2 : ℝ) * (1 - (e_lo : ℝ) * (1 - 12 * (p - (lo : ℝ)) +
              72 * ((hi : ℝ) - (lo : ℝ)) * (p - (lo : ℝ)))) ≤
              (992 / 1000 / 2 : ℝ) * (1 - Real.exp (-12 * p)) :=
            mul_le_mul_of_nonneg_left (by linarith [hbound_e]) (by norm_num)
          have hm2b : (992 / 1000 / 2 : ℝ) * (1 - Real.exp (-12 * p)) ≤ (c / 2) * (1 - Real.exp (-12 * p)) :=
            mul_le_mul_of_nonneg_right (by linarith [hc_lo6]) h1e
          linarith [htan_q, heq, hm6, hm2a, hm2b]
        rcases le_or_gt p (1 / 40 : ℝ) with hp2 | hp2
        · have hs := hshift (1 / 100) (1 / 40) (41 / 10) (887 / 1000) (166 / 10000)
            (by push_cast; linarith) (by push_cast; linarith) (by simpa using he12) (by simpa using hq41)
            (by push_cast; linarith) (by push_cast; nlinarith)
          push_cast at hs; linarith
        · have hs := hshift (1 / 40) (1 / 20) (33 / 10) (741 / 1000) (370 / 10000)
            (by push_cast; linarith) (by push_cast; linarith) (by simpa using he30) (by simpa using hq33)
            (by push_cast; linarith) (by push_cast; nlinarith)
          push_cast at hs; linarith
    linarith [htan0, sq_nonneg p]
  · refine ⟨Real.exp (-(k : ℝ)) / 20, by positivity, fun p hp0 hp20 => ?_⟩
    refine le_trans (hreduce p hp0 hp20) ?_
    have hp_sq_nn : 0 ≤ p ^ 2 / 2 := by positivity
    have hmain := dp08_small_p_k7 hk7 hp0 hp20 (fun {a} ha => htan ha hp0) hlog2_ge hhexp_quad
    dsimp only [c]
    linarith [hmain, hp_sq_nn]

/-- Uniform exponent bound on `p ∈ [1 / 20, 1 / 2]` for `k ≥ 5`:
`binaryEntropy p - log 2 + log (1 + (1 - 2*p)^k) ≤ -(1 - 2*p)^2 / 200`. -/
private theorem dp08_mid_p_exponent_le {k : ℕ} (hk : 5 ≤ k) {p : ℝ}
    (hp_lo : 1 / 20 ≤ p) (hp_hi : p ≤ 1 / 2) :
    binaryEntropy p - Real.log 2 + Real.log (1 + (1 - 2 * p) ^ k) ≤ -(1 - 2 * p) ^ 2 / 200 := by
  let u : ℝ := 1 - 2 * p
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu9 : u ≤ 9 / 10 := by dsimp only [u]; linarith
  have hu1 : u < 1 := by linarith
  have hp_eq : p = (1 - u) / 2 := by dsimp only [u]; ring
  have hkl := kl_half_lb5 hu0 hu1
  have hpoly_der : ∀ y : ℝ, HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - y + y ^ 2) y := fun y => by
    convert (((hasDerivAt_id' y).fun_sub (hasDerivAt_pow 2 y |>.div_const 2)).fun_add
      (hasDerivAt_pow 3 y |>.div_const 3)) using 1; ring
  have hlog_cubic : ∀ y : ℝ, 0 ≤ y → Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 := by
    intro y hy
    let g : ℝ → ℝ := fun s => s - s ^ 2 / 2 + s ^ 3 / 3 - Real.log (1 + s)
    have hg_der : ∀ s : ℝ, 0 ≤ s → HasDerivAt g (s ^ 3 / (1 + s)) s := fun s hs => by
      have h2 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + s)) s := by
        have hc := ((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id' s)).log
          (by linarith : 1 + s ≠ 0)
        convert hc using 1
        ring
      have h3 := (hpoly_der s).fun_sub h2
      change HasDerivAt g _ s at h3
      convert h3 using 1
      have hne : 1 + s ≠ 0 := by linarith
      field_simp [hne]; ring
    have hm : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hg_der s hs).continuousAt.continuousWithinAt)
        (fun s hs => by rw [interior_Ici] at hs; exact (hg_der s hs.le).differentiableAt.differentiableWithinAt) ?_
      intro s hs; rw [interior_Ici] at hs
      have hs0 : 0 < s := hs
      rw [(hg_der s hs0.le).deriv]; positivity
    have hge := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, Real.log_one, sub_zero] at hge
    linarith
  have hcubic_mono : MonotoneOn (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 3) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun y _ => (hpoly_der y).continuousAt.continuousWithinAt)
      (fun y _ => (hpoly_der y).differentiableAt.differentiableWithinAt) ?_
    intro y _; rw [(hpoly_der y).deriv]; nlinarith [sq_nonneg y]
  have hlog_u : Real.log (1 + u ^ k) ≤ u ^ 5 - (u ^ 5) ^ 2 / 2 + (u ^ 5) ^ 3 / 3 :=
    le_trans (hlog_cubic (u ^ k) (pow_nonneg hu0 k))
      (hcubic_mono ⟨pow_nonneg hu0 k, pow_le_one₀ hu0 hu1.le⟩
        ⟨pow_nonneg hu0 5, pow_le_one₀ hu0 hu1.le⟩ (pow_le_pow_of_le_one hu0 hu1.le hk))
  have hpoly_neg : -(u ^ 2 / 2 + u ^ 4 / 12 + u ^ 6 / 30 + u ^ 8 / 56 + u ^ 10 / 90) +
      (u ^ 5 - (u ^ 5) ^ 2 / 2 + (u ^ 5) ^ 3 / 3) ≤ -u ^ 2 / 200 := by
    have hfac : -(u ^ 2 / 2 + u ^ 4 / 12 + u ^ 6 / 30 + u ^ 8 / 56 + u ^ 10 / 90) +
        (u ^ 5 - (u ^ 5) ^ 2 / 2 + (u ^ 5) ^ 3 / 3) - (-u ^ 2 / 200) =
        u ^ 2 * (-99 / 200 - u ^ 2 / 12 - u ^ 4 / 30 - u ^ 6 / 56 - u ^ 8 / 90 +
          u ^ 3 - u ^ 8 / 2 + u ^ 13 / 3) := by ring
    suffices hq : -99 / 200 - u ^ 2 / 12 - u ^ 4 / 30 - u ^ 6 / 56 - u ^ 8 / 90 +
        u ^ 3 - u ^ 8 / 2 + u ^ 13 / 3 ≤ 0 by nlinarith [sq_nonneg u]
    rcases le_or_gt u (3 / 4 : ℝ) with hu34 | hu34
    · have hu3 : u ^ 3 ≤ 27 / 64 := by nlinarith [sq_nonneg u]
      have htail : u ^ 13 / 3 ≤ u ^ 8 / 2 := by
        have hu5 : u ^ 5 ≤ 1 := pow_le_one₀ hu0 hu1.le
        have : u ^ 13 = u ^ 8 * u ^ 5 := by ring
        nlinarith [pow_nonneg hu0 8]
      nlinarith [pow_nonneg hu0 2, pow_nonneg hu0 4, pow_nonneg hu0 6, pow_nonneg hu0 8]
    · rcases le_or_gt u (85 / 100 : ℝ) with hu85 | hu85
      · have h2 : (9 / 16 : ℝ) ≤ u ^ 2 := by nlinarith
        have h4 : (81 / 256 : ℝ) ≤ u ^ 4 := by nlinarith
        have h6 : (729 / 4096 : ℝ) ≤ u ^ 6 := by nlinarith
        have h8 : (6561 / 65536 : ℝ) ≤ u ^ 8 := by nlinarith
        have h3 : u ^ 3 ≤ (85 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu85 3
        have h13 : u ^ 13 ≤ (85 / 100 : ℝ) ^ 13 := pow_le_pow_left₀ hu0 hu85 13
        nlinarith
      · have h2 : (85 / 100 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu85.le 2
        have h4 : (85 / 100 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu85.le 4
        have h6 : (85 / 100 : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) hu85.le 6
        have h8 : (85 / 100 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hu85.le 8
        have h3 : u ^ 3 ≤ (9 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu9 3
        have h13 : u ^ 13 ≤ (9 / 10 : ℝ) ^ 13 := pow_le_pow_left₀ hu0 hu9 13
        nlinarith
  rw [hp_eq]
  have hu_back : 1 - 2 * ((1 - u) / 2) = u := by ring
  rw [hu_back]
  linarith

/-- **`Dietzfelbinger–Pagh '08` Odd-`k` Full-Rank Tail (`dp08_odd_k_full_rank_tail`):**
For any odd `k ≥ 5`, whenever `n ≤ (1 - 3 * exp(-k)) * m`, the failure probability
`Pr[¬ FullRowRank2 (parityIncidence2 ⟨h⟩)]` satisfies an explicit `(m + 1) * exp(-δ * m) + C / m`
bound (vanishing as `m → ∞` for any sequence `n m` satisfying `n m ≤ (1 - 3 * exp(-k)) * m`). -/
theorem dp08_odd_k_full_rank_tail {k : ℕ} (hk : 5 ≤ k) (hk_odd : Odd k) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      (∀ {n m : ℕ}, 1 ≤ m → 1 ≤ n →
        (n : ℝ) ≤ (1 - 3 * Real.exp (-(k : ℝ))) * (m : ℝ) →
        dp08UnifProb (fun h : Fin n → Fin k → Fin m =>
            ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)) ≤
          ((m + 1 : ℕ) : ℝ) * Real.exp (-δ * (m : ℝ)) + C / (m : ℝ)) ∧
      (∀ (n : ℕ → ℕ), (∀ m, 1 ≤ m → 1 ≤ n m ∧ (n m : ℝ) ≤ (1 - 3 * Real.exp (-(k : ℝ))) * (m : ℝ)) →
        Filter.Tendsto (fun m : ℕ =>
          dp08UnifProb (fun h : Fin (n m) → Fin k → Fin m =>
            ¬ FullRowRank2 (parityIncidence2 ⟨h⟩))) Filter.atTop (nhds 0)) := by
  obtain ⟨δ_sm, hδ_sm0, hsm⟩ := dp08_small_p_exponent_le hk
  let c : ℝ := 1 - 3 * Real.exp (-(k : ℝ))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := min δ_sm (3 * Real.exp (-(k : ℝ)) * Real.log 2)
  have hδ0 : 0 < δ := lt_min hδ_sm0 (by positivity)
  let C : ℝ := 1440 * Real.exp (1 / 2) + 240 * (200 : ℝ) ^ 5
  have hC0 : 0 ≤ C := by positivity
  have hmain : ∀ {n m : ℕ}, 1 ≤ m → 1 ≤ n → (n : ℝ) ≤ c * (m : ℝ) →
      dp08UnifProb (fun h : Fin n → Fin k → Fin m => ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)) ≤
        ((m + 1 : ℕ) : ℝ) * Real.exp (-δ * (m : ℝ)) + C / (m : ℝ) := by
    intro n m hm hn hload
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hnm : n ≤ m := by
      exact_mod_cast le_trans hload (mul_le_of_le_one_left hm_pos.le
        (by dsimp only [c]; linarith [Real.exp_pos (-(k : ℝ))]))
    have hchar := dp08_character_prob_formula (n := n) hm hk_odd
    let x : ℕ → ℝ := fun w => 1 - 2 * (w : ℝ) / (m : ℝ)
    let T : ℕ → ℝ := fun w =>
      (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) *
        ((1 + (x w) ^ k) ^ n - 1 - (n : ℝ) * (x w) ^ k)
    have hchar' : dp08UnifProb (fun h : Fin n → Fin k → Fin m =>
          ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)) ≤ ∑ w ∈ Finset.range (m + 1), T w := by
      refine le_trans hchar (le_of_eq ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by dsimp only [T, x]; ring
    let goodHalf : Finset ℕ := (Finset.range (m + 1)).filter fun w =>
      2 * w ≤ m ∧ (w = 0 ∨ 20 * w ≤ m ∨ 1 < (n : ℝ) * (x w) ^ k)
    have hsplit : ∑ w ∈ Finset.range (m + 1), T w =
        ∑ w ∈ goodHalf, T w + ∑ w ∈ Finset.range (m + 1) \ goodHalf, T w := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
        (fun w => 2 * w ≤ m ∧ (w = 0 ∨ 20 * w ≤ m ∨ 1 < (n : ℝ) * (x w) ^ k))]
      congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w; simp only [goodHalf, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]; tauto
    have h2m : (1 / (2 : ℝ) ^ m) = Real.exp (-((m : ℝ) * Real.log 2)) := by
      have h2e : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
        conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [← Real.exp_nat_mul]
      rw [one_div, h2e, Real.exp_neg]
    have hgood : ∀ w ∈ goodHalf, T w ≤ Real.exp (-δ * (m : ℝ)) + (120 * (200 : ℝ) ^ 5) / (m : ℝ) ^ 3 := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hw2, hw_case⟩
      have hxw0 : 0 ≤ x w := by
        dsimp only [x]; rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hw2
      have hxw1 : x w ≤ 1 := by dsimp only [x]; linarith [show 0 ≤ 2 * (w : ℝ) / (m : ℝ) by positivity]
      have hT_le_pow : T w ≤ (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) * (1 + (x w) ^ k) ^ n := by
        have hsub : (1 + (x w) ^ k) ^ n - 1 - (n : ℝ) * (x w) ^ k ≤ (1 + (x w) ^ k) ^ n := by
          have : 0 ≤ (x w) ^ k := pow_nonneg hxw0 k
          linarith [show (0 : ℝ) ≤ (n : ℝ) * (x w) ^ k by positivity]
        exact mul_le_mul_of_nonneg_left hsub (by positivity)
      by_cases hwz : w = 0
      · subst hwz
        have hT0 : T 0 ≤ (1 / 2 : ℝ) ^ (m - n) := by
          refine le_trans hT_le_pow (le_of_eq ?_)
          have hpow : ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (m - n) := by
            conv_lhs => lhs; rw [show m = (m - n) + n by omega, pow_add, mul_inv]
            rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, ← inv_pow, ← one_div]
          simpa [x, one_add_one_eq_two] using hpow
        have hmn_exp : (1 / 2 : ℝ) ^ (m - n) ≤ Real.exp (-δ * (m : ℝ)) := by
          have hmnR : 3 * Real.exp (-(k : ℝ)) * (m : ℝ) ≤ ((m - n : ℕ) : ℝ) := by
            rw [Nat.cast_sub hnm]; dsimp only [c] at hload; linarith
          have h12 : (1 / 2 : ℝ) ^ (m - n) = Real.exp (-(((m - n : ℕ) : ℝ) * Real.log 2)) := by
            rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), ← Real.exp_nat_mul,
              show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; congr 1; ring
          rw [h12, Real.exp_le_exp]
          have hδ_le : δ ≤ 3 * Real.exp (-(k : ℝ)) * Real.log 2 := min_le_right _ _
          have h1 := mul_le_mul_of_nonneg_right hmnR hlog2_pos.le
          have h2 := mul_le_mul_of_nonneg_right hδ_le hm_pos.le
          linarith [show δ * (m : ℝ) ≤ (3 * Real.exp (-(k : ℝ)) * Real.log 2) * (m : ℝ) from h2,
            show 3 * Real.exp (-(k : ℝ)) * (m : ℝ) * Real.log 2 ≤
              ((m - n : ℕ) : ℝ) * Real.log 2 from h1,
            show 3 * Real.exp (-(k : ℝ)) * Real.log 2 * (m : ℝ) =
              3 * Real.exp (-(k : ℝ)) * (m : ℝ) * Real.log 2 by ring]
        exact le_trans (le_trans hT0 hmn_exp) (le_add_of_nonneg_right (by positivity))
      · have hw0 : 0 < w := Nat.pos_of_ne_zero hwz
        by_cases hsm20 : 20 * w ≤ m
        · have hwm : w < m := by omega
          have hchoose := choose_le_exp_entropy hw0 hwm
          let p : ℝ := (w : ℝ) / (m : ℝ)
          have hp0 : 0 < p := div_pos (by positivity) hm_pos
          have hp20 : p ≤ 1 / 20 := by
            rw [div_le_iff₀ hm_pos]
            linarith [show 20 * (w : ℝ) ≤ (m : ℝ) by exact_mod_cast hsm20]
          have hx_eq : x w = 1 - 2 * p := by dsimp only [x, p]; ring
          have hp12 : 0 ≤ 1 - 2 * p := by linarith
          have hpos12 : 0 < 1 + (1 - 2 * p) ^ k := by positivity
          have hpow_le : (1 + (x w) ^ k) ^ n ≤ Real.exp (c * (m : ℝ) * Real.log (1 + (1 - 2 * p) ^ k)) := by
            rw [hx_eq, ← Real.exp_log (pow_pos hpos12 n), Real.log_pow, Real.exp_le_exp]
            have hlog_nn : 0 ≤ Real.log (1 + (1 - 2 * p) ^ k) :=
              Real.log_nonneg (by linarith [pow_nonneg hp12 k])
            have hm := mul_le_mul_of_nonneg_right hload hlog_nn
            linarith [show c * (m : ℝ) * Real.log (1 + (1 - 2 * p) ^ k) =
              c * (m : ℝ) * Real.log (1 + (1 - 2 * p) ^ k) from rfl]
          have hcomb : (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) * (1 + (x w) ^ k) ^ n ≤
              Real.exp ((m : ℝ) * (binaryEntropy p - Real.log 2 + c * Real.log (1 + (1 - 2 * p) ^ k))) := by
            rw [mul_assoc]
            refine le_trans (mul_le_mul_of_nonneg_left
              (mul_le_mul hchoose hpow_le (pow_nonneg (by positivity) _) (Real.exp_pos _).le)
              (by positivity)) ?_
            rw [h2m, ← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by dsimp only [p]; ring_nf; exact le_rfl)
          have hexp_sm := hsm p hp0 hp20
          have hδ_le1 : δ ≤ δ_sm := min_le_left _ _
          have hδm : Real.exp ((m : ℝ) * (binaryEntropy p - Real.log 2 + c * Real.log (1 + (1 - 2 * p) ^ k))) ≤
              Real.exp (-δ * (m : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 := mul_le_mul_of_nonneg_left hexp_sm hm_pos.le
            have h2 := mul_le_mul_of_nonneg_right hδ_le1 hm_pos.le
            linarith
          exact le_trans (le_trans hT_le_pow (le_trans hcomb hδm)) (le_add_of_nonneg_right (by positivity))
        · have hmid : 1 < (n : ℝ) * (x w) ^ k :=
            (hw_case.resolve_left hwz).resolve_left hsm20
          have hwm : w < m := by omega
          have hchoose := choose_le_exp_entropy hw0 hwm
          let p : ℝ := (w : ℝ) / (m : ℝ)
          have hp_lo : 1 / 20 ≤ p := by
            rw [le_div_iff₀ hm_pos]
            linarith [show (m : ℝ) ≤ 20 * (w : ℝ) by exact_mod_cast (by omega : m ≤ 20 * w)]
          have hp_hi : p ≤ 1 / 2 := by
            rw [div_le_iff₀ hm_pos]
            linarith [show 2 * (w : ℝ) ≤ (m : ℝ) by exact_mod_cast hw2]
          have hx_eq : x w = 1 - 2 * p := by dsimp only [x, p]; ring
          have hp12 : 0 ≤ 1 - 2 * p := by linarith
          have hpos12 : 0 < 1 + (1 - 2 * p) ^ k := by positivity
          have hpow_le : (1 + (x w) ^ k) ^ n ≤ Real.exp ((m : ℝ) * Real.log (1 + (1 - 2 * p) ^ k)) := by
            rw [hx_eq, ← Real.exp_log (pow_pos hpos12 n), Real.log_pow, Real.exp_le_exp]
            have hlog_nn : 0 ≤ Real.log (1 + (1 - 2 * p) ^ k) :=
              Real.log_nonneg (by linarith [pow_nonneg hp12 k])
            have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
            exact mul_le_mul_of_nonneg_right hnmR hlog_nn
          have hcomb : (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) * (1 + (x w) ^ k) ^ n ≤
              Real.exp ((m : ℝ) * (binaryEntropy p - Real.log 2 + Real.log (1 + (1 - 2 * p) ^ k))) := by
            rw [mul_assoc]
            refine le_trans (mul_le_mul_of_nonneg_left
              (mul_le_mul hchoose hpow_le (pow_nonneg (by positivity) _) (Real.exp_pos _).le)
              (by positivity)) ?_
            rw [h2m, ← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by dsimp only [p]; ring_nf; exact le_rfl)
          have hmid_exp := dp08_mid_p_exponent_le hk hp_lo hp_hi
          have hexp_u2 : Real.exp ((m : ℝ) * (binaryEntropy p - Real.log 2 + Real.log (1 + (1 - 2 * p) ^ k))) ≤
              Real.exp (-((m : ℝ) * (x w) ^ 2 / 200)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 := mul_le_mul_of_nonneg_left hmid_exp hm_pos.le
            rw [← hx_eq] at h1 ⊢
            linarith
          have hmu5 : 1 < (m : ℝ) * (x w) ^ 5 := by
            have hu5 : (x w) ^ k ≤ (x w) ^ 5 := pow_le_pow_of_le_one hxw0 hxw1 hk
            have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
            have h1 : (n : ℝ) * (x w) ^ k ≤ (m : ℝ) * (x w) ^ k :=
              mul_le_mul_of_nonneg_right hnmR (pow_nonneg hxw0 k)
            have h2 : (m : ℝ) * (x w) ^ k ≤ (m : ℝ) * (x w) ^ 5 :=
              mul_le_mul_of_nonneg_left hu5 hm_pos.le
            linarith
          let a : ℝ := (m : ℝ) * (x w) ^ 2 / 200
          have ha5_gt : (m : ℝ) ^ 3 / (200 : ℝ) ^ 5 < a ^ 5 := by
            have heq : a ^ 5 = ((m : ℝ) ^ 3 * ((m : ℝ) * (x w) ^ 5) ^ 2) / (200 : ℝ) ^ 5 := by
              dsimp only [a]; ring
            rw [heq]; refine div_lt_div_of_pos_right ?_ (by positivity)
            have hsq : 1 < ((m : ℝ) * (x w) ^ 5) ^ 2 := one_lt_pow₀ hmu5 (by norm_num)
            simpa using mul_lt_mul_of_pos_left hsq (pow_pos hm_pos 3)
          have ha5_exp : a ^ 5 / 120 ≤ Real.exp a := by
            have h6 : a ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp a :=
              le_trans (Finset.single_le_sum (f := fun j => a ^ j / (Nat.factorial j : ℝ))
                (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega)))
                (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a) 6)
            simpa [Nat.factorial] using h6
          have hexp_a : Real.exp (-a) ≤ (120 * (200 : ℝ) ^ 5) / (m : ℝ) ^ 3 := by
            rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hm_pos 3)]
            have h1 : (m : ℝ) ^ 3 < 120 * (200 : ℝ) ^ 5 * Real.exp a := by
              rw [div_lt_iff₀ (by positivity)] at ha5_gt
              have h2 : a ^ 5 * (200 : ℝ) ^ 5 ≤ 120 * Real.exp a * (200 : ℝ) ^ 5 :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              linarith
            linarith
          exact le_trans (le_trans hT_le_pow (le_trans hcomb (le_trans hexp_u2 hexp_a)))
            (le_add_of_nonneg_left (Real.exp_pos _).le)
    have hgood_sum : ∑ w ∈ goodHalf, T w ≤
        ((m + 1 : ℕ) : ℝ) * Real.exp (-δ * (m : ℝ)) + (240 * (200 : ℝ) ^ 5) / (m : ℝ) := by
      have h1 := Finset.sum_le_sum hgood
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard : (goodHalf.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have hnn : 0 ≤ Real.exp (-δ * (m : ℝ)) + (120 * (200 : ℝ) ^ 5) / (m : ℝ) ^ 3 := by positivity
      have h2 := mul_le_mul_of_nonneg_right hcard hnn
      have h3 : ((m + 1 : ℕ) : ℝ) * ((120 * (200 : ℝ) ^ 5) / (m : ℝ) ^ 3) ≤
          (240 * (200 : ℝ) ^ 5) / (m : ℝ) := by
        have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
        rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hm_pos 3) hm_pos]
        have hpos : (0 : ℝ) ≤ 120 * (200 : ℝ) ^ 5 := by positivity
        have ha : ((m + 1 : ℕ) : ℝ) * (120 * (200 : ℝ) ^ 5) * (m : ℝ) ≤
            2 * (m : ℝ) * (120 * (200 : ℝ) ^ 5) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 hpos) hm_pos.le
        have hb : 2 * (m : ℝ) * (120 * (200 : ℝ) ^ 5) * (m : ℝ) ≤
            (240 * (200 : ℝ) ^ 5) * (m : ℝ) ^ 3 := by
          have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have heq1 : 2 * (m : ℝ) * (120 * (200 : ℝ) ^ 5) * (m : ℝ) =
              (240 * (200 : ℝ) ^ 5) * (m : ℝ) ^ 2 * 1 := by ring
          have heq2 : (240 * (200 : ℝ) ^ 5) * (m : ℝ) ^ 3 =
              (240 * (200 : ℝ) ^ 5) * (m : ℝ) ^ 2 * (m : ℝ) := by ring
          rw [heq1, heq2]
          exact mul_le_mul_of_nonneg_left hm1' (by positivity)
        linarith
      linarith
    have hbad_pt : ∀ w ∈ Finset.range (m + 1) \ goodHalf,
        T w ≤ (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) * ((m : ℝ) ^ 2 * (x w) ^ 6) := by
      intro w hw
      have hwm_range := Finset.mem_range.mp (Finset.mem_sdiff.mp hw).1
      have hnot := (Finset.mem_sdiff.mp hw).2
      simp only [goodHalf, Finset.mem_filter, Finset.mem_range, not_and, not_or, not_lt] at hnot
      have hdiff_le : (1 + (x w) ^ k) ^ n - 1 - (n : ℝ) * (x w) ^ k ≤ (m : ℝ) ^ 2 * (x w) ^ 6 := by
        by_cases hw2 : 2 * w ≤ m
        · have hnx : (n : ℝ) * (x w) ^ k ≤ 1 := hnot hwm_range hw2 |>.2.2
          have hxw0 : 0 ≤ x w := by dsimp only [x]; rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hw2
          have hxw1 : x w ≤ 1 := by dsimp only [x]; linarith [show 0 ≤ 2 * (w : ℝ) / (m : ℝ) by positivity]
          have hpow_exp : (1 + (x w) ^ k) ^ n ≤ Real.exp ((n : ℝ) * (x w) ^ k) := by
            have h1 := Real.add_one_le_exp ((x w) ^ k); rw [add_comm] at h1
            simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by positivity) h1 n
          have hexp2 : Real.exp ((n : ℝ) * (x w) ^ k) ≤ 1 + (n : ℝ) * (x w) ^ k + ((n : ℝ) * (x w) ^ k) ^ 2 := by
            have hb := Real.exp_bound' (by positivity : 0 ≤ (n : ℝ) * (x w) ^ k) hnx (n := 2) (by norm_num)
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_two,
              Nat.cast_ofNat] at hb
            nlinarith [sq_nonneg ((n : ℝ) * (x w) ^ k)]
          have h2k : (x w) ^ (2 * k) ≤ (x w) ^ 6 :=
            pow_le_pow_of_le_one hxw0 hxw1 (by omega : 6 ≤ 2 * k)
          have hnm2 : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnm) 2
          calc
            (1 + (x w) ^ k) ^ n - 1 - (n : ℝ) * (x w) ^ k
                ≤ ((n : ℝ) * (x w) ^ k) ^ 2 := by linarith
            _ = (n : ℝ) ^ 2 * (x w) ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
            _ ≤ (m : ℝ) ^ 2 * (x w) ^ 6 := mul_le_mul hnm2 h2k (by positivity) (by positivity)
        · have hxw_neg : x w < 0 := by
            dsimp only [x]; rw [sub_lt_zero, one_lt_div hm_pos]; exact_mod_cast (by omega : m < 2 * w)
          have hxw_ge : -1 ≤ x w := by
            dsimp only [x]
            have : 2 * (w : ℝ) / (m : ℝ) ≤ 2 := by rw [div_le_iff₀ hm_pos]; exact_mod_cast (by omega : 2 * w ≤ 2 * m)
            linarith
          have habs_le : |x w| ≤ 1 := abs_le.mpr ⟨hxw_ge, hxw_neg.le.trans (by norm_num)⟩
          have hy_nn : 0 ≤ -((x w) ^ k) := by
            rw [neg_nonneg]; rcases hk_odd with ⟨q, rfl⟩; rw [pow_succ]
            exact mul_nonpos_of_nonneg_of_nonpos (by rw [pow_mul]; positivity) hxw_neg.le
          have hy_le1 : -((x w) ^ k) ≤ 1 := by
            rw [neg_le]
            have ha := pow_le_one₀ (abs_nonneg (x w)) habs_le (n := k)
            rw [← abs_pow] at ha; exact (abs_le.mp ha).1
          let y : ℝ := -((x w) ^ k)
          have hb : (1 - y) ^ n - 1 + (n : ℝ) * y ≤ ((n : ℝ) ^ 2 / 2) * y ^ 2 :=
            dp08_sub_binom_quad hy_nn hy_le1 n
          have hy2 : y ^ 2 = (x w) ^ (2 * k) := by dsimp only [y]; rw [neg_sq, ← pow_mul, mul_comm k 2]
          have h2k : (x w) ^ (2 * k) ≤ (x w) ^ 6 := by
            have h6 := pow_le_pow_of_le_one (abs_nonneg (x w)) habs_le (by omega : 2 * 3 ≤ 2 * k)
            rw [show (6 : ℕ) = 2 * 3 by rfl]
            simpa only [pow_mul, sq_abs] using h6
          have hnm2 : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnm) 2
          have h12y : (1 + (x w) ^ k) ^ n - 1 - (n : ℝ) * (x w) ^ k = (1 - y) ^ n - 1 + (n : ℝ) * y := by
            dsimp only [y]; ring
          have hmul_y : ((n : ℝ) ^ 2 / 2) * y ^ 2 ≤ (m : ℝ) ^ 2 * (x w) ^ 6 := by
            have h2k_nn : 0 ≤ (x w) ^ (2 * k) := by rw [pow_mul]; positivity
            have hmul_nn : 0 ≤ (n : ℝ) ^ 2 * (x w) ^ (2 * k) := mul_nonneg (by positivity) h2k_nn
            have hny : ((n : ℝ) ^ 2 / 2) * (x w) ^ (2 * k) ≤ (n : ℝ) ^ 2 * (x w) ^ (2 * k) := by
              linarith [hmul_nn]
            have hm_le : (n : ℝ) ^ 2 * (x w) ^ (2 * k) ≤ (m : ℝ) ^ 2 * (x w) ^ 6 :=
              mul_le_mul hnm2 h2k h2k_nn (by positivity)
            rw [hy2]; linarith [hny, hm_le]
          linarith
      exact mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    have hbad_sum : ∑ w ∈ Finset.range (m + 1) \ goodHalf, T w ≤ (1440 * Real.exp (1 / 2)) / (m : ℝ) := by
      calc
        ∑ w ∈ Finset.range (m + 1) \ goodHalf, T w
            ≤ ∑ w ∈ Finset.range (m + 1) \ goodHalf,
                (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) * ((m : ℝ) ^ 2 * (x w) ^ 6) :=
              Finset.sum_le_sum hbad_pt
        _ ≤ ∑ w ∈ Finset.range (m + 1),
              (1 / (2 : ℝ) ^ m) * (Nat.choose m w : ℝ) * ((m : ℝ) ^ 2 * (x w) ^ 6) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity
        _ = (m : ℝ) ^ 2 * ((1 / (2 : ℝ) ^ m) * ∑ w ∈ Finset.range (m + 1),
              (Nat.choose m w : ℝ) * (x w) ^ 6) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => by ring
        _ ≤ (m : ℝ) ^ 2 * ((1440 * Real.exp (1 / 2)) / (m : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (binom_sixth_moment_le hm) (by positivity)
        _ = (1440 * Real.exp (1 / 2)) / (m : ℝ) := by field_simp [hm_pos.ne']
    have htot := add_le_add hgood_sum hbad_sum
    have hCeq : (240 * (200 : ℝ) ^ 5) / (m : ℝ) + (1440 * Real.exp (1 / 2)) / (m : ℝ) = C / (m : ℝ) := by
      dsimp only [C]; ring
    linarith [hchar', hsplit, htot, hCeq]
  refine ⟨δ, C, hδ0, hC0, @hmain, fun n hn => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 / δ ^ 2 + C) / ε)
  refine ⟨max N 1, fun m hm => ?_⟩
  have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1 : (4 / δ ^ 2 + C) / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have hlt := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN hmN); linarith
  have hm_bound := hmain hm1 (hn m hm1).1 (hn m hm1).2
  have hexp_bound : ((m + 1 : ℕ) : ℝ) * Real.exp (-δ * (m : ℝ)) ≤ (4 / δ ^ 2) / (m : ℝ) := by
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
    have hsq : (δ * (m : ℝ)) ^ 2 / 2 ≤ Real.exp (δ * (m : ℝ)) := by
      have h2 : (δ * (m : ℝ)) ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp (δ * (m : ℝ)) :=
        le_trans (Finset.single_le_sum (f := fun j => (δ * (m : ℝ)) ^ j / (Nat.factorial j : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega)))
          (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ δ * (m : ℝ)) 3)
      simpa [Nat.factorial] using h2
    have hrec : Real.exp (-δ * (m : ℝ)) ≤ 2 / (δ ^ 2 * (m : ℝ) ^ 2) := by
      rw [show -δ * (m : ℝ) = -(δ * (m : ℝ)) by ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      nlinarith
    calc ((m + 1 : ℕ) : ℝ) * Real.exp (-δ * (m : ℝ))
        ≤ (2 * (m : ℝ)) * (2 / (δ ^ 2 * (m : ℝ) ^ 2)) :=
          mul_le_mul hm1_le hrec (Real.exp_pos _).le (by positivity)
      _ = (4 / δ ^ 2) / (m : ℝ) := by field_simp [hm_pos.ne', hδ0.ne']; ring
  have hprob_nn : 0 ≤ dp08UnifProb (fun h : Fin (n m) → Fin k → Fin m =>
      ¬ FullRowRank2 (parityIncidence2 ⟨h⟩)) := by unfold dp08UnifProb; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hprob_nn]
  linarith [hm_bound, hexp_bound, show (4 / δ ^ 2) / (m : ℝ) + C / (m : ℝ) = (4 / δ ^ 2 + C) / (m : ℝ) by ring]

/-- **`DP '08` Overhead vs `2`-Core Peeling (`dp08_retrieval_overhead_vs_peeling`):**
For every `k ≥ 3`:
1. `1 - 2 * exp(-k) ≤ cOrient k` (exponentially decaying `(1 + O(e^{-k}))` space overhead);
2. `1 - cOrient k < 1 - cPeel k` (`2`-core + Gaussian elimination achieves strictly smaller storage
   redundancy than greedy `2`-core peeling);
3. Any `m`-row `r`-bit retrieval table at load `c ≤ n / m` stays within `(1 / c) * (n * r)` bits. -/
theorem dp08_retrieval_overhead_vs_peeling {k : ℕ} (hk : 3 ≤ k) :
    (1 - 2 * Real.exp (-(k : ℝ)) ≤ cOrient k) ∧
    (1 - cOrient k < 1 - cPeel k) ∧
    (∀ {n m r : ℕ} {c : ℝ}, 0 < c → c * (m : ℝ) ≤ (n : ℝ) →
      (m : ℝ) * (r : ℝ) ≤ (1 / c) * ((n : ℝ) * (r : ℝ))) := by
  have hsep : 1 - cOrient k < 1 - cPeel k := by linarith [cPeel_lt_cOrient hk]
  have hspace : ∀ {n m r : ℕ} {c : ℝ}, 0 < c → c * (m : ℝ) ≤ (n : ℝ) →
      (m : ℝ) * (r : ℝ) ≤ (1 / c) * ((n : ℝ) * (r : ℝ)) := fun {n m r c} hc hcm => by
    have hle : (m : ℝ) ≤ (1 / c) * (n : ℝ) := by rw [one_div_mul_eq_div, le_div_iff₀ hc]; linarith
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg r)
  refine ⟨?_, hsep, hspace⟩
  have hk_cases : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ 7 ≤ k := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | hk7
  · rw [Nat.cast_ofNat]
    linarith [dp08_k3_to_k6_exp_lo.1, cOrient_k3_to_k6_intervals.1.1]
  · rw [Nat.cast_ofNat]
    linarith [dp08_k3_to_k6_exp_lo.2.1, cOrient_k3_to_k6_intervals.2.1.1]
  · rw [Nat.cast_ofNat]
    linarith [dp08_k3_to_k6_exp_lo.2.2.1, cOrient_k3_to_k6_intervals.2.2.1.1]
  · rw [Nat.cast_ofNat]
    linarith [dp08_k3_to_k6_exp_lo.2.2.2, cOrient_k3_to_k6_intervals.2.2.2.1]
  · obtain ⟨tstar, ht_pos, hsign0, _, _, hsign_pos, hmin⟩ := cOrient_attained_by_sign_root hk
    have hkR : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    let t_lo : ℝ := (k : ℝ) - 1 / 2
    have htlo_pos : 0 < t_lo := by dsimp only [t_lo]; linarith
    have hsign_lo : orientSign k t_lo < 0 := by
      have hs5 : ∑ j ∈ Finset.range 5, t_lo ^ j / (Nat.factorial j : ℝ) ≤ Real.exp t_lo :=
        Real.sum_le_exp_of_nonneg htlo_pos.le 5
      let s : ℝ := (k : ℝ) - 7
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have hk_eq : (k : ℝ) = s + 7 := by dsimp only [s]; ring
      have htlo_eq : t_lo = s + 13 / 2 := by dsimp only [t_lo, s]; ring
      have hexp_gt : (k : ℝ) + ((k : ℝ) - 1) * t_lo < (1 / 2 : ℝ) * Real.exp t_lo := by
        have hp : (s + 7) + ((s + 7) - 1) * (s + 13 / 2) <
            (1 / 2 : ℝ) * ∑ j ∈ Finset.range 5, (s + 13 / 2) ^ j / (Nat.factorial j : ℝ) := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial]
          nlinarith [sq_nonneg s, pow_nonneg hs0 3, pow_nonneg hs0 4]
        rw [← hk_eq, ← htlo_eq] at hp; linarith
      unfold orientSign
      have hmul := mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos (-t_lo))
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
      dsimp only [t_lo] at hmul ⊢; linarith
    have ht_gt : t_lo < tstar := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq] at hsign_lo; linarith
      · have := hsign_pos t_lo hlt; linarith
    have ht_lt_k : tstar < (k : ℝ) := by
      by_contra hle; push Not at hle
      unfold orientSign at hsign0
      have hkm1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      have hk_pos2 : 0 < (k : ℝ) + ((k : ℝ) - 1) * tstar := by positivity
      linarith [mul_pos hk_pos2 (Real.exp_pos (-tstar))]
    let u : ℝ := Real.exp (-tstar)
    have hu_pos : 0 < u := Real.exp_pos _
    have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hco_eq : cOrient k = (tstar / (k : ℝ)) / (1 - u) ^ (k - 1) := by
      rw [(hmin tstar ht_pos).1]
      unfold orientCurveT
      have h1u : 0 < 1 - u := by linarith
      have hnum : 1 - (1 + tstar) * u = (tstar / (k : ℝ)) * (1 - u) := by
        have h1 : tstar - (k : ℝ) + ((k : ℝ) + ((k : ℝ) - 1) * tstar) * u = 0 := hsign0
        have heq1 : (k : ℝ) * (1 - (1 + tstar) * u) = tstar * (1 - u) := by linarith
        field_simp [hk_pos.ne']; linarith
      have hpow_split : (1 - u) ^ k = (1 - u) ^ (k - 1) * (1 - u) := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      dsimp only [u] at h1u hnum hpow_split ⊢
      rw [hnum, hpow_split]
      have hne1 : 1 - Real.exp (-tstar) ≠ 0 := h1u.ne'
      have hne2 : (1 - Real.exp (-tstar)) ^ (k - 1) ≠ 0 := pow_ne_zero _ hne1
      field_simp [hk_pos.ne', hne1, hne2]
    have hinv_ge : 1 + ((k : ℝ) - 1) * u ≤ 1 / (1 - u) ^ (k - 1) := by
      have h1 : 1 + u ≤ 1 / (1 - u) := by
        rw [le_div_iff₀ (by linarith : 0 < 1 - u)]; nlinarith [sq_nonneg u]
      have h2 := pow_le_pow_left₀ (by linarith) h1 (k - 1)
      have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ u) (k - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hbern
      rw [one_div, inv_pow, ← one_div] at h2
      linarith
    have hts_k : tstar / (k : ℝ) = 1 - (1 + (((k : ℝ) - 1) / (k : ℝ)) * tstar) * u := by
      have h1 : tstar - (k : ℝ) + ((k : ℝ) + ((k : ℝ) - 1) * tstar) * u = 0 := hsign0
      field_simp [hk_pos.ne']; linarith
    have hprod_ge : 1 - (1 + (k : ℝ) ^ 2 * u) * u ≤ cOrient k := by
      have hhmul := mul_le_mul_of_nonneg_left hinv_ge (by positivity : 0 ≤ tstar / (k : ℝ))
      rw [hts_k] at hhmul
      rw [hco_eq, div_eq_mul_one_div, hts_k]
      refine le_trans ?_ hhmul
      let A : ℝ := 1 + (((k : ℝ) - 1) / (k : ℝ)) * tstar
      let B : ℝ := (k : ℝ) - 1
      have hAk : A ≤ (k : ℝ) := by
        have ht1 : tstar / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr ht_lt_k.le
        have hkm : (((k : ℝ) - 1) / (k : ℝ)) * tstar ≤ (k : ℝ) - 1 := by
          nlinarith [show (((k : ℝ) - 1) / (k : ℝ)) * tstar = ((k : ℝ) - 1) * (tstar / (k : ℝ)) by ring,
            show 0 ≤ (k : ℝ) - 1 by linarith]
        dsimp only [A]; linarith
      have h1AB : 0 ≤ 1 - (A - B) := by dsimp only [B]; linarith
      have hk2_AB : 0 ≤ (k : ℝ) ^ 2 - A * B := by
        have hB0 : 0 ≤ B := by dsimp only [B]; linarith
        nlinarith [mul_le_mul_of_nonneg_right hAk hB0, show (k : ℝ) * B ≤ (k : ℝ) ^ 2 by dsimp only [B]; nlinarith]
      have hdiff : (1 - A * u) * (1 + B * u) - (1 - (1 + (k : ℝ) ^ 2 * u) * u) =
          (1 - (A - B)) * u + ((k : ℝ) ^ 2 - A * B) * u ^ 2 := by ring
      have hnn := add_nonneg (mul_nonneg h1AB hu_pos.le) (mul_nonneg hk2_AB (sq_nonneg u))
      dsimp only [A, B] at hdiff; linarith
    have hu_exp : u ≤ Real.exp (1 / 2) * Real.exp (-(k : ℝ)) := by
      dsimp only [u]
      have h1 : -tstar ≤ 1 / 2 - (k : ℝ) := by dsimp only [t_lo] at ht_gt; linarith
      have h2 := Real.exp_le_exp.mpr h1
      rwa [show (1 / 2 : ℝ) - (k : ℝ) = 1 / 2 + -(k : ℝ) by ring, Real.exp_add] at h2
    have hehalf : Real.exp (1 / 2 : ℝ) ≤ 165 / 100 := by
      have hb := expUnit_bounds (y := 1 / 2) (by norm_num) (by norm_num) (N := 6) (by norm_num)
      have hq : (expUnitHiQ (1 / 2) 6 : ℝ) ≤ (165 / 100 : ℝ) := by
        simpa using (show ((expUnitHiQ (1 / 2) 6 : ℚ) : ℝ) ≤ ((165 / 100 : ℚ) : ℝ) from by
          exact_mod_cast (by
            norm_num [expUnitHiQ, expUnitLoQ, Finset.sum_range_succ, Nat.factorial] :
              expUnitHiQ (1 / 2) 6 ≤ (165 / 100 : ℚ)))
      have hb2 : Real.exp (1 / 2 : ℝ) ≤ (expUnitHiQ (1 / 2) 6 : ℝ) := by simpa using hb.2
      exact le_trans hb2 hq
    have hk2_exp : (k : ℝ) ^ 2 * Real.exp (-(k : ℝ)) ≤ 1 / 10 := by
      have hs7 : ∑ j ∈ Finset.range 7, (k : ℝ) ^ j / (Nat.factorial j : ℝ) ≤ Real.exp (k : ℝ) :=
        Real.sum_le_exp_of_nonneg hk_pos.le 7
      let s : ℝ := (k : ℝ) - 7
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have hk_eq : (k : ℝ) = s + 7 := by dsimp only [s]; ring
      have hp : 10 * (s + 7) ^ 2 ≤ ∑ j ∈ Finset.range 7, (s + 7) ^ j / (Nat.factorial j : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial]
        nlinarith [sq_nonneg s, pow_nonneg hs0 3, pow_nonneg hs0 4,
          pow_nonneg hs0 5, pow_nonneg hs0 6]
      rw [← hk_eq] at hp
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
    have hk2u : (k : ℝ) ^ 2 * u ≤ (165 / 1000 : ℝ) := by
      calc (k : ℝ) ^ 2 * u ≤ (k : ℝ) ^ 2 * (Real.exp (1 / 2) * Real.exp (-(k : ℝ))) :=
            mul_le_mul_of_nonneg_left hu_exp (by positivity)
        _ = Real.exp (1 / 2) * ((k : ℝ) ^ 2 * Real.exp (-(k : ℝ))) := by ring
        _ ≤ (165 / 100 : ℝ) * (1 / 10 : ℝ) := mul_le_mul hehalf hk2_exp (by positivity) (by norm_num)
        _ = 165 / 1000 := by norm_num
    have hfinal_u : (1 + (k : ℝ) ^ 2 * u) * u ≤ 2 * Real.exp (-(k : ℝ)) := by
      calc (1 + (k : ℝ) ^ 2 * u) * u
          ≤ (1 + 165 / 1000 : ℝ) * (Real.exp (1 / 2) * Real.exp (-(k : ℝ))) :=
            mul_le_mul (by linarith) hu_exp hu_pos.le (by positivity)
        _ ≤ (1 + 165 / 1000 : ℝ) * ((165 / 100 : ℝ) * Real.exp (-(k : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hehalf (Real.exp_pos _).le) (by norm_num)
        _ ≤ 2 * Real.exp (-(k : ℝ)) := by nlinarith [Real.exp_pos (-(k : ℝ))]
    linarith

end F2StaticRetrievalDP08

end PNP.BucketizedCuckooAndF2RetrievalCore