/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore

/-!
# Nisan–Zuckerman Block-Source Extractor & Read-Once Branching Program PRG (`NisanZuckermanBlockSourcePRG`)

This module formalizes the core block-source extractor and read-once branching program (`ROBP`)
fooling machinery of Noam Nisan and David Zuckerman (*Randomness is Linear in Space*,
*J. Comput. System Sci.* 52(1):43–52, 1996, `doi:10.1006/jcss.1996.0004`):

1. **Prefix Bit-Chain Decomposition & `2r`-Wise Independent Subsampling (`Section 1`):**
   - Exact rational conditional bit probabilities (`prefixCondProb`) and telescoping chain-rule
     bounds (`prefixCondProb_pos_chain`, `probEvent_rarePrefixBit_le`,
     `prefix_product_restrict_prob_le`).
   - Computable `15/16`-dyadic bucket discretization (`dyadicBucket`) and weighted `2r`-wise
     independent polynomial concentration (`kWise_weighted_low_prob_le`), proving **Zuckerman's
     Subsampling Min-Entropy Lemma** (`kWise_subsample_minEntropy`,
     `kWise_subsample_toeplitz_lhl`).
2. **Nisan–Zuckerman Algebraic Block-Source Extractor (`Section 2`):**
   - Algebraic block extractor (`nzBlockExtAlg`), proved close to uniform against bounded-entropy
     sources (`nzBlockExtAlgStrong_tvDist`) via single-pass prefix conditioning and shared
     Toeplitz left-hand hashing, together with bit-vector splitting helpers (`splitAddBits`,
     `splitMulBits`, `joinMulBits`).
3. **Layered `ROBP` Hybrid Conditioning & Recycling (`Section 3`):**
   - Deterministic layered read-once branching programs (`ROBP`), block hybrid decomposition
     (`robp_block_recycling_hybrid`), and unconditional **Nisan–Zuckerman Block-Source Recycling
     ROBP Fooling Theorem** (`nzBlockAlgRecycling_fools_robp`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NisanZuckermanBlockSourcePRG

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Conditional Bit-Chain Decomposition & `2r`-Wise Subsampling -/

section Helpers

/-- Canonical `Nonempty` instance for fixed-length bit vectors `Fin n → Bool`. -/
instance instNonemptyFinBool (n : Nat) : Nonempty (Fin n → Bool) := ⟨fun _ => false⟩

/-- Canonical `Nonempty` instance for `Fin r → Fin m → Bool`. -/
instance instNonemptyFinFinBool (r m : Nat) : Nonempty (Fin r → Fin m → Bool) :=
  ⟨fun _ _ => false⟩

/-- Canonical `Nonempty` instance for `(Fin r → Fin (2 * rMom) → ZMod p)` whenever `[Fact p.Prime]`
(or `[NeZero p]`). -/
instance instNonemptyPolySeeds (p rMom r : Nat) [NeZero p] :
    Nonempty (Fin r → Fin (2 * rMom) → ZMod p) :=
  ⟨fun _ _ => 0⟩

/-- Expectation of any `[0, 1]`-bounded function differs between `P` and `Q` by at most
`tvDist P Q`. -/
theorem abs_expect_sub_le_tvDist {α : Type} [Fintype α] (P Q : Dist α) (g : α → ℚ)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    |expect P g - expect Q g| ≤ tvDist P Q := by
  have hhalf : ∀ A B : Dist α, expect A g - expect B g ≤ tvDist A B := by
    intro A B
    rw [← posPartSum_eq_tvDist A B]
    unfold expect
    calc
      ∑ x : α, A.p x * g x - ∑ x : α, B.p x * g x
          = ∑ x : α, (A.p x - B.p x) * g x := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x : α, max (A.p x - B.p x) 0 * 1 := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hle : A.p x - B.p x ≤ max (A.p x - B.p x) 0 := le_max_left _ _
            have h1 : (A.p x - B.p x) * g x ≤ max (A.p x - B.p x) 0 * g x :=
              mul_le_mul_of_nonneg_right hle (hg0 x)
            have h2 : max (A.p x - B.p x) 0 * g x ≤ max (A.p x - B.p x) 0 * 1 :=
              mul_le_mul_of_nonneg_left (hg1 x) (le_max_right _ _)
            exact le_trans h1 h2
      _ = ∑ x : α, max (A.p x - B.p x) 0 := by simp
  refine abs_le.mpr ⟨?_, hhalf P Q⟩
  have hQP := hhalf Q P
  rw [tvDist_symm] at hQP
  linarith

/-- Total-variation distance between `D : Dist α` and its conditioned restriction
`condDist D G hpos` equals `probEvent D (fun x => !G x)`. -/
theorem tvDist_self_condDist {α : Type} [Fintype α] (D : Dist α) (G : α → Bool)
    (hpos : 0 < probEvent D G) :
    tvDist D (condDist D G hpos) = probEvent D (fun x => !G x) := by
  let q : ℚ := probEvent D G
  have hq0 : 0 < q := hpos
  have hq1 : q ≤ 1 := probEvent_le_one D G
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hcomp : probEvent D (fun x => !G x) = 1 - q := by
    simpa [q] using probEvent_compl D G
  have hl1 : l1Dist D (condDist D G hpos) = 2 * (1 - q) := by
    unfold l1Dist condDist
    have hsplit : ∀ x : α, |D.p x - (if G x = true then D.p x / q else 0)| =
        (if G x = true then D.p x * (1 / q - 1) else 0) +
          (if (!G x) = true then D.p x else 0) := by
      intro x
      by_cases hx : G x = true
      · simp only [hx, ↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero]
        have hle : D.p x ≤ D.p x / q :=
          (le_div_iff₀ hq0).mpr (mul_le_of_le_one_right (D.nonneg x) hq1)
        have hsub : D.p x - D.p x / q ≤ 0 := sub_nonpos.mpr hle
        rw [abs_of_nonpos hsub]
        field_simp [hqne]
        ring
      · have hxf : G x = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, zero_add, sub_zero]
        exact abs_of_nonneg (D.nonneg x)
    calc
      ∑ x : α, |D.p x - (if G x = true then D.p x / q else 0)|
          = ∑ x : α, ((if G x = true then D.p x * (1 / q - 1) else 0) +
              (if (!G x) = true then D.p x else 0)) :=
            Finset.sum_congr rfl fun x _ => hsplit x
      _ = (∑ x : α, if G x = true then D.p x * (1 / q - 1) else 0) +
            probEvent D (fun x => !G x) := by
            rw [Finset.sum_add_distrib]
            rfl
      _ = q * (1 / q - 1) + (1 - q) := by
            rw [hcomp]
            congr 1
            have hmul : (∑ x : α, if G x = true then D.p x * (1 / q - 1) else 0) =
                (∑ x : α, if G x = true then D.p x else 0) * (1 / q - 1) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
            rw [hmul]
            rfl
      _ = 2 * (1 - q) := by
            field_simp [hqne]
            ring
  unfold tvDist
  rw [hl1, hcomp]
  ring

/-- Uniformity of `Function.update f k₀ z` when `z ~ unifDist γ` and `f ~ unifDist (Fin r → γ)`. -/
theorem mapDist_update_unif {r : Nat} {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (k₀ : Fin r) :
    mapDist (fun pr : γ × (Fin r → γ) => Function.update pr.2 k₀ pr.1)
      (prodDist (unifDist γ) (unifDist (Fin r → γ))) = unifDist (Fin r → γ) := by
  have heq : prodDist (unifDist γ) (unifDist (Fin r → γ)) = unifDist (γ × (Fin r → γ)) :=
    prodDist_unif (α := γ) (β := Fin r → γ)
  rw [heq]
  refine mapDist_unif_of_regular _ (Fintype.card γ) fun g => ?_
  refine Finset.card_bij (fun pr _ => pr.2 k₀) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ heq0
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    have hz1 : p₁.1 = g k₀ := by
      have := congrFun h1 k₀
      simpa [Function.update] using this
    have hz2 : p₂.1 = g k₀ := by
      have := congrFun h2 k₀
      simpa [Function.update] using this
    have hf : p₁.2 = p₂.2 := by
      funext j
      by_cases hj : j = k₀
      · subst hj; exact heq0
      · have h1j := congrFun h1 j
        have h2j := congrFun h2 j
        simp only [Function.update, hj, ↓reduceDIte] at h1j h2j
        exact h1j.trans h2j.symm
    exact Prod.ext (hz1.trans hz2.symm) hf
  · intro c _
    refine ⟨(g k₀, Function.update g k₀ c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · funext j
      by_cases hj : j = k₀ <;> simp [Function.update, hj]
    · simp [Function.update]

/-- Pushforward distributes over finite mixtures `mapDist f (mixDist w K)`. -/
theorem mapDist_mixDist {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) (w : Dist ι) (K : ι → Dist α) :
    mapDist f (mixDist w K) = mixDist w (fun i => mapDist f (K i)) := by
  ext b
  dsimp only [mapDist, mixDist]
  have h1 : ∀ a : α,
      (if f a = b then ∑ i : ι, w.p i * (K i).p a else 0) =
      ∑ i : ι, if f a = b then w.p i * (K i).p a else 0 := fun a => by
    by_cases ha : f a = b <;> simp [ha]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

/-- Pushforward of a product `prodDist w P` equals `mixDist w (fun i => mapDist (F i) P)`. -/
theorem mapDist_prodDist_left {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq β]
    (w : Dist ι) (P : Dist α) (F : ι → α → β) :
    mapDist (fun pr : ι × α => F pr.1 pr.2) (prodDist w P) =
      mixDist w (fun i => mapDist (F i) P) := by
  ext b
  dsimp only [mapDist, prodDist, mixDist]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

/-- Decomposing `mapDist (fun pr : α × γ => G pr.1 (slice pr.1) pr.2) (prodDist D Q)` as a
mixture over `z ~ marginalSnd (bindDist D (fun x => diracDist (slice x)))`. -/
theorem mapDist_prod_dirac_slice {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [DecidableEq β] [DecidableEq δ] [Nonempty δ]
    (D : Dist α) (Q : Dist γ) (slice : α → β) (G : α → β → γ → δ) :
    let J := bindDist D (fun x => diracDist (slice x))
    mapDist (fun pr : α × γ => G pr.1 (slice pr.1) pr.2) (prodDist D Q) =
      mixDist (marginalSnd J) (fun z =>
        if hz : 0 < (marginalSnd J).p z then
          mapDist (fun pr : α × γ => G pr.1 z pr.2) (prodDist (condSndFiber J z hz) Q)
        else unifDist δ) := by
  intro J
  ext d
  have hite : ∀ z : β,
      (if hz : 0 < (marginalSnd J).p z then
        mapDist (fun pr : α × γ => G pr.1 z pr.2) (prodDist (condSndFiber J z hz) Q)
      else unifDist δ).p d =
      (if hz : 0 < (marginalSnd J).p z then
        ∑ pr : α × γ, if G pr.1 z pr.2 = d then (condSndFiber J z hz).p pr.1 * Q.p pr.2 else 0
      else (unifDist δ).p d) := fun z => by
    by_cases hz : 0 < (marginalSnd J).p z
    · simp only [hz, ↓reduceDIte, mapDist, prodDist]
    · simp only [hz, ↓reduceDIte]
  dsimp only [mixDist]
  simp_rw [hite]
  dsimp only [mapDist]
  have hrhs_z : ∀ z : β,
      (marginalSnd J).p z *
        (if hz : 0 < (marginalSnd J).p z then
          ∑ pr : α × γ, if G pr.1 z pr.2 = d then (condSndFiber J z hz).p pr.1 * Q.p pr.2 else 0
        else (unifDist δ).p d) =
      ∑ pr : α × γ, if G pr.1 z pr.2 = d ∧ slice pr.1 = z then D.p pr.1 * Q.p pr.2 else 0 := by
    intro z
    by_cases hz : 0 < (marginalSnd J).p z
    · simp only [hz, ↓reduceDIte]
      have hne : (marginalSnd J).p z ≠ 0 := ne_of_gt hz
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun pr _ => ?_
      dsimp only [condSndFiber]
      have hJ : J.p (pr.1, z) = if slice pr.1 = z then D.p pr.1 else 0 := by
        dsimp only [J, bindDist, diracDist]
        by_cases hs : slice pr.1 = z
        · simp [hs]
        · simp [hs, Ne.symm hs]
      rw [hJ]
      by_cases hG : G pr.1 z pr.2 = d <;> by_cases hs : slice pr.1 = z
      · simp only [hG, hs, ↓reduceIte, and_self]
        field_simp [hne]
      · simp [hG, hs]
      · simp [hG, hs]
      · simp [hG, hs]
    · simp only [hz, ↓reduceDIte]
      have hm0 : (marginalSnd J).p z = 0 :=
        le_antisymm (not_lt.mp hz) ((marginalSnd J).nonneg z)
      rw [hm0, zero_mul]
      symm
      refine Finset.sum_eq_zero fun pr _ => ?_
      by_cases hcond : G pr.1 z pr.2 = d ∧ slice pr.1 = z
      · simp only [hcond, ↓reduceIte]
        have hle : D.p pr.1 ≤ (marginalSnd J).p z := by
          rw [marginalSnd_apply]
          have hJ : J.p (pr.1, z) = D.p pr.1 := by
            simp [J, bindDist, diracDist, hcond.2]
          rw [← hJ]
          exact Finset.single_le_sum (fun x _ => J.nonneg (x, z)) (Finset.mem_univ pr.1)
        have hDx0 : D.p pr.1 = 0 := le_antisymm (by linarith) (D.nonneg pr.1)
        simp [hDx0]
      · simp only [hcond, ↓reduceIte]
  simp_rw [hrhs_z]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pr _ => ?_
  have h1 : ∀ z : β,
      (if G pr.1 z pr.2 = d ∧ slice pr.1 = z then D.p pr.1 * Q.p pr.2 else 0) =
      if z = slice pr.1 then (if G pr.1 (slice pr.1) pr.2 = d then D.p pr.1 * Q.p pr.2 else 0) else 0 :=
    fun z => by
      by_cases hz : z = slice pr.1
      · subst hz; simp
      · simp [hz, Ne.symm hz]
  simp_rw [h1, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, prodDist]

end Helpers

section PrefixChain

/-- Decidable agreement of bit vectors `x y : Fin n → Bool` on all coordinates `< k`. -/
def prefixAgree {n : Nat} (k : Nat) (x y : Fin n → Bool) : Bool :=
  decide (∀ j : Fin n, j.1 < k → y j = x j)

/-- Marginal probability that a draw from `D : Dist (Fin n → Bool)` agrees with `x` on `< k`. -/
def prefixProb {n : Nat} (D : Dist (Fin n → Bool)) (k : Nat) (x : Fin n → Bool) : ℚ :=
  ∑ y : Fin n → Bool, if prefixAgree k x y = true then D.p y else 0

/-- Conditional probability of bit `k` equaling `x k` given prefix `< k`. -/
def prefixCondProb {n : Nat} (D : Dist (Fin n → Bool)) (k : Fin n) (x : Fin n → Bool) : ℚ :=
  if prefixProb D k.1 x = 0 then 0 else prefixProb D (k.1 + 1) x / prefixProb D k.1 x

/-- Canonical `k`-prefix representative setting coordinates `≥ k` to `false`. -/
def canonPrefix {n : Nat} (k : Nat) (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j.1 < k then x j else false

/-- Agreement on `0` prefix coordinates always holds. -/
theorem prefixAgree_zero {n : Nat} (x y : Fin n → Bool) :
    prefixAgree 0 x y = true := by
  simp [prefixAgree]

/-- Prefix marginal at `k = 0` equals total probability `1`. -/
theorem prefixProb_zero {n : Nat} (D : Dist (Fin n → Bool)) (x : Fin n → Bool) :
    prefixProb D 0 x = 1 := by
  simp [prefixProb, prefixAgree_zero, D.sum_one]

/-- Prefix marginal at `k = n` equals the point mass `D.p x`. -/
theorem prefixProb_n {n : Nat} (D : Dist (Fin n → Bool)) (x : Fin n → Bool) :
    prefixProb D n x = D.p x := by
  unfold prefixProb
  have h1 : ∀ y : Fin n → Bool,
      (if prefixAgree n x y = true then D.p y else 0) = if y = x then D.p x else 0 := by
    intro y
    by_cases hy : y = x
    · subst hy
      simp [prefixAgree]
    · have hne : prefixAgree n x y = false := by
        refine decide_eq_false ?_
        intro hall
        apply hy
        funext j
        exact hall j j.isLt
      simp [hy, hne]
  simp_rw [h1, Finset.sum_ite_eq']
  simp

/-- Nonnegativity of prefix probabilities. -/
theorem prefixProb_nonneg {n : Nat} (D : Dist (Fin n → Bool)) (k : Nat) (x : Fin n → Bool) :
    0 ≤ prefixProb D k x := by
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact D.nonneg y
  · exact le_rfl

private theorem prefixAgree_update_of_le {n k : Nat} {i₀ : Fin n} (hle : k ≤ i₀.1)
    (b : Bool) (x y : Fin n → Bool) :
    prefixAgree k (Function.update x i₀ b) y = prefixAgree k x y := by
  unfold prefixAgree
  have heq : (∀ j : Fin n, j.1 < k → y j = Function.update x i₀ b j) ↔
      (∀ j : Fin n, j.1 < k → y j = x j) := by
    constructor <;> intro h j hj
    · have hne : j ≠ i₀ := fun he => by subst he; omega
      simpa [Function.update, hne] using h j hj
    · have hne : j ≠ i₀ := fun he => by subst he; omega
      simpa [Function.update, hne] using h j hj
  simp [heq]

private theorem prefixProb_update_of_le {n k : Nat} (D : Dist (Fin n → Bool)) {i₀ : Fin n}
    (hle : k ≤ i₀.1) (b : Bool) (x : Fin n → Bool) :
    prefixProb D k (Function.update x i₀ b) = prefixProb D k x := by
  unfold prefixProb
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [prefixAgree_update_of_le hle b x y]

private theorem prefixCondProb_update_of_lt {n : Nat} (D : Dist (Fin n → Bool)) {i i₀ : Fin n}
    (hlt : i.1 < i₀.1) (b : Bool) (x : Fin n → Bool) :
    prefixCondProb D i (Function.update x i₀ b) = prefixCondProb D i x := by
  unfold prefixCondProb
  rw [prefixProb_update_of_le D (Nat.le_of_lt hlt) b x,
      prefixProb_update_of_le D hlt b x]

private theorem prefixProb_succ_add_update {n k : Nat} (D : Dist (Fin n → Bool)) (hk : k < n)
    (x : Fin n → Bool) :
    prefixProb D (k + 1) (Function.update x ⟨k, hk⟩ false) +
        prefixProb D (k + 1) (Function.update x ⟨k, hk⟩ true) =
      prefixProb D k x := by
  unfold prefixProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (if prefixAgree (k + 1) (Function.update x ⟨k, hk⟩ false) y = true then D.p y else 0) +
      (if prefixAgree (k + 1) (Function.update x ⟨k, hk⟩ true) y = true then D.p y else 0) =
    if prefixAgree k x y = true then D.p y else 0
  let i₀ : Fin n := ⟨k, hk⟩
  by_cases hp : prefixAgree k x y = true
  · have hall : ∀ j : Fin n, j.1 < k → y j = x j := by simpa [prefixAgree] using hp
    by_cases hy : y i₀ = false
    · have hf : prefixAgree (k + 1) (Function.update x i₀ false) y = true := by
        refine decide_eq_true fun j hj => ?_
        by_cases hjk : j = i₀
        · subst hjk; simp [Function.update, hy]
        · have hne : j.1 < k := by
            have hne' : j.1 ≠ k := fun h => hjk (Fin.ext h)
            omega
          simp [Function.update, hjk, hall j hne]
      have ht : prefixAgree (k + 1) (Function.update x i₀ true) y = false := by
        refine decide_eq_false fun h => ?_
        have := h i₀ (by simp [i₀])
        simp [Function.update, i₀, hy] at this
      simp only [hp, ↓reduceIte]
      change (if prefixAgree (k + 1) (Function.update x i₀ false) y = true then D.p y else 0) +
          (if prefixAgree (k + 1) (Function.update x i₀ true) y = true then D.p y else 0) = D.p y
      simp only [hf, ht, ↓reduceIte, add_zero, Bool.false_eq_true]
    · have hyt : y i₀ = true := Bool.eq_true_of_not_eq_false hy
      have hf : prefixAgree (k + 1) (Function.update x i₀ false) y = false := by
        refine decide_eq_false fun h => ?_
        have := h i₀ (by simp [i₀])
        simp [Function.update, i₀, hyt] at this
      have ht : prefixAgree (k + 1) (Function.update x i₀ true) y = true := by
        refine decide_eq_true fun j hj => ?_
        by_cases hjk : j = i₀
        · subst hjk; simp [Function.update, hyt]
        · have hne : j.1 < k := by
            have hne' : j.1 ≠ k := fun h => hjk (Fin.ext h)
            omega
          simp [Function.update, hjk, hall j hne]
      simp only [hp, ↓reduceIte]
      change (if prefixAgree (k + 1) (Function.update x i₀ false) y = true then D.p y else 0) +
          (if prefixAgree (k + 1) (Function.update x i₀ true) y = true then D.p y else 0) = D.p y
      simp only [hf, ht, ↓reduceIte, zero_add, Bool.false_eq_true]
  · have hpf : prefixAgree k x y = false := Bool.eq_false_iff.mpr hp
    have not_succ : ∀ b : Bool,
        prefixAgree (k + 1) (Function.update x i₀ b) y = false := fun b => by
      refine decide_eq_false fun h => hp ?_
      refine decide_eq_true fun j hj => ?_
      have hne : j ≠ i₀ := fun he => by
        subst he
        have : i₀.1 = k := rfl
        omega
      simpa [Function.update, hne] using h j (Nat.lt_succ_of_lt hj)
    simp only [hpf, Bool.false_eq_true, ↓reduceIte]
    change (if prefixAgree (k + 1) (Function.update x i₀ false) y = true then D.p y else 0) +
        (if prefixAgree (k + 1) (Function.update x i₀ true) y = true then D.p y else 0) = 0
    simp only [not_succ false, not_succ true, Bool.false_eq_true, ↓reduceIte, add_zero]

private theorem prefixProb_succ_le {n : Nat} (D : Dist (Fin n → Bool)) (k : Nat)
    (x : Fin n → Bool) :
    prefixProb D (k + 1) x ≤ prefixProb D k x := by
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h1 : prefixAgree (k + 1) x y = true
  · have h0 : prefixAgree k x y = true := by
      have hall : ∀ j : Fin n, j.1 < k + 1 → y j = x j := by simpa [prefixAgree] using h1
      exact decide_eq_true fun j hj => hall j (Nat.lt_succ_of_lt hj)
    simp [h1, h0]
  · have h1f : prefixAgree (k + 1) x y = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact D.nonneg y
    · exact le_rfl

private theorem prefixProb_le_of_le {n : Nat} (D : Dist (Fin n → Bool)) {k₁ k₂ : Nat}
    (hle : k₁ ≤ k₂) (x : Fin n → Bool) :
    prefixProb D k₂ x ≤ prefixProb D k₁ x := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (prefixProb_succ_le D _ x) ih

/-- Nonnegativity of `prefixCondProb D k x`. -/
theorem prefixCondProb_nonneg {n : Nat} (D : Dist (Fin n → Bool)) (k : Fin n) (x : Fin n → Bool) :
    0 ≤ prefixCondProb D k x := by
  unfold prefixCondProb
  split_ifs
  · exact le_rfl
  · exact div_nonneg (prefixProb_nonneg D (k.1 + 1) x) (prefixProb_nonneg D k.1 x)

/-- Upper bound `prefixCondProb D k x ≤ 1`. -/
theorem prefixCondProb_le_one {n : Nat} (D : Dist (Fin n → Bool)) (k : Fin n) (x : Fin n → Bool) :
    prefixCondProb D k x ≤ 1 := by
  unfold prefixCondProb
  split_ifs with h0
  · norm_num
  · have hpos : 0 < prefixProb D k.1 x :=
      lt_of_le_of_ne (prefixProb_nonneg D k.1 x) (Ne.symm h0)
    exact (div_le_one hpos).mpr (prefixProb_succ_le D k.1 x)

/-- Telescoping prefix identity: whenever `D.p x > 0`, `∏ k : Fin n, prefixCondProb D k x = D.p x`. -/
theorem prefixCondProb_pos_chain {n : Nat} (D : Dist (Fin n → Bool)) (x : Fin n → Bool)
    (hx : 0 < D.p x) :
    (∀ k : Fin n, 0 < prefixCondProb D k x) ∧
      ∏ k : Fin n, prefixCondProb D k x = D.p x := by
  have hpref_pos : ∀ k : Nat, k ≤ n → 0 < prefixProb D k x := fun k hkn => by
    have h1 : prefixProb D n x ≤ prefixProb D k x := prefixProb_le_of_le D hkn x
    rw [prefixProb_n] at h1
    exact lt_of_lt_of_le hx h1
  have hcond_pos : ∀ k : Fin n, 0 < prefixCondProb D k x := fun k => by
    unfold prefixCondProb
    have hk0 : prefixProb D k.1 x ≠ 0 := ne_of_gt (hpref_pos k.1 (Nat.le_of_lt k.isLt))
    have hk1 : 0 < prefixProb D (k.1 + 1) x := hpref_pos (k.1 + 1) k.isLt
    simp only [hk0, ↓reduceIte]
    exact div_pos hk1 (hpref_pos k.1 (Nat.le_of_lt k.isLt))
  have hprod : ∀ m : Nat, m ≤ n →
      (∏ k : Fin n, if k.1 < m then prefixCondProb D k x else 1) = prefixProb D m x := by
    intro m hm
    induction m with
    | zero =>
        simp [prefixProb_zero]
    | succ m' ih =>
        have hlt : m' < n := hm
        let k₀ : Fin n := ⟨m', hlt⟩
        have h1 : (∏ k : Fin n, if k.1 < m' + 1 then prefixCondProb D k x else 1) =
            prefixCondProb D k₀ x *
              ∏ k ∈ Finset.univ.erase k₀, if k.1 < m' + 1 then prefixCondProb D k x else 1 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
          simp [k₀]
        have h2 : (∏ k ∈ Finset.univ.erase k₀, if k.1 < m' + 1 then prefixCondProb D k x else 1) =
            ∏ k : Fin n, if k.1 < m' then prefixCondProb D k x else 1 := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun k : Fin n => if k.1 < m' then prefixCondProb D k x else 1) (Finset.mem_univ k₀)]
          have hfalse : ¬ (k₀.1 < m') := by simp [k₀]
          simp only [hfalse, ↓reduceIte, one_mul]
          refine Finset.prod_congr rfl fun k hk => ?_
          have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
          have hne_val : k.1 ≠ m' := fun h => hne (Fin.ext h)
          have hiff : k.1 < m' + 1 ↔ k.1 < m' := by omega
          simp [hiff]
        rw [h1, h2, ih (Nat.le_of_lt hlt)]
        unfold prefixCondProb
        have hm0 : prefixProb D m' x ≠ 0 := ne_of_gt (hpref_pos m' (Nat.le_of_lt hlt))
        simp only [k₀, hm0, ↓reduceIte]
        field_simp [hm0]
  refine ⟨hcond_pos, ?_⟩
  have hn := hprod n le_rfl
  simpa [prefixProb_n, Fin.isLt] using hn

/-- At most one bit at coordinate `k` can have conditional probability `< η ≤ 1/2`:
`probEvent D (fun x => decide (prefixCondProb D k x < η)) ≤ η`. -/
theorem probEvent_rarePrefixBit_k_le {n : Nat} (D : Dist (Fin n → Bool)) (k : Fin n)
    {η : ℚ} (hη0 : 0 ≤ η) (hηhalf : η ≤ 1 / 2) :
    probEvent D (fun x => decide (prefixCondProb D k x < η)) ≤ η := by
  let proj : (Fin n → Bool) → (Fin n → Bool) := fun x => canonPrefix k.1 x
  let roots : Finset (Fin n → Bool) := Finset.univ.image proj
  let projBit : (Fin n → Bool) → (Fin n → Bool) := fun x => canonPrefix (k.1 + 1) x
  have hcanon_agree : ∀ p x : Fin n → Bool,
      prefixAgree k.1 p x = true ↔ proj x = proj p := by
    intro p x
    unfold prefixAgree proj canonPrefix
    constructor
    · intro h
      have hp : ∀ j : Fin n, j.1 < k.1 → x j = p j := by simpa using h
      funext j
      split_ifs with hj
      · exact hp j hj
      · rfl
    · intro h
      refine decide_eq_true fun j hj => ?_
      have hj' := congrFun h j
      simpa [hj] using hj'
  have hcanon_succ_agree : ∀ u x : Fin n → Bool,
      prefixAgree (k.1 + 1) u x = true ↔ projBit x = projBit u := by
    intro u x
    unfold prefixAgree projBit canonPrefix
    constructor
    · intro h
      have hu : ∀ j : Fin n, j.1 < k.1 + 1 → x j = u j := by simpa using h
      funext j
      split_ifs with hj
      · exact hu j hj
      · rfl
    · intro h
      refine decide_eq_true fun j hj => ?_
      have hj' := congrFun h j
      simpa [hj] using hj'
  have hsum_root : ∀ p ∈ roots,
      (∑ x : Fin n → Bool, if proj x = p ∧ prefixCondProb D k x < η then D.p x else 0) ≤
        η * prefixProb D k.1 p := by
    intro p hp
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hp
    let p₀ : Fin n → Bool := Function.update (proj x₀) k false
    let p₁ : Fin n → Bool := Function.update (proj x₀) k true
    have hsplit_x : ∀ x : Fin n → Bool,
        (if proj x = proj x₀ ∧ prefixCondProb D k x < η then D.p x else 0) =
        (if projBit x = projBit p₀ ∧ prefixCondProb D k p₀ < η then D.p x else 0) +
        (if projBit x = projBit p₁ ∧ prefixCondProb D k p₁ < η then D.p x else 0) := by
      intro x
      have hcond_eq : ∀ u x : Fin n → Bool, projBit x = projBit u →
          prefixCondProb D k x = prefixCondProb D k u := by
        intro u x hpb
        have hag1 : prefixAgree (k.1 + 1) u x = true := (hcanon_succ_agree u x).mpr hpb
        have hx_eq_u : ∀ j : Fin n, j.1 < k.1 + 1 → x j = u j := by simpa [prefixAgree] using hag1
        have hp0 : prefixProb D k.1 x = prefixProb D k.1 u := by
          unfold prefixProb
          refine Finset.sum_congr rfl fun y _ => ?_
          have hag : prefixAgree k.1 x y = prefixAgree k.1 u y := by
            unfold prefixAgree
            simp only [decide_eq_decide]
            constructor <;> intro h j hj
            · rw [← hx_eq_u j (Nat.lt_succ_of_lt hj)]; exact h j hj
            · rw [hx_eq_u j (Nat.lt_succ_of_lt hj)]; exact h j hj
          rw [hag]
        have hp1 : prefixProb D (k.1 + 1) x = prefixProb D (k.1 + 1) u := by
          unfold prefixProb
          refine Finset.sum_congr rfl fun y _ => ?_
          have hag : prefixAgree (k.1 + 1) x y = prefixAgree (k.1 + 1) u y := by
            unfold prefixAgree
            simp only [decide_eq_decide]
            constructor <;> intro h j hj
            · rw [← hx_eq_u j hj]; exact h j hj
            · rw [hx_eq_u j hj]; exact h j hj
          rw [hag]
        simp [prefixCondProb, hp0, hp1]
      by_cases hpx : proj x = proj x₀
      · have hcase : projBit x = projBit p₀ ∨ projBit x = projBit p₁ := by
          by_cases hxk : x k = false
          · left
            funext j
            by_cases hj : j = k
            · subst hj; simp [projBit, canonPrefix, p₀, Function.update, hxk]
            · by_cases hlt : j.1 < k.1 + 1
              · have hlt' : j.1 < k.1 := by
                  have hne : j.1 ≠ k.1 := fun h => hj (Fin.ext h)
                  omega
                have hxj := congrFun hpx j
                simp [projBit, proj, canonPrefix, p₀, Function.update, hj, hlt, hlt'] at hxj ⊢
                exact hxj
              · simp [projBit, canonPrefix, hlt]
          · right
            have hxkt : x k = true := Bool.eq_true_of_not_eq_false hxk
            funext j
            by_cases hj : j = k
            · subst hj; simp [projBit, canonPrefix, p₁, Function.update, hxkt]
            · by_cases hlt : j.1 < k.1 + 1
              · have hlt' : j.1 < k.1 := by
                  have hne : j.1 ≠ k.1 := fun h => hj (Fin.ext h)
                  omega
                have hxj := congrFun hpx j
                simp [projBit, proj, canonPrefix, p₁, Function.update, hj, hlt, hlt'] at hxj ⊢
                exact hxj
              · simp [projBit, canonPrefix, hlt]
        have hdisj : projBit p₀ ≠ projBit p₁ := fun he => by
          have hk := congrFun he k
          simp [projBit, canonPrefix, p₀, p₁, Function.update] at hk
        rcases hcase with hc₀ | hc₁
        · have hnc₁ : projBit x ≠ projBit p₁ := by rw [hc₀]; exact hdisj
          rw [hcond_eq p₀ x hc₀]
          by_cases hp0 : prefixCondProb D k p₀ < η <;> by_cases hp1 : prefixCondProb D k p₁ < η <;>
            simp [hpx, hc₀, hdisj, hp0, hp1]
        · have hnc₀ : projBit x ≠ projBit p₀ := by rw [hc₁]; exact hdisj.symm
          rw [hcond_eq p₁ x hc₁]
          by_cases hp0 : prefixCondProb D k p₀ < η <;> by_cases hp1 : prefixCondProb D k p₁ < η <;>
            simp [hpx, hc₁, hdisj.symm, hp0, hp1]
      · have hnp0 : projBit x ≠ projBit p₀ := fun he => hpx (by
          funext j
          by_cases hlt : j.1 < k.1
          · have hj := congrFun he j
            have hne : j ≠ k := fun h => by subst h; omega
            simpa [proj, projBit, canonPrefix, p₀, Function.update, hlt,
              Nat.lt_succ_of_lt hlt, hne] using hj
          · simp [proj, canonPrefix, hlt])
        have hnp1 : projBit x ≠ projBit p₁ := fun he => hpx (by
          funext j
          by_cases hlt : j.1 < k.1
          · have hj := congrFun he j
            have hne : j ≠ k := fun h => by subst h; omega
            simpa [proj, projBit, canonPrefix, p₁, Function.update, hlt,
              Nat.lt_succ_of_lt hlt, hne] using hj
          · simp [proj, canonPrefix, hlt])
        simp [hpx, hnp0, hnp1]
    simp_rw [hsplit_x, Finset.sum_add_distrib]
    have hsum_pb : ∀ u : Fin n → Bool,
        (∑ x : Fin n → Bool, if projBit x = projBit u ∧ prefixCondProb D k u < η then D.p x else 0) =
        if prefixCondProb D k u < η then prefixProb D (k.1 + 1) u else 0 := by
      intro u
      by_cases hlt : prefixCondProb D k u < η
      · simp only [hlt, and_true, ↓reduceIte]
        unfold prefixProb
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [hcanon_succ_agree u x]
      · simp [hlt]
    rw [hsum_pb p₀, hsum_pb p₁]
    have hsum_eq : prefixProb D (k.1 + 1) p₀ + prefixProb D (k.1 + 1) p₁ =
        prefixProb D k.1 (proj x₀) := by
      simpa [p₀, p₁] using prefixProb_succ_add_update D k.isLt (proj x₀)
    have hp0_eq : prefixProb D k.1 p₀ = prefixProb D k.1 (proj x₀) :=
      prefixProb_update_of_le D le_rfl false (proj x₀)
    have hp1_eq : prefixProb D k.1 p₁ = prefixProb D k.1 (proj x₀) :=
      prefixProb_update_of_le D le_rfl true (proj x₀)
    by_cases hzero : prefixProb D k.1 (proj x₀) = 0
    · have h0a : prefixProb D (k.1 + 1) p₀ = 0 := by
        linarith [prefixProb_nonneg D (k.1 + 1) p₀, prefixProb_nonneg D (k.1 + 1) p₁]
      have h0b : prefixProb D (k.1 + 1) p₁ = 0 := by
        linarith [prefixProb_nonneg D (k.1 + 1) p₀, prefixProb_nonneg D (k.1 + 1) p₁]
      simp [hzero, h0a, h0b]
    · have hpos : 0 < prefixProb D k.1 (proj x₀) :=
        lt_of_le_of_ne (prefixProb_nonneg D k.1 (proj x₀)) (Ne.symm hzero)
      have hc0 : prefixCondProb D k p₀ = prefixProb D (k.1 + 1) p₀ / prefixProb D k.1 (proj x₀) := by
        simp [prefixCondProb, hp0_eq, hzero]
      have hc1 : prefixCondProb D k p₁ = prefixProb D (k.1 + 1) p₁ / prefixProb D k.1 (proj x₀) := by
        simp [prefixCondProb, hp1_eq, hzero]
      by_cases h0 : prefixCondProb D k p₀ < η <;> by_cases h1 : prefixCondProb D k p₁ < η
      · exfalso
        have hl0 : prefixProb D (k.1 + 1) p₀ < η * prefixProb D k.1 (proj x₀) :=
          (div_lt_iff₀ hpos).mp (by rwa [← hc0])
        have hl1 : prefixProb D (k.1 + 1) p₁ < η * prefixProb D k.1 (proj x₀) :=
          (div_lt_iff₀ hpos).mp (by rwa [← hc1])
        have : prefixProb D k.1 (proj x₀) < (2 * η) * prefixProb D k.1 (proj x₀) := by linarith
        nlinarith [hηhalf, hpos]
      · simp only [h0, ↓reduceIte, h1, add_zero]
        exact le_of_lt ((div_lt_iff₀ hpos).mp (by rwa [← hc0]))
      · simp only [h0, ↓reduceIte, h1, zero_add]
        exact le_of_lt ((div_lt_iff₀ hpos).mp (by rwa [← hc1]))
      · simp only [h0, ↓reduceIte, h1, add_zero]
        exact mul_nonneg hη0 (prefixProb_nonneg D k.1 (proj x₀))
  have hpart : probEvent D (fun x => decide (prefixCondProb D k x < η)) =
      ∑ p ∈ roots, ∑ x : Fin n → Bool, if proj x = p ∧ prefixCondProb D k x < η then D.p x else 0 := by
    unfold probEvent
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmem : proj x ∈ roots := Finset.mem_image_of_mem proj (Finset.mem_univ x)
    by_cases hlt : prefixCondProb D k x < η
    · have hd : decide (prefixCondProb D k x < η) = true := decide_eq_true hlt
      simp only [hd, ↓reduceIte]
      have hr : (∑ p ∈ roots, if proj x = p ∧ prefixCondProb D k x < η then D.p x else 0) =
          ∑ p ∈ roots, if p = proj x then D.p x else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : proj x = p
        · subst hp; simp [hlt]
        · simp [hp, Ne.symm hp]
      rw [hr, Finset.sum_ite_eq']
      simp [hmem]
    · have hd : decide (prefixCondProb D k x < η) = false := decide_eq_false hlt
      simp [hd, hlt]
  have hsum_roots : ∑ p ∈ roots, prefixProb D k.1 p = 1 := by
    unfold prefixProb
    rw [Finset.sum_comm]
    calc
      ∑ y : Fin n → Bool, ∑ p ∈ roots, (if prefixAgree k.1 p y = true then D.p y else 0)
          = ∑ y : Fin n → Bool, D.p y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hr : (∑ p ∈ roots, if prefixAgree k.1 p y = true then D.p y else 0) =
                ∑ p ∈ roots, if p = proj y then D.p y else 0 := by
              refine Finset.sum_congr rfl fun p hp => ?_
              obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hp
              have hpp : proj (proj x₀) = proj x₀ := by
                funext j
                by_cases hj : j.1 < k.1 <;> simp [proj, canonPrefix, hj]
              simp only [hcanon_agree (proj x₀) y, hpp]
              by_cases hpy : proj x₀ = proj y
              · simp [hpy]
              · simp [hpy, Ne.symm hpy]
            have hyr : proj y ∈ roots := Finset.mem_image_of_mem proj (Finset.mem_univ y)
            rw [hr, Finset.sum_ite_eq']
            simp only [hyr, ↓reduceIte]
      _ = 1 := D.sum_one
  calc
    probEvent D (fun x => decide (prefixCondProb D k x < η))
        = ∑ p ∈ roots, ∑ x : Fin n → Bool,
            if proj x = p ∧ prefixCondProb D k x < η then D.p x else 0 := hpart
    _ ≤ ∑ p ∈ roots, η * prefixProb D k.1 p := Finset.sum_le_sum hsum_root
    _ = η * ∑ p ∈ roots, prefixProb D k.1 p := (Finset.mul_sum _ _ _).symm
    _ = η := by rw [hsum_roots, mul_one]

/-- Union bound over all `n` coordinates: probability of having any rare conditional bit `< η`
is at most `n * η`. -/
theorem probEvent_rarePrefixBit_le {n : Nat} (D : Dist (Fin n → Bool))
    {η : ℚ} (hη0 : 0 ≤ η) (hηhalf : η ≤ 1 / 2) :
    probEvent D (fun x => decide (∃ k : Fin n, prefixCondProb D k x < η)) ≤ (n : ℚ) * η := by
  unfold probEvent
  calc
    ∑ x : Fin n → Bool,
        (if decide (∃ k : Fin n, prefixCondProb D k x < η) = true then D.p x else 0)
        ≤ ∑ x : Fin n → Bool,
            ∑ k : Fin n, (if decide (prefixCondProb D k x < η) = true then D.p x else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)),
              0 ≤ (if decide (prefixCondProb D k x < η) = true then D.p x else 0) := fun k _ => by
            by_cases hkx : prefixCondProb D k x < η
            · simp [decide_eq_true hkx, D.nonneg x]
            · simp [decide_eq_false hkx]
          by_cases h : ∃ k : Fin n, prefixCondProb D k x < η
          · simp only [decide_eq_true h, ↓reduceIte]
            obtain ⟨k₀, hk₀⟩ := h
            have hle := Finset.single_le_sum hnonneg (Finset.mem_univ k₀)
            simpa [decide_eq_true hk₀] using hle
          · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
            exact Finset.sum_nonneg hnonneg
    _ = ∑ k : Fin n, probEvent D (fun x => decide (prefixCondProb D k x < η)) := by
          rw [Finset.sum_comm]
          rfl
    _ ≤ ∑ _k : Fin n, η := Finset.sum_le_sum fun k _ =>
          probEvent_rarePrefixBit_k_le D k hη0 hηhalf
    _ = (n : ℚ) * η := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Prefix Telescoping Subset Probability Bound:** for any subset `S : Finset (Fin n)` of
coordinates, any target values `z : Fin n → Bool` on `S`, and any threshold `α ≥ 0`, the total
`D`-mass of strings `x` matching `z` on `S` and having `∏ i ∈ S, prefixCondProb D i x ≤ α` is
at most `α`. -/
theorem prefix_product_restrict_prob_le {n : Nat} (D : Dist (Fin n → Bool))
    (S : Finset (Fin n)) (z : Fin n → Bool) {α : ℚ} (hα : 0 ≤ α) :
    (∑ x : Fin n → Bool,
      if (∀ i ∈ S, x i = z i) ∧ (∏ i ∈ S, prefixCondProb D i x) ≤ α then D.p x else 0) ≤ α := by
  let remSum : Nat → (Fin n → Bool) → ℚ := fun k u =>
    ∑ x : Fin n → Bool,
      if canonPrefix k x = canonPrefix k u ∧ (∀ i ∈ S, x i = z i) ∧
          (∏ i ∈ S, prefixCondProb D i x) ≤ α
      then D.p x else 0
  have hbound : ∀ d k : Nat, k + d = n → ∀ u : Fin n → Bool,
      (∏ i ∈ S.filter (fun i => i.1 < k), prefixCondProb D i u) * remSum k u ≤
        prefixProb D k u * α := by
    intro d
    induction d with
    | zero =>
        intro k hkn u
        have hk : k = n := by omega
        rw [hk]
        have hrem : remSum n u =
            if (∀ i ∈ S, u i = z i) ∧ (∏ i ∈ S, prefixCondProb D i u) ≤ α
            then D.p u else 0 := by
          dsimp only [remSum]
          have hcanon : ∀ x : Fin n → Bool, canonPrefix n x = canonPrefix n u ↔ x = u := by
            intro x
            constructor
            · intro h; funext j; simpa [canonPrefix, j.isLt] using congrFun h j
            · intro h; rw [h]
          have h1 : ∀ x : Fin n → Bool,
              (if canonPrefix n x = canonPrefix n u ∧ (∀ i ∈ S, x i = z i) ∧
                  (∏ i ∈ S, prefixCondProb D i x) ≤ α
              then D.p x else 0) =
              if x = u then
                (if (∀ i ∈ S, u i = z i) ∧ (∏ i ∈ S, prefixCondProb D i u) ≤ α
                then D.p u else 0)
              else 0 := by
            intro x
            simp only [hcanon]
            by_cases hx : x = u
            · subst hx; simp
            · simp [hx]
          simp_rw [h1, Finset.sum_ite_eq']
          simp
        rw [hrem, prefixProb_n]
        have hfilt : S.filter (fun i : Fin n => i.1 < n) = S := by
          ext i; simp [i.isLt]
        rw [hfilt]
        by_cases hcond : (∀ i ∈ S, u i = z i) ∧ (∏ i ∈ S, prefixCondProb D i u) ≤ α
        · simp only [eq_true hcond.1, eq_true hcond.2, and_self, ↓reduceIte]
          rw [mul_comm _ (D.p u)]
          exact mul_le_mul_of_nonneg_left hcond.2 (D.nonneg u)
        · simp only [eq_false hcond, ↓reduceIte, mul_zero]
          exact mul_nonneg (D.nonneg u) hα
    | succ d ih =>
        intro k hk u
        have hkn : k < n := by omega
        let i₀ : Fin n := ⟨k, hkn⟩
        let u₀ : Fin n → Bool := Function.update u i₀ false
        let u₁ : Fin n → Bool := Function.update u i₀ true
        have hsplit : remSum k u = remSum (k + 1) u₀ + remSum (k + 1) u₁ := by
          dsimp only [remSum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hiff : canonPrefix k x = canonPrefix k u ↔
              canonPrefix (k + 1) x = canonPrefix (k + 1) u₀ ∨
              canonPrefix (k + 1) x = canonPrefix (k + 1) u₁ := by
            constructor
            · intro h
              by_cases hxk : x i₀ = false
              · left
                funext j
                by_cases hj : j = i₀
                · subst hj; simp [canonPrefix, u₀, Function.update, hxk, i₀]
                · by_cases hlt : j.1 < k + 1
                  · have hlt' : j.1 < k := by
                      have hne : j.1 ≠ k := fun h => hj (Fin.ext h)
                      omega
                    have hjx := congrFun h j
                    simpa [canonPrefix, u₀, Function.update, hj, hlt, hlt'] using hjx
                  · simp [canonPrefix, hlt]
              · right
                have hxkt : x i₀ = true := Bool.eq_true_of_not_eq_false hxk
                funext j
                by_cases hj : j = i₀
                · subst hj; simp [canonPrefix, u₁, Function.update, hxkt, i₀]
                · by_cases hlt : j.1 < k + 1
                  · have hlt' : j.1 < k := by
                      have hne : j.1 ≠ k := fun h => hj (Fin.ext h)
                      omega
                    have hjx := congrFun h j
                    simpa [canonPrefix, u₁, Function.update, hj, hlt, hlt'] using hjx
                  · simp [canonPrefix, hlt]
            · intro h
              rcases h with hc | hc <;> funext j <;> by_cases hlt : j.1 < k
              · have hne : j ≠ i₀ := fun he => by
                  have hval : j.1 = k := congrArg Fin.val he
                  omega
                have hjx := congrFun hc j
                simpa [canonPrefix, u₀, Function.update, hne, hlt, Nat.lt_succ_of_lt hlt] using hjx
              · simp [canonPrefix, hlt]
              · have hne : j ≠ i₀ := fun he => by
                  have hval : j.1 = k := congrArg Fin.val he
                  omega
                have hjx := congrFun hc j
                simpa [canonPrefix, u₁, Function.update, hne, hlt, Nat.lt_succ_of_lt hlt] using hjx
              · simp [canonPrefix, hlt]
          have hdisj : canonPrefix (k + 1) u₀ ≠ canonPrefix (k + 1) u₁ := fun he => by
            have hk' := congrFun he i₀
            simp [canonPrefix, u₀, u₁, Function.update, i₀] at hk'
          by_cases hc : (∀ i ∈ S, x i = z i) ∧ (∏ i ∈ S, prefixCondProb D i x) ≤ α
          · have hc1 := hc.1
            have hc2 := hc.2
            by_cases hk0 : canonPrefix (k + 1) x = canonPrefix (k + 1) u₀
            · have hk1 : canonPrefix (k + 1) x ≠ canonPrefix (k + 1) u₁ := by rw [hk0]; exact hdisj
              have hk' : canonPrefix k x = canonPrefix k u := hiff.mpr (Or.inl hk0)
              simp only [hk', hk0, hk1, hdisj, hdisj.symm, eq_true hc1, eq_true hc2, and_self,
                ↓reduceIte]
              simp only [false_and, ↓reduceIte, add_zero]
            · by_cases hk1 : canonPrefix (k + 1) x = canonPrefix (k + 1) u₁
              · have hk' : canonPrefix k x = canonPrefix k u := hiff.mpr (Or.inr hk1)
                simp only [hk', hk0, hk1, hdisj, hdisj.symm, eq_true hc1, eq_true hc2, and_self,
                  ↓reduceIte]
                simp only [false_and, ↓reduceIte, zero_add]
              · have hnk : canonPrefix k x ≠ canonPrefix k u := fun h =>
                  (hiff.mp h).elim hk0 hk1
                simp only [hnk, hk0, hk1, eq_true hc1, eq_true hc2, and_self, false_and, ↓reduceIte,
                  add_zero]
          · simp only [eq_false hc, and_false, ↓reduceIte, add_zero]
        have hlt_eq : ∀ b : Bool,
            (∏ i ∈ S.filter (fun i => i.1 < k), prefixCondProb D i (Function.update u i₀ b)) =
            ∏ i ∈ S.filter (fun i => i.1 < k), prefixCondProb D i u := fun b => by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hilt : i.1 < i₀.1 := (Finset.mem_filter.mp hi).2
          exact prefixCondProb_update_of_lt D hilt b u
        by_cases hi0 : i₀ ∈ S
        · have hfilt_succ : ∀ b : Bool,
              S.filter (fun i : Fin n => i.1 < k + 1) =
              insert i₀ (S.filter (fun i : Fin n => i.1 < k)) := fun _ => by
            ext i
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hiS, hilt⟩
              by_cases hval : i.1 = k
              · left; exact Fin.ext hval
              · right; exact ⟨hiS, by omega⟩
            · rintro (rfl | ⟨hiS, hilt⟩)
              · exact ⟨hi0, by simp [i₀]⟩
              · exact ⟨hiS, Nat.lt_succ_of_lt hilt⟩
          have hnot_mem : i₀ ∉ S.filter (fun i : Fin n => i.1 < k) := by
            simp [i₀]
          let bKeep := z i₀
          let ub := Function.update u i₀ bKeep
          have hrem_zero : remSum (k + 1) (Function.update u i₀ (!bKeep)) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            by_cases hcond : canonPrefix (k + 1) x =
                canonPrefix (k + 1) (Function.update u i₀ (!bKeep)) ∧
                (∀ i ∈ S, x i = z i) ∧ (∏ i ∈ S, prefixCondProb D i x) ≤ α
            · exfalso
              have hx1 := congrFun hcond.1 i₀
              have hx2 := hcond.2.1 i₀ hi0
              simp only [canonPrefix, i₀, Nat.lt_succ_self, ↓reduceIte, Function.update,
                ↓reduceDIte] at hx1
              have hx1' : z i₀ = !z i₀ := hx2.symm.trans hx1
              cases hzb : z i₀ <;> simp [hzb] at hx1'
            · simp [hcond]
          have hrem_eq : remSum k u = remSum (k + 1) ub := by
            rw [hsplit]
            cases hzb : bKeep
            · have hnot : (!bKeep) = true := by simp [hzb]
              have hzero1 : remSum (k + 1) u₁ = 0 := by simpa [u₁, hnot] using hrem_zero
              simp [ub, u₀, hzb, hzero1]
            · have hnot : (!bKeep) = false := by simp [hzb]
              have hzero0 : remSum (k + 1) u₀ = 0 := by simpa [u₀, hnot] using hrem_zero
              simp [ub, u₁, hzb, hzero0]
          have hih := ih (k + 1) (by omega) ub
          rw [hfilt_succ bKeep, Finset.prod_insert hnot_mem, hlt_eq bKeep] at hih
          rw [hrem_eq]
          by_cases hp1 : prefixProb D (k + 1) ub = 0
          · have hrem0 : remSum (k + 1) ub = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hcond : canonPrefix (k + 1) x = canonPrefix (k + 1) ub ∧
                  (∀ i ∈ S, x i = z i) ∧ (∏ i ∈ S, prefixCondProb D i x) ≤ α
              · have hag : prefixAgree (k + 1) ub x = true := by
                  refine decide_eq_true fun j hj => ?_
                  simpa [canonPrefix, hj] using congrFun hcond.1 j
                have hDx : D.p x ≤ prefixProb D (k + 1) ub := by
                  unfold prefixProb
                  have hnonneg : ∀ y ∈ (Finset.univ : Finset (Fin n → Bool)),
                      0 ≤ (if prefixAgree (k + 1) ub y = true then D.p y else 0) := fun y _ => by
                    split_ifs
                    · exact D.nonneg y
                    · exact le_rfl
                  have hterm := Finset.single_le_sum hnonneg (Finset.mem_univ x)
                  simpa [hag] using hterm
                have hDx0 : D.p x = 0 := le_antisymm (by linarith) (D.nonneg x)
                simp [hcond, hDx0]
              · simp [hcond]
            rw [hrem0, mul_zero]
            exact mul_nonneg (prefixProb_nonneg D k u) hα
          · have hp1_pos : 0 < prefixProb D (k + 1) ub :=
              lt_of_le_of_ne (prefixProb_nonneg D (k + 1) ub) (Ne.symm hp1)
            have hp0_eq : prefixProb D k ub = prefixProb D k u :=
              prefixProb_update_of_le D (i₀ := i₀) (le_rfl : k ≤ i₀.1) bKeep u
            have hp0_pos : 0 < prefixProb D k u := by
              have hle := prefixProb_succ_le D k ub
              rw [hp0_eq] at hle
              exact lt_of_lt_of_le hp1_pos hle
            have hp0_ne : prefixProb D k u ≠ 0 := ne_of_gt hp0_pos
            have hcond_eq : prefixCondProb D i₀ ub =
                prefixProb D (k + 1) ub / prefixProb D k u := by
              simp [prefixCondProb, i₀, hp0_eq, hp0_ne]
            rw [hcond_eq] at hih
            have hdiv : ((prefixProb D (k + 1) ub / prefixProb D k u) *
                ((∏ i ∈ S.filter (fun i => i.1 < k), prefixCondProb D i u) *
                  remSum (k + 1) ub)) ≤ prefixProb D (k + 1) ub * α := by
              linarith
            have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hp0_pos)
            have hsimpl : prefixProb D k u *
                ((prefixProb D (k + 1) ub / prefixProb D k u) *
                  ((∏ i ∈ S.filter (fun i => i.1 < k), prefixCondProb D i u) *
                    remSum (k + 1) ub)) =
                prefixProb D (k + 1) ub *
                  ((∏ i ∈ S.filter (fun i => i.1 < k), prefixCondProb D i u) *
                    remSum (k + 1) ub) := by
              field_simp [hp0_ne]
            rw [hsimpl] at hmul
            have hmul_rhs : prefixProb D k u * (prefixProb D (k + 1) ub * α) =
                prefixProb D (k + 1) ub * (prefixProb D k u * α) := by ring
            rw [hmul_rhs] at hmul
            exact le_of_mul_le_mul_left hmul hp1_pos
        · have hfilt_succ : S.filter (fun i : Fin n => i.1 < k + 1) =
              S.filter (fun i : Fin n => i.1 < k) := by
            ext i
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hiS, hilt⟩
              have hne : i ≠ i₀ := fun he => by subst he; exact hi0 hiS
              have hne_val : i.1 ≠ k := fun h => hne (Fin.ext h)
              exact ⟨hiS, by omega⟩
            · rintro ⟨hiS, hilt⟩
              exact ⟨hiS, Nat.lt_succ_of_lt hilt⟩
          have hih0 := ih (k + 1) (by omega) u₀
          have hih1 := ih (k + 1) (by omega) u₁
          rw [hfilt_succ, hlt_eq false] at hih0
          rw [hfilt_succ, hlt_eq true] at hih1
          calc
            (∏ i ∈ S.filter (fun i : Fin n => i.1 < k), prefixCondProb D i u) * remSum k u
                = (∏ i ∈ S.filter (fun i : Fin n => i.1 < k), prefixCondProb D i u) *
                    remSum (k + 1) u₀ +
                  (∏ i ∈ S.filter (fun i : Fin n => i.1 < k), prefixCondProb D i u) *
                    remSum (k + 1) u₁ := by
                  rw [hsplit, mul_add]
            _ ≤ prefixProb D (k + 1) u₀ * α + prefixProb D (k + 1) u₁ * α :=
                  add_le_add hih0 hih1
            _ = (prefixProb D (k + 1) u₀ + prefixProb D (k + 1) u₁) * α := by ring
            _ = prefixProb D k u * α := by
                  rw [prefixProb_succ_add_update D hkn u]
  have h0 := hbound n 0 (zero_add n) (fun _ => false)
  have hfilt0 : S.filter (fun i : Fin n => i.1 < 0) = ∅ := by ext i; simp
  have h0_eq : ∀ x : Fin n → Bool, canonPrefix 0 x = (fun _ => false) := fun x =>
    funext fun j => by simp [canonPrefix]
  rw [hfilt0, Finset.prod_empty, one_mul, prefixProb_zero, one_mul] at h0
  simpa [remSum, h0_eq] using h0

end PrefixChain

section DyadicBucket

/-- Base `15/16` used for pure rational log-bucket discretization of bit probabilities. -/
def dyadicRho : ℚ := (15 : ℚ) / 16

/-- Upper half-comparison `(15/16)^11 ≤ 1/2`. -/
theorem dyadicRho_half_le : dyadicRho ^ 11 ≤ (1 : ℚ) / 2 := by
  dsimp [dyadicRho]; norm_num

/-- Lower `1/32` comparison `1/32 ≤ (15/16)^52`. -/
theorem dyadicRho_fifth_le : (1 : ℚ) / 32 ≤ dyadicRho ^ 52 := by
  dsimp [dyadicRho]; norm_num

/-- Computable rational bucket count `≤ L`: largest `b ≤ L` with `q ≤ (15/16)^b`. -/
def dyadicBucket : Nat → ℚ → Nat
  | 0, _ => 0
  | b + 1, q => if q ≤ dyadicRho ^ (b + 1) then b + 1 else dyadicBucket b q

/-- `dyadicBucket L q ≤ L`. -/
theorem dyadicBucket_le (L : Nat) (q : ℚ) : dyadicBucket L q ≤ L := by
  induction L with
  | zero => simp [dyadicBucket]
  | succ b ih =>
      unfold dyadicBucket
      split_ifs
      · exact le_rfl
      · exact Nat.le_succ_of_le ih

/-- Upper bound `q ≤ (15/16) ^ dyadicBucket L q` whenever `q ≤ 1`. -/
theorem le_dyadicRho_pow_bucket (L : Nat) {q : ℚ} (hq : q ≤ 1) :
    q ≤ dyadicRho ^ dyadicBucket L q := by
  induction L with
  | zero => simpa [dyadicBucket] using hq
  | succ b ih =>
      unfold dyadicBucket
      split_ifs with h
      · exact h
      · exact ih

private theorem dyadicRho_pow_bucket_lt_of_lt : ∀ (b : Nat) (q : ℚ),
    dyadicBucket b q < b → dyadicRho ^ (dyadicBucket b q + 1) < q
  | 0, _, h => by simp [dyadicBucket] at h
  | b + 1, q, h => by
      unfold dyadicBucket at h ⊢
      split_ifs with hle
      · simp only [hle, ↓reduceIte] at h
        exact absurd h (Nat.lt_irrefl _)
      · have hgt : dyadicRho ^ (b + 1) < q := lt_of_not_ge hle
        simp only [hle, ↓reduceIte] at h
        by_cases heq : dyadicBucket b q = b
        · rw [heq]; exact hgt
        · have hlt : dyadicBucket b q < b := Nat.lt_of_le_of_ne (dyadicBucket_le b q) heq
          exact dyadicRho_pow_bucket_lt_of_lt b q hlt

/-- Lower comparison `(15/16) ^ (dyadicBucket L q + 1) < q` whenever `(15/16)^L ≤ q`. -/
theorem dyadicRho_pow_bucket_succ_lt (L : Nat) {q : ℚ} (hq : dyadicRho ^ L ≤ q) :
    dyadicRho ^ (dyadicBucket L q + 1) < q := by
  by_cases heq : dyadicBucket L q = L
  · rw [heq, pow_succ]
    have hpos : (0 : ℚ) < dyadicRho ^ L := by dsimp [dyadicRho]; positivity
    have hlt1 : dyadicRho < 1 := by dsimp [dyadicRho]; norm_num
    nlinarith
  · have hlt : dyadicBucket L q < L := Nat.lt_of_le_of_ne (dyadicBucket_le L q) heq
    exact dyadicRho_pow_bucket_lt_of_lt L q hlt

private theorem prod_nonneg_finset {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_nonneg (hf a (Finset.mem_insert_self a s'))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem prod_le_prod_finset {ι : Type} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s')
      have hs0 : 0 ≤ ∏ i ∈ s', f i :=
        prod_nonneg_finset s' f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul (hle a (Finset.mem_insert_self a s'))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
        hs0 (le_trans ha0 (hle a (Finset.mem_insert_self a s')))

private theorem prod_lt_prod_finset {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      simp only [Finset.prod_singleton]
      exact hlt a (Finset.mem_singleton_self a)
  | cons a s' hmem _ ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_cons_self a s')
      have halt : f a < g a := hlt a (Finset.mem_cons_self a s')
      have hs0 : 0 ≤ ∏ i ∈ s', f i :=
        prod_nonneg_finset s' f (fun i hi => hf i (Finset.mem_cons_of_mem hi))
      have hslt : ∏ i ∈ s', f i < ∏ i ∈ s', g i :=
        ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
           (fun i hi => hlt i (Finset.mem_cons_of_mem hi))
      have hgpos : 0 < ∏ i ∈ s', g i := lt_of_le_of_lt hs0 hslt
      have h1 : f a * ∏ i ∈ s', f i ≤ f a * ∏ i ∈ s', g i :=
        mul_le_mul_of_nonneg_left (le_of_lt hslt) ha0
      have h2 : f a * ∏ i ∈ s', g i < g a * ∏ i ∈ s', g i :=
        mul_lt_mul_of_pos_right halt hgpos
      exact lt_of_le_of_lt h1 h2

/-- If `1 ≤ n`, `HasMinEntropy D kMin` with `5 * n ≤ 8 * kMin` (`H_∞ ≥ (5/8) n`), and `x` has no
rare conditional bit `< (15/16)^L` with `0 < D.p x`, then the sum of dyadic bucket weights exceeds
`(11 / 2) * n`. -/
theorem sum_dyadicBucket_gt_of_minEntropy {n kMin L : Nat} (hn : 1 ≤ n)
    (D : Dist (Fin n → Bool)) (hmin : HasMinEntropy D kMin) (h58 : 5 * n ≤ 8 * kMin)
    (x : Fin n → Bool) (hxpos : 0 < D.p x)
    (hnorare : ∀ k : Fin n, dyadicRho ^ L ≤ prefixCondProb D k x) :
    (11 : ℚ) / 2 * (n : ℚ) < ∑ k : Fin n, (dyadicBucket L (prefixCondProb D k x) : ℚ) := by
  let b : Fin n → Nat := fun k => dyadicBucket L (prefixCondProb D k x)
  let S : Nat := ∑ k : Fin n, (b k + 1)
  have hrho_pos : (0 : ℚ) < dyadicRho := by dsimp [dyadicRho]; norm_num
  have hrho_lt1 : dyadicRho < 1 := by dsimp [dyadicRho]; norm_num
  have hprod_lt : dyadicRho ^ S < D.p x := by
    have hpow : dyadicRho ^ S = ∏ k : Fin n, dyadicRho ^ (b k + 1) := by
      dsimp only [S]
      exact (Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin n)) (fun k => b k + 1) dyadicRho).symm
    rw [hpow, ← (prefixCondProb_pos_chain D x hxpos).2]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine prod_lt_prod_finset Finset.univ hne _ _ (fun k _ => by positivity) (fun k _ => ?_)
    exact dyadicRho_pow_bucket_succ_lt L (hnorare k)
  have hpow8_lt : dyadicRho ^ (8 * S) < dyadicRho ^ (52 * n) := by
    have h1 : (dyadicRho ^ S) ^ 8 < (D.p x) ^ 8 :=
      pow_lt_pow_left₀ hprod_lt (by positivity) (by omega)
    have h2 : (D.p x) ^ 8 ≤ ((1 : ℚ) / 2) ^ (8 * kMin) := by
      have hmx : D.p x ≤ (1 : ℚ) / 2 ^ kMin := hmin x
      have hmx' : D.p x ≤ ((1 : ℚ) / 2) ^ kMin := by simpa [one_div, inv_pow] using hmx
      have h8 := pow_le_pow_left₀ (D.nonneg x) hmx' 8
      rwa [← pow_mul, mul_comm kMin 8] at h8
    have h3 : ((1 : ℚ) / 2) ^ (8 * kMin) ≤ ((1 : ℚ) / 2) ^ (5 * n) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h58
    have h4 : ((1 : ℚ) / 2) ^ (5 * n) ≤ dyadicRho ^ (52 * n) := by
      rw [pow_mul, pow_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ n
      have h5eq : ((1 : ℚ) / 2) ^ 5 = (1 : ℚ) / 32 := by norm_num
      rw [h5eq]
      exact dyadicRho_fifth_le
    have hpow8 : (dyadicRho ^ S) ^ 8 = dyadicRho ^ (8 * S) := by rw [← pow_mul, mul_comm]
    linarith
  have hlt_exp : 52 * n < 8 * S := by
    by_contra hle
    have hge : 8 * S ≤ 52 * n := Nat.le_of_not_lt hle
    have hcmp : dyadicRho ^ (52 * n) ≤ dyadicRho ^ (8 * S) :=
      pow_le_pow_of_le_one (le_of_lt hrho_pos) (le_of_lt hrho_lt1) hge
    linarith
  have hS_eq : S = (∑ k : Fin n, b k) + n := by
    dsimp only [S]
    rw [Finset.sum_add_distrib]
    simp
  have hsum_nat : 44 * n < 8 * ∑ k : Fin n, b k := by omega
  have hsum_q : (44 : ℚ) * (n : ℚ) < (8 : ℚ) * ∑ k : Fin n, (b k : ℚ) := by
    exact_mod_cast hsum_nat
  linarith

end DyadicBucket

section WeightedKWise

private theorem expect_pi_zero_of_coord_zero_m2 {p : Nat} [Fact p.Prime] :
    ∀ (m : Nat) (i₀ : Fin m) (F₀ : ZMod p → ℚ) (F₁ : (Fin m → ZMod p) → ℚ),
      (∑ z : ZMod p, F₀ z = 0) →
      (∀ v z, F₁ (Function.update v i₀ z) = F₁ v) →
      (∑ v : Fin m → ZMod p, F₀ (v i₀) * F₁ v) = 0
  | 0, i₀, _, _, _, _ => Fin.elim0 i₀
  | m + 1, i₀, F₀, F₁, hF0, hF1 => by
      let e : (Fin (m + 1) → ZMod p) ≃ ZMod p × (Fin m → ZMod p) :=
        { toFun := fun v => (v 0, fun j => v j.succ)
          invFun := fun pr => Fin.cons (α := fun _ => ZMod p) pr.1 pr.2
          left_inv := fun v => by
            funext i
            refine Fin.cases (motive := fun i =>
              Fin.cons (α := fun _ => ZMod p) (v 0) (fun j => v j.succ) i = v i)
              rfl (fun _ => rfl) i
          right_inv := fun ⟨x, w⟩ => by
            ext <;> rfl }
      rw [Fintype.sum_equiv e _ (fun pr => F₀ (e.symm pr i₀) * F₁ (e.symm pr))
        (fun v => by rw [e.symm_apply_apply])]
      rw [Fintype.sum_prod_type]
      refine Fin.cases (motive := fun i₀ =>
        (∀ v z, F₁ (Function.update v i₀ z) = F₁ v) →
        ∑ x : ZMod p, ∑ w : Fin m → ZMod p,
          F₀ (Fin.cons (α := fun _ => ZMod p) x w i₀) *
            F₁ (Fin.cons (α := fun _ => ZMod p) x w) = 0) ?_ ?_ i₀ hF1
      · intro hF1'
        have hconst : ∀ (x : ZMod p) (w : Fin m → ZMod p),
            F₁ (Fin.cons (α := fun _ => ZMod p) x w) =
              F₁ (Fin.cons (α := fun _ => ZMod p) 0 w) := fun x w => by
          have hupd : Function.update (Fin.cons (α := fun _ => ZMod p) 0 w) 0 x =
              Fin.cons (α := fun _ => ZMod p) x w := by
            funext i
            refine Fin.cases (motive := fun i =>
              Function.update (Fin.cons (α := fun _ => ZMod p) 0 w) 0 x i =
              Fin.cons (α := fun _ => ZMod p) x w i)
              rfl (fun j => by simp [Function.update, Fin.succ_ne_zero]) i
          rw [← hupd, hF1']
        simp_rw [Fin.cons_zero, hconst]
        have hfac : ∀ x : ZMod p,
            (∑ w : Fin m → ZMod p, F₀ x * F₁ (Fin.cons (α := fun _ => ZMod p) 0 w)) =
            F₀ x * ∑ w : Fin m → ZMod p, F₁ (Fin.cons (α := fun _ => ZMod p) 0 w) := fun x =>
          (Finset.mul_sum _ _ _).symm
        simp_rw [hfac, ← Finset.sum_mul, hF0, zero_mul]
      · intro j₀ hF1'
        refine Finset.sum_eq_zero fun x _ => ?_
        have ih := expect_pi_zero_of_coord_zero_m2 m j₀ F₀
          (fun w => F₁ (Fin.cons (α := fun _ => ZMod p) x w)) hF0
          (fun w z => by
            have hupd : Function.update (Fin.cons (α := fun _ => ZMod p) x w) j₀.succ z =
                Fin.cons (α := fun _ => ZMod p) x (Function.update w j₀ z) := by
              funext i
              refine Fin.cases (motive := fun i =>
                Function.update (Fin.cons (α := fun _ => ZMod p) x w) j₀.succ z i =
                Fin.cons (α := fun _ => ZMod p) x (Function.update w j₀ z) i)
                (by
                  have hne0 : (0 : Fin (m + 1)) ≠ j₀.succ := (Fin.succ_ne_zero j₀).symm
                  simp [Function.update, hne0])
                (fun j => by
                  by_cases hj : j = j₀
                  · subst hj; simp [Function.update]
                  · simp [Function.update, hj, Fin.succ_inj]) i
            rw [← hupd, hF1'])
        simpa using ih

private theorem choose_le_pow_nat_m2 (t r : Nat) : Nat.choose t r ≤ t ^ r := by
  induction t generalizing r with
  | zero => cases r <;> simp
  | succ t' ih =>
      cases r with
      | zero => simp
      | succ r' =>
          rw [Nat.choose_succ_succ]
          have h1 := ih r'
          have h2 := ih (r' + 1)
          have h3 : t' ^ r' * (t' + 1) ≤ (t' + 1) ^ r' * (t' + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ t') r')
          have hpow1 : t' ^ (r' + 1) = t' ^ r' * t' := Nat.pow_succ t' r'
          have hpow2 : (t' + 1) ^ (r' + 1) = (t' + 1) ^ r' * (t' + 1) := Nat.pow_succ (t' + 1) r'
          rw [hpow2]
          nlinarith [h1, h2, h3, hpow1]

private theorem exists_superset_card_eq_fin_m2 {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) {r : Nat} (hle : S.card ≤ r) (hr : r ≤ Fintype.card α) :
    ∃ T : Finset α, S ⊆ T ∧ T.card = r := by
  have hdiff : ∀ d : Nat, ∀ S : Finset α, S.card + d = r → S.card ≤ r → r ≤ Fintype.card α →
      ∃ T : Finset α, S ⊆ T ∧ T.card = r := by
    intro d
    induction d with
    | zero =>
        intro S hsum _ _
        exact ⟨S, Finset.Subset.rfl, by omega⟩
    | succ d ih =>
        intro S hsum _ hcard
        have hlt : S.card < (Finset.univ : Finset α).card := by
          rw [Finset.card_univ]; omega
        have hne : (Finset.univ \ S).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          have := Finset.card_le_card hempty
          omega
        obtain ⟨x, hx⟩ := hne
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        obtain ⟨T, hST, hTcard⟩ := ih (insert x S)
          (by rw [Finset.card_insert_of_notMem hxS]; omega)
          (by rw [Finset.card_insert_of_notMem hxS]; omega) hcard
        exact ⟨T, Finset.Subset.trans (Finset.subset_insert x S) hST, hTcard⟩
  exact hdiff (r - S.card) S (by omega) hle hr

private theorem card_tuples_image_le_m2 {t r : Nat} (hr : 1 ≤ r) :
    ((Finset.univ : Finset (Fin (2 * r) → Fin t)).filter
      (fun τ => (Finset.univ.image τ).card ≤ r)).card ≤ t ^ r * r ^ (2 * r) := by
  by_cases htr : t ≤ r
  · calc
      ((Finset.univ : Finset (Fin (2 * r) → Fin t)).filter
          (fun τ => (Finset.univ.image τ).card ≤ r)).card
          ≤ (Finset.univ : Finset (Fin (2 * r) → Fin t)).card := Finset.card_filter_le _ _
      _ = t ^ (2 * r) := by simp [Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
      _ = t ^ r * t ^ r := by rw [two_mul, Nat.pow_add]
      _ ≤ t ^ r * r ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htr r)
      _ ≤ t ^ r * r ^ (2 * r) := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by omega))
  · have hrt : r ≤ t := by omega
    let families : Finset (Finset (Fin t)) := Finset.powersetCard r Finset.univ
    have hsub :
        (Finset.univ : Finset (Fin (2 * r) → Fin t)).filter
          (fun τ => (Finset.univ.image τ).card ≤ r) ⊆
        families.biUnion (fun T => Finset.univ.filter (fun τ : Fin (2 * r) → Fin t => ∀ j, τ j ∈ T)) := by
      intro τ hτ
      have hcard : (Finset.univ.image τ).card ≤ r := (Finset.mem_filter.mp hτ).2
      obtain ⟨T, hsubT, hTcard⟩ := exists_superset_card_eq_fin_m2 (Finset.univ.image τ) hcard
        (by simpa using hrt)
      refine Finset.mem_biUnion.mpr ⟨T, ?_, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ τ, fun j => ?_⟩
        exact hsubT (Finset.mem_image_of_mem τ (Finset.mem_univ j))
    have hfiber : ∀ T ∈ families,
        (Finset.univ.filter (fun τ : Fin (2 * r) → Fin t => ∀ j, τ j ∈ T)).card ≤ r ^ (2 * r) := by
      intro T hT
      have hTc : T.card = r := (Finset.mem_powersetCard.mp hT).2
      let liftFn : (Fin (2 * r) → T) → (Fin (2 * r) → Fin t) := fun g j => (g j).1
      have hsub_img :
          (Finset.univ.filter (fun τ : Fin (2 * r) → Fin t => ∀ j, τ j ∈ T)) ⊆
          Finset.univ.image liftFn := by
        intro τ hτ
        have hall : ∀ j, τ j ∈ T := (Finset.mem_filter.mp hτ).2
        exact Finset.mem_image.mpr ⟨fun j => ⟨τ j, hall j⟩, Finset.mem_univ _, rfl⟩
      calc
        (Finset.univ.filter (fun τ : Fin (2 * r) → Fin t => ∀ j, τ j ∈ T)).card
            ≤ (Finset.univ.image liftFn).card := Finset.card_le_card hsub_img
        _ ≤ (Finset.univ : Finset (Fin (2 * r) → T)).card := Finset.card_image_le
        _ = r ^ (2 * r) := by simp [Finset.card_univ, Fintype.card_pi, hTc]
    calc
      ((Finset.univ : Finset (Fin (2 * r) → Fin t)).filter
          (fun τ => (Finset.univ.image τ).card ≤ r)).card
          ≤ (families.biUnion
              (fun T => Finset.univ.filter (fun τ : Fin (2 * r) → Fin t => ∀ j, τ j ∈ T))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ T ∈ families,
            (Finset.univ.filter (fun τ : Fin (2 * r) → Fin t => ∀ j, τ j ∈ T)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ families, r ^ (2 * r) := Finset.sum_le_sum fun T hT => hfiber T hT
      _ = families.card * r ^ (2 * r) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = Nat.choose t r * r ^ (2 * r) := by
            simp [families, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ t ^ r * r ^ (2 * r) := Nat.mul_le_mul_right _ (choose_le_pow_nat_m2 t r)

/-- **Weighted `2r`-Wise Independent Moment Concentration Bound:**
For `[Fact p.Prime]`, `1 ≤ r`, `t ≤ p`, `1 ≤ t`, nonnegative bounded bin weights
`0 ≤ w u z ≤ L` (`L > 0`), letting `μTotal = (p : ℚ)⁻¹ * ∑ u z, w u z` be the expected total
weight and `0 < Δ` satisfy `θ ≤ μTotal - t * Δ`, a uniformly random degree-`< 2r` polynomial over
`ZMod p` has probability at most `(t^r * r^(2*r) * L^(2*r)) / (t * Δ)^(2*r)` of yielding sample
weight `≤ θ`. -/
theorem kWise_weighted_low_prob_le {p r t : Nat} [Fact p.Prime] (hr : 1 ≤ r) (ht : t ≤ p)
    (htpos : 1 ≤ t) (w : Fin t → ZMod p → ℚ) {L θ Δ : ℚ} (hLpos : 0 < L)
    (hw : ∀ u z, 0 ≤ w u z ∧ w u z ≤ L) (hΔ : 0 < Δ)
    (hθ : θ ≤ (p : ℚ)⁻¹ * (∑ u : Fin t, ∑ z : ZMod p, w u z) - (t : ℚ) * Δ) :
    probEvent (unifDist (Fin (2 * r) → ZMod p))
      (fun a => decide (∑ u : Fin t, w u (polyEvalZMod a (u.1 : ZMod p)) ≤ θ)) ≤
      ((t : ℚ) ^ r * (r : ℚ) ^ (2 * r) * L ^ (2 * r)) / ((t : ℚ) * Δ) ^ (2 * r) := by
  let U := unifDist (Fin (2 * r) → ZMod p)
  let μu : Fin t → ℚ := fun u => (p : ℚ)⁻¹ * ∑ z : ZMod p, w u z
  let Y : Fin t → (Fin (2 * r) → ZMod p) → ℚ := fun u a =>
    w u (polyEvalZMod a (u.1 : ZMod p)) - μu u
  let Z : (Fin (2 * r) → ZMod p) → ℚ := fun a => ∑ u : Fin t, Y u a
  have hμ_total : ∑ u : Fin t, μu u = (p : ℚ)⁻¹ * ∑ u : Fin t, ∑ z : ZMod p, w u z := by
    simp only [μu, ← Finset.mul_sum]
  have hZ_miss : ∀ a, (∑ u : Fin t, w u (polyEvalZMod a (u.1 : ZMod p)) ≤ θ) →
      ((t : ℚ) * Δ) ^ (2 * r) ≤ (Z a) ^ (2 * r) := by
    intro a ha
    have hZle : Z a ≤ -((t : ℚ) * Δ) := by
      dsimp only [Z, Y]
      rw [Finset.sum_sub_distrib, hμ_total]
      linarith
    have hneg : (t : ℚ) * Δ ≤ -(Z a) := by linarith
    have htq : 0 ≤ (t : ℚ) * Δ := by
      have : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
      exact mul_nonneg this (le_of_lt hΔ)
    calc
      ((t : ℚ) * Δ) ^ (2 * r) ≤ (-(Z a)) ^ (2 * r) := pow_le_pow_left₀ htq hneg (2 * r)
      _ = (Z a) ^ (2 * r) := Even.neg_pow ⟨r, by omega⟩ (Z a)
  have hmarkov : ((t : ℚ) * Δ) ^ (2 * r) *
      probEvent U (fun a => decide (∑ u : Fin t, w u (polyEvalZMod a (u.1 : ZMod p)) ≤ θ)) ≤
      expect U (fun a => (Z a) ^ (2 * r)) := by
    unfold probEvent expect
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : ∑ u : Fin t, w u (polyEvalZMod a (u.1 : ZMod p)) ≤ θ
    · have hd : decide (∑ u : Fin t, w u (polyEvalZMod a (u.1 : ZMod p)) ≤ θ) = true :=
        decide_eq_true ha
      simp only [hd, ↓reduceIte]
      have hpow := hZ_miss a ha
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hpow (U.nonneg a)
    · have hd : decide (∑ u : Fin t, w u (polyEvalZMod a (u.1 : ZMod p)) ≤ θ) = false :=
        decide_eq_false ha
      simp only [hd, Bool.false_eq_true, ↓reduceIte, mul_zero]
      exact mul_nonneg (U.nonneg a) (Even.pow_nonneg ⟨r, by omega⟩ (Z a))
  have hexp_expand : expect U (fun a => (Z a) ^ (2 * r)) =
      ∑ τ : Fin (2 * r) → Fin t, expect U (fun a => ∏ j : Fin (2 * r), Y (τ j) a) := by
    unfold expect
    have hpow : ∀ a, (Z a) ^ (2 * r) = ∑ τ : Fin (2 * r) → Fin t, ∏ j : Fin (2 * r), Y (τ j) a := by
      intro a
      dsimp only [Z]
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl fun τ _ => rfl
    simp_rw [hpow, Finset.mul_sum]
    exact Finset.sum_comm
  have hsingle_zero : ∀ τ : Fin (2 * r) → Fin t,
      (∃ j₀ : Fin (2 * r), ∀ j : Fin (2 * r), j ≠ j₀ → τ j ≠ τ j₀) →
      expect U (fun a => ∏ j : Fin (2 * r), Y (τ j) a) = 0 := by
    intro τ ⟨j₀, hj₀⟩
    let S : Finset (Fin t) := Finset.univ.image τ
    let l : List (Fin t) := S.sort (· ≤ ·)
    have hl_nodup : l.Nodup := S.sort_nodup (· ≤ ·)
    have hl_len : l.length ≤ 2 * r := by
      have hlen : l.length = S.card := S.length_sort (· ≤ ·)
      rw [hlen]
      calc
        S.card ≤ (Finset.univ : Finset (Fin (2 * r))).card := Finset.card_image_le
        _ = 2 * r := by simp
    have hmem_l : ∀ j : Fin (2 * r), τ j ∈ l := fun j =>
      (S.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem τ (Finset.mem_univ j))
    let uFn : Fin l.length → ZMod p := fun i => (l[i].1 : ZMod p)
    have huFn_inj : Function.Injective uFn := by
      intro i₁ i₂ heq
      have h1 : l[i₁].1 < p := lt_of_lt_of_le l[i₁].isLt ht
      have h2 : l[i₂].1 < p := lt_of_lt_of_le l[i₂].isLt ht
      have hv1 : ((l[i₁].1 : ZMod p).val) = l[i₁].1 := ZMod.val_natCast_of_lt h1
      have hv2 : ((l[i₂].1 : ZMod p).val) = l[i₂].1 := ZMod.val_natCast_of_lt h2
      have hval : l[i₁].1 = l[i₂].1 := by
        calc
          l[i₁].1 = (uFn i₁).val := hv1.symm
          _ = (uFn i₂).val := congrArg ZMod.val heq
          _ = l[i₂].1 := hv2
      have hfin : l[i₁] = l[i₂] := Fin.ext hval
      exact Fin.ext (hl_nodup.getElem_inj_iff.mp hfin)
    have hidx : ∀ j : Fin (2 * r), ∃ i : Fin l.length, l[i] = τ j := fun j => by
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (hmem_l j)
      exact ⟨⟨i, hi⟩, heq⟩
    choose idx hidx_eq using hidx
    let i₀ : Fin l.length := idx j₀
    have hi₀_ne : ∀ j : Fin (2 * r), j ≠ j₀ → idx j ≠ i₀ := by
      intro j hne heq
      apply hj₀ j hne
      rw [← hidx_eq j, ← hidx_eq j₀, heq]
    let F₀ : ZMod p → ℚ := fun z => w (τ j₀) z - μu (τ j₀)
    let F₁ : (Fin l.length → ZMod p) → ℚ := fun v =>
      ∏ j ∈ Finset.univ.erase j₀, (w (τ j) (v (idx j)) - μu (τ j))
    have hF0_zero : ∑ z : ZMod p, F₀ z = 0 := by
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      simp only [F₀, μu, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ZMod.card p, nsmul_eq_mul]
      field_simp [hp_ne]
      ring
    have hF1_upd : ∀ v z, F₁ (Function.update v i₀ z) = F₁ v := by
      intro v z
      dsimp only [F₁]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne (hi₀_ne j hne)]
    have hsplit_prod : ∀ a : Fin (2 * r) → ZMod p,
        (∏ j : Fin (2 * r), Y (τ j) a) =
          F₀ (polyEvalZMod a (uFn i₀)) *
            ∏ j ∈ Finset.univ.erase j₀,
              (w (τ j) (polyEvalZMod a (uFn (idx j))) - μu (τ j)) := by
      intro a
      rw [← Finset.mul_prod_erase Finset.univ (fun j => Y (τ j) a) (Finset.mem_univ j₀)]
      have hY_eq : ∀ j : Fin (2 * r),
          Y (τ j) a = w (τ j) (polyEvalZMod a (uFn (idx j))) - μu (τ j) := fun j => by
        dsimp only [Y, uFn]
        rw [hidx_eq j]
      rw [hY_eq j₀]
      congr 1
      refine Finset.prod_congr rfl fun j _ => hY_eq j
    have hunif := kWisePolyHash_uniform_on_tuples hl_len uFn huFn_inj
    have hexp_eq : expect U (fun a => ∏ j : Fin (2 * r), Y (τ j) a) =
        expect (unifDist (Fin l.length → ZMod p)) (fun v => F₀ (v i₀) * F₁ v) := by
      rw [← hunif, expect_mapDist]
      unfold expect
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [hsplit_prod a]
    rw [hexp_eq]
    unfold expect
    simp_rw [unifDist_apply, ← Finset.mul_sum]
    rw [expect_pi_zero_of_coord_zero_m2 l.length i₀ F₀ F₁ hF0_zero hF1_upd, mul_zero]
  have hY_abs_le : ∀ u a, |Y u a| ≤ L := fun u a => by
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hμ0 : 0 ≤ μu u := by
      dsimp only [μu]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hp_pos))
        (Finset.sum_nonneg fun z _ => (hw u z).1)
    have hμL : μu u ≤ L := by
      dsimp only [μu]
      have hsum : ∑ _z : ZMod p, w u _z ≤ ∑ _z : ZMod p, L :=
        Finset.sum_le_sum fun z _ => (hw u z).2
      have hcard : (∑ _z : ZMod p, L) = (p : ℚ) * L := by
        simp [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul]
      calc
        (p : ℚ)⁻¹ * ∑ z : ZMod p, w u z ≤ (p : ℚ)⁻¹ * ((p : ℚ) * L) :=
          mul_le_mul_of_nonneg_left (hsum.trans_eq hcard) (inv_nonneg.mpr (le_of_lt hp_pos))
        _ = L := by field_simp [ne_of_gt hp_pos]
    have hw_bounds := hw u (polyEvalZMod a (u.1 : ZMod p))
    exact abs_le.mpr ⟨by linarith [hw_bounds.1, hμL], by linarith [hw_bounds.2, hμ0]⟩
  have habs_prod : ∀ (s : Finset (Fin (2 * r))) (g : Fin (2 * r) → ℚ),
      (∀ j ∈ s, |g j| ≤ L) → |∏ j ∈ s, g j| ≤ L ^ s.card := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ', abs_mul]
        have ha1 := hg a (Finset.mem_insert_self a s)
        have hs1 := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
        exact mul_le_mul ha1 hs1 (abs_nonneg _) (le_of_lt hLpos)
  have hterm_le_L : ∀ τ : Fin (2 * r) → Fin t,
      expect U (fun a => ∏ j : Fin (2 * r), Y (τ j) a) ≤ L ^ (2 * r) := fun τ => by
    unfold expect
    calc
      ∑ a : Fin (2 * r) → ZMod p, U.p a * ∏ j : Fin (2 * r), Y (τ j) a
          ≤ ∑ a : Fin (2 * r) → ZMod p, U.p a * L ^ (2 * r) := by
            refine Finset.sum_le_sum fun a _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (U.nonneg a)
            have habs : |∏ j : Fin (2 * r), Y (τ j) a| ≤ L ^ (2 * r) := by
              simpa [Finset.card_univ, Fintype.card_fin] using
                habs_prod Finset.univ (fun j => Y (τ j) a) (fun j _ => hY_abs_le (τ j) a)
            exact (abs_le.mp habs).2
      _ = L ^ (2 * r) := by rw [← Finset.sum_mul, U.sum_one, one_mul]
  have hnosingle_card : ∀ τ : Fin (2 * r) → Fin t,
      (¬ ∃ j₀ : Fin (2 * r), ∀ j : Fin (2 * r), j ≠ j₀ → τ j ≠ τ j₀) →
      (Finset.univ.image τ).card ≤ r := by
    intro τ hno
    have h2 : ∀ x ∈ Finset.univ.image τ,
        2 ≤ (Finset.univ.filter (fun j : Fin (2 * r) => τ j = x)).card := by
      intro x hx
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx
      have hne : ∃ j₂ : Fin (2 * r), j₂ ≠ j₁ ∧ τ j₂ = τ j₁ := by
        by_contra hall
        push Not at hall
        exact hno ⟨j₁, hall⟩
      obtain ⟨j₂, hne, heq⟩ := hne
      have hsub : {j₁, j₂} ⊆ Finset.univ.filter (fun j : Fin (2 * r) => τ j = τ j₁) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp
        · rw [Finset.mem_singleton.mp hj']
          simp [heq]
      calc
        2 = ({j₁, j₂} : Finset (Fin (2 * r))).card := (Finset.card_pair hne.symm).symm
        _ ≤ (Finset.univ.filter (fun j : Fin (2 * r) => τ j = τ j₁)).card :=
            Finset.card_le_card hsub
    have hsum_fibers : (∑ x ∈ Finset.univ.image τ,
        (Finset.univ.filter (fun j : Fin (2 * r) => τ j = x)).card) = 2 * r := by
      have h := Finset.card_eq_sum_card_fiberwise (f := τ)
        (s := (Finset.univ : Finset (Fin (2 * r))))
        (t := Finset.univ.image τ)
        (fun j _ => Finset.mem_image_of_mem τ (Finset.mem_univ j))
      simpa using h.symm
    have hmul2 : 2 * (Finset.univ.image τ).card ≤ 2 * r := by
      calc
        2 * (Finset.univ.image τ).card
            = ∑ _x ∈ Finset.univ.image τ, 2 := by simp [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ x ∈ Finset.univ.image τ,
              (Finset.univ.filter (fun j : Fin (2 * r) => τ j = x)).card :=
            Finset.sum_le_sum h2
        _ = 2 * r := hsum_fibers
    omega
  have hexp_bound : expect U (fun a => (Z a) ^ (2 * r)) ≤
      (t : ℚ) ^ r * (r : ℚ) ^ (2 * r) * L ^ (2 * r) := by
    rw [hexp_expand]
    let bad := (Finset.univ : Finset (Fin (2 * r) → Fin t)).filter
      (fun τ => (Finset.univ.image τ).card ≤ r)
    calc
      ∑ τ : Fin (2 * r) → Fin t, expect U (fun a => ∏ j : Fin (2 * r), Y (τ j) a)
          ≤ ∑ τ : Fin (2 * r) → Fin t, if τ ∈ bad then L ^ (2 * r) else 0 := by
            refine Finset.sum_le_sum fun τ _ => ?_
            by_cases hs : ∃ j₀, ∀ j, j ≠ j₀ → τ j ≠ τ j₀
            · rw [hsingle_zero τ hs]
              split_ifs <;> positivity
            · have hbad : τ ∈ bad :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hnosingle_card τ hs⟩
              simp only [hbad, ↓reduceIte]
              exact hterm_le_L τ
      _ = (bad.card : ℚ) * L ^ (2 * r) := by
            rw [← Finset.sum_filter]
            simp [bad, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((t : ℚ) ^ r * (r : ℚ) ^ (2 * r)) * L ^ (2 * r) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast card_tuples_image_le_m2 (t := t) (r := r) hr
  have hden_pos : (0 : ℚ) < ((t : ℚ) * Δ) ^ (2 * r) := by
    have htq : (0 : ℚ) < (t : ℚ) := by exact_mod_cast htpos
    positivity
  exact (le_div_iff₀' hden_pos).mpr (le_trans hmarkov hexp_bound)

end WeightedKWise

section Subsampling

/-- Linear bijection `(Fin t × ZMod p) ≃ Fin (t * p)` partitioning the `t * p` source bits into
`t` equal-sized bins of width `p`. -/
def blockIndexEquiv (t p : Nat) (hp : 0 < p) : (Fin t × ZMod p) ≃ Fin (t * p) where
  toFun uz := ⟨uz.1.1 * p + uz.2.val, by
    have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    have hz : uz.2.val < p := ZMod.val_lt uz.2
    have hu : uz.1.1 + 1 ≤ t := uz.1.isLt
    calc
      uz.1.1 * p + uz.2.val < uz.1.1 * p + p := Nat.add_lt_add_left hz _
      _ = (uz.1.1 + 1) * p := by ring
      _ ≤ t * p := Nat.mul_le_mul_right p hu⟩
  invFun k :=
    (⟨k.1 / p, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm t p))⟩,
      (k.1 % p : ZMod p))
  left_inv uz := by
    have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    have hz : uz.2.val < p := ZMod.val_lt uz.2
    have hdiv : (uz.1.1 * p + uz.2.val) / p = uz.1.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hz, add_zero]
    have hmod : (uz.1.1 * p + uz.2.val) % p = uz.2.val := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hz]
    ext
    · exact hdiv
    · simp [hmod, ZMod.natCast_zmod_val]
  right_inv k := by
    have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    have hmod : k.1 % p < p := Nat.mod_lt k.1 hp
    ext
    simp only [ZMod.val_natCast_of_lt hmod]
    exact Nat.div_add_mod' k.1 p

/-- Subsample `t` coordinates from `x : Fin (t * p) → Bool` using degree-`< 2r` polynomial
evaluation across the `t` bins. -/
def subsampleBits {t p r : Nat} (hp : 0 < p) (a : Fin (2 * r) → ZMod p)
    (x : Fin (t * p) → Bool) : Fin t → Bool :=
  fun u => x (blockIndexEquiv t p hp (u, polyEvalZMod a (u.1 : ZMod p)))

/-- Exact pushforward distribution of `subsampleBits` under source `D`. -/
def subsampleDist {t p r : Nat} (hp : 0 < p) (D : Dist (Fin (t * p) → Bool))
    (a : Fin (2 * r) → ZMod p) : Dist (Fin t → Bool) :=
  mapDist (subsampleBits hp a) D

/-- Moment error bound for `2r`-wise bin subsampling with `15/16`-bucket truncation `L`. -/
def subsampleMomErr (r L t : Nat) : ℚ :=
  ((16 : ℚ) * (r : ℚ) ^ 2 * (L : ℚ) ^ 2 / ((121 : ℚ) * (t : ℚ))) ^ r

/-- **Zuckerman's `2r`-Wise Subsampling Min-Entropy Lemma:**
Let `p` be prime, `1 ≤ r`, `t ≤ p`, `1 ≤ t`, `8 * m₀ ≤ t`, `1 ≤ L`, and `D : Dist (Fin (t * p) → Bool)`
with `HasMinEntropy D kMin` and `5 * (t * p) ≤ 8 * kMin` (`H_∞(D) ≥ (5/8) (t * p)`). For any
threshold `0 < γ < 1`, letting `η = (15/16)^L` (assuming `η ≤ 1/2`), with probability at least
`1 - ((t * p : ℚ) * η + subsampleMomErr r L t) / γ` over `a ~ unifDist (Fin (2 * r) → ZMod p)`,
there exists `D' : Dist (Fin t → Bool)` with `tvDist (subsampleDist hp D a) D' ≤ γ` and
`HasMaxProb D' ((1 / 2) ^ (2 * m₀) / (1 - γ))`. -/
theorem kWise_subsample_minEntropy {p r t m₀ kMin L : Nat} [Fact p.Prime]
    (hr : 1 ≤ r) (ht : t ≤ p) (htpos : 1 ≤ t) (hm₀ : 8 * m₀ ≤ t) (hL : 1 ≤ L)
    (D : Dist (Fin (t * p) → Bool)) (hmin : HasMinEntropy D kMin)
    (h58 : 5 * (t * p) ≤ 8 * kMin) {γ : ℚ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hηhalf : dyadicRho ^ L ≤ 1 / 2) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    let badMass : ℚ := (t * p : ℚ) * dyadicRho ^ L + subsampleMomErr r L t
    probEvent (unifDist (Fin (2 * r) → ZMod p))
      (fun a => by classical exact decide (¬ ∃ D' : Dist (Fin t → Bool),
        tvDist (subsampleDist hp D a) D' ≤ γ ∧
        HasMaxProb D' (((1 : ℚ) / 2) ^ (2 * m₀) / (1 - γ)))) ≤
      badMass / γ := by
  classical
  intro hp badMass
  let e := blockIndexEquiv t p hp
  let coord : (Fin (2 * r) → ZMod p) → Fin t → Fin (t * p) :=
    fun a u => e (u, polyEvalZMod a (u.1 : ZMod p))
  have hcoord_inj : ∀ a, Function.Injective (coord a) := fun a u₁ u₂ heq => by
    have heq' := e.injective heq
    exact (Prod.mk.inj heq').1
  let rareEvent : (Fin (t * p) → Bool) → Bool :=
    fun x => decide (∃ i : Fin (t * p), prefixCondProb D i x < dyadicRho ^ L)
  let lowSumEvent : (Fin (2 * r) → ZMod p) → (Fin (t * p) → Bool) → Bool :=
    fun a x => decide ((∑ u : Fin t,
      (dyadicBucket L (prefixCondProb D (coord a u) x) : ℚ)) ≤ (11 : ℚ) / 4 * (t : ℚ))
  let badPair : (Fin (2 * r) → ZMod p) → (Fin (t * p) → Bool) → Bool :=
    fun a x => rareEvent x || lowSumEvent a x
  let badMassOfA : (Fin (2 * r) → ZMod p) → ℚ := fun a => probEvent D (badPair a)
  have hrare_prob : probEvent D rareEvent ≤ (t * p : ℚ) * dyadicRho ^ L := by
    have hη0 : 0 ≤ dyadicRho ^ L := by dsimp [dyadicRho]; positivity
    simpa [rareEvent, Nat.cast_mul] using probEvent_rarePrefixBit_le D hη0 hηhalf
  have hlow_prob : ∀ x : Fin (t * p) → Bool, 0 < D.p x → rareEvent x = false →
      probEvent (unifDist (Fin (2 * r) → ZMod p)) (fun a => lowSumEvent a x) ≤
        subsampleMomErr r L t := by
    intro x hxpos hnorare
    have hnorare' : ∀ i : Fin (t * p), dyadicRho ^ L ≤ prefixCondProb D i x := by
      intro i
      by_contra hlt
      have hrt : rareEvent x = true := decide_eq_true ⟨i, lt_of_not_ge hlt⟩
      rw [hnorare] at hrt
      cases hrt
    let w : Fin t → ZMod p → ℚ := fun u z =>
      (dyadicBucket L (prefixCondProb D (e (u, z)) x) : ℚ)
    have hLpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
    have hw : ∀ u z, 0 ≤ w u z ∧ w u z ≤ (L : ℚ) := fun u z =>
      ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (dyadicBucket_le L _)⟩
    have hsum_w : (∑ u : Fin t, ∑ z : ZMod p, w u z) =
        ∑ i : Fin (t * p), (dyadicBucket L (prefixCondProb D i x) : ℚ) := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e _ (fun i => (dyadicBucket L (prefixCondProb D i x) : ℚ))
        (fun _ => rfl)
    have htp : 1 ≤ t * p := Nat.mul_pos htpos hp
    have hgt := sum_dyadicBucket_gt_of_minEntropy htp D hmin h58 x hxpos hnorare'
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
    have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
    have hμ : (11 : ℚ) / 4 * (t : ℚ) ≤
        (p : ℚ)⁻¹ * (∑ u : Fin t, ∑ z : ZMod p, w u z) - (t : ℚ) * ((11 : ℚ) / 4) := by
      rw [hsum_w]
      have hgt' : (11 : ℚ) / 2 * ((t : ℚ) * (p : ℚ)) <
          ∑ i : Fin (t * p), (dyadicBucket L (prefixCondProb D i x) : ℚ) := by
        simpa [Nat.cast_mul] using hgt
      have hdiv : (11 : ℚ) / 2 * (t : ℚ) <
          (p : ℚ)⁻¹ * ∑ i : Fin (t * p), (dyadicBucket L (prefixCondProb D i x) : ℚ) := by
        have hmul := mul_lt_mul_of_pos_left hgt' (inv_pos.mpr hp_pos)
        have hlhs : (p : ℚ)⁻¹ * ((11 : ℚ) / 2 * ((t : ℚ) * (p : ℚ))) = (11 : ℚ) / 2 * (t : ℚ) := by
          field_simp [hp_ne]
        linarith
      linarith
    have hmom := kWise_weighted_low_prob_le hr ht htpos w hLpos hw (by norm_num : (0 : ℚ) < 11 / 4) hμ
    have hrhs : (((t : ℚ) ^ r * (r : ℚ) ^ (2 * r) * (L : ℚ) ^ (2 * r)) /
        ((t : ℚ) * (11 / 4)) ^ (2 * r)) = subsampleMomErr r L t := by
      have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [subsampleMomErr]
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      have h16 : (11 / 4 : ℚ) ^ (2 * r) = (121 : ℚ) ^ r / (16 : ℚ) ^ r := by
        rw [pow_mul, show ((11 / 4 : ℚ) ^ 2) = 121 / 16 by norm_num, div_pow]
      have htr2 : (t : ℚ) ^ (2 * r) = (t : ℚ) ^ r * (t : ℚ) ^ r := by
        rw [two_mul, pow_add]
      have hr2 : ((r : ℚ) ^ 2) ^ r = (r : ℚ) ^ (2 * r) := by rw [← pow_mul, mul_comm]
      have hL2 : ((L : ℚ) ^ 2) ^ r = (L : ℚ) ^ (2 * r) := by rw [← pow_mul, mul_comm]
      rw [h16, htr2, hr2, hL2]
      have h16_ne : (16 : ℚ) ^ r ≠ 0 := by positivity
      have h121_ne : (121 : ℚ) ^ r ≠ 0 := by positivity
      have htr_ne : (t : ℚ) ^ r ≠ 0 := pow_ne_zero r ht_ne
      field_simp [htr_ne, h16_ne, h121_ne]
    exact hmom.trans_eq hrhs
  have hexpect_bad : expect (unifDist (Fin (2 * r) → ZMod p)) badMassOfA ≤ badMass := by
    let U := unifDist (Fin (2 * r) → ZMod p)
    have hsplit : ∀ a x, (if badPair a x = true then D.p x else 0) ≤
        (if rareEvent x = true then D.p x else 0) +
        (if rareEvent x = false ∧ lowSumEvent a x = true then D.p x else 0) := by
      intro a x
      dsimp only [badPair]
      by_cases hr_x : rareEvent x = true <;> by_cases hl_ax : lowSumEvent a x = true <;>
        simp [hr_x, hl_ax, D.nonneg x]
    calc
      expect U badMassOfA
          = ∑ a, U.p a * ∑ x, (if badPair a x = true then D.p x else 0) := rfl
      _ ≤ ∑ a, U.p a * ∑ x, ((if rareEvent x = true then D.p x else 0) +
            (if rareEvent x = false ∧ lowSumEvent a x = true then D.p x else 0)) := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hsplit a x) (U.nonneg a)
      _ = (∑ a, U.p a * probEvent D rareEvent) +
            ∑ x, D.p x * (if rareEvent x = false then
              probEvent U (fun a => lowSumEvent a x) else 0) := by
            have h1 : ∀ a, U.p a * ∑ x, ((if rareEvent x = true then D.p x else 0) +
                  (if rareEvent x = false ∧ lowSumEvent a x = true then D.p x else 0)) =
                U.p a * probEvent D rareEvent +
                  ∑ x, (if rareEvent x = false ∧ lowSumEvent a x = true then U.p a * D.p x else 0) := by
              intro a
              dsimp only [probEvent]
              rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hrx : rareEvent x = false <;> by_cases hlx : lowSumEvent a x = true <;>
                simp [hrx, hlx, mul_zero]
            simp_rw [h1, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hrx : rareEvent x = false
            · simp only [hrx, ↓reduceIte, true_and]
              unfold probEvent
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by
                by_cases hl : lowSumEvent a x = true <;> simp [hl, mul_comm]
            · simp [hrx]
      _ ≤ (t * p : ℚ) * dyadicRho ^ L + subsampleMomErr r L t := by
            refine add_le_add ?_ ?_
            · rw [← Finset.sum_mul, U.sum_one, one_mul]
              exact hrare_prob
            · calc
                ∑ x, D.p x * (if rareEvent x = false then
                    probEvent U (fun a => lowSumEvent a x) else 0)
                    ≤ ∑ x, D.p x * subsampleMomErr r L t := by
                      refine Finset.sum_le_sum fun x _ => ?_
                      by_cases hx0 : D.p x = 0
                      · simp [hx0]
                      · have hxpos : 0 < D.p x := lt_of_le_of_ne (D.nonneg x) (Ne.symm hx0)
                        by_cases hrx : rareEvent x = false
                        · simp only [hrx, ↓reduceIte]
                          exact mul_le_mul_of_nonneg_left (hlow_prob x hxpos hrx) (D.nonneg x)
                        · simp only [Bool.eq_true_of_not_eq_false hrx, Bool.true_eq_false,
                            ↓reduceIte, mul_zero]
                          have hmom0 : 0 ≤ subsampleMomErr r L t := by
                            dsimp [subsampleMomErr]; positivity
                          exact mul_nonneg (D.nonneg x) hmom0
                _ = subsampleMomErr r L t := by rw [← Finset.sum_mul, D.sum_one, one_mul]
  have hgood_witness : ∀ a, badMassOfA a ≤ γ →
      ∃ D' : Dist (Fin t → Bool),
        tvDist (subsampleDist hp D a) D' ≤ γ ∧
        HasMaxProb D' (((1 : ℚ) / 2) ^ (2 * m₀) / (1 - γ)) := by
    intro a ha_le
    let G : (Fin (t * p) → Bool) → Bool := fun x => !badPair a x
    have hprobG_comp : probEvent D (fun x => !G x) = badMassOfA a := by
      dsimp only [G, badMassOfA, probEvent]
      refine Finset.sum_congr rfl fun x _ => by simp
    have hprobG : 1 - γ ≤ probEvent D G := by
      have hc := probEvent_compl D G
      rw [hprobG_comp] at hc
      linarith
    have hposG : 0 < probEvent D G := lt_of_lt_of_le (sub_pos.mpr hγ1) hprobG
    let Xgood := condDist D G hposG
    let D' := subsampleDist hp Xgood a
    refine ⟨D', ?_, ?_⟩
    · calc
        tvDist (subsampleDist hp D a) (subsampleDist hp Xgood a)
            ≤ tvDist D Xgood := tvDist_mapDist_le (subsampleBits hp a) D Xgood
        _ = probEvent D (fun x => !G x) := tvDist_self_condDist D G hposG
        _ = badMassOfA a := hprobG_comp
        _ ≤ γ := ha_le
    · intro z
      let S : Finset (Fin (t * p)) := Finset.univ.image (coord a)
      let zFull : Fin (t * p) → Bool := fun i =>
        if h : ∃ u : Fin t, coord a u = i then z (Classical.choose h) else false
      have hzFull : ∀ u : Fin t, zFull (coord a u) = z u := fun u => by
        have hex : ∃ u' : Fin t, coord a u' = coord a u := ⟨u, rfl⟩
        simp only [zFull, hex, ↓reduceDIte]
        have hch := Classical.choose_spec hex
        rw [hcoord_inj a hch]
      have hbad_prod : ∀ x, G x = true →
          ∏ i ∈ S, prefixCondProb D i x ≤ ((1 : ℚ) / 2) ^ (2 * m₀) := by
        intro x hGx
        have hnotbad : badPair a x = false := by simpa [G] using hGx
        have hnotlow : lowSumEvent a x = false := by
          dsimp only [badPair] at hnotbad
          cases hr_x : rareEvent x <;> cases hl_x : lowSumEvent a x <;> simp [hr_x, hl_x] at hnotbad ⊢
        have hgt_sum : (11 : ℚ) / 4 * (t : ℚ) <
            ∑ u : Fin t, (dyadicBucket L (prefixCondProb D (coord a u) x) : ℚ) := by
          by_contra hle
          have : lowSumEvent a x = true := decide_eq_true (not_lt.mp hle)
          rw [hnotlow] at this
          cases this
        have hsum_m0 : 22 * m₀ ≤ ∑ u : Fin t, dyadicBucket L (prefixCondProb D (coord a u) x) := by
          have h1 : (22 * m₀ : ℚ) ≤ (11 : ℚ) / 4 * (t : ℚ) := by
            have hm0q : (8 : ℚ) * (m₀ : ℚ) ≤ (t : ℚ) := by exact_mod_cast hm₀
            linarith
          have h2 : (22 * m₀ : ℚ) <
              ∑ u : Fin t, (dyadicBucket L (prefixCondProb D (coord a u) x) : ℚ) :=
            lt_of_le_of_lt h1 hgt_sum
          exact Nat.le_of_lt (by exact_mod_cast h2)
        have hprod_S : (∏ i ∈ S, prefixCondProb D i x) =
            ∏ u : Fin t, prefixCondProb D (coord a u) x := by
          rw [Finset.prod_image (fun u₁ _ u₂ _ h => hcoord_inj a h)]
        rw [hprod_S]
        calc
          ∏ u : Fin t, prefixCondProb D (coord a u) x
              ≤ ∏ u : Fin t, dyadicRho ^ dyadicBucket L (prefixCondProb D (coord a u) x) :=
                prod_le_prod_finset Finset.univ _ _ (fun u _ => prefixCondProb_nonneg D _ x)
                  (fun u _ => le_dyadicRho_pow_bucket L (prefixCondProb_le_one D _ x))
          _ = dyadicRho ^ (∑ u : Fin t, dyadicBucket L (prefixCondProb D (coord a u) x)) :=
                Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ dyadicRho ^ (22 * m₀) := by
                refine pow_le_pow_of_le_one (by dsimp [dyadicRho]; norm_num)
                  (by dsimp [dyadicRho]; norm_num) hsum_m0
          _ = (dyadicRho ^ 11) ^ (2 * m₀) := by rw [← pow_mul, show 11 * (2 * m₀) = 22 * m₀ by ring]
          _ ≤ ((1 : ℚ) / 2) ^ (2 * m₀) := pow_le_pow_left₀ (by dsimp [dyadicRho]; positivity)
                dyadicRho_half_le (2 * m₀)
      have hsum_num : (∑ x : Fin (t * p) → Bool,
            if subsampleBits hp a x = z ∧ G x = true then D.p x else 0) ≤
          ((1 : ℚ) / 2) ^ (2 * m₀) := by
        calc
          (∑ x : Fin (t * p) → Bool,
              if subsampleBits hp a x = z ∧ G x = true then D.p x else 0)
              ≤ ∑ x : Fin (t * p) → Bool,
                  if (∀ i ∈ S, x i = zFull i) ∧
                      ∏ i ∈ S, prefixCondProb D i x ≤ ((1 : ℚ) / 2) ^ (2 * m₀)
                  then D.p x else 0 := by
                refine Finset.sum_le_sum fun x _ => ?_
                by_cases hcond : subsampleBits hp a x = z ∧ G x = true
                · have hmatch : ∀ i ∈ S, x i = zFull i := fun i hi => by
                    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
                    rw [hzFull u]
                    exact congrFun hcond.1 u
                  have hprod := hbad_prod x hcond.2
                  simp only [hcond.1, hcond.2, eq_true hmatch, eq_true hprod, and_self,
                    ↓reduceIte, le_rfl]
                · simp only [eq_false hcond, ↓reduceIte]
                  split_ifs
                  · exact D.nonneg x
                  · exact le_rfl
          _ ≤ ((1 : ℚ) / 2) ^ (2 * m₀) :=
              prefix_product_restrict_prob_le D S zFull (by positivity)
      calc
        D'.p z = (∑ x, if subsampleBits hp a x = z then Xgood.p x else 0) := rfl
        _ = (∑ x, if subsampleBits hp a x = z ∧ G x = true then D.p x else 0) / probEvent D G := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [Xgood, condDist]
              by_cases hs : subsampleBits hp a x = z <;> by_cases hg : G x = true <;>
                simp [hs, hg]
        _ ≤ ((1 : ℚ) / 2) ^ (2 * m₀) / probEvent D G :=
              div_le_div_of_nonneg_right hsum_num (le_of_lt hposG)
        _ ≤ ((1 : ℚ) / 2) ^ (2 * m₀) / (1 - γ) :=
              div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hγ1) hprobG
  have hmarkov : γ * probEvent (unifDist (Fin (2 * r) → ZMod p)) (fun a => decide (γ ≤ badMassOfA a)) ≤
      expect (unifDist (Fin (2 * r) → ZMod p)) badMassOfA :=
    markov_probEvent (unifDist (Fin (2 * r) → ZMod p)) badMassOfA
      (fun a => probEvent_nonneg D (badPair a))
  have hsub : probEvent (unifDist (Fin (2 * r) → ZMod p))
      (fun a => decide (¬ ∃ D' : Dist (Fin t → Bool),
        tvDist (subsampleDist hp D a) D' ≤ γ ∧
        HasMaxProb D' (((1 : ℚ) / 2) ^ (2 * m₀) / (1 - γ)))) ≤
      probEvent (unifDist (Fin (2 * r) → ZMod p)) (fun a => decide (γ ≤ badMassOfA a)) := by
    refine probEvent_mono _ fun a ha => ?_
    have hnot : ¬ ∃ D', tvDist (subsampleDist hp D a) D' ≤ γ ∧
        HasMaxProb D' (((1 : ℚ) / 2) ^ (2 * m₀) / (1 - γ)) := by
      simpa using ha
    refine decide_eq_true ?_
    by_contra hlt
    exact hnot (hgood_witness a (le_of_lt (not_le.mp hlt)))
  have hdiv := (le_div_iff₀' hγ0).mpr (le_trans hmarkov hexpect_bad)
  exact le_trans hsub hdiv

/-- **Subsampled Toeplitz Extraction Lemma:** combining `kWise_subsample_minEntropy` with
`toeplitzHash_lhl`, whenever `tvDist (subsampleDist hp D a) D' ≤ γ` with
`HasMaxProb D' ((1/2)^(2*m₀) / (1 - γ))` (`γ ≤ 1/2`), `(h₀, toeplitzHash h₀ (subsample D a))`
is `(γ + (1/2)^(m₀ / 2))`-close to uniform. -/
theorem kWise_subsample_toeplitz_lhl {t p r m₀ : Nat} (hp : 0 < p)
    (D : Dist (Fin (t * p) → Bool)) (a : Fin (2 * r) → ZMod p)
    (D' : Dist (Fin t → Bool)) {γ : ℚ} (hγ : tvDist (subsampleDist hp D a) D' ≤ γ)
    (hγhalf : γ ≤ 1 / 2) (hmax : HasMaxProb D' (((1 : ℚ) / 2) ^ (2 * m₀) / (1 - γ))) :
    tvDist (lhlJointDist (toeplitzHash (m := m₀) (n := t)) (subsampleDist hp D a))
      (unifDist (((Fin (m₀ + t) → Bool) × (Fin m₀ → Bool)) × (Fin m₀ → Bool))) ≤
      γ + ((1 : ℚ) / 2) ^ (m₀ / 2) := by
  let S := subsampleDist hp D a
  let SeedT := (Fin (m₀ + t) → Bool) × (Fin m₀ → Bool)
  let OutT := Fin m₀ → Bool
  have hdpi : tvDist (lhlJointDist (toeplitzHash (m := m₀) (n := t)) S)
      (lhlJointDist (toeplitzHash (m := m₀) (n := t)) D') ≤ tvDist S D' := by
    unfold lhlJointDist
    calc
      tvDist (mapDist (fun sx : SeedT × (Fin t → Bool) => (sx.1, toeplitzHash sx.1 sx.2))
          (prodDist (unifDist SeedT) S))
          (mapDist (fun sx : SeedT × (Fin t → Bool) => (sx.1, toeplitzHash sx.1 sx.2))
          (prodDist (unifDist SeedT) D'))
          ≤ tvDist (prodDist (unifDist SeedT) S) (prodDist (unifDist SeedT) D') :=
            tvDist_mapDist_le _ _ _
      _ ≤ tvDist (unifDist SeedT) (unifDist SeedT) + tvDist S D' :=
            tvDist_prodDist_le _ _ _ _
      _ = tvDist S D' := by rw [tvDist_self, zero_add]
  have hε0 : (0 : ℚ) ≤ ((1 : ℚ) / 2) ^ (m₀ / 2) := by positivity
  have hlhl : tvDist (lhlJointDist (toeplitzHash (m := m₀) (n := t)) D')
      (unifDist (SeedT × OutT)) ≤ ((1 : ℚ) / 2) ^ (m₀ / 2) := by
    refine toeplitzHash_lhl D' hε0 ?_
    have hcol : colProb D' ≤ ((1 : ℚ) / 2) ^ (2 * m₀) / (1 - γ) := colProb_le_maxProb D' hmax
    have h1γ : (1 : ℚ) / 2 ≤ 1 - γ := by linarith
    have hcol' : colProb D' ≤ 2 * ((1 : ℚ) / 2) ^ (2 * m₀) := by
      calc
        colProb D' ≤ ((1 : ℚ) / 2) ^ (2 * m₀) / (1 - γ) := hcol
        _ ≤ ((1 : ℚ) / 2) ^ (2 * m₀) / ((1 : ℚ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) h1γ
        _ = 2 * ((1 : ℚ) / 2) ^ (2 * m₀) := by ring
    have hmul : (2 : ℚ) ^ m₀ * colProb D' ≤ 2 * ((1 : ℚ) / 2) ^ m₀ := by
      calc
        (2 : ℚ) ^ m₀ * colProb D' ≤ (2 : ℚ) ^ m₀ * (2 * ((1 : ℚ) / 2) ^ (2 * m₀)) :=
          mul_le_mul_of_nonneg_left hcol' (by positivity)
        _ = 2 * ((1 : ℚ) / 2) ^ m₀ := by
          rw [Nat.two_mul m₀, pow_add]
          rw [show (2 : ℚ) ^ m₀ * (2 * (((1 : ℚ) / 2) ^ m₀ * ((1 : ℚ) / 2) ^ m₀)) =
              2 * (((2 : ℚ) * ((1 : ℚ) / 2)) ^ m₀ * ((1 : ℚ) / 2) ^ m₀) by rw [mul_pow]; ring]
          norm_num
    have hsq : 4 * (((1 : ℚ) / 2) ^ (m₀ / 2)) ^ 2 ≥ 2 * ((1 : ℚ) / 2) ^ m₀ := by
      rw [← pow_mul]
      have hle : (m₀ / 2) * 2 ≤ m₀ := Nat.div_mul_le_self m₀ 2
      have hge_pow : ((1 : ℚ) / 2) ^ m₀ ≤ ((1 : ℚ) / 2) ^ ((m₀ / 2) * 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      have h2le4 : 2 * ((1 : ℚ) / 2) ^ m₀ ≤ 4 * ((1 : ℚ) / 2) ^ m₀ := by
        have hpos_p : (0 : ℚ) ≤ ((1 : ℚ) / 2) ^ m₀ := by positivity
        linarith
      linarith
    exact le_trans hmul hsq
  calc
    tvDist (lhlJointDist (toeplitzHash (m := m₀) (n := t)) S) (unifDist (SeedT × OutT))
        ≤ tvDist (lhlJointDist (toeplitzHash (m := m₀) (n := t)) S)
            (lhlJointDist (toeplitzHash (m := m₀) (n := t)) D') +
          tvDist (lhlJointDist (toeplitzHash (m := m₀) (n := t)) D')
            (unifDist (SeedT × OutT)) := tvDist_triangle _ _ _
    _ ≤ tvDist S D' + ((1 : ℚ) / 2) ^ (m₀ / 2) := add_le_add hdpi hlhl
    _ ≤ γ + ((1 : ℚ) / 2) ^ (m₀ / 2) := add_le_add hγ le_rfl

end Subsampling

/-! ## Section 2: Nisan–Zuckerman Block-Source Extractor & Bit-Vector Splitting -/

section BlockExtractor

/-- Toeplitz extractor seed type `(Fin (m₀ + t) → Bool) × (Fin m₀ → Bool)`. -/
abbrev ToeplitzSeed (m₀ t : Nat) : Type := (Fin (m₀ + t) → Bool) × (Fin m₀ → Bool)

/-- Polynomial subsampler seeds for `r` blocks (`2 * rMom`-wise independent over `ZMod p`). -/
abbrev PolySeeds (p rMom r : Nat) : Type := Fin r → Fin (2 * rMom) → ZMod p

/-- Bit-encoded polynomial subsampler seeds (`kp` bits per `ZMod p` coefficient). -/
abbrev BitPolySeeds (kp rMom r : Nat) : Type := Fin r → Fin (2 * rMom) → Fin kp → Bool

/-- Algebraic Nisan–Zuckerman block-source extractor taking `x : Fin (t * p) → Bool` and seed
`(h₀, ws) : ToeplitzSeed m₀ t × PolySeeds p rMom r`, outputting `r * m₀` bits as `Fin r → Fin m₀ → Bool`. -/
def nzBlockExtAlg {t p rMom r m₀ : Nat} (hp : 0 < p)
    (x : Fin (t * p) → Bool) (seed : ToeplitzSeed m₀ t × PolySeeds p rMom r) :
    Fin r → Fin m₀ → Bool :=
  fun l => toeplitzHash seed.1 (subsampleBits hp (seed.2 l) x)

/-- Total-variation distance bound per block step of `nzBlockExtAlgStrong_tvDist`. -/
def nzBlockStepErr (p rMom t m₀ L : Nat) (γ δ₂ : ℚ) : ℚ :=
  δ₂ + ((t * p : ℚ) * dyadicRho ^ L + subsampleMomErr rMom L t) / γ +
    γ + ((1 : ℚ) / 2) ^ (m₀ / 2)

private theorem nzBlockStepErr_nonneg {p rMom t m₀ L : Nat} {γ δ₂ : ℚ}
    (hγ0 : 0 < γ) (hδ₂0 : 0 < δ₂) :
    0 ≤ nzBlockStepErr p rMom t m₀ L γ δ₂ := by
  dsimp [nzBlockStepErr, subsampleMomErr, dyadicRho]
  positivity

private theorem prodDist_unif_left_map {σ α β : Type} [Fintype σ] [Fintype α] [Fintype β]
    [DecidableEq σ] [DecidableEq β] (U : Dist σ) (f : α → β) (D : Dist α) :
    mapDist (fun pr : α × σ => (pr.2, f pr.1)) (prodDist D U) =
      prodDist U (mapDist f D) := by
  ext ⟨s, b⟩
  dsimp only [mapDist, prodDist]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : α, (∑ s' : σ, if (s', f a) = (s, b) then D.p a * U.p s' else 0) =
      if f a = b then D.p a * U.p s else 0 := fun a => by
    by_cases hf : f a = b
    · simp only [hf, ↓reduceIte]
      have h2 : ∀ s' : σ,
          (if (s', b) = (s, b) then D.p a * U.p s' else 0) =
          if s' = s then D.p a * U.p s else 0 := fun s' => by
        by_cases hs : s' = s
        · subst hs; simp
        · simp [hs]
      simp_rw [h2, Finset.sum_ite_eq']
      simp
    · simp only [eq_false hf, ↓reduceIte]
      exact Finset.sum_eq_zero fun s' _ =>
        by simp only [show (s', f a) ≠ (s, b) from fun (h : (s', f a) = (s, b)) =>
          hf (congrArg Prod.snd h), ↓reduceIte]
  simp_rw [h1]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

private abbrev NZSeed (p rMom r t m₀ : Nat) : Type := ToeplitzSeed m₀ t × PolySeeds p rMom r
private abbrev NZOut (r m₀ : Nat) : Type := Fin r → Fin m₀ → Bool
private abbrev NZPoly (p rMom : Nat) : Type := Fin (2 * rMom) → ZMod p
private abbrev NZOut1 (m₀ : Nat) : Type := Fin m₀ → Bool
private abbrev NZSamp (p rMom r t m₀ : Nat) : Type :=
  (Fin (t * p) → Bool) × NZSeed p rMom r t m₀ × NZOut r m₀
private abbrev NZTailSeed (p rMom r m₀ : Nat) : Type := PolySeeds p rMom r × NZOut r m₀
private abbrev NZSeedExt (p rMom r t m₀ : Nat) : Type :=
  NZTailSeed p rMom r m₀ × NZPoly p rMom × ToeplitzSeed m₀ t × NZOut1 m₀
private abbrev NZFull (p rMom r t m₀ : Nat) : Type :=
  NZTailSeed p rMom r m₀ × NZPoly p rMom × (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × NZOut1 m₀)

open Classical in
/-- **Strong Algebraic Block-Source Extraction Theorem:**
If `D : Dist (Fin (t * p) → Bool)` has `HasMinEntropy D kMin` with enough margin to absorb
revealing `r` sub-blocks of size `t` plus leakage `δ₂` (`2^(kSub + r*t) / δ₂ ≤ 2^kMin` with
`5 * (t * p) ≤ 8 * kSub`), then `(seed, nzBlockExtAlg hp x seed)` is within `r * nzBlockStepErr`
of uniform. -/
theorem nzBlockExtAlgStrong_tvDist {p rMom r t m₀ kMin kSub L : Nat} [Fact p.Prime]
    (hrm : 1 ≤ rMom) (ht : t ≤ p) (htpos : 1 ≤ t) (hm₀ : 8 * m₀ ≤ t) (hL : 1 ≤ L)
    (D : Dist (Fin (t * p) → Bool)) (hmin : HasMinEntropy D kMin)
    (h58 : 5 * (t * p) ≤ 8 * kSub) (hkMargin : kSub + r * t ≤ kMin)
    {γ δ₂ : ℚ} (hγ0 : 0 < γ) (hγhalf : γ ≤ 1 / 2)
    (hδ₂0 : 0 < δ₂) (hδ₂pow : ((1 : ℚ) / 2) ^ (kMin - (kSub + r * t)) ≤ δ₂)
    (hηhalf : dyadicRho ^ L ≤ 1 / 2) :
    tvDist
      (mapDist (fun xs : (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × PolySeeds p rMom r) =>
          (xs.2, nzBlockExtAlg (Fact.out : p.Prime).pos xs.1 xs.2))
        (prodDist D (unifDist (ToeplitzSeed m₀ t × PolySeeds p rMom r))))
      (unifDist ((ToeplitzSeed m₀ t × PolySeeds p rMom r) × (Fin r → Fin m₀ → Bool))) ≤
      (r : ℚ) * nzBlockStepErr p rMom t m₀ L γ δ₂ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let baseDist : Dist (NZSamp p rMom r t m₀) :=
    prodDist D (prodDist (unifDist (NZSeed p rMom r t m₀)) (unifDist (NZOut r m₀)))
  let hybridMap : Nat → NZSamp p rMom r t m₀ → NZSeed p rMom r t m₀ × NZOut r m₀ := fun k xsou =>
    (xsou.2.1, fun l : Fin r => if l.1 < k then nzBlockExtAlg hp xsou.1 xsou.2.1 l else xsou.2.2 l)
  let hybridDist : Nat → Dist (NZSeed p rMom r t m₀ × NZOut r m₀) :=
    fun k => mapDist (hybridMap k) baseDist
  have hzero : hybridDist 0 = unifDist (NZSeed p rMom r t m₀ × NZOut r m₀) := by
    have hfn : hybridMap 0 = Prod.snd := by
      funext xsou; rfl
    dsimp only [hybridDist]
    rw [hfn]
    change marginalSnd baseDist = unifDist (NZSeed p rMom r t m₀ × NZOut r m₀)
    rw [marginalSnd_prodDist, prodDist_unif]
  have hr_eq : hybridDist r =
      mapDist (fun xs : (Fin (t * p) → Bool) × NZSeed p rMom r t m₀ =>
          (xs.2, nzBlockExtAlg hp xs.1 xs.2))
        (prodDist D (unifDist (NZSeed p rMom r t m₀))) := by
    have hfn : hybridMap r = fun xsou : NZSamp p rMom r t m₀ =>
        (xsou.2.1, nzBlockExtAlg hp xsou.1 xsou.2.1) := by
      funext xsou
      refine Prod.ext rfl ?_
      funext l
      simp [hybridMap, l.isLt]
    dsimp only [hybridDist]
    rw [hfn]
    let dropU : NZSamp p rMom r t m₀ → (Fin (t * p) → Bool) × NZSeed p rMom r t m₀ :=
      fun xsou => (xsou.1, xsou.2.1)
    have hdU : mapDist dropU baseDist = prodDist D (unifDist (NZSeed p rMom r t m₀)) := by
      ext xs
      dsimp only [dropU, baseDist, mapDist, prodDist]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x' : Fin (t * p) → Bool,
          (∑ su : NZSeed p rMom r t m₀ × NZOut r m₀, if (x', su.1) = xs
            then D.p x' * ((unifDist (NZSeed p rMom r t m₀)).p su.1 *
              (unifDist (NZOut r m₀)).p su.2) else 0) =
          if x' = xs.1 then D.p xs.1 * (unifDist (NZSeed p rMom r t m₀)).p xs.2 else 0 := fun x' => by
        rw [Fintype.sum_prod_type]
        by_cases hxx : x' = xs.1
        · subst hxx
          have hs : ∀ s' : NZSeed p rMom r t m₀,
              (∑ u' : NZOut r m₀, if (xs.1, s') = xs
                then D.p xs.1 * ((unifDist (NZSeed p rMom r t m₀)).p s' *
                  (unifDist (NZOut r m₀)).p u') else 0) =
              if s' = xs.2 then D.p xs.1 * (unifDist (NZSeed p rMom r t m₀)).p xs.2 else 0 := fun s' => by
            by_cases hss : s' = xs.2
            · subst hss
              have heqp : (xs.1, xs.2) = xs := Prod.ext rfl rfl
              simp only [↓reduceIte, heqp]
              have hfac : (∑ u' : NZOut r m₀, D.p xs.1 *
                    ((unifDist (NZSeed p rMom r t m₀)).p xs.2 * (unifDist (NZOut r m₀)).p u')) =
                  D.p xs.1 * (unifDist (NZSeed p rMom r t m₀)).p xs.2 *
                    ∑ u' : NZOut r m₀, (unifDist (NZOut r m₀)).p u' := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u' _ => by ring
              rw [hfac, (unifDist (NZOut r m₀)).sum_one, mul_one]
            · have hne : (xs.1, s') ≠ xs := fun h => hss (congrArg Prod.snd h)
              simp only [hss, ↓reduceIte]
              exact Finset.sum_eq_zero fun u' _ => by simp only [hne, ↓reduceIte]
          simp only [↓reduceIte]
          simp_rw [hs, Finset.sum_ite_eq']
          simp
        · have hs : ∀ s' : NZSeed p rMom r t m₀,
              (∑ u' : NZOut r m₀, if (x', s') = xs
                then D.p x' * ((unifDist (NZSeed p rMom r t m₀)).p s' *
                  (unifDist (NZOut r m₀)).p u') else 0) = 0 := fun s' =>
            Finset.sum_eq_zero fun u' _ => by
              simp only [show (x', s') ≠ xs from fun h => hxx (congrArg Prod.fst h), ↓reduceIte]
          simp_rw [hs]
          simp [hxx]
      simp_rw [h1, Finset.sum_ite_eq']
      simp
    rw [← hdU, mapDist_comp]
  have hstep : ∀ k : Nat, k < r →
      tvDist (hybridDist (k + 1)) (hybridDist k) ≤ nzBlockStepErr p rMom t m₀ L γ δ₂ := by
    intro k hk
    let k₀ : Fin r := ⟨k, hk⟩
    let liftSeedOnly : NZSeedExt p rMom r t m₀ → NZSeed p rMom r t m₀ × NZOut r m₀ :=
      fun ⟨⟨ws, u⟩, wNew, h₀, yNew⟩ => ((h₀, Function.update ws k₀ wNew), Function.update u k₀ yNew)
    have hseed_unif : mapDist liftSeedOnly (unifDist (NZSeedExt p rMom r t m₀)) =
        unifDist (NZSeed p rMom r t m₀ × NZOut r m₀) := by
      refine mapDist_unif_of_regular liftSeedOnly
        (Fintype.card (NZPoly p rMom × NZOut1 m₀)) fun ⟨⟨h₀, ws⟩, u⟩ => ?_
      refine Finset.card_bij (fun pr _ => (pr.1.1 k₀, pr.1.2 k₀)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq0
        have hp1e : liftSeedOnly p₁ = ((h₀, ws), u) := (Finset.mem_filter.mp hp₁).2
        have hp2e : liftSeedOnly p₂ = ((h₀, ws), u) := (Finset.mem_filter.mp hp₂).2
        rcases p₁ with ⟨⟨ws₁, u₁⟩, w₁, h₁, y₁⟩
        rcases p₂ with ⟨⟨ws₂, u₂⟩, w₂, h₂', y₂⟩
        simp only [liftSeedOnly, Prod.mk.injEq] at hp1e hp2e
        rcases hp1e with ⟨⟨hh1, hws1⟩, hu1⟩
        rcases hp2e with ⟨⟨hh2, hws2⟩, hu2⟩
        have hw12 : w₁ = w₂ := by
          have e1 : w₁ = ws k₀ := by simpa [Function.update] using congrFun hws1 k₀
          have e2 : w₂ = ws k₀ := by simpa [Function.update] using congrFun hws2 k₀
          exact e1.trans e2.symm
        have hy12 : y₁ = y₂ := by
          have e1 : y₁ = u k₀ := by simpa [Function.update] using congrFun hu1 k₀
          have e2 : y₂ = u k₀ := by simpa [Function.update] using congrFun hu2 k₀
          exact e1.trans e2.symm
        have hws12 : ws₁ = ws₂ := by
          funext j
          by_cases hj : j = k₀
          · subst hj; exact congrArg Prod.fst heq0
          · have e1 : ws₁ j = ws j := by simpa [Function.update, hj] using congrFun hws1 j
            have e2 : ws₂ j = ws j := by simpa [Function.update, hj] using congrFun hws2 j
            exact e1.trans e2.symm
        have hu12 : u₁ = u₂ := by
          funext j
          by_cases hj : j = k₀
          · subst hj; exact congrArg Prod.snd heq0
          · have e1 : u₁ j = u j := by simpa [Function.update, hj] using congrFun hu1 j
            have e2 : u₂ j = u j := by simpa [Function.update, hj] using congrFun hu2 j
            exact e1.trans e2.symm
        subst hw12; subst hy12; subst hws12; subst hu12
        rw [hh1, hh2]
      · intro ⟨wOld, uOld⟩ _
        refine ⟨((Function.update ws k₀ wOld, Function.update u k₀ uOld), ws k₀, h₀, u k₀),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [liftSeedOnly, Prod.mk.injEq]
          refine ⟨⟨trivial, ?_⟩, ?_⟩ <;> funext j <;> by_cases hj : j = k₀ <;>
            simp [Function.update, hj]
        · simp [Function.update]
    let liftBase : NZFull p rMom r t m₀ → NZSamp p rMom r t m₀ := fun pr =>
      let ws := Function.update pr.1.1 k₀ pr.2.1
      let u := Function.update pr.1.2 k₀ pr.2.2.2.2
      (pr.2.2.1, (pr.2.2.2.1, ws), u)
    have hbase_eq : mapDist liftBase
        (prodDist (unifDist (NZTailSeed p rMom r m₀))
          (prodDist (unifDist (NZPoly p rMom))
            (prodDist D (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀)))))) =
        baseDist := by
      let perm : NZFull p rMom r t m₀ → (Fin (t * p) → Bool) × NZSeedExt p rMom r t m₀ :=
        fun pr => (pr.2.2.1, (pr.1, pr.2.1, pr.2.2.2.1, pr.2.2.2.2))
      have hperm_unif : mapDist perm
          (prodDist (unifDist (NZTailSeed p rMom r m₀))
            (prodDist (unifDist (NZPoly p rMom))
              (prodDist D (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀)))))) =
          prodDist D (unifDist (NZSeedExt p rMom r t m₀)) := by
        ext ⟨x, se⟩
        dsimp only [mapDist, prodDist, unifDist]
        have heq_p : ∀ pr : NZFull p rMom r t m₀, (if perm pr = (x, se) then
              (Fintype.card (NZTailSeed p rMom r m₀) : ℚ)⁻¹ *
                ((Fintype.card (NZPoly p rMom) : ℚ)⁻¹ *
                  (D.p pr.2.2.1 * ((Fintype.card (ToeplitzSeed m₀ t) : ℚ)⁻¹ *
                    (Fintype.card (NZOut1 m₀) : ℚ)⁻¹)))
            else 0) =
            if pr = (se.1, se.2.1, x, se.2.2.1, se.2.2.2) then
              D.p x * (Fintype.card (NZSeedExt p rMom r t m₀) : ℚ)⁻¹ else 0 := fun pr => by
          have hiff : perm pr = (x, se) ↔ pr = (se.1, se.2.1, x, se.2.2.1, se.2.2.2) := by
            rcases pr with ⟨tu, w, x', h₀', y'⟩
            rcases se with ⟨tu', w', h₀'', y''⟩
            simp only [perm, Prod.mk.injEq]
            tauto
          simp only [hiff]
          by_cases hp' : pr = (se.1, se.2.1, x, se.2.2.1, se.2.2.2)
          · subst hp'
            simp only [↓reduceIte, NZSeedExt, Fintype.card_prod, Nat.cast_mul, mul_inv]
            ring
          · simp [hp']
        simp_rw [heq_p, Finset.sum_ite_eq']
        simp
      have hlift : liftBase = fun pr : NZFull p rMom r t m₀ =>
          ((perm pr).1, liftSeedOnly (perm pr).2) := rfl
      rw [hlift, ← mapDist_comp (g := fun pr : (Fin (t * p) → Bool) × NZSeedExt p rMom r t m₀ =>
        (pr.1, liftSeedOnly pr.2)) (f := perm), hperm_unif]
      have hprod_map : mapDist (fun pr : (Fin (t * p) → Bool) × NZSeedExt p rMom r t m₀ =>
            (pr.1, liftSeedOnly pr.2)) (prodDist D (unifDist (NZSeedExt p rMom r t m₀))) =
          prodDist D (mapDist liftSeedOnly (unifDist (NZSeedExt p rMom r t m₀))) := by
        ext ⟨x, su⟩
        dsimp only [mapDist, prodDist]
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x' : Fin (t * p) → Bool,
            (∑ se : NZSeedExt p rMom r t m₀, if (x', liftSeedOnly se) = (x, su)
              then D.p x' * (unifDist (NZSeedExt p rMom r t m₀)).p se else 0) =
            if x' = x then D.p x * ∑ se : NZSeedExt p rMom r t m₀, if liftSeedOnly se = su
              then (unifDist (NZSeedExt p rMom r t m₀)).p se else 0 else 0 := fun x' => by
          by_cases hxx : x' = x
          · subst hxx
            simp only [↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun se _ => by
              by_cases hs : liftSeedOnly se = su <;> simp [hs]
          · simp only [hxx, ↓reduceIte]
            refine Finset.sum_eq_zero fun se _ => by
              simp only [show (x', liftSeedOnly se) ≠ (x, su) from fun h =>
                hxx (congrArg Prod.fst h), ↓reduceIte]
        simp_rw [h1, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun se _ => by congr 1
      rw [hprod_map, hseed_unif, ← prodDist_unif]
    let SliceVal := Fin k → Fin t → Bool
    let prefSlice : PolySeeds p rMom r → (Fin (t * p) → Bool) → SliceVal := fun ws x j =>
      subsampleBits hp (ws ⟨j.1, lt_trans j.isLt hk⟩) x
    let branchMap : Bool → NZTailSeed p rMom r m₀ →
        (NZPoly p rMom × (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × NZOut1 m₀)) →
        NZSeed p rMom r t m₀ × NZOut r m₀ :=
      fun bStep ⟨ws, u⟩ ⟨wNew, x, h₀, yNew⟩ =>
        let ws' := Function.update ws k₀ wNew
        let outVec : NZOut r m₀ := fun l : Fin r =>
          if hlt : l.1 < k then nzBlockExtAlg hp x (h₀, ws) l
          else if l = k₀ then (if bStep then toeplitzHash h₀ (subsampleBits hp wNew x) else yNew)
          else u l
        ((h₀, ws'), outVec)
    have hhybrid_eq : ∀ bStep : Bool,
        hybridDist (if bStep then k + 1 else k) =
        mixDist (unifDist (NZTailSeed p rMom r m₀)) (fun tu : NZTailSeed p rMom r m₀ =>
          let ws := tu.1
          let u := tu.2
          let J := bindDist D (fun x => diracDist (prefSlice ws x))
          mixDist (marginalSnd J) (fun z =>
            if hz : 0 < (marginalSnd J).p z then
              let Dz := condSndFiber J z hz
              mixDist (unifDist (NZPoly p rMom)) (fun wNew =>
                let postMap : (ToeplitzSeed m₀ t × NZOut1 m₀) →
                    NZSeed p rMom r t m₀ × NZOut r m₀ := fun ⟨h₀, yOut⟩ =>
                  let ws' := Function.update ws k₀ wNew
                  let outVec : NZOut r m₀ := fun l : Fin r =>
                    if hlt : l.1 < k then toeplitzHash h₀ (z ⟨l.1, hlt⟩)
                    else if l = k₀ then yOut
                    else u l
                  ((h₀, ws'), outVec)
                if bStep then
                  mapDist postMap
                    (lhlJointDist (toeplitzHash (m := m₀) (n := t)) (subsampleDist hp Dz wNew))
                else
                  mapDist postMap (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀))))
            else unifDist (NZSeed p rMom r t m₀ × NZOut r m₀))) := by
      intro bStep
      have hcomp_lift : hybridDist (if bStep then k + 1 else k) =
          mapDist (fun pr : NZTailSeed p rMom r m₀ × NZPoly p rMom × (Fin (t * p) → Bool) ×
              (ToeplitzSeed m₀ t × NZOut1 m₀) => branchMap bStep pr.1 pr.2)
            (prodDist (unifDist (NZTailSeed p rMom r m₀))
              (prodDist (unifDist (NZPoly p rMom))
                (prodDist D (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀)))))) := by
        dsimp only [hybridDist]
        rw [← hbase_eq, mapDist_comp]
        congr 1
        funext pr
        simp only [liftBase, hybridMap, branchMap, Prod.ext_iff, true_and]
        funext l
        by_cases hlk : l.1 < k
        · have hne : l ≠ k₀ := fun he => by subst he; simp [k₀] at hlk
          have hlt_succ : l.1 < k + 1 := Nat.lt_succ_of_lt hlk
          have hw_eq : Function.update pr.1.1 k₀ pr.2.1 l = pr.1.1 l :=
            Function.update_of_ne hne _ _
          cases bStep <;> simp [hlk, hlt_succ, hne, nzBlockExtAlg, hw_eq]
        · by_cases hlk0 : l = k₀
          · subst hlk0
            have hnotlt : ¬ (k₀.1 < k) := by simp [k₀]
            have hlt_succ : k₀.1 < k + 1 := by simp [k₀]
            cases bStep <;> simp [hnotlt, hlt_succ, nzBlockExtAlg, Function.update]
          · have hnotlt_succ : ¬ (l.1 < k + 1) := by
              have : l.1 ≠ k := fun h => hlk0 (Fin.ext h)
              omega
            have hu_eq : Function.update pr.1.2 k₀ pr.2.2.2.2 l = pr.1.2 l :=
              Function.update_of_ne hlk0 _ _
            cases bStep <;> simp [hlk, hnotlt_succ, hlk0, hu_eq]
      rw [hcomp_lift, mapDist_prodDist_left]
      refine congrArg (mixDist (unifDist (NZTailSeed p rMom r m₀))) (funext fun ⟨ws, u⟩ => ?_)
      let J := bindDist D (fun x => diracDist (prefSlice ws x))
      have hswap_poly : ∀ F : NZPoly p rMom → (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × NZOut1 m₀) →
            NZSeed p rMom r t m₀ × NZOut r m₀,
          mapDist (fun pr : NZPoly p rMom × (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × NZOut1 m₀) =>
              F pr.1 pr.2)
            (prodDist (unifDist (NZPoly p rMom))
              (prodDist D (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀))))) =
          mapDist (fun pr : (Fin (t * p) → Bool) × NZPoly p rMom × (ToeplitzSeed m₀ t × NZOut1 m₀) =>
              F pr.2.1 (pr.1, pr.2.2))
            (prodDist D (prodDist (unifDist (NZPoly p rMom))
              (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀))))) := by
        intro F
        ext c
        dsimp only [mapDist, prodDist]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      let sliceFn : (Fin (t * p) → Bool) → SliceVal := prefSlice ws
      let Gslice : (Fin (t * p) → Bool) → SliceVal →
          NZPoly p rMom × (ToeplitzSeed m₀ t × NZOut1 m₀) → NZSeed p rMom r t m₀ × NZOut r m₀ :=
        fun x z ⟨wNew, h₀, yNew⟩ =>
          let ws' := Function.update ws k₀ wNew
          let outVec : NZOut r m₀ := fun l : Fin r =>
            if hlt : l.1 < k then toeplitzHash h₀ (z ⟨l.1, hlt⟩)
            else if l = k₀ then (if bStep then toeplitzHash h₀ (subsampleBits hp wNew x) else yNew)
            else u l
          ((h₀, ws'), outVec)
      have hG_match : (fun pr : (Fin (t * p) → Bool) × NZPoly p rMom × (ToeplitzSeed m₀ t × NZOut1 m₀) =>
            branchMap bStep (ws, u) (pr.2.1, pr.1, pr.2.2)) =
          fun pr => Gslice pr.1 (sliceFn pr.1) pr.2 := by
        funext ⟨x, wNew, h₀, yNew⟩
        simp only [branchMap, Gslice, sliceFn, prefSlice, nzBlockExtAlg]
      rw [hswap_poly (fun w pr => branchMap bStep (ws, u) (w, pr))]
      rw [hG_match]
      rw [mapDist_prod_dirac_slice D
        (prodDist (unifDist (NZPoly p rMom)) (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀))))
        sliceFn Gslice]
      refine congrArg (mixDist (marginalSnd J)) (funext fun z => ?_)
      dsimp only [J, sliceFn]
      by_cases hz : 0 < (marginalSnd (bindDist D fun x => diracDist (prefSlice ws x))).p z
      · simp only [hz, ↓reduceDIte]
        let Dz := condSndFiber (bindDist D fun x => diracDist (prefSlice ws x)) z hz
        have hswap_back :
            mapDist (fun pr : (Fin (t * p) → Bool) × NZPoly p rMom × (ToeplitzSeed m₀ t × NZOut1 m₀) =>
              Gslice pr.1 z pr.2)
              (prodDist Dz (prodDist (unifDist (NZPoly p rMom))
                (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀))))) =
            mixDist (unifDist (NZPoly p rMom)) (fun wNew =>
              mapDist (fun pr : (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × NZOut1 m₀) =>
                Gslice pr.1 z (wNew, pr.2))
                (prodDist Dz (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀))))) := by
          have h1 : mapDist (fun pr : (Fin (t * p) → Bool) × NZPoly p rMom × (ToeplitzSeed m₀ t × NZOut1 m₀) =>
                Gslice pr.1 z pr.2)
                (prodDist Dz (prodDist (unifDist (NZPoly p rMom))
                  (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀))))) =
              mapDist (fun pr : NZPoly p rMom × (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × NZOut1 m₀) =>
                Gslice pr.2.1 z (pr.1, pr.2.2))
                (prodDist (unifDist (NZPoly p rMom))
                  (prodDist Dz (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀))))) := by
            ext c
            dsimp only [mapDist, prodDist]
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
          rw [h1, mapDist_prodDist_left (F := fun wNew
              (pr : (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × NZOut1 m₀)) => Gslice pr.1 z (wNew, pr.2))]
        rw [hswap_back]
        refine congrArg (mixDist (unifDist (NZPoly p rMom))) (funext fun wNew => ?_)
        let postMap : (ToeplitzSeed m₀ t × NZOut1 m₀) → NZSeed p rMom r t m₀ × NZOut r m₀ :=
          fun ⟨h₀, yOut⟩ =>
            let ws' := Function.update ws k₀ wNew
            let outVec : NZOut r m₀ := fun l : Fin r =>
              if hlt : l.1 < k then toeplitzHash h₀ (z ⟨l.1, hlt⟩)
              else if l = k₀ then yOut
              else u l
            ((h₀, ws'), outVec)
        cases bStep
        · simp only [Bool.false_eq_true, ↓reduceIte]
          ext c
          dsimp only [mapDist, prodDist, Gslice, postMap]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          have hfact : ∀ x : Fin (t * p) → Bool,
              (∑ pr : ToeplitzSeed m₀ t × NZOut1 m₀,
                if ((pr.1, Function.update ws k₀ wNew), fun l : Fin r =>
                    if hlt : l.1 < k then toeplitzHash pr.1 (z ⟨l.1, hlt⟩)
                    else if l = k₀ then if false = true then
                      toeplitzHash pr.1 (subsampleBits hp wNew x) else pr.2
                    else u l) = c
                then Dz.p x * ((unifDist (ToeplitzSeed m₀ t)).p pr.1 * (unifDist (NZOut1 m₀)).p pr.2)
                else 0) =
              Dz.p x * ∑ h₀ : ToeplitzSeed m₀ t, ∑ yNew : NZOut1 m₀,
                if postMap (h₀, yNew) = c then
                  (unifDist (ToeplitzSeed m₀ t)).p h₀ * (unifDist (NZOut1 m₀)).p yNew else 0 := by
            intro x
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h₀ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun yNew _ => by
              dsimp only [postMap]
              simp only [Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> ring
          simp_rw [hfact]
          rw [← Finset.sum_mul, Dz.sum_one, one_mul]
        · simp only [↓reduceIte]
          let dropY : (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × NZOut1 m₀) →
              (Fin (t * p) → Bool) × ToeplitzSeed m₀ t := fun pr => (pr.1, pr.2.1)
          have hdrop : mapDist dropY
              (prodDist Dz (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀)))) =
              prodDist Dz (unifDist (ToeplitzSeed m₀ t)) := by
            ext ⟨x, h₀⟩
            dsimp only [dropY, mapDist, prodDist]
            rw [Fintype.sum_prod_type]
            have h1 : ∀ x' : Fin (t * p) → Bool,
                (∑ pr : ToeplitzSeed m₀ t × NZOut1 m₀,
                  if (x', pr.1) = (x, h₀) then
                    Dz.p x' * ((unifDist (ToeplitzSeed m₀ t)).p pr.1 * (unifDist (NZOut1 m₀)).p pr.2)
                  else 0) =
                if x' = x then Dz.p x * (unifDist (ToeplitzSeed m₀ t)).p h₀ else 0 := fun x' => by
              rw [Fintype.sum_prod_type]
              by_cases hxx : x' = x
              · subst hxx
                simp only [↓reduceIte]
                have h2 : ∀ h₀' : ToeplitzSeed m₀ t,
                    (∑ y' : NZOut1 m₀, if (x', h₀') = (x', h₀) then
                      Dz.p x' * ((unifDist (ToeplitzSeed m₀ t)).p h₀' * (unifDist (NZOut1 m₀)).p y')
                    else 0) =
                    if h₀' = h₀ then Dz.p x' * (unifDist (ToeplitzSeed m₀ t)).p h₀ else 0 := fun h₀' => by
                  by_cases hh : h₀' = h₀
                  · subst hh
                    simp only [↓reduceIte]
                    have hfac : (∑ y' : NZOut1 m₀, Dz.p x' *
                          ((unifDist (ToeplitzSeed m₀ t)).p h₀' * (unifDist (NZOut1 m₀)).p y')) =
                        Dz.p x' * (unifDist (ToeplitzSeed m₀ t)).p h₀' *
                          ∑ y' : NZOut1 m₀, (unifDist (NZOut1 m₀)).p y' := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun y' _ => by ring
                    rw [hfac, (unifDist (NZOut1 m₀)).sum_one, mul_one]
                  · simp only [hh, ↓reduceIte]
                    exact Finset.sum_eq_zero fun y' _ =>
                      by simp only [show (x', h₀') ≠ (x', h₀) from fun h => hh (congrArg Prod.snd h),
                        ↓reduceIte]
                simp_rw [h2, Finset.sum_ite_eq']
                simp
              · have h2 : ∀ h₀' : ToeplitzSeed m₀ t,
                    (∑ y' : NZOut1 m₀, if (x', h₀') = (x, h₀) then
                      Dz.p x' * ((unifDist (ToeplitzSeed m₀ t)).p h₀' * (unifDist (NZOut1 m₀)).p y')
                    else 0) = 0 := fun h₀' =>
                  Finset.sum_eq_zero fun y' _ =>
                    by simp only [show (x', h₀') ≠ (x, h₀) from fun h => hxx (congrArg Prod.fst h),
                      ↓reduceIte]
                simp_rw [h2]
                simp [hxx]
            simp_rw [h1, Finset.sum_ite_eq']
            simp
          have hcompL : mapDist (fun pr : (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × NZOut1 m₀) =>
                Gslice pr.1 z (wNew, pr.2))
                (prodDist Dz (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀)))) =
              mapDist (fun pr : (Fin (t * p) → Bool) × ToeplitzSeed m₀ t =>
                postMap (pr.2, toeplitzHash pr.2 (subsampleBits hp wNew pr.1)))
                (mapDist dropY
                  (prodDist Dz (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (NZOut1 m₀))))) := by
            rw [mapDist_comp]
            congr 1
          rw [hcompL, hdrop]
          dsimp only [lhlJointDist]
          have hsub_eq : subsampleDist hp Dz wNew = mapDist (subsampleBits hp wNew) Dz := rfl
          rw [hsub_eq, ← prodDist_unif_left_map (unifDist (ToeplitzSeed m₀ t)) (subsampleBits hp wNew) Dz,
            mapDist_comp, mapDist_comp]
      · simp only [hz, ↓reduceDIte, ite_self]
    rw [show hybridDist (k + 1) = hybridDist (if true then k + 1 else k) by rfl]
    rw [show hybridDist k = hybridDist (if false then k + 1 else k) by rfl]
    rw [hhybrid_eq true, hhybrid_eq false]
    refine le_trans (tvDist_mixDist_le _ _ _) ?_
    calc
      ∑ tu : NZTailSeed p rMom r m₀, (unifDist (NZTailSeed p rMom r m₀)).p tu * tvDist _ _
          ≤ ∑ _tu : NZTailSeed p rMom r m₀,
              (unifDist (NZTailSeed p rMom r m₀)).p _tu * nzBlockStepErr p rMom t m₀ L γ δ₂ := by
            refine Finset.sum_le_sum fun ⟨ws, u⟩ _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ ((unifDist (NZTailSeed p rMom r m₀)).nonneg _)
            dsimp only
            simp only [↓reduceIte, Bool.false_eq_true]
            let J := bindDist D (fun x => diracDist (prefSlice ws x))
            have hpMaxD : HasMaxProb D ((1 : ℚ) / 2 ^ kMin) := hmin
            have hcond := maxProb_slice_conditioning D (prefSlice ws) hpMaxD hδ₂0
            let goodZ : SliceVal → Bool :=
              fun z => decide (δ₂ / (Fintype.card SliceVal : ℚ) ≤ (marginalSnd J).p z)
            refine le_trans (tvDist_mixDist_le (marginalSnd J) _ _) ?_
            let tailErr : ℚ := ((t * p : ℚ) * dyadicRho ^ L + subsampleMomErr rMom L t) / γ +
              γ + ((1 : ℚ) / 2) ^ (m₀ / 2)
            have htail0 : 0 ≤ tailErr := by
              dsimp [tailErr, subsampleMomErr, dyadicRho]; positivity
            have hbad_z : probEvent (marginalSnd J) (fun z => !goodZ z) ≤ δ₂ := hcond.1
            calc
              ∑ z : SliceVal, (marginalSnd J).p z * tvDist _ _
                  ≤ ∑ z : SliceVal, ((if (!goodZ z) = true then (marginalSnd J).p z else 0) +
                      (if goodZ z = true then (marginalSnd J).p z * tailErr else 0)) := by
                    refine Finset.sum_le_sum fun z _ => ?_
                    by_cases hgz : goodZ z = true
                    · simp only [hgz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
                      refine mul_le_mul_of_nonneg_left ?_ ((marginalSnd J).nonneg z)
                      obtain ⟨hzpos, hmax_z⟩ := hcond.2 z hgz
                      simp only [hzpos, ↓reduceDIte]
                      have hmin_z : HasMinEntropy (condSndFiber J z hzpos) kSub := by
                        intro x
                        have hx1 := hmax_z x
                        have hcardZ : (Fintype.card SliceVal : ℚ) = (2 : ℚ) ^ (k * t) := by
                          simp [SliceVal, Fintype.card_pi, Fintype.card_bool, ← pow_mul, Nat.mul_comm]
                        have hpow_k : (2 : ℚ) ^ (k * t) ≤ (2 : ℚ) ^ (r * t) :=
                          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right t (le_of_lt hk))
                        have h1_le : ((1 : ℚ) / 2 ^ kMin) * (2 : ℚ) ^ (k * t) / δ₂ ≤
                            (1 : ℚ) / 2 ^ kSub := by
                          have h2_kMin : (0 : ℚ) < (2 : ℚ) ^ kMin := by positivity
                          have h2_kSub : (0 : ℚ) < (2 : ℚ) ^ kSub := by positivity
                          have hpow_split : (2 : ℚ) ^ kMin =
                              (2 : ℚ) ^ kSub * (2 : ℚ) ^ (r * t) *
                                (2 : ℚ) ^ (kMin - (kSub + r * t)) := by
                            rw [← pow_add, ← pow_add, show kSub + r * t + (kMin - (kSub + r * t)) = kMin by omega]
                          have hδ_pow : (2 : ℚ) ^ (kSub + r * t) ≤ (2 : ℚ) ^ kMin * δ₂ := by
                            rw [pow_add, hpow_split]
                            have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ (kMin - (kSub + r * t)) * δ₂ := by
                              have := mul_le_mul_of_nonneg_left hδ₂pow
                                (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (kMin - (kSub + r * t)))
                              simpa [one_div, inv_pow] using this
                            nlinarith [show (0 : ℚ) ≤ (2 : ℚ) ^ kSub * (2 : ℚ) ^ (r * t) by positivity]
                          have hnum : (2 : ℚ) ^ (k * t) * (2 : ℚ) ^ kSub ≤ (2 : ℚ) ^ kMin * δ₂ := calc
                            (2 : ℚ) ^ (k * t) * (2 : ℚ) ^ kSub
                                ≤ (2 : ℚ) ^ (r * t) * (2 : ℚ) ^ kSub := by
                                  nlinarith [show (0 : ℚ) ≤ (2 : ℚ) ^ kSub by positivity]
                            _ = (2 : ℚ) ^ (kSub + r * t) := by rw [pow_add, mul_comm]
                            _ ≤ (2 : ℚ) ^ kMin * δ₂ := hδ_pow
                          rw [div_le_iff₀ hδ₂0,
                            show (1 : ℚ) / 2 ^ kMin * (2 : ℚ) ^ (k * t) = (2 : ℚ) ^ (k * t) / 2 ^ kMin by ring,
                            show (1 : ℚ) / 2 ^ kSub * δ₂ = δ₂ / 2 ^ kSub by ring,
                            div_le_div_iff₀ h2_kMin h2_kSub]
                          linarith [hnum]
                        exact le_trans hx1 (by rw [hcardZ]; exact h1_le)
                      refine le_trans (tvDist_mixDist_le _ _ _) ?_
                      classical
                      have hsub_sam := kWise_subsample_minEntropy hrm ht htpos hm₀ hL
                        (condSndFiber J z hzpos) hmin_z h58 hγ0 (lt_of_le_of_lt hγhalf (by norm_num)) hηhalf
                      let badW : NZPoly p rMom → Bool := fun wNew =>
                        decide (¬ ∃ D' : Dist (Fin t → Bool),
                          tvDist (subsampleDist hp (condSndFiber J z hzpos) wNew) D' ≤ γ ∧
                          HasMaxProb D' (((1 : ℚ) / 2) ^ (2 * m₀) / (1 - γ)))
                      calc
                        ∑ wNew : NZPoly p rMom, (unifDist (NZPoly p rMom)).p wNew * tvDist _ _
                            ≤ ∑ wNew : NZPoly p rMom,
                                ((if badW wNew = true then (unifDist (NZPoly p rMom)).p wNew else 0) +
                                  (if badW wNew = false then
                                    (unifDist (NZPoly p rMom)).p wNew * (γ + ((1 : ℚ) / 2) ^ (m₀ / 2))
                                  else 0)) := by
                              refine Finset.sum_le_sum fun wNew _ => ?_
                              by_cases hb : badW wNew = true
                              · simp only [hb, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
                                exact mul_le_of_le_one_right ((unifDist (NZPoly p rMom)).nonneg _)
                                  (tvDist_le_one _ _)
                              · have hbf : badW wNew = false := Bool.eq_false_iff.mpr hb
                                simp only [hbf, Bool.false_eq_true, ↓reduceIte, zero_add]
                                refine mul_le_mul_of_nonneg_left ?_
                                  ((unifDist (NZPoly p rMom)).nonneg _)
                                have hex : ∃ D',
                                    tvDist (subsampleDist hp (condSndFiber J z hzpos) wNew) D' ≤ γ ∧
                                    HasMaxProb D' (((1 : ℚ) / 2) ^ (2 * m₀) / (1 - γ)) :=
                                  not_not.mp (of_decide_eq_false hbf)
                                obtain ⟨D', hγ', hmax'⟩ := hex
                                refine le_trans (tvDist_mapDist_le _ _ _) ?_
                                convert kWise_subsample_toeplitz_lhl hp (condSndFiber J z hzpos) wNew D'
                                  hγ' hγhalf hmax' using 2
                                exact prodDist_unif
                        _ = probEvent (unifDist (NZPoly p rMom)) badW +
                              (∑ wNew : NZPoly p rMom,
                                if badW wNew = false then (unifDist (NZPoly p rMom)).p wNew else 0) *
                                (γ + ((1 : ℚ) / 2) ^ (m₀ / 2)) := by
                              rw [Finset.sum_add_distrib, Finset.sum_mul]
                              congr 1
                              refine Finset.sum_congr rfl fun wNew _ => by split_ifs <;> ring
                        _ ≤ ((t * p : ℚ) * dyadicRho ^ L + subsampleMomErr rMom L t) / γ +
                              1 * (γ + ((1 : ℚ) / 2) ^ (m₀ / 2)) := by
                              refine add_le_add hsub_sam ?_
                              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                              calc
                                ∑ wNew : NZPoly p rMom, (if badW wNew = false then
                                    (unifDist (NZPoly p rMom)).p wNew else 0)
                                    ≤ ∑ wNew : NZPoly p rMom, (unifDist (NZPoly p rMom)).p wNew :=
                                      Finset.sum_le_sum fun wNew _ => by
                                        split_ifs
                                        · exact le_rfl
                                        · exact (unifDist (NZPoly p rMom)).nonneg _
                                _ = 1 := (unifDist (NZPoly p rMom)).sum_one
                        _ = tailErr := by dsimp [tailErr]; ring
                    · have hgzf : goodZ z = false := Bool.eq_false_iff.mpr hgz
                      simp only [hgzf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, add_zero]
                      exact mul_le_of_le_one_right ((marginalSnd J).nonneg _) (tvDist_le_one _ _)
              _ = probEvent (marginalSnd J) (fun z => !goodZ z) +
                    (∑ z : SliceVal, if goodZ z = true then (marginalSnd J).p z else 0) * tailErr := by
                    rw [Finset.sum_add_distrib, Finset.sum_mul]
                    congr 1
                    refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
              _ ≤ probEvent (marginalSnd J) (fun z => !goodZ z) + 1 * tailErr := by
                    refine add_le_add le_rfl ?_
                    refine mul_le_mul_of_nonneg_right ?_ htail0
                    calc
                      ∑ z : SliceVal, (if goodZ z = true then (marginalSnd J).p z else 0)
                          ≤ ∑ z : SliceVal, (marginalSnd J).p z :=
                            Finset.sum_le_sum fun z _ => by split_ifs; exact le_rfl; exact (marginalSnd J).nonneg _
                      _ = 1 := (marginalSnd J).sum_one
              _ ≤ δ₂ + tailErr := by linarith
              _ = nzBlockStepErr p rMom t m₀ L γ δ₂ := by dsimp [tailErr, nzBlockStepErr]; ring
      _ = nzBlockStepErr p rMom t m₀ L γ δ₂ := by
            rw [← Finset.sum_mul, (unifDist (NZTailSeed p rMom r m₀)).sum_one, one_mul]
  have htri : ∀ k : Nat, k ≤ r →
      tvDist (hybridDist k) (hybridDist 0) ≤ (k : ℚ) * nzBlockStepErr p rMom t m₀ L γ δ₂ := by
    intro k hk
    induction k with
    | zero => simp [tvDist_self]
    | succ k' ih =>
        have hk' : k' < r := hk
        calc
          tvDist (hybridDist (k' + 1)) (hybridDist 0)
              ≤ tvDist (hybridDist (k' + 1)) (hybridDist k') +
                tvDist (hybridDist k') (hybridDist 0) := tvDist_triangle _ _ _
          _ ≤ nzBlockStepErr p rMom t m₀ L γ δ₂ +
                (k' : ℚ) * nzBlockStepErr p rMom t m₀ L γ δ₂ :=
                add_le_add (hstep k' hk') (ih (Nat.le_of_lt hk'))
          _ = ((k' + 1 : Nat) : ℚ) * nzBlockStepErr p rMom t m₀ L γ δ₂ := by
                push_cast; ring
  rw [← hr_eq, ← hzero]
  exact htri r le_rfl

/-- Seed length `2 * m₀ + t` for Toeplitz `2`-universal hashing `Fin t → Bool` to `Fin m₀ → Bool`. -/
def toeplitzSeedLen (m₀ t : Nat) : Nat := (m₀ + t) + m₀

/-- Total bit-encoded seed length for `nzBlockExt`. -/
def nzExtSeedLen (kp rMom r t m₀ : Nat) : Nat :=
  toeplitzSeedLen m₀ t + r * (2 * rMom * kp)

/-- Output bit length `r * m₀` of `nzBlockExt`. -/
def nzExtOutLen (r m₀ : Nat) : Nat := r * m₀

/-- Split a bit vector `Fin (a + b) → Bool` into its prefix and suffix components. -/
def splitAddBits {a b : Nat} (s : Fin (a + b) → Bool) : (Fin a → Bool) × (Fin b → Bool) :=
  (fun i => s ⟨i.1, Nat.lt_add_right b i.isLt⟩, fun j => s ⟨a + j.1, Nat.add_lt_add_left j.isLt a⟩)

/-- Join two bit vectors `(Fin a → Bool) × (Fin b → Bool)` into `Fin (a + b) → Bool`. -/
def joinAddBits {a b : Nat} (pr : (Fin a → Bool) × (Fin b → Bool)) : Fin (a + b) → Bool :=
  fun i => if h : i.1 < a then pr.1 ⟨i.1, h⟩ else pr.2 ⟨i.1 - a, by have := i.isLt; omega⟩

/-- Equivalence `(Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool)`. -/
def splitAddBitsEquiv (a b : Nat) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun := splitAddBits
  invFun := joinAddBits
  left_inv s := by
    funext i
    dsimp only [splitAddBits, joinAddBits]
    by_cases h : i.1 < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      have hi := i.isLt
      omega
  right_inv pr := by
    rcases pr with ⟨u, v⟩
    ext i
    · simp [splitAddBits, joinAddBits, i.isLt]
    · have hge : ¬ (a + i.1 < a) := by omega
      simp [splitAddBits, joinAddBits, hge]

/-- Uniformity of `splitAddBits` on `unifDist (Fin (a + b) → Bool)`. -/
theorem mapDist_splitAddBits_unif (a b : Nat) :
    mapDist (splitAddBits (a := a) (b := b)) (unifDist (Fin (a + b) → Bool)) =
      prodDist (unifDist (Fin a → Bool)) (unifDist (Fin b → Bool)) := by
  rw [prodDist_unif]
  exact mapDist_unif_of_bijective (splitAddBitsEquiv a b) (splitAddBitsEquiv a b).bijective

/-- Split a bit vector `Fin (a * b) → Bool` into a `Fin a`-indexed array of `Fin b → Bool` chunks. -/
def splitMulBits {a b : Nat} (s : Fin (a * b) → Bool) : Fin a → Fin b → Bool :=
  fun i j => s ⟨i.1 * b + j.1, by
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ j.isLt)
    have hlt : i.1 * b + j.1 < (i.1 + 1) * b := by rw [Nat.add_one_mul]; exact Nat.add_lt_add_left j.isLt _
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right b i.isLt)⟩

/-- Flatten a `Fin a`-indexed array of `Fin b → Bool` chunks into `Fin (a * b) → Bool`. -/
def joinMulBits {a b : Nat} (f : Fin a → Fin b → Bool) : Fin (a * b) → Bool :=
  fun k =>
    if hb : 0 < b then
      f ⟨k.1 / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm a b))⟩
        ⟨k.1 % b, Nat.mod_lt k.1 hb⟩
    else false

/-- Equivalence `(Fin (a * b) → Bool) ≃ (Fin a → Fin b → Bool)`. -/
def splitMulBitsEquiv (a b : Nat) : (Fin (a * b) → Bool) ≃ (Fin a → Fin b → Bool) where
  toFun := splitMulBits
  invFun := joinMulBits
  left_inv s := by
    funext k
    by_cases hb : 0 < b
    · dsimp only [splitMulBits, joinMulBits]
      simp only [hb, ↓reduceDIte]
      congr 1
      ext
      exact Nat.div_add_mod' k.1 b
    · have hb0 : b = 0 := by omega
      subst hb0
      exact Fin.elim0 (Fin.cast (by simp) k)
  right_inv f := by
    funext i j
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 j)
    dsimp only [splitMulBits, joinMulBits]
    simp only [hb, ↓reduceDIte]
    have hdiv : (i.1 * b + j.1) / b = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.1 * b + j.1) % b = j.1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
    congr 1 <;> ext <;> [exact hdiv; exact hmod]

/-- Uniformity of `splitMulBits` on `unifDist (Fin (a * b) → Bool)`. -/
theorem mapDist_splitMulBits_unif (a b : Nat) :
    mapDist (splitMulBits (a := a) (b := b)) (unifDist (Fin (a * b) → Bool)) =
      unifDist (Fin a → Fin b → Bool) :=
  mapDist_unif_of_bijective (splitMulBitsEquiv a b) (splitMulBitsEquiv a b).bijective

end BlockExtractor

/-! ## Section 3: Layered ROBPs and Block-Source Recycling Hybrids -/

section ROBPRecycling

/-- Deterministic layered read-once branching program (`ROBP`) of width `W` and length `L`. -/
structure ROBP (W L : Nat) where
  -- Initial state at layer `0`.
  start : Fin W
  -- Deterministic transition function from layer `i`, current state, and input bit to next state.
  step : Fin L → Fin W → Bool → Fin W
  -- Accepting predicate on final states at layer `L`.
  acc : Fin W → Bool

/-- Run `M : ROBP W L` for `m` steps starting at layer `k` in state `s` on `bits : Fin m → Bool`. -/
def robpRunFrom {W L : Nat} (M : ROBP W L) (s : Fin W) (k : Nat) :
    (m : Nat) → (k + m ≤ L) → (Fin m → Bool) → Fin W
  | 0, _, _ => s
  | m + 1, hk, bits =>
      M.step ⟨k + m, by omega⟩
        (robpRunFrom M s k m (by omega) (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩))
        (bits ⟨m, Nat.lt_succ_self m⟩)

private theorem robpRunFrom_cast {W L : Nat} (M : ROBP W L) (s : Fin W) (k : Nat)
    {m₁ m₂ : Nat} (hm : m₁ = m₂) (hk₁ : k + m₁ ≤ L) (bits : Fin m₁ → Bool) :
    robpRunFrom M s k m₁ hk₁ bits =
      robpRunFrom M s k m₂ (hm ▸ hk₁) (fun i => bits ⟨i.1, hm ▸ i.isLt⟩) := by
  subst hm
  rfl

/-- Concatenation law for `robpRunFrom` over `splitAddBits`. -/
theorem robpRunFrom_add {W L : Nat} (M : ROBP W L) (s : Fin W) (k a b : Nat)
    (hk : k + (a + b) ≤ L) (bits : Fin (a + b) → Bool) :
    robpRunFrom M s k (a + b) hk bits =
      robpRunFrom M (robpRunFrom M s k a (by omega) (splitAddBits bits).1) (k + a) b (by omega)
        (splitAddBits bits).2 := by
  induction b with
  | zero =>
      dsimp only [robpRunFrom, Nat.add_zero]
      rfl
  | succ b ih =>
      dsimp only [robpRunFrom]
      have hsub : (splitAddBits (a := a) (b := b + 1) bits).2 ⟨b, Nat.lt_succ_self b⟩ =
          bits ⟨a + b, by omega⟩ := rfl
      have ih_eq := ih (by omega) (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
      have hs1 : (splitAddBits (a := a) (b := b) (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)).1 =
          (splitAddBits (a := a) (b := b + 1) bits).1 := rfl
      have hs2 : (splitAddBits (a := a) (b := b) (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)).2 =
          fun j => (splitAddBits (a := a) (b := b + 1) bits).2 ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ := by
        funext j; rfl
      rw [hs1, hs2] at ih_eq
      rw [← ih_eq, hsub]
      congr 1
      exact Fin.ext (by dsimp only; change k + (a + b) = k + a + b; rw [Nat.add_assoc])

/-- Run `M : ROBP W L` sequentially across `K` contiguous blocks of length `m` starting at layer `k`. -/
def robpRunBlocks {W L : Nat} (M : ROBP W L) (s : Fin W) (k : Nat) :
    (K : Nat) → (m : Nat) → (k + K * m ≤ L) → (Fin K → Fin m → Bool) → Fin W
  | 0, _, _, _ => s
  | K + 1, m, hk, blocks =>
      let prev := robpRunBlocks M s k K m (by
        have hle : K * m ≤ (K + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ K)
        omega) (fun j => blocks j.castSucc)
      robpRunFrom M prev (k + K * m) m (by
        have heq : (K + 1) * m = K * m + m := Nat.succ_mul K m
        omega) (blocks (Fin.last K))

/-- Compatibility of `robpRunFrom` on `joinMulBits blocks` with block-wise `robpRunBlocks`. -/
theorem robpRunFrom_joinMulBits {W L : Nat} (M : ROBP W L) (s : Fin W) (k K m : Nat)
    (hk : k + K * m ≤ L) (blocks : Fin K → Fin m → Bool) :
    robpRunFrom M s k (K * m) hk (joinMulBits blocks) =
      robpRunBlocks M s k K m hk blocks := by
  induction K with
  | zero =>
      rw [robpRunFrom_cast M s k (Nat.zero_mul m)]
      rfl
  | succ K ih =>
      have hcast := robpRunFrom_cast M s k (Nat.succ_mul K m) hk (joinMulBits blocks)
      have hle : K * m ≤ (K + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ K)
      rw [hcast, robpRunFrom_add]
      dsimp only [robpRunBlocks]
      by_cases hm : 0 < m
      · have hfst : (splitAddBits (a := K * m) (b := m)
            (fun i => joinMulBits blocks ⟨i.1, by have := i.isLt; rw [Nat.succ_mul]; omega⟩)).1 =
            joinMulBits (fun j : Fin K => blocks j.castSucc) := by
          funext i
          have hdiv : i.1 / m < K := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm K m))
          simp only [splitAddBits, joinMulBits, hm, ↓reduceDIte]
          rfl
        have hsnd : (splitAddBits (a := K * m) (b := m)
            (fun i => joinMulBits blocks ⟨i.1, by have := i.isLt; rw [Nat.succ_mul]; omega⟩)).2 =
            blocks (Fin.last K) := by
          funext j
          have hdiv : (K * m + j.1) / m = K := by
            rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
          have hmod : (K * m + j.1) % m = j.1 := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
          simp only [splitAddBits, joinMulBits, hm, ↓reduceDIte]
          congr 1 <;> apply Fin.ext <;> dsimp only <;> [exact hdiv; exact hmod]
        rw [hfst, hsnd, ih (by omega)]
      · have hm0 : m = 0 := by omega
        subst hm0
        dsimp only [robpRunFrom]
        have heq := ih (by omega) (fun j => blocks j.castSucc)
        simp only [Nat.mul_zero] at heq ⊢
        simpa [splitAddBits, robpRunFrom] using heq

private theorem robpRunBlocks_cast {W L : Nat} (M : ROBP W L) (s : Fin W) (k : Nat)
    {K₁ K₂ : Nat} (hK : K₁ = K₂) (m : Nat) (hk : k + K₁ * m ≤ L) (blocks : Fin K₁ → Fin m → Bool) :
    robpRunBlocks M s k K₁ m hk blocks =
      robpRunBlocks M s k K₂ m (hK ▸ hk) (fun j => blocks ⟨j.1, hK ▸ j.isLt⟩) := by
  subst hK; rfl

private theorem robpRunFrom_k_congr {W L : Nat} (M : ROBP W L) (s : Fin W)
    {k₁ k₂ m : Nat} (hk : k₁ = k₂) (h1 : k₁ + m ≤ L) (bits : Fin m → Bool) :
    robpRunFrom M s k₁ m h1 bits = robpRunFrom M s k₂ m (hk ▸ h1) bits := by
  subst hk; rfl

/-- Splitting `robpRunBlocks` at an intermediate block boundary `K₁ ≤ K₁ + K₂`. -/
theorem robpRunBlocks_split {W L : Nat} (M : ROBP W L) (s : Fin W) (k K₁ K₂ m : Nat)
    (hk : k + (K₁ + K₂) * m ≤ L) (blocks : Fin (K₁ + K₂) → Fin m → Bool) :
    robpRunBlocks M s k (K₁ + K₂) m hk blocks =
      robpRunBlocks M
        (robpRunBlocks M s k K₁ m (by
          have hle : K₁ * m ≤ (K₁ + K₂) * m := Nat.mul_le_mul_right m (Nat.le_add_right K₁ K₂)
          omega) (fun j => blocks ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right K₁ K₂)⟩))
        (k + K₁ * m) K₂ m (by rw [Nat.add_mul] at hk; omega)
        (fun j => blocks ⟨K₁ + j.1, by omega⟩) := by
  induction K₂ with
  | zero => rfl
  | succ K₂ ih =>
      rw [robpRunBlocks_cast M s k (Nat.add_assoc K₁ K₂ 1).symm m hk blocks]
      dsimp only [robpRunBlocks]
      have hle : (K₁ + K₂) * m ≤ (K₁ + (K₂ + 1)) * m := Nat.mul_le_mul_right m (by omega)
      rw [ih (Nat.le_trans (Nat.add_le_add_left hle k) hk)]
      have hk_eq : k + (K₁ + K₂) * m = k + K₁ * m + K₂ * m := by rw [Nat.add_mul]; ring
      rw [robpRunFrom_k_congr M _ hk_eq]
      exact congrArg (robpRunFrom M _ _ m _) (congrArg blocks (Fin.ext (by simp [Fin.last])))

/-- Acceptance Boolean value `robpEval M x` on full input `x : Fin L → Bool`. -/
def robpEval {W L : Nat} (M : ROBP W L) (x : Fin L → Bool) : Bool :=
  M.acc (robpRunFrom M M.start 0 L (by omega) x)

/-- Acceptance probability `probEvent D (robpEval M)` of an ROBP `M` under distribution `D`. -/
def robpProb {W L : Nat} (M : ROBP W L) (D : Dist (Fin L → Bool)) : ℚ :=
  probEvent D (robpEval M)

/-- Generator `G : Seed → (Fin L → Bool)` `ε`-fools every width-`W` length-`L` ROBP `M`. -/
def robpFools {Seed : Type} [Fintype Seed] [Nonempty Seed]
    (W L : Nat) (G : Seed → (Fin L → Bool)) (ε : ℚ) : Prop :=
  ∀ M : ROBP W L, |robpProb M (mapDist G (unifDist Seed)) - robpProb M (unifDist (Fin L → Bool))| ≤ ε

/-- Uniformity of `joinMulBits` on `unifDist (Fin a → Fin b → Bool)`. -/
theorem mapDist_joinMulBits_unif (a b : Nat) :
    mapDist (joinMulBits (a := a) (b := b)) (unifDist (Fin a → Fin b → Bool)) =
      unifDist (Fin (a * b) → Bool) :=
  mapDist_unif_of_bijective (splitMulBitsEquiv a b).symm (splitMulBitsEquiv a b).symm.bijective

private theorem sum_fin_update_avg {K : Nat} {α : Type} [Fintype α] [Nonempty α]
    (k₀ : Fin K) (g : (Fin K → α) → ℚ) :
    ∑ f : Fin K → α, g f =
      (Fintype.card α : ℚ)⁻¹ * ∑ f : Fin K → α, ∑ a : α, g (Function.update f k₀ a) := by
  let swapFn : (Fin K → α) × α → (Fin K → α) × α :=
    fun pr => (Function.update pr.1 k₀ pr.2, pr.1 k₀)
  have hbij : Function.Bijective swapFn := Function.Involutive.bijective fun ⟨f, a⟩ => by
    simp only [swapFn, Function.update_self]
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases hj : j = k₀
    · subst hj; simp [Function.update]
    · simp [Function.update, hj]
  have hsum_eq : ∑ pr : (Fin K → α) × α, g (swapFn pr).1 =
      ∑ pr : (Fin K → α) × α, g pr.1 :=
    Fintype.sum_bijective swapFn hbij (fun pr => g (swapFn pr).1) (fun pr => g pr.1) (fun _ => rfl)
  have hLHS : ∑ pr : (Fin K → α) × α, g pr.1 = (Fintype.card α : ℚ) * ∑ f : Fin K → α, g f := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have hRHS : ∑ pr : (Fin K → α) × α, g (swapFn pr).1 =
      ∑ f : Fin K → α, ∑ a : α, g (Function.update f k₀ a) := by rw [Fintype.sum_prod_type]
  have hcard_ne : (Fintype.card α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← hRHS, hsum_eq, hLHS]
  field_simp [hcard_ne]

private theorem sum_unif_update_avg {K : Nat} {α : Type} [Fintype α] [Nonempty α]
    (k₀ : Fin K) (g : (Fin K → α) → ℚ) :
    ∑ f : Fin K → α, (unifDist (Fin K → α)).p f * g f =
      ∑ f : Fin K → α, (unifDist (Fin K → α)).p f *
        ∑ a : α, (unifDist α).p a * g (Function.update f k₀ a) := by
  simp_rw [unifDist_apply, ← Finset.mul_sum]
  congr 1
  rw [sum_fin_update_avg k₀ g, Finset.mul_sum]

/-- **Generic Block-Source Recycling ROBP Fooling Theorem (Nisan–Zuckerman Section 3):**
recycling a source `X ~ D_X` (`HasMaxProb D_X p₀`) across `K` independent block seeds `ys : Fin K → β`
via block extractor `B : α → β → (Fin m → Bool)` fools every width-`W` length-`K*m` ROBP within
`K * (δ + ε)` whenever every `δ/W`-dense conditional fiber of `D_X` extracts within `ε` of uniform. -/
theorem robp_block_recycling_hybrid {α β : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    [Fintype β] [Nonempty β]
    {W K m : Nat} {p₀ δ ε : ℚ} (D_X : Dist α) (hmaxX : HasMaxProb D_X p₀)
    (hδ0 : 0 < δ) (hε0 : 0 ≤ ε)
    (B : α → β → (Fin m → Bool))
    (hB_ext : ∀ D' : Dist α, HasMaxProb D' (p₀ * (W : ℚ) / δ) →
      tvDist (mapDist (fun pr : α × β => B pr.1 pr.2) (prodDist D' (unifDist β)))
        (unifDist (Fin m → Bool)) ≤ ε) :
    ∀ M : ROBP W (K * m),
      |robpProb M (mapDist (fun xys : α × (Fin K → β) =>
          joinMulBits (fun j : Fin K => B xys.1 (xys.2 j))) (prodDist D_X (unifDist (Fin K → β)))) -
        robpProb M (unifDist (Fin (K * m) → Bool))| ≤ (K : ℚ) * (δ + ε) := by
  intro M
  have : Nonempty (Fin W) := ⟨M.start⟩
  let hybProb : Nat → ℚ := fun k =>
    ∑ x : α, D_X.p x * ∑ ys : Fin K → β, (unifDist (Fin K → β)).p ys *
      ∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us *
        if robpEval M (joinMulBits (fun l : Fin K => if l.1 < k then B x (ys l) else us l)) = true
        then 1 else 0
  have hhyb_K : hybProb K =
      robpProb M (mapDist (fun xys : α × (Fin K → β) =>
        joinMulBits (fun j : Fin K => B xys.1 (xys.2 j))) (prodDist D_X (unifDist (Fin K → β)))) := by
    rw [robpProb, probEvent_mapDist]
    unfold probEvent
    rw [Fintype.sum_prod_type]
    dsimp only [hybProb, prodDist]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ys _ => ?_
    have hcon' : ∀ us : Fin K → Fin m → Bool,
        (if robpEval M (joinMulBits (fun l : Fin K => if l.1 < K then B x (ys l) else us l)) = true
          then (1 : ℚ) else 0) =
        if robpEval M (joinMulBits (fun l : Fin K => B x (ys l))) = true then 1 else 0 := fun us => by
      have hfn : (fun l : Fin K => if l.1 < K then B x (ys l) else us l) =
          fun l : Fin K => B x (ys l) := by funext l; simp [l.isLt]
      rw [hfn]
    simp_rw [hcon', ← Finset.sum_mul, (unifDist _).sum_one, one_mul]
    split_ifs <;> ring
  have hhyb_0 : hybProb 0 = robpProb M (unifDist (Fin (K * m) → Bool)) := by
    rw [robpProb, ← mapDist_joinMulBits_unif K m, probEvent_mapDist]
    unfold probEvent
    dsimp only [hybProb]
    have h0_eq : ∀ (x : α) (ys : Fin K → β) (us : Fin K → Fin m → Bool),
        joinMulBits (fun l : Fin K => if l.1 < 0 then B x (ys l) else us l) =
          joinMulBits us := fun _ _ us => congrArg joinMulBits (funext fun l => by simp)
    simp_rw [h0_eq]
    have hsum_y : (∑ ys : Fin K → β, (unifDist (Fin K → β)).p ys *
        ∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us *
          (if robpEval M (joinMulBits us) = true then (1 : ℚ) else 0)) =
        ∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us *
          (if robpEval M (joinMulBits us) = true then 1 else 0) := by
      rw [← Finset.sum_mul, (unifDist _).sum_one, one_mul]
    simp_rw [hsum_y, ← Finset.sum_mul, D_X.sum_one, one_mul]
    refine Finset.sum_congr rfl fun us _ => by split_ifs <;> ring
  have hstep : ∀ k : Nat, k < K → |hybProb (k + 1) - hybProb k| ≤ δ + ε := by
    intro k hk
    let k₀ : Fin K := ⟨k, hk⟩
    let prefState : (Fin K → β) → α → Fin W := fun ys x =>
      robpRunBlocks M M.start 0 k m (by
        have hle : k * m ≤ K * m := Nat.mul_le_mul_right m (le_of_lt hk)
        omega) (fun j => B x (ys ⟨j.1, lt_trans j.isLt hk⟩))
    let contEval : Fin W → (Fin K → Fin m → Bool) → (Fin m → Bool) → Bool := fun z us blk =>
      M.acc (robpRunBlocks M (robpRunFrom M z (k * m) m (by
          have hle : (k + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
          rw [Nat.succ_mul] at hle; omega) blk)
        ((k + 1) * m) (K - (k + 1)) m (by
          have hle : (k + 1 + (K - (k + 1))) * m = K * m := by rw [Nat.add_sub_of_le hk]
          rw [Nat.add_mul] at hle; omega)
        (fun j => us ⟨k + 1 + j.1, by omega⟩))
    have heval_step : ∀ (bStep : Bool) (x : α) (ys : Fin K → β) (us : Fin K → Fin m → Bool),
        robpEval M (joinMulBits (fun l : Fin K =>
          if l.1 < k then B x (ys l)
          else if l = k₀ then (if bStep then B x (ys k₀) else us k₀)
          else us l)) =
        contEval (prefState ys x) us (if bStep then B x (ys k₀) else us k₀) := by
      intro bStep x ys us
      unfold robpEval
      rw [robpRunFrom_joinMulBits]
      have hK_eq : K = k + (1 + (K - (k + 1))) := by omega
      let blocks' : Fin (k + (1 + (K - (k + 1)))) → Fin m → Bool := fun l =>
        let l' : Fin K := ⟨l.1, by omega⟩
        if l'.1 < k then B x (ys l')
        else if l' = k₀ then (if bStep then B x (ys k₀) else us k₀)
        else us l'
      have hcast_gen : ∀ {N : Nat} (hN : K = N) (hL : 0 + N * m ≤ K * m)
          (b₁ : Fin K → Fin m → Bool) (b₂ : Fin N → Fin m → Bool),
          (∀ i (hi : i < K), b₁ ⟨i, hi⟩ = b₂ ⟨i, hN ▸ hi⟩) →
          robpRunBlocks M M.start 0 K m (by omega) b₁ = robpRunBlocks M M.start 0 N m hL b₂ := by
        intro N hN hL b₁ b₂ hb; subst hN; congr 1; funext i; exact hb i.1 i.isLt
      have hcast := hcast_gen hK_eq (by rw [← hK_eq]; omega)
        (fun l : Fin K => if l.1 < k then B x (ys l)
          else if l = k₀ then (if bStep then B x (ys k₀) else us k₀) else us l)
        blocks' (fun _ _ => rfl)
      rw [hcast, robpRunBlocks_split M M.start 0 k (1 + (K - (k + 1))) m]
      have hpref_match : (fun j : Fin k => blocks' ⟨j.1, by omega⟩) =
          fun j : Fin k => B x (ys ⟨j.1, lt_trans j.isLt hk⟩) := by
        funext j; dsimp only [blocks']; simp [j.isLt]
      rw [hpref_match]
      change M.acc (robpRunBlocks M (prefState ys x) (0 + k * m) (1 + (K - (k + 1))) m _ _) = _
      rw [robpRunBlocks_split M (prefState ys x) (0 + k * m) 1 (K - (k + 1)) m]
      have hk1m : (k + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
      have hblk1 : robpRunBlocks M (prefState ys x) (0 + k * m) 1 m (by rw [Nat.succ_mul] at hk1m; omega)
          (fun j : Fin 1 => blocks' ⟨k + j.1, by omega⟩) =
          robpRunFrom M (prefState ys x) (k * m) m (by rw [Nat.succ_mul] at hk1m; omega)
            (if bStep then B x (ys k₀) else us k₀) := by
        dsimp only [robpRunBlocks]
        have h0 : blocks' ⟨k + (Fin.last 0).1, by omega⟩ =
            (if bStep then B x (ys k₀) else us k₀) := by
          dsimp only [blocks', Fin.last]
          have hnk : ¬ (k < k) := Nat.lt_irrefl k
          have hek : (⟨k, hk⟩ : Fin K) = k₀ := rfl
          simp [hnk, hek]
        rw [h0, robpRunFrom_k_congr M _ (show 0 + k * m + 0 * m = k * m by simp)]
      have hsuf_match : (fun j : Fin (K - (k + 1)) =>
          blocks' ⟨k + (1 + j.1), by omega⟩) =
          fun j : Fin (K - (k + 1)) => us ⟨k + 1 + j.1, by omega⟩ := by
        funext j; dsimp only [blocks']
        have hnk : ¬ (k + (1 + j.1) < k) := by omega
        have hne : (⟨k + (1 + j.1), by omega⟩ : Fin K) ≠ k₀ := fun h => by
          have := congrArg Fin.val h; simp [k₀] at this
        simp [hnk, hne, Nat.add_assoc]
      rw [hblk1, hsuf_match]
      dsimp only [contEval]
      have hoff : 0 + k * m + 1 * m = (k + 1) * m := by ring
      have hblk_k_congr : ∀ (s : Fin W) {k₁ k₂ : Nat} (hk' : k₁ = k₂)
          (h1 : k₁ + (K - (k + 1)) * m ≤ K * m) (blk : Fin (K - (k + 1)) → Fin m → Bool),
          robpRunBlocks M s k₁ (K - (k + 1)) m h1 blk =
          robpRunBlocks M s k₂ (K - (k + 1)) m (hk' ▸ h1) blk := fun _ _ _ hk' _ _ => by subst hk'; rfl
      rw [hblk_k_congr _ hoff]
    have hhyb_split : ∀ bStep : Bool,
        hybProb (if bStep then k + 1 else k) =
        ∑ ys : Fin K → β, (unifDist (Fin K → β)).p ys *
          ∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us *
            ∑ x : α, D_X.p x *
              ∑ yNew : β, (unifDist β).p yNew *
                ∑ uNew : Fin m → Bool, (unifDist (Fin m → Bool)).p uNew *
                  (if contEval (prefState ys x) us (if bStep then B x yNew else uNew) = true
                  then 1 else 0) := by
      intro bStep
      let coreFn : α → (Fin K → β) → (Fin K → Fin m → Bool) → ℚ := fun x ys us =>
        if contEval (prefState ys x) us (if bStep then B x (ys k₀) else us k₀) = true then 1 else 0
      have hupd_ys : ∀ ys : Fin K → β, ∀ yNew : β, ∀ x : α,
          prefState (Function.update ys k₀ yNew) x = prefState ys x := fun ys yNew x => by
        dsimp only [prefState]
        congr 1; funext j
        have hne : (⟨j.1, lt_trans j.isLt hk⟩ : Fin K) ≠ k₀ := fun h => by
          have hv := congrArg Fin.val h; simp [k₀] at hv; exact absurd hv (ne_of_lt j.isLt)
        simp [Function.update, hne]
      have hupd_us : ∀ us : Fin K → Fin m → Bool, ∀ uNew : Fin m → Bool, ∀ z : Fin W, ∀ blk,
          contEval z (Function.update us k₀ uNew) blk = contEval z us blk := fun us uNew z blk => by
        dsimp only [contEval]
        congr 2; funext j
        have hne : (⟨k + 1 + j.1, by omega⟩ : Fin K) ≠ k₀ := fun h => by
          have hv := congrArg Fin.val h; simp [k₀] at hv; omega
        simp [Function.update, hne]
      have hcore_eq : ∀ ys yNew us uNew x,
          coreFn x (Function.update ys k₀ yNew) (Function.update us k₀ uNew) =
          if contEval (prefState ys x) us (if bStep then B x yNew else uNew) = true
          then 1 else 0 := fun ys yNew us uNew x => by
        dsimp only [coreFn]
        rw [Function.update_self, Function.update_self, hupd_ys, hupd_us]
      have hvec : ∀ (x : α) (ys : Fin K → β) (us : Fin K → Fin m → Bool),
          (fun l : Fin K => if l.1 < (if bStep = true then k + 1 else k)
            then B x (ys l) else us l) =
          fun l : Fin K => if l.1 < k then B x (ys l)
            else if l = k₀ then (if bStep = true then B x (ys k₀) else us k₀)
            else us l := fun x ys us => by
        funext l
        by_cases hlk : l.1 < k
        · cases bStep <;> simp [hlk, Nat.lt_succ_of_lt hlk]
        · by_cases hlk0 : l = k₀
          · subst hlk0
            cases bStep <;> simp [show ¬ (k₀.1 < k) by simp [k₀], show k₀.1 < k + 1 by simp [k₀]]
          · have hnotlt_succ : ¬ (l.1 < k + 1) := by
              have : l.1 ≠ k := fun h => hlk0 (Fin.ext h); omega
            cases bStep <;> simp [hlk, hnotlt_succ, hlk0]
      have hstep_val : ∀ (x : α) (ys : Fin K → β) (us : Fin K → Fin m → Bool),
          robpEval M (joinMulBits (fun l : Fin K => if l.1 < (if bStep = true then k + 1 else k)
            then B x (ys l) else us l)) =
          contEval (prefState ys x) us (if bStep = true then B x (ys k₀) else us k₀) := fun x ys us => by
        rw [hvec x ys us]
        exact heval_step bStep x ys us
      dsimp only [hybProb]
      simp_rw [hstep_val]
      change (∑ x : α, D_X.p x * ∑ ys : Fin K → β, (unifDist (Fin K → β)).p ys *
        ∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us * coreFn x ys us) = _
      calc
        ∑ x : α, D_X.p x * ∑ ys : Fin K → β, (unifDist (Fin K → β)).p ys *
            ∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us * coreFn x ys us
            = ∑ x : α, D_X.p x * ∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us *
                ∑ ys : Fin K → β, (unifDist (Fin K → β)).p ys * coreFn x ys us := by
              refine Finset.sum_congr rfl fun x _ => congrArg (D_X.p x * ·) ?_
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun us _ => Finset.sum_congr rfl fun ys _ => by ring
        _ = ∑ x : α, D_X.p x * ∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us *
              ∑ ys : Fin K → β, (unifDist (Fin K → β)).p ys *
                ∑ yNew : β, (unifDist β).p yNew * coreFn x (Function.update ys k₀ yNew) us := by
              refine Finset.sum_congr rfl fun x _ => congrArg (D_X.p x * ·) ?_
              refine Finset.sum_congr rfl fun us _ => congrArg ((unifDist _).p us * ·) ?_
              exact sum_unif_update_avg k₀ (fun ys => coreFn x ys us)
        _ = ∑ ys : Fin K → β, (unifDist (Fin K → β)).p ys *
              ∑ x : α, D_X.p x * ∑ yNew : β, (unifDist β).p yNew *
                ∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us *
                  coreFn x (Function.update ys k₀ yNew) us := by
              simp_rw [Finset.mul_sum]
              calc
                ∑ x : α, ∑ us : Fin K → Fin m → Bool, ∑ ys : Fin K → β, ∑ yNew : β,
                    D_X.p x * ((unifDist (Fin K → Fin m → Bool)).p us *
                      ((unifDist (Fin K → β)).p ys * ((unifDist β).p yNew *
                        coreFn x (Function.update ys k₀ yNew) us)))
                    = ∑ x : α, ∑ ys : Fin K → β, ∑ yNew : β, ∑ us : Fin K → Fin m → Bool,
                        D_X.p x * ((unifDist (Fin K → Fin m → Bool)).p us *
                          ((unifDist (Fin K → β)).p ys * ((unifDist β).p yNew *
                            coreFn x (Function.update ys k₀ yNew) us))) := by
                      refine Finset.sum_congr rfl fun x _ => ?_
                      rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun ys _ => Finset.sum_comm
                _ = ∑ ys : Fin K → β, ∑ x : α, ∑ yNew : β, ∑ us : Fin K → Fin m → Bool, _ :=
                      Finset.sum_comm
                _ = _ := by
                      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ ys : Fin K → β, (unifDist (Fin K → β)).p ys *
              ∑ x : α, D_X.p x * ∑ yNew : β, (unifDist β).p yNew *
                ∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us *
                  ∑ uNew : Fin m → Bool, (unifDist (Fin m → Bool)).p uNew *
                    coreFn x (Function.update ys k₀ yNew) (Function.update us k₀ uNew) := by
              refine Finset.sum_congr rfl fun ys _ => congrArg ((unifDist _).p ys * ·) ?_
              refine Finset.sum_congr rfl fun x _ => congrArg (D_X.p x * ·) ?_
              refine Finset.sum_congr rfl fun yNew _ => congrArg ((unifDist β).p yNew * ·) ?_
              exact sum_unif_update_avg k₀ (fun us => coreFn x (Function.update ys k₀ yNew) us)
        _ = _ := by
              simp_rw [hcore_eq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ys _ => ?_
              calc
                (∑ x : α, ∑ yNew : β, ∑ us : Fin K → Fin m → Bool, ∑ uNew : Fin m → Bool,
                    (unifDist (Fin K → β)).p ys * (D_X.p x * ((unifDist β).p yNew *
                      ((unifDist (Fin K → Fin m → Bool)).p us * ((unifDist (Fin m → Bool)).p uNew *
                        (if contEval (prefState ys x) us (if bStep then B x yNew else uNew) = true
                          then 1 else 0))))))
                    = ∑ x : α, ∑ us : Fin K → Fin m → Bool, ∑ yNew : β, ∑ uNew : Fin m → Bool, _ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ us : Fin K → Fin m → Bool, ∑ x : α, ∑ yNew : β, ∑ uNew : Fin m → Bool, _ :=
                      Finset.sum_comm
                _ = _ := by
                      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [show hybProb (k + 1) = hybProb (if true then k + 1 else k) by rfl]
    rw [show hybProb k = hybProb (if false then k + 1 else k) by rfl]
    rw [hhyb_split true, hhyb_split false, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ ys : Fin K → β, |(unifDist (Fin K → β)).p ys *
            (∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us * _) -
          (unifDist (Fin K → β)).p ys *
            (∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us * _)|
          ≤ ∑ ys : Fin K → β, (unifDist (Fin K → β)).p ys * (δ + ε) := by
            refine Finset.sum_le_sum fun ys _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg ((unifDist _).nonneg ys)]
            refine mul_le_mul_of_nonneg_left ?_ ((unifDist _).nonneg ys)
            rw [← Finset.sum_sub_distrib]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            calc
              ∑ us : Fin K → Fin m → Bool, |(unifDist (Fin K → Fin m → Bool)).p us * _ -
                    (unifDist (Fin K → Fin m → Bool)).p us * _|
                  ≤ ∑ us : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p us * (δ + ε) := by
                    refine Finset.sum_le_sum fun us _ => ?_
                    rw [← mul_sub, abs_mul, abs_of_nonneg ((unifDist _).nonneg us)]
                    refine mul_le_mul_of_nonneg_left ?_ ((unifDist _).nonneg us)
                    let J := bindDist D_X (fun x => diracDist (prefState ys x))
                    have hcond := maxProb_slice_conditioning D_X (prefState ys) hmaxX hδ0
                    let goodZ : Fin W → Bool :=
                      fun z => decide (δ / (Fintype.card (Fin W) : ℚ) ≤ (marginalSnd J).p z)
                    have hfib : ∀ bStep : Bool,
                        (∑ x : α, D_X.p x * ∑ yNew : β, (unifDist β).p yNew *
                          ∑ uNew : Fin m → Bool, (unifDist (Fin m → Bool)).p uNew *
                            (if contEval (prefState ys x) us (if bStep then B x yNew else uNew) = true
                            then 1 else 0)) =
                        ∑ z : Fin W, if hz : 0 < (marginalSnd J).p z then
                          (marginalSnd J).p z *
                            probEvent (if bStep then
                                mapDist (fun xy : α × β => B xy.1 xy.2)
                                  (prodDist (condSndFiber J z hz) (unifDist β))
                              else unifDist (Fin m → Bool)) (contEval z us)
                        else 0 := by
                      intro bStep
                      let G : α → Fin W → ℚ := fun x z =>
                        ∑ yNew : β, (unifDist β).p yNew *
                          ∑ uNew : Fin m → Bool, (unifDist (Fin m → Bool)).p uNew *
                            (if contEval z us (if bStep then B x yNew else uNew) = true then 1 else 0)
                      change (∑ x : α, D_X.p x * G x (prefState ys x)) = _
                      have hlhs_z : ∀ x : α, G x (prefState ys x) =
                          ∑ z : Fin W, if prefState ys x = z then G x z else 0 := fun x => by simp
                      simp_rw [hlhs_z, Finset.mul_sum]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun z _ => ?_
                      by_cases hz : 0 < (marginalSnd J).p z
                      · simp only [hz, ↓reduceDIte]
                        have hJ : ∀ x : α, J.p (x, z) = if prefState ys x = z then D_X.p x else 0 := fun x => by
                          dsimp only [J, bindDist, diracDist]
                          by_cases hpx : prefState ys x = z <;> simp [hpx, Ne.symm]
                        have hmul_z : ∀ x : α, D_X.p x * (if prefState ys x = z then G x z else 0) =
                            (marginalSnd J).p z * ((condSndFiber J z hz).p x * G x z) := fun x => by
                          dsimp only [condSndFiber]
                          rw [hJ x]
                          have hne : (marginalSnd J).p z ≠ 0 := ne_of_gt hz
                          by_cases hpx : prefState ys x = z
                          · simp only [hpx, ↓reduceIte]; field_simp [hne]
                          · simp only [hpx, ↓reduceIte, mul_zero, zero_div]; ring
                        simp_rw [hmul_z, ← Finset.mul_sum]
                        congr 1
                        cases bStep
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          have hsimp : ∀ x : α, (condSndFiber J z hz).p x * G x z =
                              (condSndFiber J z hz).p x * probEvent (unifDist (Fin m → Bool)) (contEval z us) :=
                            fun x => by
                              dsimp only [G]
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              congr 1
                              rw [← Finset.sum_mul, (unifDist β).sum_one, one_mul]
                              unfold probEvent
                              refine Finset.sum_congr rfl fun uNew _ => by split_ifs <;> ring
                          simp_rw [hsimp, ← Finset.sum_mul, (condSndFiber J z hz).sum_one, one_mul]
                        · simp only [↓reduceIte]
                          rw [probEvent_mapDist]
                          unfold probEvent
                          rw [Fintype.sum_prod_type]
                          dsimp only [prodDist, G]
                          simp only [↓reduceIte]
                          refine Finset.sum_congr rfl fun x _ => ?_
                          rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl fun yNew _ => ?_
                          have hf : (∑ uNew : Fin m → Bool, (unifDist (Fin m → Bool)).p uNew *
                                if contEval z us (B x yNew) = true then 1 else 0) =
                              if contEval z us (B x yNew) = true then 1 else 0 := by
                            rw [← Finset.sum_mul, (unifDist (Fin m → Bool)).sum_one, one_mul]
                          rw [hf]
                          split_ifs <;> ring
                      · simp only [hz, ↓reduceDIte]
                        have hm0 : (marginalSnd J).p z = 0 :=
                          le_antisymm (not_lt.mp hz) ((marginalSnd J).nonneg z)
                        refine Finset.sum_eq_zero fun x _ => ?_
                        by_cases hpx : prefState ys x = z
                        · simp only [hpx, ↓reduceIte]
                          have hle : D_X.p x ≤ (marginalSnd J).p z := by
                            rw [marginalSnd_apply]
                            have hJ : J.p (x, z) = D_X.p x := by dsimp only [J, bindDist, diracDist]; simp [hpx]
                            exact hJ ▸ Finset.single_le_sum (fun a _ => J.nonneg (a, z)) (Finset.mem_univ x)
                          simp [le_antisymm (by linarith) (D_X.nonneg x)]
                        · simp [hpx]
                    rw [hfib true, hfib false, ← Finset.sum_sub_distrib]
                    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                    calc
                      ∑ z : Fin W, |(if hz : 0 < (marginalSnd J).p z then
                            (marginalSnd J).p z * probEvent _ (contEval z us) else 0) -
                          (if hz : 0 < (marginalSnd J).p z then
                            (marginalSnd J).p z * probEvent _ (contEval z us) else 0)|
                          ≤ ∑ z : Fin W, ((if (!goodZ z) = true then (marginalSnd J).p z else 0) +
                              (if goodZ z = true then (marginalSnd J).p z * ε else 0)) := by
                            refine Finset.sum_le_sum fun z _ => ?_
                            by_cases hz : 0 < (marginalSnd J).p z
                            · simp only [hz, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
                              rw [← mul_sub, abs_mul, abs_of_nonneg ((marginalSnd J).nonneg z)]
                              by_cases hgz : goodZ z = true
                              · simp only [hgz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
                                refine mul_le_mul_of_nonneg_left ?_ ((marginalSnd J).nonneg z)
                                obtain ⟨_, hmax_z⟩ := hcond.2 z hgz
                                exact le_trans (abs_probEvent_sub_le_tvDist _ _ _)
                                  (hB_ext (condSndFiber J z hz) (by simpa [Fintype.card_fin] using hmax_z))
                              · have hgzf : goodZ z = false := Bool.eq_false_iff.mpr hgz
                                simp only [hgzf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, add_zero]
                                refine mul_le_of_le_one_right ((marginalSnd J).nonneg z) ?_
                                let Pz := mapDist (fun xy : α × β => B xy.1 xy.2)
                                  (prodDist (condSndFiber J z hz) (unifDist β))
                                have hP0 := probEvent_nonneg Pz (contEval z us)
                                have hP1 := probEvent_le_one Pz (contEval z us)
                                have hQ0 := probEvent_nonneg (unifDist (Fin m → Bool)) (contEval z us)
                                have hQ1 := probEvent_le_one (unifDist (Fin m → Bool)) (contEval z us)
                                exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
                            · simp only [hz, ↓reduceDIte, sub_self, abs_zero]
                              have hmz := (marginalSnd J).nonneg z
                              have hmze := mul_nonneg hmz hε0
                              split_ifs <;> linarith
                      _ = probEvent (marginalSnd J) (fun z => !goodZ z) +
                            (∑ z : Fin W, if goodZ z = true then (marginalSnd J).p z else 0) * ε := by
                          rw [Finset.sum_add_distrib, Finset.sum_mul]
                          congr 1; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
                      _ ≤ δ + 1 * ε := by
                          refine add_le_add hcond.1 (mul_le_mul_of_nonneg_right ?_ hε0)
                          calc
                            ∑ z : Fin W, (if goodZ z = true then (marginalSnd J).p z else 0)
                                ≤ ∑ z : Fin W, (marginalSnd J).p z := Finset.sum_le_sum fun z _ => by
                                  split_ifs; exact le_rfl; exact (marginalSnd J).nonneg z
                            _ = 1 := (marginalSnd J).sum_one
                      _ = δ + ε := by ring
              _ = δ + ε := by rw [← Finset.sum_mul, (unifDist _).sum_one, one_mul]
      _ = δ + ε := by rw [← Finset.sum_mul, (unifDist _).sum_one, one_mul]
  have htri : ∀ k : Nat, k ≤ K → |hybProb k - hybProb 0| ≤ (k : ℚ) * (δ + ε) := by
    intro k hk
    induction k with
    | zero => simp [abs_zero]
    | succ k' ih =>
        have hle : |hybProb (k' + 1) - hybProb 0| ≤
            |hybProb (k' + 1) - hybProb k'| + |hybProb k' - hybProb 0| :=
          abs_sub_le _ _ _
        calc
          |hybProb (k' + 1) - hybProb 0|
              ≤ (δ + ε) + (k' : ℚ) * (δ + ε) := le_trans hle (add_le_add (hstep k' hk) (ih (Nat.le_of_lt hk)))
          _ = ((k' + 1 : Nat) : ℚ) * (δ + ε) := by push_cast; ring
  rw [← hhyb_K, ← hhyb_0]
  exact htri K le_rfl

open Classical in
/-- **Nisan–Zuckerman Algebraic Block-Source Recycling ROBP Fooling Theorem:**
applying `robp_block_recycling_hybrid` to `nzBlockExtAlg` proves that recycling an `n = t * p`-bit
uniform source across `K` independent algebraic extraction seeds fools every width-`W` length-`K * (r * m₀)`
ROBP within `K * (δ₁ + r * nzBlockStepErr p rMom t m₀ L γ δ₂)`. -/
theorem nzBlockAlgRecycling_fools_robp {p rMom r t m₀ kMin kSub W K L : Nat} [Fact p.Prime]
    (hrm : 1 ≤ rMom) (ht : t ≤ p) (htpos : 1 ≤ t) (hm₀ : 8 * m₀ ≤ t) (hL : 1 ≤ L)
    (h58 : 5 * (t * p) ≤ 8 * kSub) (hkMargin : kSub + r * t ≤ kMin)
    {γ δ₁ δ₂ : ℚ} (hγ0 : 0 < γ) (hγhalf : γ ≤ 1 / 2)
    (hδ₁0 : 0 < δ₁) (hδ₂0 : 0 < δ₂)
    (hWpow : (W : ℚ) * (2 : ℚ) ^ kMin ≤ (2 : ℚ) ^ (t * p) * δ₁)
    (hδ₂pow : ((1 : ℚ) / 2) ^ (kMin - (kSub + r * t)) ≤ δ₂)
    (hηhalf : dyadicRho ^ L ≤ 1 / 2) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    robpFools W (K * (r * m₀))
      (fun xys : (Fin (t * p) → Bool) × (Fin K → ToeplitzSeed m₀ t × PolySeeds p rMom r) =>
        joinMulBits (fun j : Fin K => joinMulBits (nzBlockExtAlg hp xys.1 (xys.2 j))))
      ((K : ℚ) * (δ₁ + (r : ℚ) * nzBlockStepErr p rMom t m₀ L γ δ₂)) := by
  intro hp M
  have hmaxX : HasMaxProb (unifDist (Fin (t * p) → Bool)) ((1 : ℚ) / 2 ^ (t * p)) := fun _ => by
    simp [unifDist, Fintype.card_pi, Fintype.card_bool]
  have hε0 : 0 ≤ (r : ℚ) * nzBlockStepErr p rMom t m₀ L γ δ₂ :=
    mul_nonneg (Nat.cast_nonneg r) (nzBlockStepErr_nonneg hγ0 hδ₂0)
  have hhyb := robp_block_recycling_hybrid (unifDist (Fin (t * p) → Bool)) hmaxX hδ₁0 hε0
    (fun x (s : ToeplitzSeed m₀ t × PolySeeds p rMom r) => joinMulBits (nzBlockExtAlg hp x s)) ?_ M
  · simpa only [← prodDist_unif] using hhyb
  · intro D' hmaxD'
    have hminD' : HasMinEntropy D' kMin := fun x => by
      have h2_tp : (0 : ℚ) < (2 : ℚ) ^ (t * p) := by positivity
      have h2_kMin : (0 : ℚ) < (2 : ℚ) ^ kMin := by positivity
      have hbound : ((1 : ℚ) / 2 ^ (t * p)) * (W : ℚ) / δ₁ ≤ 1 / 2 ^ kMin := by
        rw [div_le_iff₀ hδ₁0, show (1 : ℚ) / 2 ^ (t * p) * (W : ℚ) = (W : ℚ) / 2 ^ (t * p) by ring,
          show (1 : ℚ) / 2 ^ kMin * δ₁ = δ₁ / 2 ^ kMin by ring, div_le_div_iff₀ h2_tp h2_kMin]
        linarith [hWpow]
      exact le_trans (hmaxD' x) hbound
    have hstrong := nzBlockExtAlgStrong_tvDist hrm ht htpos hm₀ hL D' hminD' h58 hkMargin
      hγ0 hγhalf hδ₂0 hδ₂pow hηhalf
    let projOut : (ToeplitzSeed m₀ t × PolySeeds p rMom r) × (Fin r → Fin m₀ → Bool) →
        (Fin (r * m₀) → Bool) := fun s_out => joinMulBits s_out.2
    have hcomp_lhs : mapDist (fun pr : (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × PolySeeds p rMom r) =>
          joinMulBits (nzBlockExtAlg hp pr.1 pr.2))
        (prodDist D' (unifDist (ToeplitzSeed m₀ t × PolySeeds p rMom r))) =
        mapDist projOut
          (mapDist (fun xs : (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × PolySeeds p rMom r) =>
              (xs.2, nzBlockExtAlg hp xs.1 xs.2))
            (prodDist D' (unifDist (ToeplitzSeed m₀ t × PolySeeds p rMom r)))) := by
      rw [mapDist_comp]
    have hcomp_rhs : mapDist projOut
        (unifDist ((ToeplitzSeed m₀ t × PolySeeds p rMom r) × (Fin r → Fin m₀ → Bool))) =
        unifDist (Fin (r * m₀) → Bool) := by
      rw [← prodDist_unif, show projOut = fun pr => joinMulBits (Prod.snd pr) by rfl,
        ← mapDist_comp (g := joinMulBits) (f := Prod.snd)]
      change mapDist joinMulBits (marginalSnd _) = _
      rw [marginalSnd_prodDist, mapDist_joinMulBits_unif]
    rw [hcomp_lhs, ← hcomp_rhs]
    exact le_trans (tvDist_mapDist_le projOut _ _) (by convert hstrong)

end ROBPRecycling

end PNP.NisanZuckermanBlockSourcePRG
