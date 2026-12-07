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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.HardnessVsRandomnessNW

/-!
# Weak Combinatorial Designs & Binary List-Decodable Codes (`Trev01WeakDesignAndECCCore`)

This module formalizes the two combinatorial primitives underlying Luca Trevisan's
pseudorandom-generator-to-extractor paradigm (*Extractors and pseudorandom generators*,
*J. ACM* 48(4):860–879, 2001, `doi:10.1145/502090.502099`), together with the Raz–Reingold–Vadhan
(`1999`) weak-design refinement incorporated into the journal version:

1. **Bit-vector / `Fin (2 ^ k)` bijections (`bitsToFin`, `finToBits`, `bitsEquivFin`):**
   Computable binary representation bijections between `Fin k → Bool` and `Fin (2 ^ k)`.
2. **Weak combinatorial designs (`WeakDesign m d ℓ ρ`):**
   Families `S : Fin m → Finset (Fin d)` of `ℓ`-element subsets satisfying
   `∑_{j < i} 2 ^ |S i ∩ S j| ≤ ρ · (m - 1)` for every `i : Fin m`, together with:
   - Embedding of any Nisan–Wigderson `(ℓ, a)`-design (`HardnessVsRandomnessNW.IsNWDesign`) as an
     `(ℓ, 2 ^ a)`-weak design (`weakDesign_of_isNWDesign`), and explicit finite-field polynomial
     designs `polyNWWeakDesign` over `ZMod q` (`d = q ^ 2`, `m ≤ q ^ (a + 1)`, `ρ = 2 ^ a`).
   - **Computable RRV / Trevisan conditional-expectation weak designs (`rrvWeakDesign`):**
     Deterministic polynomial-time block-by-block greedy construction on `d = ℓ * t` coordinates
     achieving exact overlap sum `t ^ ℓ * ∑_{j < i} 2 ^ |S i ∩ S j| ≤ (t + 1) ^ ℓ * i` for arbitrary
     `m`, yielding `ρ = t / (t - ℓ)` for any `ℓ < t` (in particular `ρ = 2` at `d = 2 * ℓ ^ 2` via
     `rrvWeakDesignTwo`, `ρ = 1 + 1 / c` at `d = (c + 1) * ℓ ^ 2` via `rrvWeakDesignEps`, and exact
     `ρ = 1` disjoint designs at `d = m * ℓ` via `disjointWeakDesign`).
3. **Unconditional binary Johnson bound (`binary_johnson_bound`):**
   Pure Cauchy–Schwarz proof over `ℚ` that any binary code of relative pairwise Hamming distance
   `≥ 1/2 - ε_code` has at most `1 / (4 δ ^ 2 - 2 ε_code)` codewords inside every Hamming ball of
   radius `(1/2 - δ) · N`, and in particular `≤ 1 / (2 δ ^ 2)` whenever `ε_code ≤ δ ^ 2`.
4. **Explicit, computable concatenated Reed–Solomon + Walsh–Hadamard list-decodable codes
   (`rsHadamardEnc`, `explicitRSHadamardCode`):**
   Using a computable Bertrand-postulate prime `2 ^ r < q ≤ 2 ^ (r + 1)`, univariate polynomial
   evaluation over `ZMod q` concatenated with exact-distance `1/2` Walsh–Hadamard encoding produces
   a computable binary code of block length `2 ^ (2 * r + 1)` and pairwise relative distance
   `≥ 1/2 - n / 2 ^ (r + 1)`, hence `(δ, M)`-list-decodable whenever `n ≤ δ ^ 2 · 2 ^ (r + 1)` and
   `1 / (2 δ ^ 2) ≤ M`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Trev01WeakDesignAndECCCore

open scoped BigOperators
open PNP.HardnessVsRandomnessNW

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Binary Vector / `Fin (2 ^ k)` Bijections -/

section BitEncodings

/-- Convert a binary vector `v : Fin k → Bool` into its natural-number value `< 2 ^ k`
(little-endian: bit `i` has weight `2 ^ i`). -/
def bitsToNat : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, v => (if v 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin k => v i.succ)

/-- `bitsToNat v` is strictly less than `2 ^ k`. -/
theorem bitsToNat_lt : ∀ {k : Nat} (v : Fin k → Bool), bitsToNat v < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, v => by
      have ih := bitsToNat_lt (fun i : Fin k => v i.succ)
      simp only [bitsToNat, Nat.pow_succ]
      cases v 0 <;> simp <;> omega

/-- Convert `v : Fin k → Bool` into `Fin (2 ^ k)`. -/
def bitsToFin {k : Nat} (v : Fin k → Bool) : Fin (2 ^ k) :=
  ⟨bitsToNat v, bitsToNat_lt v⟩

/-- Extract bit `i` of a natural number `a : Fin (2 ^ k)`. -/
def finToBits {k : Nat} (a : Fin (2 ^ k)) : Fin k → Bool :=
  fun i => Nat.testBit a.val i.val

private theorem bitsToNat_testBit : ∀ {k : Nat} (v : Fin k → Bool) (i : Fin k),
    Nat.testBit (bitsToNat v) i.val = v i
  | 0, _, i => Fin.elim0 i
  | k + 1, v, i => by
      refine Fin.cases ?_ ?_ i
      · simp only [bitsToNat, Fin.val_zero]
        cases hv : v 0
        · simp [Nat.testBit_zero]
        · simp [Nat.testBit_zero]
      · intro j
        have ih := bitsToNat_testBit (fun r : Fin k => v r.succ) j
        simp only [bitsToNat, Fin.val_succ, Nat.testBit_succ]
        have hdiv : ((if v 0 then 1 else 0) + 2 * bitsToNat (fun r : Fin k => v r.succ)) / 2 =
            bitsToNat (fun r : Fin k => v r.succ) := by
          cases v 0
          · simp
          · simp; omega
        rw [hdiv]
        exact ih

private theorem bitsToNat_finToBits : ∀ {k : Nat} (n : Nat) (_hn : n < 2 ^ k),
    bitsToNat (fun i : Fin k => Nat.testBit n i.val) = n
  | 0, n, hn => by
      simp only [Nat.pow_zero] at hn
      simp [bitsToNat]
      omega
  | k + 1, n, hn => by
      have hhalf : n / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      have ih := bitsToNat_finToBits (n / 2) hhalf
      have hsucc : (fun i : Fin k => Nat.testBit n i.succ.val) =
          (fun i : Fin k => Nat.testBit (n / 2) i.val) := by
        funext i
        simp [Fin.val_succ, Nat.testBit_succ]
      simp only [bitsToNat, Fin.val_zero, hsucc, ih, Nat.testBit_zero]
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
      rcases hmod with h0 | h1
      · simp [h0]
        omega
      · simp [h1]
        omega

/-- Round-trip identity `finToBits (bitsToFin v) = v`. -/
@[simp] theorem finToBits_bitsToFin {k : Nat} (v : Fin k → Bool) :
    finToBits (bitsToFin v) = v := by
  funext i
  exact bitsToNat_testBit v i

/-- Round-trip identity `bitsToFin (finToBits a) = a`. -/
@[simp] theorem bitsToFin_finToBits {k : Nat} (a : Fin (2 ^ k)) :
    bitsToFin (finToBits a) = a := by
  apply Fin.ext
  exact bitsToNat_finToBits a.val a.isLt

/-- Computable equivalence `(Fin k → Bool) ≃ Fin (2 ^ k)`. -/
def bitsEquivFin (k : Nat) : (Fin k → Bool) ≃ Fin (2 ^ k) where
  toFun := bitsToFin
  invFun := finToBits
  left_inv := finToBits_bitsToFin
  right_inv := bitsToFin_finToBits

end BitEncodings

/-! ## Section 2: Weak Combinatorial Designs (NW Polynomial & RRV Greedy Constructions) -/

section WeakDesigns

/-- Total binary advice-table bit-length `∑_{j < i} 2 ^ |S i ∩ S j|` for row `i` of a set family. -/
def weakDesignOverlapSum {m d : Nat} (sets : Fin m → Finset (Fin d)) (i : Fin m) : Nat :=
  ∑ j : Fin m, if j.val < i.val then 2 ^ (sets i ∩ sets j).card else 0

/-- An `(ℓ, ρ)`-**weak combinatorial design** (`WeakDesign m d ℓ ρ`) of `m` subsets of `Fin d`:
every set has exact cardinality `ℓ`, and for every `i : Fin m`, the exponential overlap sum
`∑_{j < i} 2 ^ |S i ∩ S j|` is at most `ρ · (m - 1)`. -/
structure WeakDesign (m d ℓ : Nat) (ρ : ℚ) where
  -- Family of `m` subsets of the `d`-coordinate seed universe.
  sets : Fin m → Finset (Fin d)
  -- Every subset has exact size `ℓ`.
  card_eq : ∀ i : Fin m, (sets i).card = ℓ
  -- Weak-design overlap sum bound `∑_{j < i} 2 ^ |S i ∩ S j| ≤ ρ * (m - 1)`.
  overlap_sum_le : ∀ i : Fin m,
    (weakDesignOverlapSum sets i : ℚ) ≤ ρ * ((m - 1 : Nat) : ℚ)

/-- Any Nisan–Wigderson `(ℓ, a)`-design (`|S i ∩ S j| ≤ a` for `i ≠ j`) satisfies the exact `Nat`
weak-design overlap bound `weakDesignOverlapSum S i ≤ 2 ^ a * (m - 1)`. -/
theorem weakDesignOverlapSum_le_of_isNWDesign {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hNW : IsNWDesign m d ℓ a S) (i : Fin m) :
    weakDesignOverlapSum S i ≤ 2 ^ a * (m - 1) := by
  unfold weakDesignOverlapSum
  calc
    ∑ j : Fin m, (if j.val < i.val then 2 ^ (S i ∩ S j).card else 0)
        ≤ ∑ j : Fin m, (if j.val < i.val then 2 ^ a else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hlt
          · have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
            exact Nat.pow_le_pow_right (by norm_num) (hNW.2 i j hne)
          · exact le_rfl
    _ = (Finset.univ.filter (fun j : Fin m => j.val < i.val)).card * 2 ^ a := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ (m - 1) * 2 ^ a := by
          refine Nat.mul_le_mul_right _ ?_
          have hsub : Finset.univ.filter (fun j : Fin m => j.val < i.val) ⊆ Finset.univ.erase i := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_erase.mpr ⟨fun h => by subst h; exact Nat.lt_irrefl _ hj, Finset.mem_univ j⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
          exact hcard
    _ = 2 ^ a * (m - 1) := Nat.mul_comm _ _

/-- Every Nisan–Wigderson `(ℓ, a)`-design is an `(ℓ, 2 ^ a)`-weak design. -/
def weakDesign_of_isNWDesign {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hNW : IsNWDesign m d ℓ a S) : WeakDesign m d ℓ ((2 ^ a : Nat) : ℚ) where
  sets := S
  card_eq := hNW.1
  overlap_sum_le i := by
    exact_mod_cast weakDesignOverlapSum_le_of_isNWDesign hNW i

/-- **Explicit Finite-Field Polynomial NW Weak Design (`polyNWWeakDesign`):**
For any prime `q`, `ℓ ≤ q`, degree `a`, and `m ≤ q ^ (a + 1)`, taking the first `m` subsets of
`HardnessVsRandomnessNW.polyNWDesign q ℓ a` yields a computable `(ℓ, 2 ^ a)`-weak design in
universe `d = q ^ 2`. -/
def polyNWWeakDesign (q ℓ a m : Nat) (hprime : Nat.Prime q) (hq : ℓ ≤ q)
    (hm : m ≤ q ^ (a + 1)) : WeakDesign m (q ^ 2) ℓ ((2 ^ a : Nat) : ℚ) :=
  let hbase := polyNWDesign_isNWDesign (q := q) (ℓ := ℓ) (a := a) hprime hq
  let S : Fin m → Finset (Fin (q ^ 2)) :=
    fun i => polyNWDesign q ℓ a hq hprime.pos (Fin.castLE hm i)
  have hNW : IsNWDesign m (q ^ 2) ℓ a S := by
    constructor
    · intro i
      exact hbase.1 (Fin.castLE hm i)
    · intro i j hij
      refine hbase.2 (Fin.castLE hm i) (Fin.castLE hm j) ?_
      intro h
      exact hij (Fin.ext (by simpa using congrArg Fin.val h))
  weakDesign_of_isNWDesign hNW

/-- Pairwise disjoint `(ℓ, 1)`-weak design on `d = m * ℓ` coordinates (exact `ρ = 1`). -/
def disjointWeakDesign (m ℓ : Nat) : WeakDesign m (m * ℓ) ℓ 1 where
  sets i := Finset.univ.image (fun r : Fin ℓ =>
    ⟨i.val * ℓ + r.val, by
      have hi : i.val + 1 ≤ m := i.isLt
      have hr : r.val < ℓ := r.isLt
      have hmul : (i.val + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ hi
      nlinarith⟩)
  card_eq i := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h
      have hv : i.val * ℓ + r₁.val = i.val * ℓ + r₂.val := congrArg Fin.val h
      exact Fin.ext (by omega)
  overlap_sum_le i := by
    have hdisj : ∀ j : Fin m, j.val < i.val →
        (Finset.univ.image (fun r : Fin ℓ =>
          (⟨i.val * ℓ + r.val, by
            have hi : i.val + 1 ≤ m := i.isLt
            have hr : r.val < ℓ := r.isLt
            have hmul : (i.val + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ hi
            nlinarith⟩ : Fin (m * ℓ))) ∩
         Finset.univ.image (fun r : Fin ℓ =>
          (⟨j.val * ℓ + r.val, by
            have hj : j.val + 1 ≤ m := j.isLt
            have hr : r.val < ℓ := r.isLt
            have hmul : (j.val + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ hj
            nlinarith⟩ : Fin (m * ℓ)))).card = 0 := by
      intro j hlt
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_inter] at hx
      rcases Finset.mem_image.mp hx.1 with ⟨r₁, _, hr₁⟩
      rcases Finset.mem_image.mp hx.2 with ⟨r₂, _, hr₂⟩
      have hv : i.val * ℓ + r₁.val = j.val * ℓ + r₂.val := by
        simpa using congrArg Fin.val (hr₁.trans hr₂.symm)
      have hle : (j.val + 1) * ℓ ≤ i.val * ℓ := Nat.mul_le_mul_right ℓ hlt
      have hr₂lt : r₂.val < ℓ := r₂.isLt
      nlinarith
    have hsum : weakDesignOverlapSum (fun k : Fin m =>
        Finset.univ.image (fun r : Fin ℓ =>
          (⟨k.val * ℓ + r.val, by
            have hk : k.val + 1 ≤ m := k.isLt
            have hr : r.val < ℓ := r.isLt
            have hmul : (k.val + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ hk
            nlinarith⟩ : Fin (m * ℓ)))) i ≤ m - 1 := by
      unfold weakDesignOverlapSum
      calc
        ∑ j : Fin m, (if j.val < i.val then 2 ^ _ else 0)
            = ∑ j : Fin m, (if j.val < i.val then 1 else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs with hlt
              · rw [hdisj j hlt]; norm_num
              · rfl
        _ = (Finset.univ.filter (fun j : Fin m => j.val < i.val)).card := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ m - 1 := by
              have hsub : Finset.univ.filter (fun j : Fin m => j.val < i.val) ⊆ Finset.univ.erase i := by
                intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact Finset.mem_erase.mpr ⟨fun h => by subst h; exact Nat.lt_irrefl _ hj, Finset.mem_univ j⟩
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
              exact hcard
    have hq : (weakDesignOverlapSum (fun k : Fin m =>
        Finset.univ.image (fun r : Fin ℓ =>
          (⟨k.val * ℓ + r.val, by
            have hk : k.val + 1 ≤ m := k.isLt
            have hr : r.val < ℓ := r.isLt
            have hmul : (k.val + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ hk
            nlinarith⟩ : Fin (m * ℓ)))) i : ℚ) ≤ ((m - 1 : Nat) : ℚ) := by
      exact_mod_cast hsum
    simpa only [one_mul] using hq

/-! ### Computable RRV / Trevisan Conditional-Expectation Weak Designs -/

/-- Graph subset `{(r, f r) : r < ℓ} ⊆ Fin (ℓ * t)` associated to a block-selection function
`f : Fin ℓ → Fin t`. -/
def blockGraphSet {ℓ t : Nat} (f : Fin ℓ → Fin t) : Finset (Fin (ℓ * t)) :=
  Finset.univ.image (fun r : Fin ℓ =>
    ⟨r.val * t + (f r).val, by
      have hr : r.val + 1 ≤ ℓ := r.isLt
      have hf : (f r).val < t := (f r).isLt
      have hmul : (r.val + 1) * t ≤ ℓ * t := Nat.mul_le_mul_right t hr
      nlinarith⟩)

/-- Every `blockGraphSet f` has exact cardinality `ℓ`. -/
theorem card_blockGraphSet {ℓ t : Nat} (f : Fin ℓ → Fin t) :
    (blockGraphSet f).card = ℓ := by
  unfold blockGraphSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ h
    have hv : r₁.val * t + (f r₁).val = r₂.val * t + (f r₂).val := congrArg Fin.val h
    have h1 : (f r₁).val < t := (f r₁).isLt
    have h2 : (f r₂).val < t := (f r₂).isLt
    have hdiv : (r₁.val * t + (f r₁).val) / t = (r₂.val * t + (f r₂).val) / t := congrArg (· / t) hv
    have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
    rw [mul_comm r₁.val t, mul_comm r₂.val t, Nat.mul_add_div ht, Nat.mul_add_div ht,
      Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.add_zero, Nat.add_zero] at hdiv
    exact Fin.ext hdiv

/-- Two block-graph sets intersect in exactly the number of coordinates where their functions agree. -/
theorem card_inter_blockGraphSet {ℓ t : Nat} (f g : Fin ℓ → Fin t) :
    (blockGraphSet f ∩ blockGraphSet g).card =
      (Finset.univ.filter (fun r : Fin ℓ => f r = g r)).card := by
  let emb : Fin ℓ → Fin (ℓ * t) := fun r =>
    ⟨r.val * t + (f r).val, by
      have hr : r.val + 1 ≤ ℓ := r.isLt
      have hf : (f r).val < t := (f r).isLt
      have hmul : (r.val + 1) * t ≤ ℓ * t := Nat.mul_le_mul_right t hr
      nlinarith⟩
  have hinj : Function.Injective emb := by
    intro r₁ r₂ h
    have hv : r₁.val * t + (f r₁).val = r₂.val * t + (f r₂).val := congrArg Fin.val h
    have h1 : (f r₁).val < t := (f r₁).isLt
    have h2 : (f r₂).val < t := (f r₂).isLt
    have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
    have hdiv : (r₁.val * t + (f r₁).val) / t = (r₂.val * t + (f r₂).val) / t := congrArg (· / t) hv
    rw [mul_comm r₁.val t, mul_comm r₂.val t, Nat.mul_add_div ht, Nat.mul_add_div ht,
      Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.add_zero, Nat.add_zero] at hdiv
    exact Fin.ext hdiv
  have heq : blockGraphSet f ∩ blockGraphSet g =
      (Finset.univ.filter (fun r : Fin ℓ => f r = g r)).image emb := by
    ext x
    simp only [Finset.mem_inter, blockGraphSet, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
      have hv : r₁.val * t + (f r₁).val = r₂.val * t + (g r₂).val := by
        simpa using congrArg Fin.val (hr₁.trans hr₂.symm)
      have h1 : (f r₁).val < t := (f r₁).isLt
      have h2 : (g r₂).val < t := (g r₂).isLt
      have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
      have hdiv : (r₁.val * t + (f r₁).val) / t = (r₂.val * t + (g r₂).val) / t := congrArg (· / t) hv
      rw [mul_comm r₁.val t, mul_comm r₂.val t, Nat.mul_add_div ht, Nat.mul_add_div ht,
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.add_zero, Nat.add_zero] at hdiv
      have hr_eq : r₁ = r₂ := Fin.ext hdiv
      subst hr_eq
      have hfg : f r₁ = g r₁ := Fin.ext (by omega)
      exact ⟨r₁, hfg, hr₁⟩
    · rintro ⟨r, hfg, hr⟩
      refine ⟨⟨r, hr⟩, ⟨r, ?_⟩⟩
      simpa [emb, hfg] using hr
  rw [heq, Finset.card_image_of_injective _ hinj]

/-- Deterministic argmin over `Fin t` (`t > 0`) minimizing a `Nat`-valued objective `cost`. -/
def finArgmin {t : Nat} (ht : 0 < t) (cost : Fin t → Nat) : Fin t :=
  let rec go : (k : Nat) → (hk : k ≤ t) → Fin t → Fin t
    | 0, _, best => best
    | k + 1, hk, best =>
        let cand : Fin t := ⟨k, hk⟩
        let best' := if cost cand < cost best then cand else best
        go k (Nat.le_of_lt hk) best'
  go t (le_refl t) ⟨0, ht⟩

private theorem finArgmin_go_le {t : Nat} (cost : Fin t → Nat) :
    ∀ (k : Nat) (hk : k ≤ t) (best : Fin t),
      cost (finArgmin.go cost k hk best) ≤ cost best ∧
      ∀ j : Fin t, j.val < k → cost (finArgmin.go cost k hk best) ≤ cost j
  | 0, _, best => ⟨le_rfl, fun j hj => by omega⟩
  | k + 1, hk, best => by
      let cand : Fin t := ⟨k, hk⟩
      let best' := if cost cand < cost best then cand else best
      have hb_le : cost best' ≤ cost best := by
        dsimp only [best']; split_ifs with h <;> omega
      have hc_le : cost best' ≤ cost cand := by
        dsimp only [best']; split_ifs with h <;> omega
      obtain ⟨ih1, ih2⟩ := finArgmin_go_le cost k (Nat.le_of_lt hk) best'
      refine ⟨le_trans ih1 hb_le, fun j hj => ?_⟩
      by_cases hjk : j.val = k
      · have hjc : j = cand := Fin.ext hjk
        rw [hjc]
        exact le_trans ih1 hc_le
      · exact ih2 j (by omega)

/-- `finArgmin ht cost` achieves the minimum of `cost` over all `j : Fin t`. -/
theorem finArgmin_le {t : Nat} (ht : 0 < t) (cost : Fin t → Nat) (j : Fin t) :
    cost (finArgmin ht cost) ≤ cost j :=
  (finArgmin_go_le cost t (le_refl t) ⟨0, ht⟩).2 j j.isLt

/-- Pigeonhole bound for `finArgmin`: `t * cost (finArgmin ht cost) ≤ ∑ v : Fin t, cost v`. -/
theorem mul_finArgmin_le_sum {t : Nat} (ht : 0 < t) (cost : Fin t → Nat) :
    t * cost (finArgmin ht cost) ≤ ∑ v : Fin t, cost v := by
  calc
    t * cost (finArgmin ht cost)
        = ∑ _v : Fin t, cost (finArgmin ht cost) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ v : Fin t, cost v := Finset.sum_le_sum fun v _ => finArgmin_le ht cost v

/-- One-step conditional-expectation cost at coordinate `r` given current weights `ws` and previous
block functions `prev`. -/
def rrvStepCost {ℓ t : Nat} (prev : List (Fin ℓ → Fin t)) (ws : List Nat) (r : Fin ℓ)
    (v : Fin t) : Nat :=
  ((prev.zip ws).map (fun pw => pw.2 * if v = pw.1 r then 2 else 1)).sum

private theorem sum_rrvStepCost_eq {ℓ t : Nat} (prev : List (Fin ℓ → Fin t)) (ws : List Nat)
    (r : Fin ℓ) :
    ∑ v : Fin t, rrvStepCost prev ws r v = (t + 1) * ((prev.zip ws).map Prod.snd).sum := by
  induction prev generalizing ws with
  | nil => simp [rrvStepCost]
  | cons g gs ih =>
      cases ws with
      | nil => simp [rrvStepCost]
      | cons w ws' =>
          have hhead : ∑ v : Fin t, (w * if v = g r then 2 else 1) = (t + 1) * w := by
            calc
              ∑ v : Fin t, (w * if v = g r then 2 else 1)
                  = w * ∑ v : Fin t, (if v = g r then 2 else 1) := (Finset.mul_sum _ _ _).symm
              _ = w * (∑ v : Fin t, (if v = g r then 1 else 0) + ∑ _v : Fin t, 1) := by
                    congr 1
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun v _ => ?_
                    split_ifs <;> norm_num
              _ = w * (1 + t) := by
                    simp [Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              _ = (t + 1) * w := by ring
          simp only [rrvStepCost, List.zip_cons_cons, List.map_cons, List.sum_cons]
          rw [Finset.sum_add_distrib, hhead]
          have iht := ih ws'
          unfold rrvStepCost at iht
          rw [iht]
          ring

/-- Computable conditional-expectation construction of the next block function `f : Fin ℓ → Fin t`
given a list `prev` of previously chosen block functions. Returns the reversed list of chosen values
together with the final weights. -/
def rrvBuildNextLoop {ℓ t : Nat} (ht : 0 < t) (prev : List (Fin ℓ → Fin t)) :
    (k : Nat) → (hk : k ≤ ℓ) → List Nat → (Fin k → Fin t) × List Nat
  | 0, _, ws => (Fin.elim0, ws)
  | k + 1, hk, ws =>
      let (fPrev, wsPrev) := rrvBuildNextLoop ht prev k (Nat.le_of_lt hk) ws
      let r : Fin ℓ := ⟨k, hk⟩
      let v : Fin t := finArgmin ht (rrvStepCost prev wsPrev r)
      let fNext : Fin (k + 1) → Fin t := fun j =>
        if hj : j.val < k then fPrev ⟨j.val, hj⟩ else v
      let wsNext : List Nat := (prev.zip wsPrev).map (fun pw => pw.2 * if v = pw.1 r then 2 else 1)
      (fNext, wsNext)

/-- Next block function selected deterministically by conditional expectations against `prev`. -/
def rrvNextBlockFun {ℓ t : Nat} (ht : 0 < t) (prev : List (Fin ℓ → Fin t)) : Fin ℓ → Fin t :=
  (rrvBuildNextLoop ht prev ℓ (le_refl ℓ) (List.replicate prev.length 1)).1

private theorem rrvBuildNextLoop_spec {ℓ t : Nat} (ht : 0 < t) (prev : List (Fin ℓ → Fin t)) :
    ∀ (k : Nat) (hk : k ≤ ℓ),
      let res := rrvBuildNextLoop ht prev k hk (List.replicate prev.length 1)
      ∃ hlen : res.2.length = prev.length,
        (∀ (idx : Nat) (hidx : idx < prev.length),
          res.2[idx]'(by omega) =
            2 ^ ((Finset.univ.filter (fun r : Fin k =>
              res.1 r = (prev[idx]'hidx) ⟨r.val, lt_of_lt_of_le r.isLt hk⟩)).card)) ∧
        t ^ k * res.2.sum ≤ (t + 1) ^ k * prev.length := by
  intro k hk
  induction k with
  | zero =>
      refine ⟨by simp [rrvBuildNextLoop], ?_, ?_⟩
      · intro idx hidx
        simp [rrvBuildNextLoop]
      · simp [rrvBuildNextLoop, List.sum_replicate]
  | succ k ih =>
      obtain ⟨hlen, hget, hpot⟩ := ih (Nat.le_of_lt hk)
      set prevRes := rrvBuildNextLoop ht prev k (Nat.le_of_lt hk) (List.replicate prev.length 1)
      set r : Fin ℓ := ⟨k, hk⟩
      set v : Fin t := finArgmin ht (rrvStepCost prev prevRes.2 r)
      let wsNext : List Nat :=
        (prev.zip prevRes.2).map (fun pw => pw.2 * if v = pw.1 r then 2 else 1)
      have hlenNext : wsNext.length = prev.length := by
        simp [wsNext, hlen]
      refine ⟨hlenNext, ?_, ?_⟩
      · intro idx hidx
        have hidx_ws : idx < prevRes.2.length := by omega
        have hstep_val :
            wsNext[idx]'(by omega) =
            prevRes.2[idx]'hidx_ws * if v = (prev[idx]'hidx) r then 2 else 1 := by
          simp [wsNext, List.getElem_zip]
        have hfilt :
            (Finset.univ.filter (fun j : Fin (k + 1) =>
              (if hj : j.val < k then prevRes.1 ⟨j.val, hj⟩ else v) =
                (prev[idx]'hidx) ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).card =
            (Finset.univ.filter (fun j : Fin k =>
              prevRes.1 j = (prev[idx]'hidx) ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt hk)⟩)).card +
            (if v = (prev[idx]'hidx) r then 1 else 0) := by
          let P : Fin (k + 1) → Prop := fun j =>
            (if hj : j.val < k then prevRes.1 ⟨j.val, hj⟩ else v) =
              (prev[idx]'hidx) ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
          have hcard_split :
              (Finset.univ.filter P).card =
                ∑ j : Fin (k + 1), if P j then 1 else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          rw [hcard_split, Fin.sum_univ_castSucc]
          have hcast :
              (∑ j : Fin k, if P j.castSucc then 1 else 0) =
                (Finset.univ.filter (fun j : Fin k =>
                  prevRes.1 j = (prev[idx]'hidx)
                    ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt hk)⟩)).card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1
            ext j
            simp [P, j.isLt]
          have hlast : (if P (Fin.last k) then 1 else 0) =
              (if v = (prev[idx]'hidx) r then 1 else 0) := by
            simp [P, r]
          rw [hcast, hlast]
        change wsNext[idx]'(by omega) =
          2 ^ (Finset.univ.filter (fun j : Fin (k + 1) =>
            (if hj : j.val < k then prevRes.1 ⟨j.val, hj⟩ else v) =
              (prev[idx]'hidx) ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).card
        rw [hstep_val, hget idx hidx, hfilt]
        split_ifs <;> simp [Nat.pow_succ, prevRes]
      · have hmin : t * rrvStepCost prev prevRes.2 r v ≤
            ∑ u : Fin t, rrvStepCost prev prevRes.2 r u :=
          mul_finArgmin_le_sum ht (rrvStepCost prev prevRes.2 r)
        have hsum_eq : ∑ u : Fin t, rrvStepCost prev prevRes.2 r u =
            (t + 1) * prevRes.2.sum := by
          rw [sum_rrvStepCost_eq]
          congr 1
          have hmap : (prev.zip prevRes.2).map Prod.snd = prevRes.2 := by
            exact List.map_snd_zip (by omega)
          rw [hmap]
        have hstep_le : t * wsNext.sum ≤ (t + 1) * prevRes.2.sum := by
          rw [hsum_eq] at hmin
          exact hmin
        change t ^ (k + 1) * wsNext.sum ≤ (t + 1) ^ (k + 1) * prev.length
        calc
          t ^ (k + 1) * wsNext.sum = t ^ k * (t * wsNext.sum) := by ring
          _ ≤ t ^ k * ((t + 1) * prevRes.2.sum) := Nat.mul_le_mul_left _ hstep_le
          _ = (t + 1) * (t ^ k * prevRes.2.sum) := by ring
          _ ≤ (t + 1) * ((t + 1) ^ k * prev.length) := Nat.mul_le_mul_left _ hpot
          _ = (t + 1) ^ (k + 1) * prev.length := by ring

/-- Exact `Nat` potential bound for `rrvNextBlockFun`:
`t ^ ℓ * ∑_{g ∈ prev} 2 ^ |blockGraphSet f ∩ blockGraphSet g| ≤ (t + 1) ^ ℓ * prev.length`. -/
theorem rrvNextBlockFun_overlap_bound {ℓ t : Nat} (ht : 0 < t) (prev : List (Fin ℓ → Fin t)) :
    t ^ ℓ * (prev.map (fun g => 2 ^ (blockGraphSet (rrvNextBlockFun ht prev) ∩ blockGraphSet g).card)).sum ≤
      (t + 1) ^ ℓ * prev.length := by
  obtain ⟨hlen, hget, hpot⟩ := rrvBuildNextLoop_spec ht prev ℓ (le_refl ℓ)
  set res := rrvBuildNextLoop ht prev ℓ (le_refl ℓ) (List.replicate prev.length 1)
  have hlist_eq : prev.map (fun g =>
      2 ^ (blockGraphSet (rrvNextBlockFun ht prev) ∩ blockGraphSet g).card) = res.2 := by
    apply List.ext_getElem
    · simp [hlen]
    · intro idx h1 h2
      have hidx : idx < prev.length := by simpa using h1
      rw [List.getElem_map]
      rw [card_inter_blockGraphSet]
      exact (hget idx hidx).symm
  rw [hlist_eq]
  exact hpot

/-- Iteratively construct a list of `m` block functions via deterministic conditional expectations. -/
def rrvBlockFunList (ℓ : Nat) {t : Nat} (ht : 0 < t) : Nat → List (Fin ℓ → Fin t)
  | 0 => []
  | m + 1 =>
      let prev := rrvBlockFunList ℓ ht m
      prev ++ [rrvNextBlockFun ht prev]

/-- `rrvBlockFunList ℓ ht m` has length `m`. -/
theorem rrvBlockFunList_length (ℓ : Nat) {t : Nat} (ht : 0 < t) :
    ∀ m : Nat, (rrvBlockFunList ℓ ht m).length = m
  | 0 => rfl
  | m + 1 => by simp [rrvBlockFunList, rrvBlockFunList_length ℓ ht m]

private theorem rrvBlockFunList_take (ℓ : Nat) {t : Nat} (ht : 0 < t) :
    ∀ (m k : Nat), k ≤ m → (rrvBlockFunList ℓ ht m).take k = rrvBlockFunList ℓ ht k
  | 0, 0, _ => rfl
  | m + 1, k, hk => by
      by_cases hkeq : k = m + 1
      · subst hkeq
        exact List.take_of_length_le (by rw [rrvBlockFunList_length])
      · have hle : k ≤ m := by omega
        dsimp only [rrvBlockFunList]
        rw [List.take_append_of_le_length (by rw [rrvBlockFunList_length]; exact hle)]
        exact rrvBlockFunList_take ℓ ht m k hle

private theorem rrvBlockFunList_getElem_eq_next (ℓ : Nat) {t : Nat} (ht : 0 < t)
    (m i : Nat) (hi : i < m) :
    GetElem.getElem (rrvBlockFunList ℓ ht m) i (by rw [rrvBlockFunList_length]; exact hi) =
      rrvNextBlockFun ht (rrvBlockFunList ℓ ht i) := by
  induction m with
  | zero => omega
  | succ m ih =>
      dsimp only [rrvBlockFunList]
      by_cases him : i < m
      · have hlt : i < (rrvBlockFunList ℓ ht m).length := by
          rw [rrvBlockFunList_length]; exact him
        have happ : GetElem.getElem
            (rrvBlockFunList ℓ ht m ++ [rrvNextBlockFun ht (rrvBlockFunList ℓ ht m)]) i
            (by rw [List.length_append, rrvBlockFunList_length]; simp; omega) =
            GetElem.getElem (rrvBlockFunList ℓ ht m) i hlt :=
          List.getElem_append_left hlt
        exact happ.trans (ih him)
      · have hieq : i = m := by omega
        subst hieq
        have hle : (rrvBlockFunList ℓ ht i).length ≤ i := by
          rw [rrvBlockFunList_length]
        have happ : GetElem.getElem
            (rrvBlockFunList ℓ ht i ++ [rrvNextBlockFun ht (rrvBlockFunList ℓ ht i)]) i
            (by rw [List.length_append, rrvBlockFunList_length]; simp) =
            GetElem.getElem [rrvNextBlockFun ht (rrvBlockFunList ℓ ht i)]
              (i - (rrvBlockFunList ℓ ht i).length)
              (by rw [rrvBlockFunList_length]; simp) :=
          List.getElem_append_right hle
        exact happ.trans (by simp [rrvBlockFunList_length])

/-- Exact `Nat` overlap bound for the `i`-th set of `rrvBlockFunList`:
`t ^ ℓ * weakDesignOverlapSum ≤ (t + 1) ^ ℓ * i`. -/
theorem rrvBlockFunList_overlap_sum_le {m ℓ t : Nat} (ht : 0 < t) (i : Fin m) :
    let S : Fin m → Finset (Fin (ℓ * t)) := fun j =>
      blockGraphSet (GetElem.getElem (rrvBlockFunList ℓ ht m) j.val
        (by rw [rrvBlockFunList_length]; exact j.isLt))
    t ^ ℓ * weakDesignOverlapSum S i ≤ (t + 1) ^ ℓ * i.val := by
  intro S
  have hlen : (rrvBlockFunList ℓ ht m).length = m := rrvBlockFunList_length ℓ ht m
  have hi_eq : GetElem.getElem (rrvBlockFunList ℓ ht m) i.val (by rw [hlen]; exact i.isLt) =
      rrvNextBlockFun ht (rrvBlockFunList ℓ ht i.val) :=
    rrvBlockFunList_getElem_eq_next ℓ ht m i.val i.isLt
  have hprev_eq :
      weakDesignOverlapSum S i =
        ((rrvBlockFunList ℓ ht i.val).map
          (fun g => 2 ^ (blockGraphSet (rrvNextBlockFun ht (rrvBlockFunList ℓ ht i.val)) ∩
            blockGraphSet g).card)).sum := by
    unfold weakDesignOverlapSum
    have hsum_range :
        (∑ j : Fin m, if j.val < i.val then 2 ^ (S i ∩ S j).card else 0) =
          ∑ j : Fin i.val, 2 ^ (S i ∩ S ⟨j.val, lt_trans j.isLt i.isLt⟩).card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _
        refine ⟨⟨j.val, lt_trans j.isLt i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, ?_⟩
        exact Fin.ext rfl
      · intro j _; rfl
    rw [hsum_range]
    have hfin_list :
        ∀ (L : List (Fin ℓ → Fin t)) (f : (Fin ℓ → Fin t) → Nat),
          (L.map f).sum = ∑ j : Fin L.length, f (L[j.val]'j.isLt) := by
      intro L f
      induction L with
      | nil => simp
      | cons a as ihL =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
          rw [ihL]
          rfl
    rw [hfin_list (rrvBlockFunList ℓ ht i.val)]
    have hlen_i : (rrvBlockFunList ℓ ht i.val).length = i.val := rrvBlockFunList_length ℓ ht i.val
    refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      have hj_eq : GetElem.getElem (rrvBlockFunList ℓ ht m) j.val
            (by rw [hlen]; exact lt_trans j.isLt i.isLt) =
          GetElem.getElem (rrvBlockFunList ℓ ht i.val) j.val (by omega) := by
        have htake := rrvBlockFunList_take ℓ ht m i.val (Nat.le_of_lt i.isLt)
        have hj_lt : j.val < ((rrvBlockFunList ℓ ht m).take i.val).length := by
          rw [htake, hlen_i]; exact j.isLt
        have h1 : GetElem.getElem ((rrvBlockFunList ℓ ht m).take i.val) j.val hj_lt =
            GetElem.getElem (rrvBlockFunList ℓ ht m) j.val
              (by rw [hlen]; exact lt_trans j.isLt i.isLt) :=
          List.getElem_take
        simpa [htake] using h1.symm
      simp only [S, hi_eq, hj_eq]
  rw [hprev_eq]
  have hbound := rrvNextBlockFun_overlap_bound ht (rrvBlockFunList ℓ ht i.val)
  rwa [rrvBlockFunList_length] at hbound

/-- Elementary Bernoulli inequality over `ℚ`: for `0 < t`, `1 - ℓ / t ≤ (1 - 1 / t) ^ ℓ`. -/
theorem one_sub_div_le_pow_one_sub_inv (ℓ : Nat) {t : ℚ} (ht : 1 ≤ t) :
    1 - (ℓ : ℚ) / t ≤ (1 - 1 / t) ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
      have ht_pos : (0 : ℚ) < t := by linarith
      have hbase_nonneg : (0 : ℚ) ≤ 1 - 1 / t := by
        have h1 : (1 : ℚ) / t ≤ 1 := (div_le_one ht_pos).mpr ht
        linarith
      have hstep : (1 - (k : ℚ) / t) * (1 - 1 / t) ≤ (1 - 1 / t) ^ k * (1 - 1 / t) :=
        mul_le_mul_of_nonneg_right ih hbase_nonneg
      have hquad : 1 - ((k + 1 : Nat) : ℚ) / t ≤ (1 - (k : ℚ) / t) * (1 - 1 / t) := by
        push_cast
        have hnn : (0 : ℚ) ≤ (k : ℚ) / t * (1 / t) := by positivity
        have halg : (1 - (k : ℚ) / t) * (1 - 1 / t) - (1 - ((k : ℚ) + 1) / t) =
            (k : ℚ) / t * (1 / t) := by
          field_simp [ne_of_gt ht_pos]
          ring
        linarith
      rw [pow_succ]
      exact le_trans hquad hstep

/-- Elementary reciprocal upper bound: for `ℓ < t`, `((t + 1) / t) ^ ℓ ≤ t / (t - ℓ)`. -/
theorem pow_succ_div_le_div_sub {ℓ t : Nat} (hlt : ℓ < t) :
    (((t + 1 : Nat) : ℚ) / (t : ℚ)) ^ ℓ ≤ (t : ℚ) / ((t - ℓ : Nat) : ℚ) := by
  have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (by omega : 0 < t)
  have ht_ge1 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast (by omega : 1 ≤ t)
  have hsub_pos : (0 : ℚ) < ((t - ℓ : Nat) : ℚ) := by exact_mod_cast (by omega : 0 < t - ℓ)
  have hprod_le : (((t + 1 : Nat) : ℚ) / (t : ℚ)) * (1 - 1 / (t : ℚ)) ≤ 1 := by
    have halg : (((t + 1 : Nat) : ℚ) / (t : ℚ)) * (1 - 1 / (t : ℚ)) =
        1 - 1 / ((t : ℚ) ^ 2) := by
      push_cast
      field_simp [ne_of_gt ht_pos]
      ring
    rw [halg]
    have hnn : (0 : ℚ) ≤ 1 / ((t : ℚ) ^ 2) := by positivity
    linarith
  have hprod_nonneg : (0 : ℚ) ≤ (((t + 1 : Nat) : ℚ) / (t : ℚ)) * (1 - 1 / (t : ℚ)) := by
    have h1 : (0 : ℚ) ≤ 1 - 1 / (t : ℚ) := by
      have : (1 : ℚ) / (t : ℚ) ≤ 1 := (div_le_one ht_pos).mpr ht_ge1
      linarith
    positivity
  have hpow_le : ((((t + 1 : Nat) : ℚ) / (t : ℚ)) ^ ℓ) * (1 - 1 / (t : ℚ)) ^ ℓ ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ hprod_nonneg hprod_le
  have hbern : ((t - ℓ : Nat) : ℚ) / (t : ℚ) ≤ (1 - 1 / (t : ℚ)) ^ ℓ := by
    have hcast : ((t - ℓ : Nat) : ℚ) / (t : ℚ) = 1 - (ℓ : ℚ) / (t : ℚ) := by
      rw [Nat.cast_sub (Nat.le_of_lt hlt)]
      field_simp [ne_of_gt ht_pos]
    rw [hcast]
    exact one_sub_div_le_pow_one_sub_inv ℓ ht_ge1
  have hmul : ((((t + 1 : Nat) : ℚ) / (t : ℚ)) ^ ℓ) * (((t - ℓ : Nat) : ℚ) / (t : ℚ)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left hbern (by positivity)) hpow_le
  rw [le_div_iff₀ hsub_pos]
  have hmul_div : ((((t + 1 : Nat) : ℚ) / (t : ℚ)) ^ ℓ * ((t - ℓ : Nat) : ℚ)) / (t : ℚ) ≤ 1 := by
    simpa [mul_div_assoc] using hmul
  have hmul' := (div_le_iff₀ ht_pos).mp hmul_div
  linarith

/-- **Computable RRV / Trevisan Weak Design (`rrvWeakDesign`):**
For any `m`, `ℓ`, and `t > ℓ`, the deterministic conditional-expectation construction produces an
`(ℓ, t / (t - ℓ))`-weak design of `m` subsets of `Fin (ℓ * t)`. -/
def rrvWeakDesign (m ℓ t : Nat) (hlt : ℓ < t) :
    WeakDesign m (ℓ * t) ℓ ((t : ℚ) / ((t - ℓ : Nat) : ℚ)) where
  sets i := blockGraphSet (GetElem.getElem (rrvBlockFunList ℓ (by omega : 0 < t) m) i.val
    (by rw [rrvBlockFunList_length]; exact i.isLt))
  card_eq i := card_blockGraphSet _
  overlap_sum_le i := by
    have ht : 0 < t := by omega
    let S : Fin m → Finset (Fin (ℓ * t)) := fun j =>
      blockGraphSet (GetElem.getElem (rrvBlockFunList ℓ ht m) j.val
        (by rw [rrvBlockFunList_length]; exact j.isLt))
    have hnat : t ^ ℓ * weakDesignOverlapSum S i ≤ (t + 1) ^ ℓ * i.val :=
      rrvBlockFunList_overlap_sum_le (m := m) (ℓ := ℓ) ht i
    have hq : ((t : ℚ) ^ ℓ) * (weakDesignOverlapSum S i : ℚ) ≤
        (((t + 1 : Nat) : ℚ) ^ ℓ) * (i.val : ℚ) := by
      exact_mod_cast hnat
    have htpow : (0 : ℚ) < (t : ℚ) ^ ℓ := by
      have : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht
      positivity
    have hdiv : (weakDesignOverlapSum S i : ℚ) ≤
        ((((t + 1 : Nat) : ℚ) / (t : ℚ)) ^ ℓ) * (i.val : ℚ) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ htpow]
      linarith
    have hi_le : (i.val : ℚ) ≤ ((m - 1 : Nat) : ℚ) := by
      exact_mod_cast (by have := i.isLt; omega : i.val ≤ m - 1)
    have hrho := pow_succ_div_le_div_sub hlt
    have hrho_nn : (0 : ℚ) ≤ (t : ℚ) / ((t - ℓ : Nat) : ℚ) := by positivity
    change (weakDesignOverlapSum S i : ℚ) ≤ _
    calc
      (weakDesignOverlapSum S i : ℚ)
          ≤ ((((t + 1 : Nat) : ℚ) / (t : ℚ)) ^ ℓ) * (i.val : ℚ) := hdiv
      _ ≤ ((t : ℚ) / ((t - ℓ : Nat) : ℚ)) * (i.val : ℚ) :=
            mul_le_mul_of_nonneg_right hrho (by positivity)
      _ ≤ ((t : ℚ) / ((t - ℓ : Nat) : ℚ)) * ((m - 1 : Nat) : ℚ) :=
            mul_le_mul_of_nonneg_left hi_le hrho_nn

/-- Explicit computable `(ℓ, 2)`-weak design on `d = 2 * ℓ ^ 2` coordinates for arbitrary `m` and
`0 < ℓ` (instantiating `rrvWeakDesign` at `t = 2 * ℓ`). -/
def rrvWeakDesignTwo (m ℓ : Nat) (hℓ : 0 < ℓ) : WeakDesign m (2 * ℓ ^ 2) ℓ 2 :=
  let D := rrvWeakDesign m ℓ (2 * ℓ) (by omega)
  have hd : ℓ * (2 * ℓ) = 2 * ℓ ^ 2 := by ring
  { sets := fun i => (D.sets i).map (finCongr hd).toEmbedding
    card_eq := fun i => by rw [Finset.card_map, D.card_eq i]
    overlap_sum_le := fun i => by
      have hsum : weakDesignOverlapSum (fun j => (D.sets j).map (finCongr hd).toEmbedding) i =
          weakDesignOverlapSum D.sets i := by
        unfold weakDesignOverlapSum
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · congr 1
          rw [← Finset.map_inter, Finset.card_map]
        · rfl
      rw [hsum]
      have hD := D.overlap_sum_le i
      have hrho : ((2 * ℓ : Nat) : ℚ) / ((2 * ℓ - ℓ : Nat) : ℚ) = 2 := by
        have hsub : 2 * ℓ - ℓ = ℓ := by omega
        rw [hsub]
        have hℓpos : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hℓpos]
      exact le_trans hD (by rw [hrho]) }

/-- Exact `Nat` overlap bound for `rrvWeakDesignTwo`:
`weakDesignOverlapSum (rrvWeakDesignTwo m ℓ hℓ).sets i ≤ 2 * (m - 1)`. -/
theorem rrvWeakDesignTwo_overlap_nat (m ℓ : Nat) (hℓ : 0 < ℓ) (i : Fin m) :
    weakDesignOverlapSum (rrvWeakDesignTwo m ℓ hℓ).sets i ≤ 2 * (m - 1) := by
  have hq := (rrvWeakDesignTwo m ℓ hℓ).overlap_sum_le i
  exact_mod_cast hq

/-- Explicit computable `(ℓ, 1 + 1 / c)`-weak design on `d = (c + 1) * ℓ ^ 2` coordinates for
arbitrary `m`, `0 < ℓ`, and `0 < c` (instantiating `rrvWeakDesign` at `t = (c + 1) * ℓ`). -/
def rrvWeakDesignEps (m ℓ c : Nat) (hℓ : 0 < ℓ) (hc : 0 < c) :
    WeakDesign m ((c + 1) * ℓ ^ 2) ℓ (1 + 1 / (c : ℚ)) :=
  let D := rrvWeakDesign m ℓ ((c + 1) * ℓ) (by nlinarith)
  have hd : ℓ * ((c + 1) * ℓ) = (c + 1) * ℓ ^ 2 := by ring
  { sets := fun i => (D.sets i).map (finCongr hd).toEmbedding
    card_eq := fun i => by rw [Finset.card_map, D.card_eq i]
    overlap_sum_le := fun i => by
      have hsum : weakDesignOverlapSum (fun j => (D.sets j).map (finCongr hd).toEmbedding) i =
          weakDesignOverlapSum D.sets i := by
        unfold weakDesignOverlapSum
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · congr 1
          rw [← Finset.map_inter, Finset.card_map]
        · rfl
      rw [hsum]
      have hD := D.overlap_sum_le i
      have hrho : (((c + 1) * ℓ : Nat) : ℚ) / (((c + 1) * ℓ - ℓ : Nat) : ℚ) = 1 + 1 / (c : ℚ) := by
        have hsub : (c + 1) * ℓ - ℓ = c * ℓ := by
          have : (c + 1) * ℓ = c * ℓ + ℓ := by ring
          omega
        rw [hsub]
        have hℓpos : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcpos : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hℓpos, hcpos]
      exact le_trans hD (by rw [hrho]) }

end WeakDesigns

/-! ## Section 3: Hamming Distance, List-Decodable Codes, and Unconditional Johnson Bound -/

section JohnsonBound

/-- Hamming distance between two binary words `u, v : ι → Bool`. -/
def hammingDist {ι : Type} [Fintype ι] (u v : ι → Bool) : Nat :=
  (Finset.univ.filter (fun i : ι => u i ≠ v i)).card

/-- Number of coordinates where `u, v : ι → Bool` agree. -/
def agreeCount {ι : Type} [Fintype ι] (u v : ι → Bool) : Nat :=
  (Finset.univ.filter (fun i : ι => u i = v i)).card

/-- Complementary count identity `hammingDist u v + agreeCount u v = Fintype.card ι`. -/
theorem hammingDist_add_agreeCount {ι : Type} [Fintype ι] (u v : ι → Bool) :
    hammingDist u v + agreeCount u v = Fintype.card ι := by
  unfold hammingDist agreeCount
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : ι => u i = v i)
  rw [Finset.card_univ] at h
  have hcomm : (Finset.univ.filter (fun i : ι => u i ≠ v i)).card =
      (Finset.univ.filter (fun i : ι => ¬u i = v i)).card := rfl
  omega

/-- Signed `±1` encoding of a Boolean bit (`false ↦ +1`, `true ↦ -1`). -/
def signBool (b : Bool) : ℚ :=
  if b then -1 else 1

/-- Product of two signed bits is `+1` on agreement and `-1` on disagreement. -/
theorem signBool_mul (a b : Bool) :
    signBool a * signBool b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [signBool]

/-- Square of a signed bit equals `1`. -/
@[simp] theorem signBool_mul_self (a : Bool) : signBool a * signBool a = 1 := by
  cases a <;> norm_num [signBool]

/-- Signed inner product `∑ i, signBool (u i) * signBool (v i)` equals `N - 2 * hammingDist u v`. -/
theorem sum_signBool_mul {ι : Type} [Fintype ι] (u v : ι → Bool) :
    ∑ i : ι, signBool (u i) * signBool (v i) =
      (Fintype.card ι : ℚ) - 2 * (hammingDist u v : ℚ) := by
  have hrewrite :
      ∑ i : ι, signBool (u i) * signBool (v i) =
        ∑ i : ι, (1 - if u i ≠ v i then (2 : ℚ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [signBool_mul]
    by_cases h : u i = v i
    · simp [h]
    · simp [h]; norm_num
  rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold hammingDist
  ring

/-- Discrete Cauchy–Schwarz inequality over `ℚ` on any finite type `ι`. -/
theorem sum_sq_le_card_mul_sum_sq_rat {ι : Type} [Fintype ι] (f : ι → ℚ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℚ) * ∑ i : ι, (f i) ^ 2 := by
  have hnn : (0 : ℚ) ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
      2 * ((Fintype.card ι : ℚ) * ∑ i : ι, (f i) ^ 2 - (∑ i : ι, f i) ^ 2) := by
    have hsub : ∀ i j : ι, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * (f i * f j) + (f j) ^ 2 := by
      intro i j; ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ i : ι, ∑ _j : ι, (f i) ^ 2 = (Fintype.card ι : ℚ) * ∑ i : ι, (f i) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    have h2 : ∑ _i : ι, ∑ j : ι, (f j) ^ 2 = (Fintype.card ι : ℚ) * ∑ j : ι, (f j) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 : ∑ i : ι, ∑ j : ι, 2 * (f i * f j) = 2 * (∑ i : ι, f i) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [sq]
    rw [h1, h2, h3]
    ring
  linarith

/-- **Unconditional Binary Johnson Bound (`binary_johnson_bound`):**
Let `C` be a finite set of binary words on a nonempty index type `ι` (`N = Fintype.card ι`) such
that every two distinct codewords `c₁ ≠ c₂` in `C` satisfy `hammingDist c₁ c₂ ≥ (1/2 - ε_code) * N`.
Then for any target word `w : ι → Bool` and any `δ ≥ 0`, the Hamming ball
`Ball = {c ∈ C | hammingDist c w ≤ (1/2 - δ) * N}` satisfies
`(4 * δ ^ 2 - 2 * ε_code) * Ball.card ≤ 1`. -/
theorem binary_johnson_bound {ι : Type} [Fintype ι] [Nonempty ι]
    (C : Finset (ι → Bool)) (w : ι → Bool) (ε_code δ : ℚ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε_code)
    (hdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
      (1 / 2 - ε_code) * (Fintype.card ι : ℚ) ≤ (hammingDist c₁ c₂ : ℚ)) :
    let Ball := C.filter (fun c => (hammingDist c w : ℚ) ≤ (1 / 2 - δ) * (Fintype.card ι : ℚ))
    (4 * δ ^ 2 - 2 * ε_code) * (Ball.card : ℚ) ≤ 1 := by
  intro Ball
  set N : ℚ := (Fintype.card ι : ℚ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hM : Ball.card = 0
  · simp [hM]
  have hM_pos : (0 : ℚ) < (Ball.card : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  let S : ι → ℚ := fun i => ∑ c ∈ Ball, signBool (c i) * signBool (w i)
  have hsum_S : 2 * δ * N * (Ball.card : ℚ) ≤ ∑ i : ι, S i := by
    have hswap : ∑ i : ι, S i = ∑ c ∈ Ball, ∑ i : ι, signBool (c i) * signBool (w i) := by
      dsimp only [S]
      exact Finset.sum_comm
    rw [hswap]
    calc
      2 * δ * N * (Ball.card : ℚ) = ∑ _c ∈ Ball, 2 * δ * N := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ c ∈ Ball, ∑ i : ι, signBool (c i) * signBool (w i) := by
            refine Finset.sum_le_sum fun c hc => ?_
            rw [sum_signBool_mul]
            have hcw : (hammingDist c w : ℚ) ≤ (1 / 2 - δ) * N := (Finset.mem_filter.mp hc).2
            linarith
  have hsum_sq : ∑ i : ι, (S i) ^ 2 ≤
      N * (Ball.card : ℚ) + 2 * ε_code * N * ((Ball.card : ℚ) ^ 2) := by
    have hexp : ∑ i : ι, (S i) ^ 2 =
        ∑ c₁ ∈ Ball, ∑ c₂ ∈ Ball, ∑ i : ι, signBool (c₁ i) * signBool (c₂ i) := by
      calc
        ∑ i : ι, (S i) ^ 2
            = ∑ i : ι, ∑ c₁ ∈ Ball, ∑ c₂ ∈ Ball,
                (signBool (c₁ i) * signBool (w i)) * (signBool (c₂ i) * signBool (w i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [S]
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun c₁ _ => Finset.mul_sum _ _ _
        _ = ∑ i : ι, ∑ c₁ ∈ Ball, ∑ c₂ ∈ Ball, signBool (c₁ i) * signBool (c₂ i) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c₁ _ =>
                Finset.sum_congr rfl fun c₂ _ => ?_
              have hsw : signBool (w i) * signBool (w i) = 1 := signBool_mul_self (w i)
              calc
                (signBool (c₁ i) * signBool (w i)) * (signBool (c₂ i) * signBool (w i))
                    = signBool (c₁ i) * signBool (c₂ i) * (signBool (w i) * signBool (w i)) := by ring
                _ = signBool (c₁ i) * signBool (c₂ i) := by rw [hsw, mul_one]
        _ = ∑ c₁ ∈ Ball, ∑ i : ι, ∑ c₂ ∈ Ball, signBool (c₁ i) * signBool (c₂ i) := Finset.sum_comm
        _ = ∑ c₁ ∈ Ball, ∑ c₂ ∈ Ball, ∑ i : ι, signBool (c₁ i) * signBool (c₂ i) :=
              Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
    rw [hexp]
    calc
      ∑ c₁ ∈ Ball, ∑ c₂ ∈ Ball, ∑ i : ι, signBool (c₁ i) * signBool (c₂ i)
          ≤ ∑ c₁ ∈ Ball, ∑ c₂ ∈ Ball, (if c₁ = c₂ then N else 2 * ε_code * N) := by
            refine Finset.sum_le_sum fun c₁ hc₁ => Finset.sum_le_sum fun c₂ hc₂ => ?_
            rw [sum_signBool_mul]
            split_ifs with heq
            · subst heq
              have hz : hammingDist c₁ c₁ = 0 := by simp [hammingDist]
              rw [hz]; simp [N]
            · have hd := hdist c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 heq
              linarith
      _ = ∑ c₁ ∈ Ball, (N + ((Ball.card : ℚ) - 1) * (2 * ε_code * N)) := by
            refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
            have hsplit : ∑ c₂ ∈ Ball, (if c₁ = c₂ then N else 2 * ε_code * N) =
                (∑ c₂ ∈ Ball, if c₁ = c₂ then N else 0) +
                  (∑ c₂ ∈ Ball, if c₁ = c₂ then (0 : ℚ) else 2 * ε_code * N) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c₂ _ => by split_ifs <;> ring
            rw [hsplit]
            have hdiag : (∑ c₂ ∈ Ball, if c₁ = c₂ then N else 0) = N := by
              simp [hc₁]
            have hoff : (∑ c₂ ∈ Ball, if c₁ = c₂ then (0 : ℚ) else 2 * ε_code * N) =
                ((Ball.card : ℚ) - 1) * (2 * ε_code * N) := by
              have herase : (∑ c₂ ∈ Ball, if c₁ = c₂ then (0 : ℚ) else 2 * ε_code * N) =
                  ∑ _c₂ ∈ Ball.erase c₁, (2 * ε_code * N) := by
                rw [← Finset.add_sum_erase Ball _ hc₁]
                simp only [↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
                have hne : c₁ ≠ c₂ := (Finset.mem_erase.mp hc₂).1.symm
                simp [hne]
              rw [herase, Finset.sum_const, Finset.card_erase_of_mem hc₁, nsmul_eq_mul]
              have hcard1 : 1 ≤ Ball.card := Nat.one_le_iff_ne_zero.mpr hM
              rw [Nat.cast_sub hcard1, Nat.cast_one]
            rw [hdiag, hoff]
      _ = (Ball.card : ℚ) * (N + ((Ball.card : ℚ) - 1) * (2 * ε_code * N)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (Ball.card : ℚ) + 2 * ε_code * N * ((Ball.card : ℚ) ^ 2) := by
            have hsub_nn : 0 ≤ 2 * ε_code * N * (Ball.card : ℚ) := by positivity
            nlinarith
  have hcs := sum_sq_le_card_mul_sum_sq_rat S
  have hlhs_nn : 0 ≤ 2 * δ * N * (Ball.card : ℚ) := by positivity
  have hsq_le : (2 * δ * N * (Ball.card : ℚ)) ^ 2 ≤ (∑ i : ι, S i) ^ 2 := by
    nlinarith
  have hcomb : (2 * δ * N * (Ball.card : ℚ)) ^ 2 ≤
      N * (N * (Ball.card : ℚ) + 2 * ε_code * N * ((Ball.card : ℚ) ^ 2)) :=
    le_trans hsq_le (le_trans hcs (mul_le_mul_of_nonneg_left hsum_sq (le_of_lt hN_pos)))
  have hfac : 0 < N ^ 2 * (Ball.card : ℚ) := by positivity
  have hmul_ineq : (4 * δ ^ 2 - 2 * ε_code) * (Ball.card : ℚ) * (N ^ 2 * (Ball.card : ℚ)) ≤
      1 * (N ^ 2 * (Ball.card : ℚ)) := by
    nlinarith
  exact le_of_mul_le_mul_right hmul_ineq hfac

/-- Standard Johnson-bound specialization: when `0 < δ` and `0 ≤ ε_code ≤ δ ^ 2`, every Hamming
ball of radius `(1/2 - δ) · N` contains at most `1 / (2 * δ ^ 2)` codewords. -/
theorem binary_johnson_bound_half_sq {ι : Type} [Fintype ι] [Nonempty ι]
    (C : Finset (ι → Bool)) (w : ι → Bool) (ε_code δ : ℚ)
    (hδ : 0 < δ) (hε_nn : 0 ≤ ε_code) (hε_le : ε_code ≤ δ ^ 2)
    (hdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
      (1 / 2 - ε_code) * (Fintype.card ι : ℚ) ≤ (hammingDist c₁ c₂ : ℚ)) :
    let Ball := C.filter (fun c => (hammingDist c w : ℚ) ≤ (1 / 2 - δ) * (Fintype.card ι : ℚ))
    (Ball.card : ℚ) ≤ 1 / (2 * δ ^ 2) := by
  intro Ball
  have hjb := binary_johnson_bound C w ε_code δ (le_of_lt hδ) hε_nn hdist
  have hcoeff : 2 * δ ^ 2 ≤ 4 * δ ^ 2 - 2 * ε_code := by linarith
  have h2 : (2 * δ ^ 2) * (Ball.card : ℚ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)) hjb
  have hpos : (0 : ℚ) < 2 * δ ^ 2 := by positivity
  exact (le_div_iff₀' hpos).mpr h2

/-- A binary `(δ, M)`-**list-decodable code** (`ListDecodableCode n ℓ δ M`) encoding `n`-bit
messages to `2 ^ ℓ`-bit codewords such that every Hamming ball of radius `(1/2 - δ) · 2 ^ ℓ`
contains at most `M` encoded messages. -/
structure ListDecodableCode (n ℓ : Nat) (δ : ℚ) (M : Nat) where
  -- Encoding map `Enc : (Fin n → Bool) → (Fin (2 ^ ℓ) → Bool)`.
  enc : (Fin n → Bool) → (Fin (2 ^ ℓ) → Bool)
  -- List-decodability bound: every Hamming ball of radius `(1/2 - δ) · 2 ^ ℓ` has `≤ M` preimages.
  list_bound : ∀ w : Fin (2 ^ ℓ) → Bool,
    (Finset.univ.filter (fun x : Fin n → Bool =>
      (hammingDist (enc x) w : ℚ) ≤ (1 / 2 - δ) * ((2 ^ ℓ : Nat) : ℚ))).card ≤ M

/-- Any injective encoder `enc : (Fin n → Bool) → (Fin (2 ^ ℓ) → Bool)` with pairwise relative
Hamming distance `≥ 1/2 - δ ^ 2` yields a `ListDecodableCode n ℓ δ M` for every `M ≥ 1 / (2 δ ^ 2)`. -/
def listDecodableCode_of_minDist {n ℓ M : Nat} {δ : ℚ}
    (enc : (Fin n → Bool) → (Fin (2 ^ ℓ) → Bool))
    (hinj : Function.Injective enc) (hδ : 0 < δ) (hM : 1 / (2 * δ ^ 2) ≤ (M : ℚ))
    (hdist : ∀ x₁ x₂ : Fin n → Bool, x₁ ≠ x₂ →
      (1 / 2 - δ ^ 2) * ((2 ^ ℓ : Nat) : ℚ) ≤ (hammingDist (enc x₁) (enc x₂) : ℚ)) :
    ListDecodableCode n ℓ δ M where
  enc := enc
  list_bound w := by
    let C : Finset (Fin (2 ^ ℓ) → Bool) := Finset.univ.image enc
    have hCdist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
        (1 / 2 - δ ^ 2) * (Fintype.card (Fin (2 ^ ℓ)) : ℚ) ≤ (hammingDist c₁ c₂ : ℚ) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rcases Finset.mem_image.mp hc₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨x₂, _, rfl⟩
      have hx : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
      simpa [Fintype.card_fin] using hdist x₁ x₂ hx
    have hjb := binary_johnson_bound_half_sq C w (δ ^ 2) δ hδ (sq_nonneg δ) le_rfl hCdist
    have hball_eq :
        (Finset.univ.filter (fun x : Fin n → Bool =>
          (hammingDist (enc x) w : ℚ) ≤ (1 / 2 - δ) * ((2 ^ ℓ : Nat) : ℚ))).card =
        (C.filter (fun c =>
          (hammingDist c w : ℚ) ≤ (1 / 2 - δ) * (Fintype.card (Fin (2 ^ ℓ)) : ℚ))).card := by
      have himg :
          (Finset.univ.filter (fun x : Fin n → Bool =>
            (hammingDist (enc x) w : ℚ) ≤ (1 / 2 - δ) * ((2 ^ ℓ : Nat) : ℚ))).image enc =
          C.filter (fun c =>
            (hammingDist c w : ℚ) ≤ (1 / 2 - δ) * (Fintype.card (Fin (2 ^ ℓ)) : ℚ)) := by
        ext c
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, C,
          Fintype.card_fin]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, rfl⟩, hx⟩
        · rintro ⟨⟨x, rfl⟩, hx⟩
          exact ⟨x, hx, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hinj]
    have hle : ((Finset.univ.filter (fun x : Fin n → Bool =>
        (hammingDist (enc x) w : ℚ) ≤ (1 / 2 - δ) * ((2 ^ ℓ : Nat) : ℚ))).card : ℚ) ≤ (M : ℚ) := by
      rw [hball_eq]
      exact le_trans hjb hM
    exact_mod_cast hle

end JohnsonBound

/-! ## Section 4: Explicit Concatenated Reed–Solomon + Walsh–Hadamard Code -/

section RSHadamardCode

/-- Computable bounded search for the least prime strictly greater than `lo` and at most `hi`,
returning `lo + 1` as fallback if none exists in the range. -/
def findPrimeInRange (lo hi : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | _, 0 => lo + 1
    | cur, fuel + 1 => if Nat.Prime cur then cur else go (cur + 1) fuel
  go (lo + 1) (hi - lo)

private theorem findPrimeInRange_go_spec :
    ∀ (lo cur fuel : Nat),
      (∃ p, cur ≤ p ∧ p < cur + fuel ∧ Nat.Prime p) →
      let q := findPrimeInRange.go lo cur fuel
      cur ≤ q ∧ q < cur + fuel ∧ Nat.Prime q
  | lo, cur, 0, ⟨p, h1, h2, _⟩ => by omega
  | lo, cur, fuel + 1, ⟨p, h1, h2, hp⟩ => by
      by_cases hcur : Nat.Prime cur
      · have heq : findPrimeInRange.go lo cur (fuel + 1) = cur := by
          simp [findPrimeInRange.go, hcur]
        rw [heq]
        exact ⟨le_rfl, by omega, hcur⟩
      · have heq : findPrimeInRange.go lo cur (fuel + 1) =
            findPrimeInRange.go lo (cur + 1) fuel := by
          simp [findPrimeInRange.go, hcur]
        rw [heq]
        have hlt : cur + 1 ≤ p := by
          rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
          · exact absurd hp hcur
          · omega
        have ih := findPrimeInRange_go_spec lo (cur + 1) fuel ⟨p, hlt, by omega, hp⟩
        exact ⟨by omega, by omega, ih.2.2⟩

/-- Computable Bertrand prime `bertrandPrime r`: the least prime `q` satisfying
`2 ^ r < q ≤ 2 ^ (r + 1)`. -/
def bertrandPrime (r : Nat) : Nat :=
  findPrimeInRange (2 ^ r) (2 ^ (r + 1))

/-- `bertrandPrime r` is prime and satisfies `2 ^ r < bertrandPrime r ≤ 2 ^ (r + 1)`. -/
theorem bertrandPrime_spec (r : Nat) :
    Nat.Prime (bertrandPrime r) ∧ 2 ^ r < bertrandPrime r ∧ bertrandPrime r ≤ 2 ^ (r + 1) := by
  have hpow_ne : 2 ^ r ≠ 0 := by positivity
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ r) hpow_ne
  have h2pow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, mul_comm]
  have hfuel : 2 ^ r + 1 + (2 ^ (r + 1) - 2 ^ r) = 2 ^ (r + 1) + 1 := by omega
  have hex : ∃ p', 2 ^ r + 1 ≤ p' ∧ p' < (2 ^ r + 1) + (2 ^ (r + 1) - 2 ^ r) ∧ Nat.Prime p' :=
    ⟨p, by omega, by omega, hp⟩
  have hspec := findPrimeInRange_go_spec (2 ^ r) (2 ^ r + 1) (2 ^ (r + 1) - 2 ^ r) hex
  change Nat.Prime (findPrimeInRange.go (2 ^ r) (2 ^ r + 1) (2 ^ (r + 1) - 2 ^ r)) ∧
    2 ^ r < findPrimeInRange.go (2 ^ r) (2 ^ r + 1) (2 ^ (r + 1) - 2 ^ r) ∧
    findPrimeInRange.go (2 ^ r) (2 ^ r + 1) (2 ^ (r + 1) - 2 ^ r) ≤ 2 ^ (r + 1)
  exact ⟨hspec.2.2, by omega, by omega⟩

/-- Walsh–Hadamard inner-product bit `⟨v, a⟩ mod 2` for `v, a : Fin s → Bool`. -/
def hadamardBit : {s : Nat} → (Fin s → Bool) → (Fin s → Bool) → Bool
  | 0, _, _ => false
  | s + 1, v, a =>
      xor (v 0 && a 0) (hadamardBit (fun i : Fin s => v i.succ) (fun i : Fin s => a i.succ))

private theorem hadamardBit_xor_right : ∀ {s : Nat} (v a b : Fin s → Bool),
    hadamardBit v (fun i => xor (a i) (b i)) = xor (hadamardBit v a) (hadamardBit v b)
  | 0, _, _, _ => rfl
  | s + 1, v, a, b => by
      simp only [hadamardBit]
      rw [hadamardBit_xor_right (fun i : Fin s => v i.succ)]
      cases v 0 <;> cases a 0 <;> cases b 0 <;>
        cases hadamardBit (fun i : Fin s => v i.succ) (fun i : Fin s => a i.succ) <;>
        cases hadamardBit (fun i : Fin s => v i.succ) (fun i : Fin s => b i.succ) <;> rfl

private theorem hadamardBit_basis : ∀ {s : Nat} (v : Fin s → Bool) (i₀ : Fin s),
    hadamardBit v (fun i => decide (i = i₀)) = v i₀
  | 0, _, i₀ => Fin.elim0 i₀
  | s + 1, v, i₀ => by
      refine Fin.cases ?_ ?_ i₀
      · simp only [hadamardBit, decide_true, Bool.and_true]
        have hzero : (fun i : Fin s => decide (i.succ = (0 : Fin (s + 1)))) = fun _ => false := by
          funext i
          simp [Fin.succ_ne_zero]
        rw [hzero]
        have hfalse : ∀ {k : Nat} (u : Fin k → Bool), hadamardBit u (fun _ => false) = false := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ihk => intro u; simp [hadamardBit, ihk]
        rw [hfalse]
        cases v 0 <;> rfl
      · intro j
        have h0ne : (0 : Fin (s + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp only [hadamardBit, h0ne, decide_false, Bool.and_false, Bool.false_xor]
        have hsucc : (fun i : Fin s => decide (i.succ = j.succ)) = (fun i : Fin s => decide (i = j)) := by
          funext i
          simp [Fin.succ_inj]
        rw [hsucc]
        exact hadamardBit_basis (fun i : Fin s => v i.succ) j

/-- **Exact Walsh–Hadamard Distance (`hadamard_hammingDist_eq`):**
Any two distinct binary vectors `v₁ ≠ v₂ : Fin s → Bool` have Walsh–Hadamard codewords at exact
Hamming distance `2 ^ (s - 1)`. -/
theorem hadamard_hammingDist_eq {s : Nat} {v₁ v₂ : Fin s → Bool} (hne : v₁ ≠ v₂) :
    hammingDist (hadamardBit v₁) (hadamardBit v₂) = 2 ^ (s - 1) := by
  have hex : ∃ i₀ : Fin s, v₁ i₀ ≠ v₂ i₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact Fin.elim0 i₀)
  let e : Fin s → Bool := fun i => decide (i = i₀)
  let flip : (Fin s → Bool) → (Fin s → Bool) := fun a i => xor (a i) (e i)
  have hflip_inv : ∀ a, flip (flip a) = a := by
    intro a; funext i; simp [flip]
  have hflip_pred : ∀ a,
      (hadamardBit v₁ (flip a) ≠ hadamardBit v₂ (flip a)) ↔
        (hadamardBit v₁ a = hadamardBit v₂ a) := by
    intro a
    dsimp only [flip]
    rw [hadamardBit_xor_right, hadamardBit_xor_right,
      hadamardBit_basis v₁ i₀, hadamardBit_basis v₂ i₀]
    cases h1 : v₁ i₀ <;> cases h2 : v₂ i₀ <;>
      cases hadamardBit v₁ a <;> cases hadamardBit v₂ a <;> simp_all
  have hcard_eq : hammingDist (hadamardBit v₁) (hadamardBit v₂) =
      agreeCount (hadamardBit v₁) (hadamardBit v₂) := by
    unfold hammingDist agreeCount
    refine Finset.card_bij (fun a _ => flip a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have h := (hflip_pred (flip a)).mp
      rw [hflip_inv] at h
      exact h ha
    · intro a₁ _ a₂ _ h
      have := congrArg flip h
      rwa [hflip_inv, hflip_inv] at this
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨flip b, ?_, hflip_inv b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hflip_pred b).mpr hb
  have htot := hammingDist_add_agreeCount (hadamardBit v₁) (hadamardBit v₂)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, Nat.pow_succ, mul_comm]
  omega

/-- Convert a message `x : Fin n → Bool` to a coefficient list of length `n` over `ZMod q`
(`false ↦ 0`, `true ↦ 1`). -/
def msgPolyCoeffs (n q : Nat) (x : Fin n → Bool) : List (ZMod q) :=
  (List.finRange n).map (fun j => if x j then (1 : ZMod q) else 0)

/-- `msgPolyCoeffs n q x` has length `n`. -/
theorem msgPolyCoeffs_length (n q : Nat) (x : Fin n → Bool) :
    (msgPolyCoeffs n q x).length = n := by
  simp [msgPolyCoeffs]

/-- `msgPolyCoeffs n q` is injective for any `q ≥ 2`. -/
theorem msgPolyCoeffs_injective {n q : Nat} (hq : 2 ≤ q) :
    Function.Injective (msgPolyCoeffs n q) := by
  intro x₁ x₂ h
  funext j
  let L₁ := msgPolyCoeffs n q x₁
  let L₂ := msgPolyCoeffs n q x₂
  have hlen1 : j.val < L₁.length := by rw [msgPolyCoeffs_length]; exact j.isLt
  have hlen2 : j.val < L₂.length := by rw [msgPolyCoeffs_length]; exact j.isLt
  have hgetOpt : L₁[j.val]? = L₂[j.val]? := congrArg (fun L => L[j.val]?) h
  rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2] at hgetOpt
  have hget : L₁[j.val]'hlen1 = L₂[j.val]'hlen2 := Option.some.inj hgetOpt
  simp only [L₁, L₂, msgPolyCoeffs, List.getElem_map, List.getElem_finRange] at hget
  have hne01 : (1 : ZMod q) ≠ 0 := by
    have : Fact (1 < q) := ⟨by omega⟩
    exact one_ne_zero
  cases hx1 : x₁ j <;> cases hx2 : x₂ j <;> simp_all

/-- Split an index `idx : Fin (2 ^ (2 * r + 1))` into an outer RS evaluation point `Fin (2 ^ r)`
and an inner Hadamard query `Fin (2 ^ (r + 1))`. -/
def splitCodeIndex (r : Nat) (idx : Fin (2 ^ (2 * r + 1))) : Fin (2 ^ r) × Fin (2 ^ (r + 1)) :=
  let hpow : 2 ^ (2 * r + 1) = 2 ^ r * 2 ^ (r + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  let hpos : 0 < 2 ^ (r + 1) := by positivity
  (⟨idx.val / 2 ^ (r + 1), (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [← hpow]; exact idx.isLt)⟩,
   ⟨idx.val % 2 ^ (r + 1), Nat.mod_lt _ hpos⟩)

/-- Inverse of `splitCodeIndex`: combine `(u, a) : Fin (2 ^ r) × Fin (2 ^ (r + 1))` into
`Fin (2 ^ (2 * r + 1))`. -/
def joinCodeIndex (r : Nat) (ua : Fin (2 ^ r) × Fin (2 ^ (r + 1))) : Fin (2 ^ (2 * r + 1)) :=
  ⟨ua.1.val * 2 ^ (r + 1) + ua.2.val, by
    have hpow : 2 ^ (2 * r + 1) = 2 ^ r * 2 ^ (r + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h1 : ua.1.val + 1 ≤ 2 ^ r := ua.1.isLt
    have h2 : ua.2.val < 2 ^ (r + 1) := ua.2.isLt
    have hmul : (ua.1.val + 1) * 2 ^ (r + 1) ≤ 2 ^ r * 2 ^ (r + 1) :=
      Nat.mul_le_mul_right _ h1
    nlinarith⟩

/-- Equivalence `Fin (2 ^ (2 * r + 1)) ≃ Fin (2 ^ r) × Fin (2 ^ (r + 1))`. -/
def codeIndexEquiv (r : Nat) : Fin (2 ^ (2 * r + 1)) ≃ Fin (2 ^ r) × Fin (2 ^ (r + 1)) where
  toFun := splitCodeIndex r
  invFun := joinCodeIndex r
  left_inv idx := by
    apply Fin.ext
    dsimp only [splitCodeIndex, joinCodeIndex]
    rw [mul_comm, Nat.div_add_mod]
  right_inv ua := by
    rcases ua with ⟨u, a⟩
    have hpos : 0 < 2 ^ (r + 1) := by positivity
    apply Prod.ext <;> apply Fin.ext
    · dsimp only [splitCodeIndex, joinCodeIndex]
      rw [mul_comm u.val (2 ^ (r + 1)), Nat.mul_add_div hpos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
    · dsimp only [splitCodeIndex, joinCodeIndex]
      rw [mul_comm u.val (2 ^ (r + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]

/-- **Explicit Concatenated Reed–Solomon + Walsh–Hadamard Encoder (`rsHadamardEnc`):**
Given message length `n`, outer parameter `r`, and prime `q` with `2 ^ r < q ≤ 2 ^ (r + 1)`,
encodes `x : Fin n → Bool` to a binary codeword of length `2 ^ (2 * r + 1)`. -/
def rsHadamardEnc (n r q : Nat) (hhi : q ≤ 2 ^ (r + 1)) (hqPos : 0 < q)
    (x : Fin n → Bool) (idx : Fin (2 ^ (2 * r + 1))) : Bool :=
  let (u, a) := splitCodeIndex r idx
  let y : ZMod q := evalZModPoly (msgPolyCoeffs n q x) (u.val : ZMod q)
  haveI : NeZero q := ⟨Nat.ne_of_gt hqPos⟩
  let yFin : Fin (2 ^ (r + 1)) := ⟨y.val, Nat.lt_of_lt_of_le (ZMod.val_lt y) hhi⟩
  hadamardBit (finToBits yFin) (finToBits a)

/-- Exact pairwise Hamming distance lower bound for `rsHadamardEnc`: for any prime `q` with
`2 ^ r < q ≤ 2 ^ (r + 1)` and distinct messages `x₁ ≠ x₂`,
`(2 ^ r - (n - 1)) * 2 ^ r ≤ hammingDist (rsHadamardEnc ... x₁) (rsHadamardEnc ... x₂)`. -/
theorem rsHadamardEnc_hammingDist_ge {n r q : Nat} (hprime : Nat.Prime q)
    (hlow : 2 ^ r < q) (hhi : q ≤ 2 ^ (r + 1)) {x₁ x₂ : Fin n → Bool} (hne : x₁ ≠ x₂) :
    (2 ^ r - (n - 1)) * 2 ^ r ≤
      hammingDist (rsHadamardEnc n r q hhi hprime.pos x₁)
        (rsHadamardEnc n r q hhi hprime.pos x₂) := by
  have : NeZero q := ⟨hprime.ne_zero⟩
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hne (funext fun i => Fin.elim0 i)
  have hp_ne : msgPolyCoeffs n q x₁ ≠ msgPolyCoeffs n q x₂ :=
    fun h => hne (msgPolyCoeffs_injective hprime.two_le h)
  have hlen1 : (msgPolyCoeffs n q x₁).length = (n - 1) + 1 := by
    rw [msgPolyCoeffs_length]; omega
  have hlen2 : (msgPolyCoeffs n q x₂).length = (n - 1) + 1 := by
    rw [msgPolyCoeffs_length]; omega
  have hagree_q := zmodPoly_card_agree_le hprime hlen1 hlen2 hp_ne
  let agreeOuter : Finset (Fin (2 ^ r)) :=
    Finset.univ.filter (fun u : Fin (2 ^ r) =>
      evalZModPoly (msgPolyCoeffs n q x₁) (u.val : ZMod q) =
        evalZModPoly (msgPolyCoeffs n q x₂) (u.val : ZMod q))
  have hagree_outer_le : agreeOuter.card ≤ n - 1 := by
    let agreeQList := (List.finRange q).filter (fun u =>
      decide (evalZModPoly (msgPolyCoeffs n q x₁) (u.val : ZMod q) =
        evalZModPoly (msgPolyCoeffs n q x₂) (u.val : ZMod q)))
    have hnodup : agreeQList.Nodup := (List.nodup_finRange q).filter _
    let agreeQSet : Finset (Fin q) := agreeQList.toFinset
    have hcard_q : agreeQSet.card = agreeQList.length := List.toFinset_card_of_nodup hnodup
    let liftQ : Fin (2 ^ r) → Fin q := fun u => Fin.castLT u (lt_trans u.isLt hlow)
    have hsub : agreeOuter.image liftQ ⊆ agreeQSet := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
      have hmem := (Finset.mem_filter.mp hu₀).2
      rw [List.mem_toFinset]
      exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hmem⟩
    have hinj : Function.Injective liftQ :=
      fun u₁ u₂ h => Fin.ext (by simpa [liftQ] using congrArg Fin.val h)
    calc
      agreeOuter.card = (agreeOuter.image liftQ).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ agreeQSet.card := Finset.card_le_card hsub
      _ = agreeQList.length := hcard_q
      _ ≤ n - 1 := hagree_q
  let diffOuter : Finset (Fin (2 ^ r)) :=
    Finset.univ.filter (fun u : Fin (2 ^ r) =>
      evalZModPoly (msgPolyCoeffs n q x₁) (u.val : ZMod q) ≠
        evalZModPoly (msgPolyCoeffs n q x₂) (u.val : ZMod q))
  have hdiff_ge : 2 ^ r - (n - 1) ≤ diffOuter.card := by
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun u : Fin (2 ^ r) =>
        evalZModPoly (msgPolyCoeffs n q x₁) (u.val : ZMod q) =
          evalZModPoly (msgPolyCoeffs n q x₂) (u.val : ZMod q))
    rw [Finset.card_univ, Fintype.card_fin] at htot
    change agreeOuter.card + diffOuter.card = 2 ^ r at htot
    omega
  have hdist_sum :
      hammingDist (rsHadamardEnc n r q hhi hprime.pos x₁)
        (rsHadamardEnc n r q hhi hprime.pos x₂) =
      ∑ u : Fin (2 ^ r),
        (Finset.univ.filter (fun a : Fin (2 ^ (r + 1)) =>
          rsHadamardEnc n r q hhi hprime.pos x₁ (joinCodeIndex r (u, a)) ≠
            rsHadamardEnc n r q hhi hprime.pos x₂ (joinCodeIndex r (u, a)))).card := by
    unfold hammingDist
    have hbij :
        (Finset.univ.filter (fun idx : Fin (2 ^ (2 * r + 1)) =>
          rsHadamardEnc n r q hhi hprime.pos x₁ idx ≠
            rsHadamardEnc n r q hhi hprime.pos x₂ idx)).card =
        (Finset.univ.filter (fun ua : Fin (2 ^ r) × Fin (2 ^ (r + 1)) =>
          rsHadamardEnc n r q hhi hprime.pos x₁ (joinCodeIndex r ua) ≠
            rsHadamardEnc n r q hhi hprime.pos x₂ (joinCodeIndex r ua))).card := by
      refine Finset.card_bij (fun idx _ => splitCodeIndex r idx) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
        have hlr : joinCodeIndex r (splitCodeIndex r idx) = idx := (codeIndexEquiv r).left_inv idx
        rwa [hlr]
      · intro i₁ _ i₂ _ h
        exact (codeIndexEquiv r).injective h
      · intro ua hua
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hua
        refine ⟨joinCodeIndex r ua, ?_, (codeIndexEquiv r).right_inv ua⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hua
    rw [hbij]
    calc
      (Finset.univ.filter (fun ua : Fin (2 ^ r) × Fin (2 ^ (r + 1)) =>
          rsHadamardEnc n r q hhi hprime.pos x₁ (joinCodeIndex r ua) ≠
            rsHadamardEnc n r q hhi hprime.pos x₂ (joinCodeIndex r ua))).card
          = ∑ ua : Fin (2 ^ r) × Fin (2 ^ (r + 1)),
              if rsHadamardEnc n r q hhi hprime.pos x₁ (joinCodeIndex r ua) ≠
                rsHadamardEnc n r q hhi hprime.pos x₂ (joinCodeIndex r ua) then 1 else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ u : Fin (2 ^ r), ∑ a : Fin (2 ^ (r + 1)),
              if rsHadamardEnc n r q hhi hprime.pos x₁ (joinCodeIndex r (u, a)) ≠
                rsHadamardEnc n r q hhi hprime.pos x₂ (joinCodeIndex r (u, a)) then 1 else 0 :=
            Fintype.sum_prod_type _
      _ = ∑ u : Fin (2 ^ r),
            (Finset.univ.filter (fun a : Fin (2 ^ (r + 1)) =>
              rsHadamardEnc n r q hhi hprime.pos x₁ (joinCodeIndex r (u, a)) ≠
                rsHadamardEnc n r q hhi hprime.pos x₂ (joinCodeIndex r (u, a)))).card := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hdist_sum]
  calc
    (2 ^ r - (n - 1)) * 2 ^ r ≤ diffOuter.card * 2 ^ r := Nat.mul_le_mul_right _ hdiff_ge
    _ = ∑ _u ∈ diffOuter, 2 ^ r := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ u ∈ diffOuter,
          (Finset.univ.filter (fun a : Fin (2 ^ (r + 1)) =>
            rsHadamardEnc n r q hhi hprime.pos x₁ (joinCodeIndex r (u, a)) ≠
              rsHadamardEnc n r q hhi hprime.pos x₂ (joinCodeIndex r (u, a)))).card := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hne_y : evalZModPoly (msgPolyCoeffs n q x₁) (u.val : ZMod q) ≠
              evalZModPoly (msgPolyCoeffs n q x₂) (u.val : ZMod q) :=
            (Finset.mem_filter.mp hu).2
          let y₁ := evalZModPoly (msgPolyCoeffs n q x₁) (u.val : ZMod q)
          let y₂ := evalZModPoly (msgPolyCoeffs n q x₂) (u.val : ZMod q)
          let f₁ : Fin (2 ^ (r + 1)) := ⟨y₁.val, Nat.lt_of_lt_of_le (ZMod.val_lt y₁) hhi⟩
          let f₂ : Fin (2 ^ (r + 1)) := ⟨y₂.val, Nat.lt_of_lt_of_le (ZMod.val_lt y₂) hhi⟩
          have hv_ne : finToBits f₁ ≠ finToBits f₂ := by
            intro h
            have hf_eq : f₁ = f₂ := (bitsEquivFin (r + 1)).symm.injective h
            have hval : y₁.val = y₂.val := congrArg Fin.val hf_eq
            exact hne_y ((ZMod.val_injective q) hval)
          have hhad := hadamard_hammingDist_eq hv_ne
          have hinner_eq :
              (Finset.univ.filter (fun a : Fin (2 ^ (r + 1)) =>
                rsHadamardEnc n r q hhi hprime.pos x₁ (joinCodeIndex r (u, a)) ≠
                  rsHadamardEnc n r q hhi hprime.pos x₂ (joinCodeIndex r (u, a)))).card =
              hammingDist (hadamardBit (finToBits f₁)) (hadamardBit (finToBits f₂)) := by
            unfold hammingDist
            refine Finset.card_bij (fun a _ => finToBits a) ?_ ?_ ?_
            · intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
              have hrw : splitCodeIndex r (joinCodeIndex r (u, a)) = (u, a) :=
                (codeIndexEquiv r).right_inv (u, a)
              dsimp only [rsHadamardEnc] at ha
              rw [hrw] at ha
              exact ha
            · intro a₁ _ a₂ _ h
              exact (bitsEquivFin (r + 1)).symm.injective h
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              refine ⟨bitsToFin v, ?_, finToBits_bitsToFin v⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hrw : splitCodeIndex r (joinCodeIndex r (u, bitsToFin v)) = (u, bitsToFin v) :=
                (codeIndexEquiv r).right_inv (u, bitsToFin v)
              dsimp only [rsHadamardEnc]
              rw [hrw, finToBits_bitsToFin]
              exact hv
          rw [hinner_eq, hhad]
          simp
    _ ≤ ∑ u : Fin (2 ^ r),
          (Finset.univ.filter (fun a : Fin (2 ^ (r + 1)) =>
            rsHadamardEnc n r q hhi hprime.pos x₁ (joinCodeIndex r (u, a)) ≠
              rsHadamardEnc n r q hhi hprime.pos x₂ (joinCodeIndex r (u, a)))).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Rational pairwise relative Hamming distance lower bound for `rsHadamardEnc`:
`hammingDist ≥ (1/2 - n / 2 ^ (r + 1)) * 2 ^ (2 * r + 1)`. -/
theorem rsHadamardEnc_relDist_ge {n r q : Nat} (hprime : Nat.Prime q)
    (hlow : 2 ^ r < q) (hhi : q ≤ 2 ^ (r + 1)) {x₁ x₂ : Fin n → Bool} (hne : x₁ ≠ x₂) :
    (1 / 2 - (n : ℚ) / ((2 ^ (r + 1) : Nat) : ℚ)) * ((2 ^ (2 * r + 1) : Nat) : ℚ) ≤
      (hammingDist (rsHadamardEnc n r q hhi hprime.pos x₁)
        (rsHadamardEnc n r q hhi hprime.pos x₂) : ℚ) := by
  have hnat := rsHadamardEnc_hammingDist_ge hprime hlow hhi hne
  have hpow : ((2 ^ (2 * r + 1) : Nat) : ℚ) =
      ((2 ^ r : Nat) : ℚ) * ((2 ^ (r + 1) : Nat) : ℚ) := by
    exact_mod_cast (show 2 ^ (2 * r + 1) = 2 ^ r * 2 ^ (r + 1) by
      rw [← Nat.pow_add]; congr 1; omega)
  have hpow2 : ((2 ^ (r + 1) : Nat) : ℚ) = 2 * ((2 ^ r : Nat) : ℚ) := by
    exact_mod_cast (show 2 ^ (r + 1) = 2 * 2 ^ r by rw [Nat.pow_succ, mul_comm])
  have hpos : (0 : ℚ) < ((2 ^ (r + 1) : Nat) : ℚ) := by positivity
  by_cases hle : n - 1 ≤ 2 ^ r
  · have hq : (((2 ^ r - (n - 1) : Nat) : ℚ) * ((2 ^ r : Nat) : ℚ)) ≤
        (hammingDist (rsHadamardEnc n r q hhi hprime.pos x₁)
          (rsHadamardEnc n r q hhi hprime.pos x₂) : ℚ) := by
      exact_mod_cast hnat
    have hsub : ((2 ^ r - (n - 1) : Nat) : ℚ) = ((2 ^ r : Nat) : ℚ) - ((n - 1 : Nat) : ℚ) :=
      Nat.cast_sub hle
    have hn_le : ((n - 1 : Nat) : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.sub_le n 1
    rw [hsub] at hq
    have halg : (1 / 2 - (n : ℚ) / ((2 ^ (r + 1) : Nat) : ℚ)) * ((2 ^ (2 * r + 1) : Nat) : ℚ) =
        (((2 ^ r : Nat) : ℚ) - (n : ℚ)) * ((2 ^ r : Nat) : ℚ) := by
      rw [hpow, hpow2]
      field_simp [ne_of_gt (by positivity : (0 : ℚ) < ((2 ^ r : Nat) : ℚ))]
    rw [halg]
    have hnn : (0 : ℚ) ≤ ((2 ^ r : Nat) : ℚ) := by positivity
    nlinarith
  · have hn_gt : ((2 ^ r : Nat) : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast (by omega : 2 ^ r ≤ n)
    have hneg : (1 / 2 - (n : ℚ) / ((2 ^ (r + 1) : Nat) : ℚ)) ≤ 0 := by
      rw [hpow2]
      have hposr : (0 : ℚ) < ((2 ^ r : Nat) : ℚ) := by positivity
      have : (1 / 2 : ℚ) ≤ (n : ℚ) / (2 * ((2 ^ r : Nat) : ℚ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
    have hnonpos : (1 / 2 - (n : ℚ) / ((2 ^ (r + 1) : Nat) : ℚ)) *
        ((2 ^ (2 * r + 1) : Nat) : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    exact le_trans hnonpos (Nat.cast_nonneg _)

/-- `rsHadamardEnc` is injective whenever `n ≤ 2 ^ r`. -/
theorem rsHadamardEnc_injective {n r q : Nat} (hprime : Nat.Prime q)
    (hlow : 2 ^ r < q) (hhi : q ≤ 2 ^ (r + 1)) (hn : n ≤ 2 ^ r) :
    Function.Injective (rsHadamardEnc n r q hhi hprime.pos) := by
  intro x₁ x₂ heq
  by_contra hne
  have hdist := rsHadamardEnc_hammingDist_ge hprime hlow hhi hne
  have hzero : hammingDist (rsHadamardEnc n r q hhi hprime.pos x₁)
      (rsHadamardEnc n r q hhi hprime.pos x₂) = 0 := by
    rw [heq]; simp [hammingDist]
  rw [hzero] at hdist
  have hpos1 : 0 < 2 ^ r - (n - 1) := by
    have : 0 < 2 ^ r := by positivity
    omega
  have hpos2 : 0 < 2 ^ r := by positivity
  have hprod : 0 < (2 ^ r - (n - 1)) * 2 ^ r := Nat.mul_pos hpos1 hpos2
  omega

/-- **Explicit Concatenated RS + Hadamard List-Decodable Code (`rsHadamardListDecodableCode`):**
Whenever `0 < δ`, `(n : ℚ) ≤ δ ^ 2 * 2 ^ (r + 1)`, `1 / (2 * δ ^ 2) ≤ M`, and `q` is a prime in
`(2 ^ r, 2 ^ (r + 1)]`, `rsHadamardEnc` is an explicit `(δ, M)`-list-decodable code of block length
`2 ^ (2 * r + 1)`. -/
def rsHadamardListDecodableCode (n r q M : Nat) (δ : ℚ)
    (hprime : Nat.Prime q) (hlow : 2 ^ r < q) (hhi : q ≤ 2 ^ (r + 1))
    (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hr : (n : ℚ) ≤ δ ^ 2 * ((2 ^ (r + 1) : Nat) : ℚ))
    (hM : 1 / (2 * δ ^ 2) ≤ (M : ℚ)) :
    ListDecodableCode n (2 * r + 1) δ M :=
  have hn_le : n ≤ 2 ^ r := by
    have hδsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
    have hpow2 : ((2 ^ (r + 1) : Nat) : ℚ) = 2 * ((2 ^ r : Nat) : ℚ) := by
      exact_mod_cast (show 2 ^ (r + 1) = 2 * 2 ^ r by rw [Nat.pow_succ, mul_comm])
    have hq_le : (n : ℚ) ≤ ((2 ^ r : Nat) : ℚ) := by
      rw [hpow2] at hr
      have hpos : (0 : ℚ) ≤ ((2 ^ r : Nat) : ℚ) := by positivity
      nlinarith
    exact_mod_cast hq_le
  listDecodableCode_of_minDist
    (rsHadamardEnc n r q hhi hprime.pos)
    (rsHadamardEnc_injective hprime hlow hhi hn_le)
    hδ hM
    (fun x₁ x₂ hne => by
      have h1 := rsHadamardEnc_relDist_ge hprime hlow hhi hne
      have hpos : (0 : ℚ) < ((2 ^ (r + 1) : Nat) : ℚ) := by positivity
      have hdiv : (n : ℚ) / ((2 ^ (r + 1) : Nat) : ℚ) ≤ δ ^ 2 :=
        (div_le_iff₀ hpos).mpr hr
      have hmono : (1 / 2 - δ ^ 2) * ((2 ^ (2 * r + 1) : Nat) : ℚ) ≤
          (1 / 2 - (n : ℚ) / ((2 ^ (r + 1) : Nat) : ℚ)) * ((2 ^ (2 * r + 1) : Nat) : ℚ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact le_trans hmono h1)

/-- Fully explicit, computable RS + Hadamard list-decodable code using `bertrandPrime r` (no
external prime witness required). -/
def explicitRSHadamardCode (n r M : Nat) (δ : ℚ)
    (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hr : (n : ℚ) ≤ δ ^ 2 * ((2 ^ (r + 1) : Nat) : ℚ))
    (hM : 1 / (2 * δ ^ 2) ≤ (M : ℚ)) :
    ListDecodableCode n (2 * r + 1) δ M :=
  let hspec := bertrandPrime_spec r
  rsHadamardListDecodableCode n r (bertrandPrime r) M δ hspec.1 hspec.2.1 hspec.2.2 hδ hδ_le hr hM

end RSHadamardCode

end PNP.Trev01WeakDesignAndECCCore
