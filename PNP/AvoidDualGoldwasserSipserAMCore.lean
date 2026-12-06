/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Goldwasser–Sipser `AM` Upper-Bounding Core and Stretch Amplification for `AVOID`

This module formalizes the self-contained combinatorial, `GF(2)` affine-hashing, and interactive
counting infrastructure behind Ghentiyala–Li–Stephens-Davidowitz, *"Range Avoidance, Arthur-Merlin,
and TFNP"* (*STOC '26*, `doi:10.1145/3798129.3800898`), building on the public-coin interactive
proof paradigm of Goldwasser–Sipser (*STOC '86*, `doi:10.1145/12130.12137`).

## Main Results

1. **Boolean Words, Expanding Maps, and `k`-Fold Stretch Amplification (`Section 1`):**
   - Models `n`-bit strings `BWord n := Fin n → Bool`, expanding circuits `BWord n → BWord m`,
     `rangeFinset C`, `rangeCard C ≤ 2 ^ n`, and existence of avoiding strings (`avoid_exists_of_lt`).
   - Formalizes `k`-fold Cartesian stretch `stretchProd C k : (Fin k → BWord n) → (Fin k → BWord m)`,
     proving `rangeCard (stretchProd C k) = (rangeCard C) ^ k ≤ 2 ^ (k * n)` and the exact
     avoidance density lower bound `1 - (1 / 2 : ℚ) ^ k` when `n < m` (`stretchProd_avoid_prob_ge`).
2. **Pairwise-Independent `GF(2)` Affine Hash Family (`Section 2`):**
   - Defines `GF2AffineHash m b` (`y ↦ A * y ⊕ s` over `GF(2)`) with computable `gf2Dot`.
   - Proves exact uniformity (`gf2AffineHash_uniform`, fraction `1 / 2 ^ b`) and exact pairwise
     independence (`gf2AffineHash_pairwise_indep`, fraction `1 / (2 ^ b) ^ 2` for `y₁ ≠ y₂`) via
     explicit column-inversion bijections without `Matrix` overhead.
3. **First/Second-Moment Hash-Load Bounds (`Section 3`):**
   - Proves exact first and second moments of `hashLoad S h z = |S ∩ h⁻¹(z)|`, Markov upper tail
     (`hashLoad_ge_prob_le`), Chebyshev/Paley–Zygmund lower tail (`hashLoad_pos_prob_ge`), and
     the range-vs-universe load separation (`range_vs_univ_load_sep`).
4. **Dual Goldwasser–Sipser Fiber-Inversion `AM` Upper Bound (`Section 4`):**
   - Proves the exact fiber identity `∑ x, (1 : ℚ) / (fiber C x).card = rangeCard C`
     (`sum_inv_fiber_eq_rangeCard`).
   - Pairs Goldwasser–Sipser lower bounds on fibers `fiber C x` (`gsFiberProtocol_complete`,
     `gsFiberProtocol_sound`) to establish `dualGS_rangeCard_upper_bound` and the `AM` soundness
     guarantee `dualGS_protocol_sound` when `|Range(C)|` exceeds the target bound.
5. **Choice-Free `by decide` Witnesses on `C₄ : {0,1}⁴ → {0,1}⁵` (`Section 5`):**
   - Verifies `rangeCard c4Test = 16`, stretch avoidance probabilities `1/2, 3/4, 7/8, 15/16`
     for `k = 1..4`, and concrete `b = 3` affine-hash load separation (`|R ∩ h⁻¹(0)| ≤ 2 < 4`).
-/

namespace PNP.AvoidDualGoldwasserSipserAMCore

open scoped BigOperators

/-! ### Section 1: Boolean Words, Expanding Circuits, and `k`-Fold Stretch Amplification -/

/-- Fixed-width `n`-bit Boolean word represented computably as `Fin n → Bool`. -/
abbrev BWord (n : Nat) : Type := Fin n → Bool

/-- Decidable equality instance on `BWord n` (inherited from `Pi`). -/
instance instDecidableEqBWord (n : Nat) : DecidableEq (BWord n) :=
  inferInstance

/-- Exact cardinality of `BWord n`: `|BWord n| = 2 ^ n`. -/
@[simp] theorem bword_card (n : Nat) : Fintype.card (BWord n) = 2 ^ n := by
  simp [BWord]

/-- Pointwise XOR of two `n`-bit Boolean words. -/
def xorBWord {n : Nat} (u v : BWord n) : BWord n :=
  fun i => xor (u i) (v i)

/-- Pointwise XOR with itself yields the all-false word. -/
@[simp] theorem xorBWord_self {n : Nat} (u : BWord n) :
    xorBWord u u = fun _ => false := by
  funext i; dsimp only [xorBWord]; cases u i <;> rfl

/-- Pointwise XOR is involutive under left multiplication. -/
@[simp] theorem xorBWord_cancel_left {n : Nat} (u v : BWord n) :
    xorBWord u (xorBWord u v) = v := by
  funext i; dsimp only [xorBWord]; cases u i <;> cases v i <;> rfl

/-- `xorBWord u` is a bijection on `BWord n`. -/
theorem xorBWord_injective {n : Nat} (u : BWord n) :
    Function.Injective (xorBWord u) := by
  intro a b hab
  have h := congrArg (xorBWord u) hab
  simpa [xorBWord_cancel_left] using h

/-- Image `Finset` of a Boolean map `C : BWord n → BWord m`. -/
def rangeFinset {n m : Nat} (C : BWord n → BWord m) : Finset (BWord m) :=
  Finset.univ.image C

/-- Cardinality of the image of `C : BWord n → BWord m`. -/
def rangeCard {n m : Nat} (C : BWord n → BWord m) : Nat :=
  (rangeFinset C).card

/-- Membership in `rangeFinset C` characterizes `y ∈ Range(C)`. -/
theorem mem_rangeFinset_iff {n m : Nat} (C : BWord n → BWord m) (y : BWord m) :
    y ∈ rangeFinset C ↔ ∃ x : BWord n, C x = y := by
  simp [rangeFinset]

/-- The image size of `C : BWord n → BWord m` never exceeds `2 ^ n`. -/
theorem rangeCard_le {n m : Nat} (C : BWord n → BWord m) :
    rangeCard C ≤ 2 ^ n := by
  unfold rangeCard rangeFinset
  calc
    (Finset.univ.image C).card ≤ (Finset.univ : Finset (BWord n)).card :=
      Finset.card_image_le
    _ = 2 ^ n := by simp

/-- Every `C : BWord n → BWord m` has nonempty image (`C (fun _ => false)` is in range). -/
theorem rangeCard_pos {n m : Nat} (C : BWord n → BWord m) :
    1 ≤ rangeCard C := by
  unfold rangeCard rangeFinset
  exact Finset.card_pos.mpr ⟨C (fun _ => false), Finset.mem_image_of_mem C (Finset.mem_univ _)⟩

/-- An avoiding witness `y : BWord m` for `C : BWord n → BWord m` lies outside `rangeFinset C`. -/
def AvoidWitness {n m : Nat} (C : BWord n → BWord m) (y : BWord m) : Prop :=
  y ∉ rangeFinset C

/-- Equivalent quantifier characterization of `AvoidWitness C y`. -/
theorem avoidWitness_iff {n m : Nat} (C : BWord n → BWord m) (y : BWord m) :
    AvoidWitness C y ↔ ∀ x : BWord n, C x ≠ y := by
  simp [AvoidWitness, mem_rangeFinset_iff]

/-- Decidability of `AvoidWitness C y` over finite domains. -/
instance instDecidableAvoidWitness {n m : Nat} (C : BWord n → BWord m) (y : BWord m) :
    Decidable (AvoidWitness C y) :=
  inferInstanceAs (Decidable (y ∉ rangeFinset C))

/-- Number of strings in `BWord m` avoiding `rangeFinset C`. -/
def avoidCount {n m : Nat} (C : BWord n → BWord m) : Nat :=
  (Finset.univ.filter (fun y : BWord m => y ∉ rangeFinset C)).card

/-- Exact partition of `BWord m` into `rangeFinset C` and avoiding strings. -/
theorem rangeCard_add_avoidCount {n m : Nat} (C : BWord n → BWord m) :
    rangeCard C + avoidCount C = 2 ^ m := by
  unfold rangeCard avoidCount
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BWord m)))
    (p := fun y => y ∈ rangeFinset C)
  have h1 : (Finset.univ.filter fun y => y ∈ rangeFinset C) = rangeFinset C := by
    ext y; simp
  rw [h1] at hpart
  simpa using hpart

/-- If `n < m`, at least `2 ^ m - 2 ^ n ≥ 2 ^ n > 0` strings avoid `C`. -/
theorem avoidCount_ge_of_lt {n m : Nat} (C : BWord n → BWord m) (hnm : n < m) :
    2 ^ n ≤ avoidCount C := by
  have hsum := rangeCard_add_avoidCount C
  have hrc := rangeCard_le C
  have hpow : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hnm
  rw [Nat.pow_succ] at hpow
  omega

/-- Every strictly expanding map `C : BWord n → BWord m` (`n < m`) admits an avoiding witness. -/
theorem avoid_exists_of_lt {n m : Nat} (C : BWord n → BWord m) (hnm : n < m) :
    ∃ y : BWord m, AvoidWitness C y := by
  have hpos : 0 < avoidCount C := lt_of_lt_of_le (Nat.two_pow_pos n) (avoidCount_ge_of_lt C hnm)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, (Finset.mem_filter.mp hy).2⟩

/-- Rational avoidance probability of a uniformly random output string `y : BWord m`. -/
def avoidProb {n m : Nat} (C : BWord n → BWord m) : ℚ :=
  (avoidCount C : ℚ) / (2 ^ m : ℚ)

/-- Exact identity `avoidProb C = 1 - rangeCard C / 2 ^ m`. -/
theorem avoidProb_eq_one_sub {n m : Nat} (C : BWord n → BWord m) :
    avoidProb C = 1 - (rangeCard C : ℚ) / (2 ^ m : ℚ) := by
  unfold avoidProb
  have h := rangeCard_add_avoidCount C
  have hpos : (2 ^ m : ℚ) ≠ 0 := by positivity
  have hq : (rangeCard C : ℚ) + (avoidCount C : ℚ) = (2 ^ m : ℚ) := by exact_mod_cast h
  field_simp
  linarith

/-- For `n < m`, a uniform random `y : BWord m` avoids `Range(C)` with probability `≥ 1 - 2^(n-m) ≥ 1/2`. -/
theorem avoidProb_ge_half_of_lt {n m : Nat} (C : BWord n → BWord m) (hnm : n < m) :
    (1 / 2 : ℚ) ≤ avoidProb C := by
  unfold avoidProb
  have hcnt := avoidCount_ge_of_lt C hnm
  have hpow : 2 * 2 ^ n ≤ 2 ^ m := by
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by omega) hnm
  have hq : (2 : ℚ) ^ m ≤ 2 * (avoidCount C : ℚ) := by
    have hnat : 2 ^ m ≤ 2 * avoidCount C := by
      have hsum := rangeCard_add_avoidCount C
      have hrc := rangeCard_le C
      omega
    exact_mod_cast hnat
  have hpos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos]
  linarith

/-- `k`-fold Cartesian stretch of `C : BWord n → BWord m` acting on `k`-tuples. -/
def stretchProd {n m : Nat} (C : BWord n → BWord m) (k : Nat) :
    (Fin k → BWord n) → (Fin k → BWord m) :=
  fun xs i => C (xs i)

/-- Image `Finset` of `stretchProd C k` in `Fin k → BWord m`. -/
def stretchRangeFinset {n m : Nat} (C : BWord n → BWord m) (k : Nat) :
    Finset (Fin k → BWord m) :=
  Finset.univ.image (stretchProd C k)

/-- `stretchRangeFinset C k` equals the `k`-fold product `Fintype.piFinset (fun _ => rangeFinset C)`. -/
theorem stretchRangeFinset_eq_pi {n m : Nat} (C : BWord n → BWord m) (k : Nat) :
    stretchRangeFinset C k = Fintype.piFinset (fun _ : Fin k => rangeFinset C) := by
  ext ys
  simp only [stretchRangeFinset, Finset.mem_image, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, mem_rangeFinset_iff]
  constructor
  · rintro ⟨xs, rfl⟩ i
    exact ⟨xs i, rfl⟩
  · intro h
    choose xs hxs using h
    exact ⟨xs, funext hxs⟩

/-- Exact cardinality of `stretchRangeFinset C k`: `|Range(C^k)| = |Range(C)| ^ k`. -/
theorem stretchRangeCard_eq_pow {n m : Nat} (C : BWord n → BWord m) (k : Nat) :
    (stretchRangeFinset C k).card = (rangeCard C) ^ k := by
  rw [stretchRangeFinset_eq_pi, Fintype.card_piFinset]
  simp [rangeCard]

/-- Upper bound `|Range(C^k)| ≤ 2 ^ (k * n)`. -/
theorem stretchRangeCard_le {n m : Nat} (C : BWord n → BWord m) (k : Nat) :
    (stretchRangeFinset C k).card ≤ 2 ^ (k * n) := by
  rw [stretchRangeCard_eq_pow]
  calc
    (rangeCard C) ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left (rangeCard_le C) k
    _ = 2 ^ (k * n) := by rw [← Nat.pow_mul, Nat.mul_comm]

/-- Count of `k`-tuples avoiding `stretchRangeFinset C k`. -/
def stretchAvoidCount {n m : Nat} (C : BWord n → BWord m) (k : Nat) : Nat :=
  (Finset.univ.filter (fun ys : Fin k → BWord m => ys ∉ stretchRangeFinset C k)).card

/-- Partition identity for `stretchProd C k`: `|Range(C^k)| + |Avoid(C^k)| = (2 ^ m) ^ k`. -/
theorem stretchRangeCard_add_avoidCount {n m : Nat} (C : BWord n → BWord m) (k : Nat) :
    (stretchRangeFinset C k).card + stretchAvoidCount C k = (2 ^ m) ^ k := by
  unfold stretchAvoidCount
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k → BWord m))) (p := fun ys => ys ∈ stretchRangeFinset C k)
  have h1 : (Finset.univ.filter fun ys => ys ∈ stretchRangeFinset C k) =
      stretchRangeFinset C k := by
    ext ys; simp
  rw [h1] at hpart
  simpa using hpart

/-- Rational probability that a uniform `ys : Fin k → BWord m` avoids `Range(C^k)`. -/
def stretchAvoidProb {n m : Nat} (C : BWord n → BWord m) (k : Nat) : ℚ :=
  (stretchAvoidCount C k : ℚ) / ((2 ^ m : ℚ) ^ k)

/-- Exact product formula `stretchAvoidProb C k = 1 - (1 - avoidProb C) ^ k`. -/
theorem stretchAvoidProb_eq_one_sub_pow {n m : Nat} (C : BWord n → BWord m) (k : Nat) :
    stretchAvoidProb C k = 1 - (1 - avoidProb C) ^ k := by
  unfold stretchAvoidProb
  have hpart := stretchRangeCard_add_avoidCount C k
  rw [stretchRangeCard_eq_pow] at hpart
  have h1 : 1 - avoidProb C = (rangeCard C : ℚ) / (2 ^ m : ℚ) := by
    rw [avoidProb_eq_one_sub]; ring
  rw [h1, div_pow]
  have hpos : (2 ^ m : ℚ) ^ k ≠ 0 := by positivity
  have hq : (rangeCard C : ℚ) ^ k + (stretchAvoidCount C k : ℚ) = (2 ^ m : ℚ) ^ k := by
    exact_mod_cast hpart
  field_simp
  linarith

/-- When `n < m`, `k`-fold stretch amplification yields avoidance probability `≥ 1 - 2 ^ (-k)`. -/
theorem stretchProd_avoid_prob_ge {n m : Nat} (C : BWord n → BWord m) (hnm : n < m) (k : Nat) :
    1 - (1 / 2 : ℚ) ^ k ≤ stretchAvoidProb C k := by
  rw [stretchAvoidProb_eq_one_sub_pow]
  have hle : 1 - avoidProb C ≤ (1 / 2 : ℚ) := by
    have hh := avoidProb_ge_half_of_lt C hnm
    linarith
  have hnonneg : (0 : ℚ) ≤ 1 - avoidProb C := by
    rw [avoidProb_eq_one_sub]
    have hpos : (0 : ℚ) ≤ (rangeCard C : ℚ) / (2 ^ m : ℚ) := by positivity
    linarith
  have hpow : (1 - avoidProb C) ^ k ≤ (1 / 2 : ℚ) ^ k :=
    pow_le_pow_left₀ hnonneg hle k
  linarith

/-! ### Section 2: Pairwise-Independent `GF(2)` Affine Hash Family -/

/-- `GF(2)` inner product of two `m`-bit words computed by `Fin.foldl`. -/
def gf2Dot {m : Nat} (u v : BWord m) : Bool :=
  Fin.foldl m (fun acc j => xor acc (u j && v j)) false

/-- Recursive prefix XOR sum of `k` terms `f 0, ..., f (k - 1)`. -/
private def xorPrefix {m : Nat} (f : Fin m → Bool) : (k : Nat) → k ≤ m → Bool
  | 0, _ => false
  | k + 1, hk => xor (xorPrefix f k (Nat.le_of_lt hk)) (f ⟨k, hk⟩)

private theorem foldl_eq_xorPrefix_aux {m : Nat} (f : Fin m → Bool) (k : Nat) (hk : k ≤ m)
    (init : Bool) :
    Fin.foldl k (fun acc j => xor acc (f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)) init =
      xor init (xorPrefix f k hk) := by
  induction k with
  | zero => simp [xorPrefix]
  | succ k ih =>
      have hk' : k ≤ m := Nat.le_of_lt hk
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      change xor (Fin.foldl k (fun acc j =>
        xor acc (f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk'⟩)) init) (f ⟨k, hk⟩) =
        xor init (xor (xorPrefix f k hk') (f ⟨k, hk⟩))
      rw [ih hk', Bool.xor_assoc]

private theorem gf2Dot_eq_xorPrefix {m : Nat} (u v : BWord m) :
    gf2Dot u v = xorPrefix (fun j => u j && v j) m (le_refl m) := by
  unfold gf2Dot
  have h := foldl_eq_xorPrefix_aux (fun j => u j && v j) m (le_refl m) false
  simpa using h

private theorem xorPrefix_congr {m : Nat} (f g : Fin m → Bool) (k : Nat) (hk : k ≤ m)
    (hfg : ∀ j : Fin m, j.val < k → f j = g j) :
    xorPrefix f k hk = xorPrefix g k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k ≤ m := Nat.le_of_lt hk
      simp only [xorPrefix]
      rw [ih hk' (fun j hj => hfg j (Nat.lt_succ_of_lt hj)),
        hfg ⟨k, hk⟩ (Nat.lt_succ_self k)]

/-- Splitting `xorPrefix` at a distinguished coordinate `j₀` isolates `u j₀ && v j₀`. -/
private theorem xorPrefix_split_aux {m : Nat} (k : Nat) (hk : k ≤ m) (j₀ : Fin m)
    (hj₀ : j₀.val < k) (u v : BWord m) :
    ∃ rest : Bool,
      xorPrefix (fun j => u j && v j) k hk = xor (u j₀ && v j₀) rest ∧
      ∀ u' : BWord m, (∀ j : Fin m, j ≠ j₀ → u' j = u j) →
        xorPrefix (fun j => u' j && v j) k hk = xor (u' j₀ && v j₀) rest := by
  induction k with
  | zero => omega
  | succ k ih =>
      have hk' : k ≤ m := Nat.le_of_lt hk
      by_cases hlast : j₀.val = k
      · refine ⟨xorPrefix (fun j => u j && v j) k hk', ?_, ?_⟩
        · have hfin : (⟨k, hk⟩ : Fin m) = j₀ := Fin.ext hlast.symm
          simp only [xorPrefix, hfin]
          rw [Bool.xor_comm]
        · intro u' hu'
          have hfin : (⟨k, hk⟩ : Fin m) = j₀ := Fin.ext hlast.symm
          have hpref : xorPrefix (fun j => u' j && v j) k hk' =
              xorPrefix (fun j => u j && v j) k hk' :=
            xorPrefix_congr _ _ k hk' fun j hj => by
              have hne : j ≠ j₀ := by intro h; subst h; omega
              rw [hu' j hne]
          simp only [xorPrefix, hfin, hpref]
          rw [Bool.xor_comm]
      · have hjlt : j₀.val < k := by omega
        obtain ⟨rest, hr1, hr2⟩ := ih hk' hjlt
        refine ⟨xor rest (u ⟨k, hk⟩ && v ⟨k, hk⟩), ?_, ?_⟩
        · simp only [xorPrefix, hr1, Bool.xor_assoc]
        · intro u' hu'
          have hne : (⟨k, hk⟩ : Fin m) ≠ j₀ := by
            intro heq
            have hv : k = j₀.val := congrArg Fin.val heq
            exact hlast hv.symm
          simp only [xorPrefix, hr2 u' hu', hu' _ hne, Bool.xor_assoc]

/-- `gf2Dot u (xorBWord v₁ v₂) = xor (gf2Dot u v₁) (gf2Dot u v₂)`. -/
theorem gf2Dot_xor_right {m : Nat} (u v₁ v₂ : BWord m) :
    gf2Dot u (xorBWord v₁ v₂) = xor (gf2Dot u v₁) (gf2Dot u v₂) := by
  simp only [gf2Dot_eq_xorPrefix]
  have aux : ∀ (k : Nat) (hk : k ≤ m),
      xorPrefix (fun j => u j && (xorBWord v₁ v₂) j) k hk =
        xor (xorPrefix (fun j => u j && v₁ j) k hk)
            (xorPrefix (fun j => u j && v₂ j) k hk) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        have hk' : k ≤ m := Nat.le_of_lt hk
        simp only [xorPrefix]
        rw [ih hk']
        dsimp only [xorBWord]
        cases xorPrefix (fun j => u j && v₁ j) k hk' <;>
        cases xorPrefix (fun j => u j && v₂ j) k hk' <;>
        cases u ⟨k, hk⟩ <;> cases v₁ ⟨k, hk⟩ <;> cases v₂ ⟨k, hk⟩ <;> rfl
  exact aux m (le_refl m)

/-- Affine hash map `y ↦ A * y ⊕ s` over `GF(2)` from `BWord m` to `BWord b`. -/
@[ext] structure GF2AffineHash (m b : Nat) : Type where
  -- Matrix rows `mat i : BWord m` for `i : Fin b`.
  mat : Fin b → BWord m
  -- Affine shift vector `shift : BWord b`.
  shift : BWord b
  deriving DecidableEq

/-- Explicit equivalence between `GF2AffineHash m b` and `(Fin b → BWord m) × BWord b`. -/
def gf2AffineHashEquiv (m b : Nat) :
    GF2AffineHash m b ≃ (Fin b → BWord m) × BWord b where
  toFun h := ⟨h.mat, h.shift⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv h := by cases h; rfl
  right_inv p := by cases p; rfl

/-- `Fintype` instance on `GF2AffineHash m b`. -/
instance instFintypeGF2AffineHash (m b : Nat) : Fintype (GF2AffineHash m b) :=
  Fintype.ofEquiv ((Fin b → BWord m) × BWord b) (gf2AffineHashEquiv m b).symm

/-- Exact size of the `GF(2)` affine hash family `GF2AffineHash m b`: `2 ^ (b * m + b)`. -/
@[simp] theorem gf2AffineHash_card (m b : Nat) :
    Fintype.card (GF2AffineHash m b) = 2 ^ (b * m + b) := by
  rw [Fintype.card_congr (gf2AffineHashEquiv m b), Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← Nat.pow_mul, Nat.mul_comm m b, ← Nat.pow_add]

/-- Evaluate `GF2AffineHash m b` on `y : BWord m`. -/
def GF2AffineHash.eval {m b : Nat} (h : GF2AffineHash m b) (y : BWord m) : BWord b :=
  fun i => xor (gf2Dot (h.mat i) y) (h.shift i)

/-- Linearity of `GF2AffineHash.eval` on differences: `(h y₁) ⊕ (h y₂) = A * (y₁ ⊕ y₂)`. -/
theorem GF2AffineHash.eval_xor {m b : Nat} (h : GF2AffineHash m b) (y₁ y₂ : BWord m) :
    xorBWord (h.eval y₁) (h.eval y₂) =
      fun i => gf2Dot (h.mat i) (xorBWord y₁ y₂) := by
  funext i
  simp only [xorBWord, GF2AffineHash.eval, gf2Dot_xor_right]
  cases gf2Dot (h.mat i) y₁ <;> cases gf2Dot (h.mat i) y₂ <;> cases h.shift i <;> rfl

/-- **Exact Uniformity:** for every fixed `y : BWord m` and `z : BWord b`,
exactly `2 ^ (b * m)` affine hashes satisfy `h.eval y = z`. -/
theorem gf2AffineHash_uniform {m b : Nat} (y : BWord m) (z : BWord b) :
    (Finset.univ.filter fun h : GF2AffineHash m b => h.eval y = z).card = 2 ^ (b * m) := by
  let S := Finset.univ.filter fun h : GF2AffineHash m b => h.eval y = z
  have hbij : S.card = Fintype.card (Fin b → BWord m) := by
    rw [← Fintype.card_coe S]
    refine Fintype.card_congr
      { toFun := fun ⟨h, _⟩ => h.mat
        invFun := fun A =>
          ⟨⟨A, fun i => xor (gf2Dot (A i) y) (z i)⟩, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            funext i
            simp only [GF2AffineHash.eval]
            cases gf2Dot (A i) y <;> cases z i <;> rfl⟩
        left_inv := by
          rintro ⟨⟨A, s⟩, hs⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          apply Subtype.ext
          apply GF2AffineHash.ext
          · rfl
          · funext i
            have hi := congrFun hs i
            simp only [GF2AffineHash.eval] at hi
            cases hdot : gf2Dot (A i) y <;> cases hzi : z i <;> cases hsi : s i <;>
              simp_all
        right_inv := fun _ => rfl }
  rw [hbij]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← Nat.pow_mul, Nat.mul_comm m b]

/-- Column-rest matrix type omitting column `j₀ : Fin m`, used for pairwise-independence counting. -/
private def MatWithoutCol (m b : Nat) (j₀ : Fin m) : Type :=
  Fin b → { j : Fin m // j ≠ j₀ } → Bool

private instance (m b : Nat) (j₀ : Fin m) : Fintype (MatWithoutCol m b j₀) :=
  inferInstanceAs (Fintype (Fin b → { j : Fin m // j ≠ j₀ } → Bool))

private theorem matWithoutCol_card {m b : Nat} (j₀ : Fin m) :
    Fintype.card (MatWithoutCol m b j₀) = 2 ^ (b * (m - 1)) := by
  change Fintype.card (Fin b → { j : Fin m // j ≠ j₀ } → Bool) = 2 ^ (b * (m - 1))
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsub : Fintype.card { j : Fin m // j ≠ j₀ } = m - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  rw [hsub, ← Nat.pow_mul, Nat.mul_comm (m - 1) b]

/-- Reconstruct row `u` of `A` from `rest` (columns `≠ j₀`) so that `gf2Dot u Δ = target`. -/
private def solveRowAt {m : Nat} (j₀ : Fin m) (Δ : BWord m)
    (rest : { j : Fin m // j ≠ j₀ } → Bool) (target : Bool) : BWord m :=
  let base : BWord m := fun j => if h : j = j₀ then false else rest ⟨j, h⟩
  let r := gf2Dot base Δ
  fun j => if h : j = j₀ then xor target r else rest ⟨j, h⟩

private theorem solveRowAt_ne {m : Nat} (j₀ : Fin m) (Δ : BWord m)
    (rest : { j : Fin m // j ≠ j₀ } → Bool) (target : Bool) {j : Fin m} (hj : j ≠ j₀) :
    solveRowAt j₀ Δ rest target j = rest ⟨j, hj⟩ := by
  simp [solveRowAt, hj]

private theorem solveRowAt_dot {m : Nat} (j₀ : Fin m) (Δ : BWord m) (hΔ : Δ j₀ = true)
    (rest : { j : Fin m // j ≠ j₀ } → Bool) (target : Bool) :
    gf2Dot (solveRowAt j₀ Δ rest target) Δ = target := by
  let base : BWord m := fun j => if h : j = j₀ then false else rest ⟨j, h⟩
  obtain ⟨r, hr1, hr2⟩ := xorPrefix_split_aux m (le_refl m) j₀ j₀.isLt base Δ
  have hbase : base j₀ = false := by simp [base]
  rw [hbase, Bool.false_and, Bool.false_xor] at hr1
  have hr2' := hr2 (solveRowAt j₀ Δ rest target) (fun j hj => by
    simp only [solveRowAt, base, hj, ↓reduceDIte])
  have hsol_j0 : solveRowAt j₀ Δ rest target j₀ = xor target (gf2Dot base Δ) := by
    simp [solveRowAt, base]
  rw [gf2Dot_eq_xorPrefix, hr2', hsol_j0, hΔ, Bool.and_true, gf2Dot_eq_xorPrefix]
  have hgf : xorPrefix (fun j => base j && Δ j) m (le_refl m) = r := hr1
  rw [hgf]
  cases target <;> cases r <;> rfl

/-- **Exact Pairwise Independence:** for distinct `y₁ ≠ y₂ : BWord m` and any `z₁ z₂ : BWord b`,
exactly `2 ^ (b * (m - 1))` affine hashes satisfy `h.eval y₁ = z₁ ∧ h.eval y₂ = z₂`. -/
theorem gf2AffineHash_pairwise_indep {m b : Nat} {y₁ y₂ : BWord m} (hne : y₁ ≠ y₂)
    (z₁ z₂ : BWord b) :
    (Finset.univ.filter fun h : GF2AffineHash m b =>
        h.eval y₁ = z₁ ∧ h.eval y₂ = z₂).card = 2 ^ (b * (m - 1)) := by
  have hex : ∃ j₀ : Fin m, y₁ j₀ ≠ y₂ j₀ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  let Δ := xorBWord y₁ y₂
  have hΔ : Δ j₀ = true := by
    simp only [Δ, xorBWord]
    cases hy1 : y₁ j₀ <;> cases hy2 : y₂ j₀ <;> simp_all
  let S := Finset.univ.filter fun h : GF2AffineHash m b => h.eval y₁ = z₁ ∧ h.eval y₂ = z₂
  have hbij : S.card = Fintype.card (MatWithoutCol m b j₀) := by
    rw [← Fintype.card_coe S]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨h, _⟩ i j => h.mat i j.1
        invFun := fun R =>
          let A : Fin b → BWord m := fun i => solveRowAt j₀ Δ (R i) (xor (z₁ i) (z₂ i))
          let s : BWord b := fun i => xor (gf2Dot (A i) y₁) (z₁ i)
          ⟨⟨A, s⟩, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · funext i
              simp only [GF2AffineHash.eval, s]
              cases gf2Dot (A i) y₁ <;> cases z₁ i <;> rfl
            · funext i
              have hy2 : y₂ = xorBWord y₁ Δ := by
                simp only [Δ, xorBWord_cancel_left]
              have hdot : gf2Dot (A i) Δ = xor (z₁ i) (z₂ i) :=
                solveRowAt_dot j₀ Δ hΔ (R i) (xor (z₁ i) (z₂ i))
              simp only [GF2AffineHash.eval, s]
              rw [hy2, gf2Dot_xor_right, hdot]
              cases gf2Dot (A i) y₁ <;> cases z₁ i <;> cases z₂ i <;> rfl⟩
        left_inv := by
          rintro ⟨⟨A, s⟩, hs⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          rcases hs with ⟨h1, h2⟩
          apply Subtype.ext
          have hA : (fun i => solveRowAt j₀ Δ (fun j => A i j.1) (xor (z₁ i) (z₂ i))) = A := by
            funext i
            have hdiff := congrFun (GF2AffineHash.eval_xor ⟨A, s⟩ y₁ y₂) i
            rw [h1, h2] at hdiff
            have hdot_eq : gf2Dot (A i) Δ = xor (z₁ i) (z₂ i) := by
              simpa [Δ, xorBWord] using hdiff.symm
            let base : BWord m := fun j => if hj : j = j₀ then false else A i j
            obtain ⟨r, hr1, hr2⟩ := xorPrefix_split_aux m (le_refl m) j₀ j₀.isLt base Δ
            have hbase_j0 : base j₀ = false := by simp [base]
            rw [hbase_j0, Bool.false_and, Bool.false_xor] at hr1
            have hr2A := hr2 (A i) (fun j hj => by simp [base, hj])
            have hdotA : gf2Dot (A i) Δ = xor (A i j₀ && Δ j₀) r := by
              rw [gf2Dot_eq_xorPrefix]; exact hr2A
            rw [hΔ, Bool.and_true, hdot_eq] at hdotA
            funext j
            by_cases hj : j = j₀
            · have hsol : solveRowAt j₀ Δ (fun j' => A i j'.1) (xor (z₁ i) (z₂ i)) j₀ =
                  xor (xor (z₁ i) (z₂ i)) r := by
                simp only [solveRowAt, ↓reduceDIte]
                rw [gf2Dot_eq_xorPrefix]
                have hhr : xorPrefix (fun j' =>
                    (if h : j' = j₀ then false else A i j') && Δ j') m (le_refl m) = r := hr1
                rw [hhr]
              rw [hj, hsol]
              cases hAij : A i j₀ <;> cases hz1 : z₁ i <;> cases hz2 : z₂ i <;> cases hr : r <;>
                simp_all
            · exact solveRowAt_ne j₀ Δ (fun j' => A i j'.1) (xor (z₁ i) (z₂ i)) hj
          apply GF2AffineHash.ext
          · exact hA
          · funext i
            have hi := congrFun h1 i
            simp only [GF2AffineHash.eval] at hi
            have hAi : solveRowAt j₀ Δ (fun j => A i j.1) (xor (z₁ i) (z₂ i)) = A i := by
              have h := congrFun hA i
              simpa using h
            change xor (gf2Dot (solveRowAt j₀ Δ (fun j => A i j.1)
              (xor (z₁ i) (z₂ i))) y₁) (z₁ i) = s i
            rw [hAi]
            cases hdot : gf2Dot (A i) y₁ <;> cases hzi : z₁ i <;> cases hsi : s i <;>
              simp_all
        right_inv := by
          intro R
          funext i j
          exact solveRowAt_ne j₀ Δ (R i) (xor (z₁ i) (z₂ i)) j.2 }
  rw [hbij, matWithoutCol_card]

/-! ### Section 3: First/Second-Moment Hash-Load Bounds -/

/-- Number of elements of `S : Finset (BWord m)` mapped to `z : BWord b` by `h`. -/
def hashLoad {m b : Nat} (S : Finset (BWord m)) (h : GF2AffineHash m b) (z : BWord b) : Nat :=
  (S.filter fun y => h.eval y = z).card

/-- Indicator sum decomposition for `hashLoad S h z`. -/
theorem hashLoad_eq_sum {m b : Nat} (S : Finset (BWord m)) (h : GF2AffineHash m b)
    (z : BWord b) :
    (hashLoad S h z : ℚ) = ∑ y ∈ S, if h.eval y = z then (1 : ℚ) else 0 := by
  unfold hashLoad
  rw [Finset.card_filter]
  push_cast
  rfl

/-- Exact first moment of `hashLoad` over all `h : GF2AffineHash m b`:
`∑ h, hashLoad S h z = 2 ^ (b * m) * |S|`. -/
theorem hashLoad_sum {m b : Nat} (S : Finset (BWord m)) (z : BWord b) :
    ∑ h : GF2AffineHash m b, (hashLoad S h z : ℚ) = (2 ^ (b * m) : ℚ) * (S.card : ℚ) := by
  simp_rw [hashLoad_eq_sum]
  rw [Finset.sum_comm]
  calc
    ∑ y ∈ S, ∑ h : GF2AffineHash m b, (if h.eval y = z then (1 : ℚ) else 0)
        = ∑ y ∈ S, ((Finset.univ.filter fun h : GF2AffineHash m b => h.eval y = z).card : ℚ) := by
          congr 1; ext y
          rw [Finset.card_filter, Nat.cast_sum]
          simp
    _ = ∑ _y ∈ S, (2 ^ (b * m) : ℚ) := by
          congr 1; ext y; rw [gf2AffineHash_uniform]; push_cast; rfl
    _ = (2 ^ (b * m) : ℚ) * (S.card : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Rational expectation identity `E[hashLoad S h z] = |S| / 2 ^ b`. -/
theorem hashLoad_expectation {m b : Nat} (S : Finset (BWord m)) (z : BWord b) :
    (∑ h : GF2AffineHash m b, (hashLoad S h z : ℚ)) / (Fintype.card (GF2AffineHash m b) : ℚ) =
      (S.card : ℚ) / (2 ^ b : ℚ) := by
  rw [hashLoad_sum, gf2AffineHash_card, Nat.pow_add]
  push_cast
  have h1 : (2 ^ (b * m) : ℚ) ≠ 0 := by positivity
  have h2 : (2 ^ b : ℚ) ≠ 0 := by positivity
  field_simp

/-- Exact second moment of `hashLoad`:
`∑ h, (hashLoad S h z)^2 = 2^(b*m) * |S| + 2^(b*(m-1)) * |S| * (|S| - 1)` for `1 ≤ m`
(and if `m = 0`, `|S| ≤ 1`, so `|S| * (|S| - 1) = 0`). -/
theorem hashLoad_sq_sum {m b : Nat} (S : Finset (BWord m)) (z : BWord b) :
    ∑ h : GF2AffineHash m b, (hashLoad S h z : ℚ) ^ 2 =
      (2 ^ (b * m) : ℚ) * (S.card : ℚ) +
        (2 ^ (b * (m - 1)) : ℚ) * (S.card : ℚ) * ((S.card : ℚ) - 1) := by
  have hsq : ∀ h : GF2AffineHash m b,
      (hashLoad S h z : ℚ) ^ 2 =
        ∑ y₁ ∈ S, ∑ y₂ ∈ S, if h.eval y₁ = z ∧ h.eval y₂ = z then (1 : ℚ) else 0 := by
    intro h
    rw [sq, hashLoad_eq_sum, Finset.sum_mul]
    congr 1; ext y₁
    rw [Finset.mul_sum]
    congr 1; ext y₂
    split_ifs <;> simp_all
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap :
      (∑ y₁ ∈ S, ∑ h : GF2AffineHash m b, ∑ y₂ ∈ S,
          if h.eval y₁ = z ∧ h.eval y₂ = z then (1 : ℚ) else 0) =
        ∑ y₁ ∈ S, ∑ y₂ ∈ S, ∑ h : GF2AffineHash m b,
          if h.eval y₁ = z ∧ h.eval y₂ = z then (1 : ℚ) else 0 := by
    congr 1; ext y₁; exact Finset.sum_comm
  rw [hswap]
  have hinner : ∀ y₁ ∈ S,
      (∑ y₂ ∈ S, ∑ h : GF2AffineHash m b,
          if h.eval y₁ = z ∧ h.eval y₂ = z then (1 : ℚ) else 0) =
        (2 ^ (b * m) : ℚ) + (2 ^ (b * (m - 1)) : ℚ) * ((S.card : ℚ) - 1) := by
    intro y₁ hy₁
    have hsplit := Finset.add_sum_erase S (fun y₂ => ∑ h : GF2AffineHash m b,
      if h.eval y₁ = z ∧ h.eval y₂ = z then (1 : ℚ) else 0) hy₁
    have hdiag : (∑ h : GF2AffineHash m b,
        if h.eval y₁ = z ∧ h.eval y₁ = z then (1 : ℚ) else 0) = (2 ^ (b * m) : ℚ) := by
      have hc : (∑ h : GF2AffineHash m b,
          if h.eval y₁ = z ∧ h.eval y₁ = z then (1 : ℚ) else 0) =
          ((Finset.univ.filter fun h : GF2AffineHash m b => h.eval y₁ = z).card : ℚ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        simp [and_self]
      rw [hc, gf2AffineHash_uniform]
      push_cast; rfl
    have hoff : ∀ y₂ ∈ S.erase y₁,
        (∑ h : GF2AffineHash m b,
          if h.eval y₁ = z ∧ h.eval y₂ = z then (1 : ℚ) else 0) = (2 ^ (b * (m - 1)) : ℚ) := by
      intro y₂ hy₂
      have hne : y₁ ≠ y₂ := (Finset.mem_erase.mp hy₂).1.symm
      have hc : (∑ h : GF2AffineHash m b,
          if h.eval y₁ = z ∧ h.eval y₂ = z then (1 : ℚ) else 0) =
          ((Finset.univ.filter fun h : GF2AffineHash m b =>
            h.eval y₁ = z ∧ h.eval y₂ = z).card : ℚ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        simp
      rw [hc, gf2AffineHash_pairwise_indep hne z z]
      push_cast; rfl
    rw [← hsplit, hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem hy₁,
      nsmul_eq_mul]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨y₁, hy₁⟩
    have hcast : ((S.card - 1 : Nat) : ℚ) = (S.card : ℚ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [hcast]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Markov Tail Bound for `hashLoad`:** for `1 ≤ t`,
`Pr_{h}[t ≤ |S ∩ h⁻¹(z)|] ≤ |S| / (t * 2 ^ b)`. -/
theorem hashLoad_ge_prob_le {m b : Nat} (S : Finset (BWord m)) (z : BWord b) {t : Nat}
    (ht : 1 ≤ t) :
    ((Finset.univ.filter fun h : GF2AffineHash m b => t ≤ hashLoad S h z).card : ℚ) /
        (Fintype.card (GF2AffineHash m b) : ℚ) ≤
      (S.card : ℚ) / ((t : ℚ) * (2 ^ b : ℚ)) := by
  let E := Finset.univ.filter fun h : GF2AffineHash m b => t ≤ hashLoad S h z
  have hle : (t : ℚ) * (E.card : ℚ) ≤ ∑ h : GF2AffineHash m b, (hashLoad S h z : ℚ) := by
    calc
      (t : ℚ) * (E.card : ℚ) = ∑ _h ∈ E, (t : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ h ∈ E, (hashLoad S h z : ℚ) := by
        refine Finset.sum_le_sum fun h hh => ?_
        exact_mod_cast (Finset.mem_filter.mp hh).2
      _ ≤ ∑ h : GF2AffineHash m b, (hashLoad S h z : ℚ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) ?_
        intro h _ _; exact Nat.cast_nonneg _
  rw [hashLoad_sum] at hle
  rw [gf2AffineHash_card, Nat.pow_add]
  push_cast
  have ht0 : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht
  have hbm0 : (0 : ℚ) < (2 ^ (b * m) : ℚ) := by positivity
  have hb0 : (0 : ℚ) < (2 ^ b : ℚ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Specialization `t = 1`: `Pr_{h}[S ∩ h⁻¹(z) ≠ ∅] ≤ |S| / 2 ^ b`. -/
theorem hashLoad_pos_prob_le {m b : Nat} (S : Finset (BWord m)) (z : BWord b) :
    ((Finset.univ.filter fun h : GF2AffineHash m b => 1 ≤ hashLoad S h z).card : ℚ) /
        (Fintype.card (GF2AffineHash m b) : ℚ) ≤
      (S.card : ℚ) / (2 ^ b : ℚ) := by
  simpa using hashLoad_ge_prob_le S z (le_refl 1)

/-- **Paley–Zygmund / Second-Moment Lower Bound for `hashLoad`:**
for any nonempty `S ⊆ BWord m`, `Pr_{h}[1 ≤ |S ∩ h⁻¹(z)|] ≥ |S| / (|S| + 2 ^ b)`. -/
theorem hashLoad_pos_prob_ge {m b : Nat} (S : Finset (BWord m)) (hS : S.Nonempty) (z : BWord b) :
    (S.card : ℚ) / ((S.card : ℚ) + (2 ^ b : ℚ)) ≤
      ((Finset.univ.filter fun h : GF2AffineHash m b => 1 ≤ hashLoad S h z).card : ℚ) /
        (Fintype.card (GF2AffineHash m b) : ℚ) := by
  let E := Finset.univ.filter fun h : GF2AffineHash m b => 1 ≤ hashLoad S h z
  have hsum_split : ∑ h : GF2AffineHash m b, (hashLoad S h z : ℚ) = ∑ h ∈ E, (hashLoad S h z : ℚ) := by
    rw [← Finset.sum_subset (Finset.subset_univ E)]
    intro h _ hnot
    have h0 : hashLoad S h z = 0 := by
      have : ¬(1 ≤ hashLoad S h z) := fun h1 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ h, h1⟩)
      omega
    simp [h0]
  have hcs : (∑ h ∈ E, (hashLoad S h z : ℚ)) ^ 2 ≤
      (E.card : ℚ) * ∑ h ∈ E, (hashLoad S h z : ℚ) ^ 2 := by
    have hnonneg : 0 ≤ ∑ h₁ ∈ E, ∑ h₂ ∈ E,
        ((hashLoad S h₁ z : ℚ) - (hashLoad S h₂ z : ℚ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ h₁ ∈ E, ∑ h₂ ∈ E,
        ((hashLoad S h₁ z : ℚ) - (hashLoad S h₂ z : ℚ)) ^ 2 =
        2 * ((E.card : ℚ) * ∑ h ∈ E, (hashLoad S h z : ℚ) ^ 2 -
          (∑ h ∈ E, (hashLoad S h z : ℚ)) ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsum1 : ∑ x ∈ E, ∑ _y ∈ E, (hashLoad S x z : ℚ) ^ 2 =
          (E.card : ℚ) * ∑ x ∈ E, (hashLoad S x z : ℚ) ^ 2 := by
        have hinner : ∀ x ∈ E, ∑ _y ∈ E, (hashLoad S x z : ℚ) ^ 2 =
            (E.card : ℚ) * (hashLoad S x z : ℚ) ^ 2 := fun x _ => by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      have hsum2 : ∑ _x ∈ E, ∑ y ∈ E, (hashLoad S y z : ℚ) ^ 2 =
          (E.card : ℚ) * ∑ y ∈ E, (hashLoad S y z : ℚ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hsum3 : ∑ x ∈ E, ∑ y ∈ E, 2 * (hashLoad S x z : ℚ) * (hashLoad S y z : ℚ) =
          2 * (∑ x ∈ E, (hashLoad S x z : ℚ)) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, sq, Finset.sum_mul]
      rw [hsum1, hsum2, hsum3]
      ring
    linarith
  rw [← hsum_split, hashLoad_sum] at hcs
  have hsq_le : ∑ h ∈ E, (hashLoad S h z : ℚ) ^ 2 ≤
      ∑ h : GF2AffineHash m b, (hashLoad S h z : ℚ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun _ _ _ => sq_nonneg _)
  rw [hashLoad_sq_sum] at hsq_le
  have hE_pos : 0 < E.card := by
    by_contra hE0
    have hEc : E.card = 0 := by omega
    rw [hEc, Nat.cast_zero, zero_mul] at hcs
    have hSpos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hS
    have hbm : (0 : ℚ) < (2 ^ (b * m) : ℚ) := by positivity
    have hsqpos : (0 : ℚ) < ((2 ^ (b * m) : ℚ) * (S.card : ℚ)) ^ 2 := by positivity
    linarith
  by_cases hm0 : m = 0
  · subst hm0
    have hS1 : S.card ≤ 1 := by
      calc S.card ≤ Fintype.card (BWord 0) := Finset.card_le_univ S
        _ = 1 := by simp
    have hSpos := Finset.card_pos.mpr hS
    have hSeq : S.card = 1 := by omega
    rw [hSeq, gf2AffineHash_card]
    simp only [Nat.cast_one, mul_zero, zero_add]
    have hE1 : (1 : ℚ) ≤ (E.card : ℚ) := by exact_mod_cast hE_pos
    have hbpos : (0 : ℚ) < (2 ^ b : ℚ) := by positivity
    calc
      (1 : ℚ) / (1 + (2 ^ b : ℚ)) ≤ 1 / (2 ^ b : ℚ) :=
        one_div_le_one_div_of_le hbpos (by linarith)
      _ ≤ (E.card : ℚ) / (2 ^ b : ℚ) := div_le_div_of_nonneg_right hE1 (le_of_lt hbpos)
      _ = (E.card : ℚ) / ((2 ^ b : Nat) : ℚ) := by push_cast; rfl
  · have hm_ge : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hbm_eq : b * m = b * (m - 1) + b := by
      have : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_ge).symm
      conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
    have hpow_rel : (2 ^ (b * m) : ℚ) = (2 ^ (b * (m - 1)) : ℚ) * (2 ^ b : ℚ) := by
      rw [hbm_eq, pow_add]
    have hbound : ((2 ^ (b * m) : ℚ) * (S.card : ℚ)) ^ 2 ≤
        (E.card : ℚ) * ((2 ^ (b * m) : ℚ) * (S.card : ℚ) +
          (2 ^ (b * (m - 1)) : ℚ) * (S.card : ℚ) * ((S.card : ℚ) - 1)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg E.card))
    have hSpos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hS
    have hbm1pos : (0 : ℚ) < (2 ^ (b * (m - 1)) : ℚ) := by positivity
    have hbpos : (0 : ℚ) < (2 ^ b : ℚ) := by positivity
    rw [hpow_rel] at hbound
    have hfactor : (2 ^ (b * (m - 1)) : ℚ) * (S.card : ℚ) *
        ((2 ^ (b * (m - 1)) : ℚ) * (2 ^ b : ℚ) * (S.card : ℚ) * (2 ^ b : ℚ)) ≤
        (2 ^ (b * (m - 1)) : ℚ) * (S.card : ℚ) *
          ((E.card : ℚ) * ((2 ^ b : ℚ) + ((S.card : ℚ) - 1))) := by
      calc
        (2 ^ (b * (m - 1)) : ℚ) * (S.card : ℚ) *
            ((2 ^ (b * (m - 1)) : ℚ) * (2 ^ b : ℚ) * (S.card : ℚ) * (2 ^ b : ℚ))
            = ((2 ^ (b * (m - 1)) : ℚ) * (2 ^ b : ℚ) * (S.card : ℚ)) ^ 2 := by ring
        _ ≤ (E.card : ℚ) * ((2 ^ (b * (m - 1)) : ℚ) * (2 ^ b : ℚ) * (S.card : ℚ) +
              (2 ^ (b * (m - 1)) : ℚ) * (S.card : ℚ) * ((S.card : ℚ) - 1)) := hbound
        _ = (2 ^ (b * (m - 1)) : ℚ) * (S.card : ℚ) *
              ((E.card : ℚ) * ((2 ^ b : ℚ) + ((S.card : ℚ) - 1))) := by ring
    have hmulpos : (0 : ℚ) < (2 ^ (b * (m - 1)) : ℚ) * (S.card : ℚ) := by positivity
    have h1 : (2 ^ (b * (m - 1)) : ℚ) * (2 ^ b : ℚ) * (S.card : ℚ) * (2 ^ b : ℚ) ≤
        (E.card : ℚ) * ((2 ^ b : ℚ) + ((S.card : ℚ) - 1)) :=
      le_of_mul_le_mul_left hfactor hmulpos
    have hE0 : (0 : ℚ) ≤ (E.card : ℚ) := Nat.cast_nonneg _
    have hcancel : (2 ^ (b * (m - 1)) : ℚ) * (2 ^ b : ℚ) * (S.card : ℚ) * (2 ^ b : ℚ) ≤
        (E.card : ℚ) * ((S.card : ℚ) + (2 ^ b : ℚ)) := by
      linarith
    rw [gf2AffineHash_card, hbm_eq, Nat.pow_add, Nat.pow_add]
    change (S.card : ℚ) / ((S.card : ℚ) + (2 ^ b : ℚ)) ≤
      (E.card : ℚ) / (((2 ^ (b * (m - 1)) * 2 ^ b * 2 ^ b : Nat) : ℚ))
    push_cast
    have hden1 : (0 : ℚ) < (S.card : ℚ) + (2 ^ b : ℚ) := by positivity
    have hden2 : (0 : ℚ) < (2 ^ (b * (m - 1)) : ℚ) * (2 ^ b : ℚ) * (2 ^ b : ℚ) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    linarith

/-- Whenever `4 * 2 ^ b ≤ |S|`, `Pr_{h}[S ∩ h⁻¹(z) ≠ ∅] ≥ 4 / 5 ≥ 3 / 4`. -/
theorem hashLoad_pos_prob_ge_three_quarters {m b : Nat} (S : Finset (BWord m))
    (hsize : 4 * 2 ^ b ≤ S.card) (z : BWord b) :
    (3 / 4 : ℚ) ≤
      ((Finset.univ.filter fun h : GF2AffineHash m b => 1 ≤ hashLoad S h z).card : ℚ) /
        (Fintype.card (GF2AffineHash m b) : ℚ) := by
  have hS : S.Nonempty := Finset.card_pos.mp (by have := Nat.one_le_two_pow (n := b); omega)
  have hp := hashLoad_pos_prob_ge S hS z
  have hq : (4 : ℚ) * (2 ^ b : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hsize
  have h34 : (3 / 4 : ℚ) ≤ (S.card : ℚ) / ((S.card : ℚ) + (2 ^ b : ℚ)) := by
    have hden : (0 : ℚ) < (S.card : ℚ) + (2 ^ b : ℚ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hden]
    linarith
  exact h34.trans hp

/-- Expected hash-load separation between `rangeFinset C` and the full universe `BWord m`:
`E[hashLoad (Range C)] ≤ 2^n / 2^b < 2^m / 2^b = E[hashLoad Univ]` when `n < m`. -/
theorem range_vs_univ_load_sep {n m b : Nat} (C : BWord n → BWord m) (hnm : n < m)
    (z : BWord b) :
    (∑ h : GF2AffineHash m b, (hashLoad (rangeFinset C) h z : ℚ)) /
        (Fintype.card (GF2AffineHash m b) : ℚ) ≤ (2 ^ n : ℚ) / (2 ^ b : ℚ) ∧
      (2 ^ n : ℚ) / (2 ^ b : ℚ) <
        (∑ h : GF2AffineHash m b, (hashLoad Finset.univ h z : ℚ)) /
          (Fintype.card (GF2AffineHash m b) : ℚ) := by
  rw [hashLoad_expectation, hashLoad_expectation]
  have hrc : (rangeCard C : ℚ) ≤ (2 ^ n : ℚ) := by exact_mod_cast rangeCard_le C
  have huniv : ((Finset.univ : Finset (BWord m)).card : ℚ) = (2 ^ m : ℚ) := by simp
  have hlt : (2 ^ n : ℚ) < (2 ^ m : ℚ) := by
    exact_mod_cast Nat.pow_lt_pow_right (by omega) hnm
  have hbpos : (0 : ℚ) < (2 ^ b : ℚ) := by positivity
  refine ⟨div_le_div_of_nonneg_right hrc (le_of_lt hbpos), ?_⟩
  rw [huniv]
  exact div_lt_div_of_pos_right hlt hbpos

/-! ### Section 4: Dual Goldwasser–Sipser Fiber-Inversion `AM` Upper Bound -/

/-- Preimage fiber `{x' : BWord n | C x' = C x}` of `x` under `C`. -/
def fiber {n m : Nat} (C : BWord n → BWord m) (x : BWord n) : Finset (BWord n) :=
  Finset.univ.filter fun x' => C x' = C x

/-- Every `x` belongs to its own fiber `fiber C x`. -/
theorem mem_fiber_self {n m : Nat} (C : BWord n → BWord m) (x : BWord n) :
    x ∈ fiber C x := by
  simp [fiber]

/-- Every fiber `fiber C x` is nonempty (`1 ≤ (fiber C x).card`). -/
theorem fiber_card_pos {n m : Nat} (C : BWord n → BWord m) (x : BWord n) :
    1 ≤ (fiber C x).card :=
  Finset.card_pos.mpr ⟨x, mem_fiber_self C x⟩

/-- Preimage fiber indexed by an output `y : BWord m`. -/
def outFiber {n m : Nat} (C : BWord n → BWord m) (y : BWord m) : Finset (BWord n) :=
  Finset.univ.filter fun x => C x = y

/-- If `C x = y`, then `fiber C x = outFiber C y`. -/
theorem fiber_eq_outFiber {n m : Nat} (C : BWord n → BWord m) (x : BWord n) :
    fiber C x = outFiber C (C x) := rfl

/-- **Exact Fiber Identity:** `∑ x : BWord n, 1 / |fiber C x| = |Range(C)|`.
Hence `E_x[1 / |fiber C x|] = |Range(C)| / 2 ^ n`. -/
theorem sum_inv_fiber_eq_rangeCard {n m : Nat} (C : BWord n → BWord m) :
    ∑ x : BWord n, (1 : ℚ) / ((fiber C x).card : ℚ) = (rangeCard C : ℚ) := by
  have hpart : ∑ x : BWord n, (1 : ℚ) / ((fiber C x).card : ℚ) =
      ∑ y ∈ rangeFinset C, ∑ x ∈ outFiber C y, (1 : ℚ) / ((outFiber C y).card : ℚ) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (BWord n)))
      (t := rangeFinset C) (g := C) (f := fun x => (1 : ℚ) / ((fiber C x).card : ℚ))
      (fun x _ => Finset.mem_image_of_mem C (Finset.mem_univ x))
    rw [← hfib]
    congr 1; ext y
    refine Finset.sum_congr ?_ (fun x hx => ?_)
    · ext x; simp [outFiber]
    · have hcx : C x = y := (Finset.mem_filter.mp hx).2
      rw [fiber_eq_outFiber, hcx]
  rw [hpart]
  have hunit : ∀ y ∈ rangeFinset C,
      ∑ _x ∈ outFiber C y, (1 : ℚ) / ((outFiber C y).card : ℚ) = 1 := by
    intro y hy
    obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hy
    have hne : (outFiber C y).Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
    have hcpos : ((outFiber C y).card : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hne))
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- Goldwasser–Sipser fiber lower-bound acceptance predicate for a fixed `(x, h, z)`:
true iff Merlin can produce `x' ∈ fiber C x` with `h.eval x' = z`. -/
def gsFiberAccepts {n m b : Nat} (C : BWord n → BWord m) (x : BWord n)
    (h : GF2AffineHash n b) (z : BWord b) : Prop :=
  ∃ x' : BWord n, C x' = C x ∧ h.eval x' = z

/-- Decidability of `gsFiberAccepts` over finite domains. -/
instance instDecidableGsFiberAccepts {n m b : Nat} (C : BWord n → BWord m) (x : BWord n)
    (h : GF2AffineHash n b) (z : BWord b) :
    Decidable (gsFiberAccepts C x h z) :=
  inferInstanceAs (Decidable (∃ x' : BWord n, C x' = C x ∧ h.eval x' = z))

/-- Probability over `h : GF2AffineHash n b` that `gsFiberAccepts C x h z` holds. -/
def gsFiberAcceptProb {n m b : Nat} (C : BWord n → BWord m) (x : BWord n)
    (z : BWord b) : ℚ :=
  ((Finset.univ.filter fun h : GF2AffineHash n b => gsFiberAccepts C x h z).card : ℚ) /
    (Fintype.card (GF2AffineHash n b) : ℚ)

/-- Exact equivalence between `gsFiberAccepts` and positive `hashLoad` on `fiber C x`. -/
theorem gsFiberAccepts_iff_hashLoad_pos {n m b : Nat} (C : BWord n → BWord m) (x : BWord n)
    (h : GF2AffineHash n b) (z : BWord b) :
    gsFiberAccepts C x h z ↔ 1 ≤ hashLoad (fiber C x) h z := by
  unfold gsFiberAccepts hashLoad fiber
  rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  constructor
  · rintro ⟨x', hcx, hev⟩
    exact ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x', hcx⟩, hev⟩⟩
  · rintro ⟨x', hx'⟩
    have hx1 := Finset.mem_filter.mp hx'
    have hx2 := Finset.mem_filter.mp hx1.1
    exact ⟨x', hx2.2, hx1.2⟩

/-- **GS Fiber Lower-Bound Soundness:** if `|fiber C x| ≤ K`, `gsFiberAcceptProb C x z ≤ K / 2 ^ b`. -/
theorem gsFiberProtocol_sound {n m b : Nat} (C : BWord n → BWord m) (x : BWord n) (z : BWord b)
    {K : Nat} (hK : (fiber C x).card ≤ K) :
    gsFiberAcceptProb C x z ≤ (K : ℚ) / (2 ^ b : ℚ) := by
  unfold gsFiberAcceptProb
  have hfilt : (Finset.univ.filter fun h : GF2AffineHash n b => gsFiberAccepts C x h z) =
      (Finset.univ.filter fun h : GF2AffineHash n b => 1 ≤ hashLoad (fiber C x) h z) := by
    ext h; simp [gsFiberAccepts_iff_hashLoad_pos]
  rw [hfilt]
  have hp := hashLoad_pos_prob_le (fiber C x) z
  have hKq : ((fiber C x).card : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK
  exact hp.trans (div_le_div_of_nonneg_right hKq (by positivity))

/-- **GS Fiber Lower-Bound Completeness:** if `4 * 2 ^ b ≤ |fiber C x|`,
`gsFiberAcceptProb C x z ≥ 3 / 4`. -/
theorem gsFiberProtocol_complete {n m b : Nat} (C : BWord n → BWord m) (x : BWord n) (z : BWord b)
    (hbig : 4 * 2 ^ b ≤ (fiber C x).card) :
    (3 / 4 : ℚ) ≤ gsFiberAcceptProb C x z := by
  unfold gsFiberAcceptProb
  have hfilt : (Finset.univ.filter fun h : GF2AffineHash n b => gsFiberAccepts C x h z) =
      (Finset.univ.filter fun h : GF2AffineHash n b => 1 ≤ hashLoad (fiber C x) h z) := by
    ext h; simp [gsFiberAccepts_iff_hashLoad_pos]
  rw [hfilt]
  exact hashLoad_pos_prob_ge_three_quarters (fiber C x) hbig z

/-- **Dual Goldwasser–Sipser `|Range(C)|` Upper Bound:**
if `Good ⊆ BWord n` has `∀ x ∈ Good, L ≤ (fiber C x).card` (`1 ≤ L`), then
`rangeCard C ≤ |Good| / L + (2 ^ n - |Good|)`. -/
theorem dualGS_rangeCard_upper_bound {n m : Nat} (C : BWord n → BWord m)
    (Good : Finset (BWord n)) {L : Nat} (hL : 1 ≤ L)
    (hgood : ∀ x ∈ Good, L ≤ (fiber C x).card) :
    (rangeCard C : ℚ) ≤ (Good.card : ℚ) / (L : ℚ) + ((2 ^ n - Good.card : Nat) : ℚ) := by
  rw [← sum_inv_fiber_eq_rangeCard C]
  have hsplit := Finset.sum_add_sum_compl Good (fun x => (1 : ℚ) / ((fiber C x).card : ℚ))
  rw [← hsplit]
  have h1 : ∑ x ∈ Good, (1 : ℚ) / ((fiber C x).card : ℚ) ≤ (Good.card : ℚ) / (L : ℚ) := by
    calc
      ∑ x ∈ Good, (1 : ℚ) / ((fiber C x).card : ℚ) ≤ ∑ _x ∈ Good, (1 : ℚ) / (L : ℚ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hLq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
        have hfx : (L : ℚ) ≤ ((fiber C x).card : ℚ) := by exact_mod_cast hgood x hx
        exact one_div_le_one_div_of_le hLq hfx
      _ = (Good.card : ℚ) / (L : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ x ∈ Goodᶜ, (1 : ℚ) / ((fiber C x).card : ℚ) ≤ ((2 ^ n - Good.card : Nat) : ℚ) := by
    calc
      ∑ x ∈ Goodᶜ, (1 : ℚ) / ((fiber C x).card : ℚ) ≤ ∑ _x ∈ Goodᶜ, (1 : ℚ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hpos : (1 : ℚ) ≤ ((fiber C x).card : ℚ) := by exact_mod_cast fiber_card_pos C x
        exact div_le_one_of_le₀ hpos (by positivity)
      _ = (Goodᶜ.card : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ((2 ^ n - Good.card : Nat) : ℚ) := by
        rw [Finset.card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  linarith

/-- Dual GS joint `AM` protocol acceptance rate over `(x, h)` for fixed `z : BWord b` and
fiber-hash bit-dimension `b`:
`dualGSAcceptProb C b z = E_x[gsFiberAcceptProb C x z]`. -/
def dualGSAcceptProb {n m : Nat} (C : BWord n → BWord m) (b : Nat) (z : BWord b) : ℚ :=
  (∑ x : BWord n, gsFiberAcceptProb C x z) / (2 ^ n : ℚ)

/-- **Dual GS Completeness:** if a `(1 - δ)`-fraction of inputs `x` have fiber size `≥ 4 * 2 ^ b`,
then `dualGSAcceptProb C b z ≥ (3 / 4) * (1 - δ)`. -/
theorem dualGS_protocol_complete {n m : Nat} (C : BWord n → BWord m) (b : Nat) (z : BWord b)
    (Good : Finset (BWord n)) (hgood : ∀ x ∈ Good, 4 * 2 ^ b ≤ (fiber C x).card) :
    (3 / 4 : ℚ) * ((Good.card : ℚ) / (2 ^ n : ℚ)) ≤ dualGSAcceptProb C b z := by
  unfold dualGSAcceptProb
  have hsum : (3 / 4 : ℚ) * (Good.card : ℚ) ≤ ∑ x : BWord n, gsFiberAcceptProb C x z := by
    calc
      (3 / 4 : ℚ) * (Good.card : ℚ) = ∑ _x ∈ Good, (3 / 4 : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Good, gsFiberAcceptProb C x z :=
        Finset.sum_le_sum fun x hx => gsFiberProtocol_complete C x z (hgood x hx)
      _ ≤ ∑ x : BWord n, gsFiberAcceptProb C x z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good)
          (fun x _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hpos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  calc
    (3 / 4 : ℚ) * ((Good.card : ℚ) / (2 ^ n : ℚ)) =
        ((3 / 4 : ℚ) * (Good.card : ℚ)) / (2 ^ n : ℚ) := by ring
    _ ≤ (∑ x : BWord n, gsFiberAcceptProb C x z) / (2 ^ n : ℚ) :=
        div_le_div_of_nonneg_right hsum (le_of_lt hpos)

/-- **Dual GS Soundness (`|Range(C)|` Upper-Bound Guarantee):**
for every `K` such that the heavy-fiber count `|{x | K < |fiber C x|}| ≤ |Range(C)| * (K + 1)`,
`dualGSAcceptProb C b z ≤ K / 2 ^ b + |Range(C)| * (K + 1) / 2 ^ n`. -/
theorem dualGS_protocol_sound {n m : Nat} (C : BWord n → BWord m) (b : Nat) (z : BWord b)
    (K : Nat) :
    let Big := Finset.univ.filter fun x : BWord n => K < (fiber C x).card
    (Big.card : ℚ) ≤ (rangeCard C : ℚ) * ((K : ℚ) + 1) →
      dualGSAcceptProb C b z ≤
        ((K : ℚ) / (2 ^ b : ℚ)) + (rangeCard C : ℚ) * ((K : ℚ) + 1) / (2 ^ n : ℚ) := by
  intro Big hbig
  unfold dualGSAcceptProb
  let Small := Finset.univ.filter fun x : BWord n => (fiber C x).card ≤ K
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (BWord n)))
    (p := fun x => (fiber C x).card ≤ K) (f := fun x => gsFiberAcceptProb C x z)
  have hnot : (Finset.univ.filter fun x : BWord n => ¬((fiber C x).card ≤ K)) = Big := by
    ext x; simp [Big]
  rw [hnot] at hpart
  have hsmall_le : ∑ x ∈ Small, gsFiberAcceptProb C x z ≤
      (2 ^ n : ℚ) * ((K : ℚ) / (2 ^ b : ℚ)) := by
    calc
      ∑ x ∈ Small, gsFiberAcceptProb C x z ≤ ∑ _x ∈ Small, ((K : ℚ) / (2 ^ b : ℚ)) :=
        Finset.sum_le_sum fun x hx =>
          gsFiberProtocol_sound C x z (Finset.mem_filter.mp hx).2
      _ = (Small.card : ℚ) * ((K : ℚ) / (2 ^ b : ℚ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ n : ℚ) * ((K : ℚ) / (2 ^ b : ℚ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : Small.card ≤ 2 ^ n := by
          calc Small.card ≤ (Finset.univ : Finset (BWord n)).card := Finset.card_le_univ _
            _ = 2 ^ n := by simp
        exact_mod_cast this
  have hprob_le_one : ∀ x : BWord n, gsFiberAcceptProb C x z ≤ 1 := by
    intro x
    unfold gsFiberAcceptProb
    have hle : (Finset.univ.filter fun h : GF2AffineHash n b => gsFiberAccepts C x h z).card ≤
        Fintype.card (GF2AffineHash n b) := Finset.card_le_univ _
    have hpos : (0 : ℚ) < (Fintype.card (GF2AffineHash n b) : ℚ) := by
      rw [gf2AffineHash_card]; positivity
    exact (div_le_one hpos).mpr (by exact_mod_cast hle)
  have hbig_le : ∑ x ∈ Big, gsFiberAcceptProb C x z ≤
      (rangeCard C : ℚ) * ((K : ℚ) + 1) := by
    calc
      ∑ x ∈ Big, gsFiberAcceptProb C x z ≤ ∑ _x ∈ Big, (1 : ℚ) :=
        Finset.sum_le_sum fun x _ => hprob_le_one x
      _ = (Big.card : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (rangeCard C : ℚ) * ((K : ℚ) + 1) := hbig
  have htot : ∑ x : BWord n, gsFiberAcceptProb C x z ≤
      (2 ^ n : ℚ) * ((K : ℚ) / (2 ^ b : ℚ)) + (rangeCard C : ℚ) * ((K : ℚ) + 1) := by
    rw [← hpart]
    exact add_le_add hsmall_le hbig_le
  have hpos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  calc
    (∑ x : BWord n, gsFiberAcceptProb C x z) / (2 ^ n : ℚ)
        ≤ ((2 ^ n : ℚ) * ((K : ℚ) / (2 ^ b : ℚ)) +
            (rangeCard C : ℚ) * ((K : ℚ) + 1)) / (2 ^ n : ℚ) :=
          div_le_div_of_nonneg_right htot (le_of_lt hpos)
    _ = ((K : ℚ) / (2 ^ b : ℚ)) + (rangeCard C : ℚ) * ((K : ℚ) + 1) / (2 ^ n : ℚ) := by
          field_simp

/-! ### Section 5: Choice-Free `by decide` Witnesses on `C₄ : {0,1}⁴ → {0,1}⁵` -/

/-- Concrete injective expanding map `c4Test : BWord 4 → BWord 5` appending the parity bit. -/
def c4Test (x : BWord 4) : BWord 5 :=
  fun i => if h : i.val < 4 then x ⟨i.val, h⟩ else xor (xor (x 0) (x 1)) (xor (x 2) (x 3))

/-- `c4Test` is injective (its first 4 bits recover `x`). -/
theorem c4Test_injective : Function.Injective c4Test := by
  intro x y hxy
  funext i
  have hi := congrFun hxy ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  simpa [c4Test, i.isLt] using hi

/-- Exact image size of `c4Test`: `rangeCard c4Test = 16`. -/
theorem c4Test_rangeCard_eq_16 : rangeCard c4Test = 16 := by
  unfold rangeCard rangeFinset
  rw [Finset.card_image_of_injective _ c4Test_injective]
  simp

/-- Choice-free `by decide` check of `avoidCount c4Test = 16` (`1 / 2` avoidance at `k = 1`). -/
theorem c4Test_avoidCount_decide : avoidCount c4Test = 16 := by
  decide

/-- Choice-free `by decide` witness verifying `k = 1, 2, 3, 4` stretch avoidance counts
`(2^5)^k - 16^k` and exact numerators/denominators for `1/2, 3/4, 7/8, 15/16`. -/
theorem c4Test_avoid_probs_decide :
    let a₁ := avoidCount c4Test
    2 * a₁ = 32 ∧
      4 * (32 ^ 2 - 16 ^ 2) = 3 * 32 ^ 2 ∧
      8 * (32 ^ 3 - 16 ^ 3) = 7 * 32 ^ 3 ∧
      16 * (32 ^ 4 - 16 ^ 4) = 15 * 32 ^ 4 := by
  decide

/-- Bridge connecting `c4Test_avoid_probs_decide` to `stretchAvoidProb c4Test k` for `k = 1..4`. -/
theorem c4Test_stretchAvoidProb_values :
    stretchAvoidProb c4Test 1 = 1 / 2 ∧
      stretchAvoidProb c4Test 2 = 3 / 4 ∧
      stretchAvoidProb c4Test 3 = 7 / 8 ∧
      stretchAvoidProb c4Test 4 = 15 / 16 := by
  have hp : avoidProb c4Test = 1 / 2 := by
    unfold avoidProb
    rw [c4Test_avoidCount_decide]
    norm_num
  simp only [stretchAvoidProb_eq_one_sub_pow, hp]
  norm_num

/-- Concrete `b = 3` affine hash `h₃ : GF2AffineHash 5 3` projecting coordinates `(0, 1, 2)`. -/
def c4TestHashB3 : GF2AffineHash 5 3 where
  mat i j := decide (j.val = i.val)
  shift _ := false

/-- Choice-free `by decide` witness verifying `b = 3` affine-hash load separation on `c4Test`:
bucket `0` has load `2 ≤ 2` on `rangeFinset c4Test` versus load `4` on the full `BWord 5` universe. -/
theorem c4Test_hashLoad_sep_decide :
    hashLoad (rangeFinset c4Test) c4TestHashB3 (fun _ => false) = 2 ∧
      hashLoad (Finset.univ : Finset (BWord 5)) c4TestHashB3 (fun _ => false) = 4 := by
  decide

end PNP.AvoidDualGoldwasserSipserAMCore
