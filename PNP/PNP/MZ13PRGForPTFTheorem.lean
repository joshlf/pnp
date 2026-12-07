/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.MZ13RegularPTFAndInvarianceCore
import PNP.MZ13DecisionTreeRegularityCore

/-!
# Explicit Meka–Zuckerman PRG Construction & PTF Fooling Theorems (`PNP.MZ13PRGForPTFTheorem`)

This module constructs the explicit hash-partition plus bounded-independence pseudorandom
generator of Meka and Zuckerman (*Pseudorandom Generators for Polynomial Threshold Functions*,
*SIAM J. Comput.* 42(3):1275–1301, 2013, `doi:10.1137/100811623`; preliminary *STOC 2010*,
`doi:10.1145/1806689.1806749`) and proves its headline fooling theorems for halfspaces and
regular polynomial threshold functions, together with concrete non-vacuity and sharpness results:

1. **Pairwise-Independent Binary Linear Bucket Hash (`linearBucketHash`):**
   - Uses a `t × s` binary matrix over `GF(2)` (`t * s` seed bits) to hash `Fin n` (`n ≤ 2^s`)
     into `L = 2^t` buckets.
   - Proves exact pairwise collision probability `1 / 2^t` (`linearBucketHash_collision_prob`),
     injectivity union bound `Pr[¬ InjOn h H] ≤ |H|^2 / (2 * 2^t)`
     (`linearBucketHash_not_injOn_prob_le`), and the exact expected bucket-squared-load bound
     `𝔼[∑_b (∑_{i : h i = b} a_i)^2] ≤ ∑_i a_i^2 + (1 / 2^t) * (∑_i a_i)^2`
     (`linearBucketHash_expected_bucket_sq`).
2. **Exact Zero-Bias `k`-Wise Independent Binary Generator (`kWiseBitGen`):**
   - Evaluates uniformly random degree-`< k` polynomials over `GaloisField 2 m` (`k * m` seed
     bits, `1 ≤ m`, `n ≤ 2^m`) at `n` distinct field elements and projects each field element via a
     balanced half-space bit map (`2^(m - 1)` preimages per bit).
   - Proves exact `k`-wise independence (`kWiseBitGen_isKWiseIndep`) via finite-field Lagrange
     interpolation (`polyEvalF_surjective_on_tuples`).
3. **Meka–Zuckerman Generator (`mzPRG`, `mzDist`) & Injective-Hash Conditioning:**
   - Combines `linearBucketHash` (`t * m` bits) with `L = 2^t` independent copies of `kWiseBitGen`
     (`2^t * k * m` bits), giving explicit bit-string generator
     `mzPRG n t k : (Fin (mzSeedLen n t k) → Bool) → (Fin n → Bool)`.
   - Proves the coordinate-resampling conditioning lemma (`blockDist_cond_eq_of_injOn`): whenever
     a hash `h` is injective on `H : Finset (Fin n)`, conditioning `blockDist h buckets` on any
     assignment `a` on `H` yields exact uniform marginal `1 / 2^|H|` and a residual `blockDist`
     whose buckets are `(k - 1)`-wise independent on all of `Fin n`. This simultaneously yields
     `HeadUnifTailSecondMoment` (for `k ≥ 3`) and `4`-wise independent residual buckets (for
     `k ≥ 5`).
4. **Headline Fooling Theorems:**
   - **`mz13_prg_fools_regular_halfspaces`**: `mzPRG n t k` (`k ≥ 4`) unconditionally fools every
     `τ`-regular halfspace to within `5 * δ + (490 / δ^4) * τ^2 + (210 / δ^4) / 2^t`.
   - **`mz13_prg_fools_halfspaces`**: For every `n : Nat`, every `0 < ε ≤ 1`, and EVERY
     `h : Halfspace n` (arbitrary real weights and threshold — NO regularity assumption!), the
     single oblivious generator `mzPRG n (mzHalfspaceHashBits ε) 5` `ε`-fools `h`, with explicit
     seed length `mzSeedLen n (mzHalfspaceHashBits ε) 5 = O_ε(max 1 (Nat.clog 2 n))`.
   - **`mz13_prg_fools_regular_poly_smooth`** and **`mz13_prg_fools_regular_ptfs`**: For every
     `τ`-regular degree-`d` polynomial `p`, `mzPRG n t k` (`k ≥ 4 * d`) fools every smooth test
     function `ψ` to within `2 * ψ.C₄ * 9^d * (d * τ^2 + d^2 / 2^t) * p.variance^2`, and hence
     fools every `τ`-regular degree-`d` PTF under an explicit uniform anti-concentration modulus
     (instantiated for Carbery–Wright moduli in `mz13_prg_fools_regular_ptfs_carbery_wright`).
5. **Non-Vacuity & Sharpness:**
   - `majorityHalfspace_isRegular` and `mz13_prg_fools_majority` (`MAJ_n` is `(1 / √n)`-regular
     and unconditionally fooled).
   - `oddParityDist_kWiseIndep`, `twoWise_fails_to_fool_halfspaces` (`2`-wise independence fails
     on `MAJ_3` with bias `1 / 4`), `twoWise_fails_to_fool_degree2_ptf` (`n = 3`, bias `1 / 4`),
     and `threeWise_fails_to_fool_degree2_ptf` (`n = 4`, bias `1 / 4`).

**Scope & Seed-Length Note.** In Meka–Zuckerman (2013), the `L` independent bucket seeds of
`mzPRG` can additionally be compressed using Nisan's space-bounded PRG to achieve seed length
`O(log n · log(1/ε) + log^2(1/ε))` for halfspaces. Here `mzPRG` uses `L = 2^t` independent
`k`-wise bucket seeds directly, yielding an explicit, self-contained bit-string PRG with seed
length `(t + k * 2^t) * max 1 (Nat.clog 2 n)` (`O_ε(log n)`, polynomial in `1/ε` times `log n`)
for every halfspace and every `τ`-regular degree-`d` PTF.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MZ13PRGForPTFTheorem

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.MZ13RegularPTFAndInvarianceCore
open PNP.MZ13DecisionTreeRegularityCore

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Pairwise-Independent Binary Linear Bucket Hash (`linearBucketHash`) -/

section LinearBucketHash

/-- Extracts bit `r` (0-indexed from LSB) of a natural number `a`. -/
def natBit (a r : Nat) : Bool :=
  (a / 2 ^ r) % 2 == 1

/-- Two distinct natural numbers strictly below `2 ^ s` differ in at least one bit position
`j : Fin s`. -/
theorem natBit_ne_of_ne : ∀ {s a b : Nat}, a < 2 ^ s → b < 2 ^ s → a ≠ b →
    ∃ j : Fin s, natBit a j.1 ≠ natBit b j.1
  | 0, a, b, ha, hb, hne => by
      exfalso; simp at ha hb; omega
  | s + 1, a, b, ha, hb, hne => by
      by_cases hmod : a % 2 = b % 2
      · have hdiv_ne : a / 2 ≠ b / 2 := by omega
        have ha' : a / 2 < 2 ^ s := by
          rw [Nat.pow_succ, Nat.mul_comm] at ha; omega
        have hb' : b / 2 < 2 ^ s := by
          rw [Nat.pow_succ, Nat.mul_comm] at hb; omega
        obtain ⟨j, hj⟩ := natBit_ne_of_ne ha' hb' hdiv_ne
        refine ⟨⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩, ?_⟩
        dsimp only [natBit] at hj ⊢
        have h1 : a / 2 ^ (j.1 + 1) = (a / 2) / 2 ^ j.1 := by
          rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
        have h2 : b / 2 ^ (j.1 + 1) = (b / 2) / 2 ^ j.1 := by
          rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
        rw [h1, h2]; exact hj
      · refine ⟨⟨0, Nat.zero_lt_succ s⟩, ?_⟩
        dsimp only [natBit]
        simp only [Nat.pow_zero, Nat.div_one]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1 <;> simp_all

private theorem foldl_xor_shift {α : Type} (l : List α) (g : α → Bool) (init : Bool) :
    l.foldl (fun acc x => xor acc (g x)) init =
      xor init (l.foldl (fun acc x => xor acc (g x)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init (g x)), ih (g x), Bool.xor_assoc]

private theorem foldl_xor_congr_notMem {α : Type} [DecidableEq α] {l : List α} {j₀ : α}
    (hn : j₀ ∉ l) (g₁ g₂ : α → Bool) (h : ∀ j, j ≠ j₀ → g₁ j = g₂ j) (init : Bool) :
    l.foldl (fun acc x => xor acc (g₁ x)) init =
      l.foldl (fun acc x => xor acc (g₂ x)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
      have hne : x ≠ j₀ := fun heq => hn (heq ▸ List.mem_cons_self)
      have hn' : j₀ ∉ xs := fun hm => hn (List.mem_cons_of_mem x hm)
      simp only [List.foldl_cons, h x hne]
      exact ih hn' _

private theorem foldl_xor_flip_mem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {j₀ : α} (hm : j₀ ∈ l) (g : α → Bool) (b : Bool) (init : Bool) :
    l.foldl (fun acc x => xor acc (if x = j₀ then xor (g x) b else g x)) init =
      xor (l.foldl (fun acc x => xor acc (g x)) init) b := by
  induction l generalizing init with
  | nil => cases hm
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hxnin, hnd'⟩
      by_cases hxj : x = j₀
      · subst hxj
        simp only [List.foldl_cons, ↓reduceIte]
        rw [foldl_xor_congr_notMem hxnin _ g (fun j hne => by simp [hne])]
        rw [foldl_xor_shift xs g (xor init (xor (g x) b)),
          foldl_xor_shift xs g (xor init (g x))]
        cases init <;> cases g x <;> cases b <;> cases (xs.foldl (fun acc y => xor acc (g y)) false) <;> rfl
      · have hm' : j₀ ∈ xs := by
          rcases List.mem_cons.mp hm with rfl | hmem
          · exact absurd rfl hxj
          · exact hmem
        simp only [List.foldl_cons, hxj, ↓reduceIte]
        exact ih hnd' hm' (xor init (g x))

/-- Inner product over `GF(2)` between a binary row vector `row : Fin s → Bool` and the `s`-bit
binary encoding of `idx : Nat`. -/
def hashRowBit {s : Nat} (row : Fin s → Bool) (idx : Nat) : Bool :=
  (List.finRange s).foldl (fun acc j => xor acc (row j && natBit idx j.1)) false

/-- Flipping coordinate `j₀` of `row` XORs `hashRowBit row idx` with `natBit idx j₀.1`. -/
theorem hashRowBit_flip {s : Nat} (row : Fin s → Bool) (j₀ : Fin s) (idx : Nat) :
    hashRowBit (Function.update row j₀ (!(row j₀))) idx =
      xor (hashRowBit row idx) (natBit idx j₀.1) := by
  unfold hashRowBit
  have hfn : ∀ j : Fin s,
      (Function.update row j₀ (!(row j₀)) j && natBit idx j.1) =
        if j = j₀ then xor (row j && natBit idx j.1) (natBit idx j₀.1)
        else (row j && natBit idx j.1) := by
    intro j
    by_cases h : j = j₀
    · subst h
      simp only [Function.update_self, ↓reduceIte]
      cases row j <;> cases natBit idx j.1 <;> rfl
    · simp only [Function.update_of_ne h, h, ↓reduceIte]
  simp_rw [hfn]
  exact foldl_xor_flip_mem (List.nodup_finRange s) (List.mem_finRange j₀)
    (fun j => row j && natBit idx j.1) (natBit idx j₀.1) false

/-- Bijection reshaping a flat `t * s`-bit seed into a `t × s` binary matrix. -/
def matrixSeedEquiv (s t : Nat) : (Fin (t * s) → Bool) ≃ (Fin t → Fin s → Bool) where
  toFun A r j := A ⟨r.1 * s + j.1, by
    have hr := r.isLt
    have hj := j.isLt
    calc
      r.1 * s + j.1 < r.1 * s + s := Nat.add_lt_add_left hj _
      _ = (r.1 + 1) * s := by ring
      _ ≤ t * s := Nat.mul_le_mul_right s hr⟩
  invFun M idx :=
    if hs : s = 0 then false
    else
      M ⟨idx.1 / s, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm t s))⟩
        ⟨idx.1 % s, Nat.mod_lt _ (Nat.pos_of_ne_zero hs)⟩
  left_inv A := by
    funext idx
    by_cases hs : s = 0
    · exfalso; subst hs; simp at idx; exact idx.elim0
    · simp only [hs, ↓reduceDIte]
      congr 1; apply Fin.ext
      dsimp only
      have := Nat.div_add_mod idx.1 s
      linarith [Nat.mul_comm s (idx.1 / s)]
  right_inv M := by
    funext r j
    have hs : s ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
    simp only [hs, ↓reduceDIte]
    have hdiv : (r.1 * s + j.1) / s = r.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hs), Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (r.1 * s + j.1) % s = j.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod

/-- Canonical bijection `(Fin t → Bool) ≃ Fin (2 ^ t)`. -/
noncomputable def bitsFinEquiv (t : Nat) : (Fin t → Bool) ≃ Fin (2 ^ t) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_pi])

/-- **Pairwise-Independent Binary Linear Bucket Hash:**
Maps a `t * s`-bit seed `A` and an index `i : Fin n` (`n ≤ 2 ^ s`) to a bucket in `Fin (2 ^ t)`
by multiplying the `t × s` binary matrix `A` with the `s`-bit binary representation of `i.1`. -/
noncomputable def linearBucketHash (n s t : Nat) (A : Fin (t * s) → Bool) (i : Fin n) :
    Fin (2 ^ t) :=
  bitsFinEquiv t (fun r : Fin t => hashRowBit (matrixSeedEquiv s t A r) i.1)

/-- **Exact Pairwise Collision Probability of `linearBucketHash`:**
For any `n ≤ 2 ^ s` and distinct `i₁ ≠ i₂ : Fin n`, the collision probability over a uniform
`t * s`-bit seed is exactly `1 / 2 ^ t`. -/
theorem linearBucketHash_collision_prob {n s t : Nat} (hn : n ≤ 2 ^ s) {i₁ i₂ : Fin n}
    (hne : i₁ ≠ i₂) :
    probEventR (unifDist (Fin (t * s) → Bool))
      (fun A => decide (linearBucketHash n s t A i₁ = linearBucketHash n s t A i₂)) =
      1 / (2 : ℝ) ^ t := by
  have hi₁ : i₁.1 < 2 ^ s := lt_of_lt_of_le i₁.isLt hn
  have hi₂ : i₂.1 < 2 ^ s := lt_of_lt_of_le i₂.isLt hn
  obtain ⟨j₀, hj₀⟩ := natBit_ne_of_ne hi₁ hi₂ (Fin.val_ne_of_ne hne)
  let diff : (Fin t → Fin s → Bool) → (Fin t → Bool) := fun M r =>
    xor (hashRowBit (M r) i₁.1) (hashRowBit (M r) i₂.1)
  have hflip : ∀ (M : Fin t → Fin s → Bool) (y : Fin t → Bool),
      let M' : Fin t → Fin s → Bool := fun r =>
        if y r then Function.update (M r) j₀ (!(M r j₀)) else M r
      diff M' = fun r => xor (diff M r) (y r) := by
    intro M y
    funext r
    dsimp only [diff]
    by_cases hy : y r = true
    · simp only [hy, ↓reduceIte, hashRowBit_flip]
      cases hashRowBit (M r) i₁.1 <;> cases hashRowBit (M r) i₂.1 <;>
        cases h1 : natBit i₁.1 j₀.1 <;> cases h2 : natBit i₂.1 j₀.1 <;>
        simp_all
    · have hyf : y r = false := Bool.eq_false_iff.mpr hy
      simp only [hyf, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
  let fiber (y : Fin t → Bool) : Finset (Fin t → Fin s → Bool) :=
    Finset.univ.filter (fun M => diff M = y)
  have hfiber_eq : ∀ y : Fin t → Bool, (fiber y).card = (fiber (fun _ => false)).card := by
    intro y
    refine Finset.card_bij
      (fun M _ r => if y r then Function.update (M r) j₀ (!(M r j₀)) else M r)
      ?_ ?_ ?_
    · intro M hM
      have hMy : diff M = y := (Finset.mem_filter.mp hM).2
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      have hf := hflip M y
      dsimp only at hf
      rw [hf, hMy]
      funext r; simp
    · intro M₁ _ M₂ _ heq
      funext r j
      have hr := congrFun heq r
      by_cases hy : y r = true
      · simp only [hy, ↓reduceIte] at hr
        by_cases hj : j = j₀
        · subst hj
          have := congrFun hr j
          simp only [Function.update_self] at this
          cases h1 : M₁ r j <;> cases h2 : M₂ r j <;> simp_all
        · have := congrFun hr j
          simpa [Function.update_of_ne hj] using this
      · have hyf : y r = false := Bool.eq_false_iff.mpr hy
        simp only [hyf, Bool.false_eq_true, ↓reduceIte] at hr
        exact congrFun hr j
    · intro M hM
      have hM0 : diff M = fun _ => false := (Finset.mem_filter.mp hM).2
      refine ⟨fun r => if y r then Function.update (M r) j₀ (!(M r j₀)) else M r, ?_, ?_⟩
      · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        have hf := hflip M y
        dsimp only at hf
        rw [hf, hM0]
        funext r; simp
      · funext r j
        by_cases hy : y r = true
        · simp only [hy, ↓reduceIte]
          by_cases hj : j = j₀
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        · have hyf : y r = false := Bool.eq_false_iff.mpr hy
          simp [hyf]
  have htotal : (Fintype.card (Fin t → Fin s → Bool) : Nat) =
      2 ^ t * (fiber (fun _ => false)).card := by
    have hsum : ∑ y : Fin t → Bool, (fiber y).card = Fintype.card (Fin t → Fin s → Bool) := by
      rw [← Finset.card_univ]
      exact Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by simp)
    rw [← hsum]
    simp_rw [hfiber_eq, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [probEventR_eq_expectR, expectR_unifDist]
  have hcard_eq : Fintype.card (Fin (t * s) → Bool) = Fintype.card (Fin t → Fin s → Bool) :=
    Fintype.card_congr (matrixSeedEquiv s t)
  rw [hcard_eq, htotal]
  rw [← Equiv.sum_comp (matrixSeedEquiv s t).symm]
  have hterm : ∀ M : Fin t → Fin s → Bool,
      (if decide (linearBucketHash n s t ((matrixSeedEquiv s t).symm M) i₁ =
          linearBucketHash n s t ((matrixSeedEquiv s t).symm M) i₂) = true then (1 : ℝ) else 0) =
        if M ∈ fiber (fun _ => false) then 1 else 0 := by
    intro M
    have hiff : linearBucketHash n s t ((matrixSeedEquiv s t).symm M) i₁ =
        linearBucketHash n s t ((matrixSeedEquiv s t).symm M) i₂ ↔ M ∈ fiber (fun _ => false) := by
      unfold linearBucketHash
      simp only [Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq, fiber, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro heq; funext r; dsimp only [diff]; rw [congrFun heq r, Bool.xor_self]
      · intro heq; funext r
        have := congrFun heq r
        dsimp only [diff] at this
        cases h1 : hashRowBit (M r) i₁.1 <;> cases h2 : hashRowBit (M r) i₂.1 <;> simp_all
    by_cases h : M ∈ fiber (fun _ => false)
    · rw [decide_eq_true (hiff.mpr h), ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
        ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    · rw [decide_eq_false (mt hiff.mp h),
        ite_eq_right_iff.mpr (fun hn => absurd hn Bool.false_ne_true),
        ite_eq_right_iff.mpr (fun hn => absurd hn h)]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : Finset.univ.filter (fun M : Fin t → Fin s → Bool => M ∈ fiber (fun _ => false)) =
      fiber (fun _ => false) := by ext M; simp
  rw [hfilt]
  have hfib_pos : 0 < (fiber (fun _ => false)).card := by
    have hcard_pos : 0 < Fintype.card (Fin t → Fin s → Bool) := Fintype.card_pos
    rw [htotal] at hcard_pos
    exact Nat.pos_of_mul_pos_left hcard_pos
  push_cast
  have hne0 : ((fiber (fun _ => false)).card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hfib_pos
  have h2t0 : (2 : ℝ) ^ t ≠ 0 := by positivity
  field_simp

/-- **Injectivity Union Bound for `linearBucketHash`:**
For any `n ≤ 2 ^ s` and any subset `H : Finset (Fin n)`, the probability that `linearBucketHash`
fails to be injective on `H` is at most `|H|^2 / (2 * 2^t)`. -/
theorem linearBucketHash_not_injOn_prob_le {n s t : Nat} (hn : n ≤ 2 ^ s) (H : Finset (Fin n)) :
    letI := Classical.decPred (fun A : Fin (t * s) → Bool =>
      ¬ Set.InjOn (linearBucketHash n s t A) (SetLike.coe H))
    probEventR (unifDist (Fin (t * s) → Bool))
      (fun A => decide (¬ Set.InjOn (linearBucketHash n s t A) (SetLike.coe H))) ≤
      (H.card : ℝ) ^ 2 / (2 * (2 : ℝ) ^ t) := by
  let P : (Fin (t * s) → Bool) → Prop :=
    fun A => ¬ Set.InjOn (linearBucketHash n s t A) (SetLike.coe H)
  let _ : DecidablePred P := Classical.decPred P
  let pairs : Finset (Fin n × Fin n) := (H ×ˢ H).filter (fun p => p.1.1 < p.2.1)
  have hpair_card : 2 * pairs.card ≤ H.card ^ 2 := by
    let sw : Fin n × Fin n → Fin n × Fin n := fun p => (p.2, p.1)
    let pairs' : Finset (Fin n × Fin n) := (H ×ˢ H).filter (fun p => p.2.1 < p.1.1)
    have hdisj : Disjoint pairs pairs' := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hcard_eq : pairs'.card = pairs.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
    have hsub : pairs ∪ pairs' ⊆ H ×ˢ H :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_eq, Finset.card_product] at hle
    linarith [sq H.card]
  have hunion :
      probEventR (unifDist (Fin (t * s) → Bool)) (fun A => decide (P A)) ≤
        ∑ p ∈ pairs, probEventR (unifDist (Fin (t * s) → Bool))
          (fun A => decide (linearBucketHash n s t A p.1 = linearBucketHash n s t A p.2)) := by
    simp_rw [probEventR_eq_expectR]
    rw [← expectR_sum]
    refine expectR_mono (unifDist (Fin (t * s) → Bool)) fun A => ?_
    by_cases hA : P A
    · rw [decide_eq_true hA, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hex : ∃ p ∈ pairs, linearBucketHash n s t A p.1 = linearBucketHash n s t A p.2 := by
        dsimp only [P, Set.InjOn] at hA
        push Not at hA
        obtain ⟨i, hi, j, hj, heq, hne⟩ := hA
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hlt⟩, heq⟩
        · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hgt⟩, heq.symm⟩
      obtain ⟨p₀, hp₀, heq⟩ := hex
      calc
        (1 : ℝ) = if decide (linearBucketHash n s t A p₀.1 = linearBucketHash n s t A p₀.2) = true
            then 1 else 0 := by rw [decide_eq_true heq]; simp
        _ ≤ ∑ p ∈ pairs,
              if decide (linearBucketHash n s t A p.1 = linearBucketHash n s t A p.2) = true
              then (1 : ℝ) else 0 :=
            Finset.single_le_sum
              (f := fun p : Fin n × Fin n =>
                if decide (linearBucketHash n s t A p.1 = linearBucketHash n s t A p.2) = true
                then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hp₀
    · rw [decide_eq_false hA, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true)]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hsum_val :
      (∑ p ∈ pairs, probEventR (unifDist (Fin (t * s) → Bool))
        (fun A => decide (linearBucketHash n s t A p.1 = linearBucketHash n s t A p.2))) =
        (pairs.card : ℝ) / (2 : ℝ) ^ t := by
    have hterm : ∀ p ∈ pairs,
        probEventR (unifDist (Fin (t * s) → Bool))
          (fun A => decide (linearBucketHash n s t A p.1 = linearBucketHash n s t A p.2)) =
          1 / (2 : ℝ) ^ t := fun p hp => by
      have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
      exact linearBucketHash_collision_prob hn (fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  calc
    probEventR (unifDist (Fin (t * s) → Bool)) (fun A => decide (P A))
        ≤ (pairs.card : ℝ) / (2 : ℝ) ^ t := by rw [← hsum_val]; exact hunion
    _ ≤ ((H.card : ℝ) ^ 2 / 2) / (2 : ℝ) ^ t := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hle : 2 * (pairs.card : ℝ) ≤ (H.card : ℝ) ^ 2 := by exact_mod_cast hpair_card
        linarith
    _ = (H.card : ℝ) ^ 2 / (2 * (2 : ℝ) ^ t) := by ring

/-- **Expected Squared Bucket Load of `linearBucketHash`:**
For any `n ≤ 2 ^ s` and nonnegative weights `a : Fin n → ℝ`:
`𝔼_A[∑_b (∑_{i : h_A i = b} a_i)^2] ≤ ∑_i a_i^2 + (1 / 2^t) * (∑_i a_i)^2`. -/
theorem linearBucketHash_expected_bucket_sq {n s t : Nat} (hn : n ≤ 2 ^ s)
    (a : Fin n → ℝ) (ha : ∀ i : Fin n, 0 ≤ a i) :
    expectR (unifDist (Fin (t * s) → Bool))
      (fun A => ∑ b : Fin (2 ^ t),
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => linearBucketHash n s t A i = b), a i) ^ 2) ≤
      (∑ i : Fin n, (a i) ^ 2) + (1 / (2 : ℝ) ^ t) * (∑ i : Fin n, a i) ^ 2 := by
  have hexpand : ∀ A : Fin (t * s) → Bool,
      (∑ b : Fin (2 ^ t),
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => linearBucketHash n s t A i = b), a i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        (if decide (linearBucketHash n s t A i = linearBucketHash n s t A j) = true
          then (1 : ℝ) else 0) * (a i * a j) := by
    intro A
    set h := linearBucketHash n s t A
    have h1 : ∀ b : Fin (2 ^ t),
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => h i = b), a i) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, if h i = b ∧ h j = b then a i * a j else 0 := fun b => by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : h i = b
      · simp only [hi, ↓reduceIte, true_and]
        rw [Finset.sum_filter]
      · simp only [hi, ↓reduceIte, false_and, Finset.sum_const_zero]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : h i = h j
    · rw [Finset.sum_eq_single (h i)]
      · simp [hij]
      · intro b _ hne
        have : ¬ (h i = b ∧ h j = b) := fun ⟨h1, _⟩ => hne h1.symm
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro b _
        have : ¬ (h i = b ∧ h j = b) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
        simp [this]
  simp_rw [hexpand]
  rw [expectR_sum]
  have hinner : ∀ i : Fin n,
      expectR (unifDist (Fin (t * s) → Bool))
        (fun A => ∑ j : Fin n,
          (if decide (linearBucketHash n s t A i = linearBucketHash n s t A j) = true
            then (1 : ℝ) else 0) * (a i * a j)) =
      (a i) ^ 2 + (1 / (2 : ℝ) ^ t) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), a i * a j := by
    intro i
    rw [expectR_sum]
    have hterm : ∀ j : Fin n,
        expectR (unifDist (Fin (t * s) → Bool))
          (fun A => (if decide (linearBucketHash n s t A i = linearBucketHash n s t A j) = true
            then (1 : ℝ) else 0) * (a i * a j)) =
        if j = i then (a i) ^ 2 else (1 / (2 : ℝ) ^ t) * (a i * a j) := by
      intro j
      have hpull : expectR (unifDist (Fin (t * s) → Bool))
          (fun A => (if decide (linearBucketHash n s t A i = linearBucketHash n s t A j) = true
            then (1 : ℝ) else 0) * (a i * a j)) =
          (a i * a j) * probEventR (unifDist (Fin (t * s) → Bool))
            (fun A => decide (linearBucketHash n s t A i = linearBucketHash n s t A j)) := by
        rw [probEventR_eq_expectR, ← expectR_const_mul]
        exact congrArg (expectR _) (funext fun A => mul_comm _ _)
      rw [hpull]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, decide_true]
        rw [probEventR_eq_expectR]
        simp only [↓reduceIte, expectR_const, mul_one, sq]
      · simp only [hji, ↓reduceIte]
        rw [linearBucketHash_collision_prob hn (Ne.symm hji), mul_comm]
    simp_rw [hterm]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert i (Finset.univ.filter (fun j : Fin n => j ≠ i)) := by
      ext j; simp [em]
    have hnin : i ∉ Finset.univ.filter (fun j : Fin n => j ≠ i) := by simp
    conv_lhs => rw [hsplit, Finset.sum_insert hnin]
    simp only [↓reduceIte]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [(Finset.mem_filter.mp hj).2]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ t))
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg
      (s := Finset.univ.filter (fun j : Fin n => j ≠ i)) (Finset.filter_subset _ _)
      (fun j _ _ => ha j)) (ha i)

end LinearBucketHash

/-! ## Section 2: Exact Zero-Bias `k`-Wise Independent Binary Generator (`kWiseBitGen`) -/

section KWiseBitGenerator

/-- Evaluates a degree-`< k` polynomial with coefficients `a : Fin k → F` at `x : F`. -/
def polyEvalF {F : Type} [Field F] {k : Nat} (a : Fin k → F) (x : F) : F :=
  ∑ r : Fin k, a r * x ^ r.1

private def evalPolyListF {F : Type} [Field F] : List F → F → F
  | [], _ => 0
  | c :: cs, x => c + x * evalPolyListF cs x

private def scalePolyListF {F : Type} [Field F] (s : F) : List F → List F :=
  List.map (fun c => s * c)

private def addPolyListF {F : Type} [Field F] : List F → List F → List F
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addPolyListF p q

private def mulLinearPolyListF {F : Type} [Field F] (u : F) (p : List F) : List F :=
  addPolyListF (0 :: p) (scalePolyListF (-u) p)

private theorem eval_scalePolyListF {F : Type} [Field F] (s : F) (p : List F) (x : F) :
    evalPolyListF (scalePolyListF s p) x = s * evalPolyListF p x := by
  induction p with
  | nil => simp [scalePolyListF, evalPolyListF]
  | cons c cs ih =>
      simp only [scalePolyListF, List.map_cons, evalPolyListF]
      rw [show List.map (fun c => s * c) cs = scalePolyListF s cs from rfl, ih]; ring

private theorem eval_addPolyListF {F : Type} [Field F] (p q : List F) (x : F) :
    evalPolyListF (addPolyListF p q) x = evalPolyListF p x + evalPolyListF q x := by
  induction p generalizing q with
  | nil => simp [addPolyListF, evalPolyListF]
  | cons a p ih =>
      cases q with
      | nil => simp [addPolyListF, evalPolyListF]
      | cons b q => simp only [addPolyListF, evalPolyListF, ih]; ring

private theorem eval_mulLinearPolyListF {F : Type} [Field F] (u : F) (p : List F) (x : F) :
    evalPolyListF (mulLinearPolyListF u p) x = (x - u) * evalPolyListF p x := by
  unfold mulLinearPolyListF
  rw [eval_addPolyListF, eval_scalePolyListF]
  simp only [evalPolyListF]; ring

private theorem len_scalePolyListF {F : Type} [Field F] (s : F) (p : List F) :
    (scalePolyListF s p).length = p.length := List.length_map _

private theorem len_addPolyListF {F : Type} [Field F] (p q : List F) :
    (addPolyListF p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addPolyListF]
  | cons a p ih =>
      cases q with
      | nil => simp [addPolyListF]
      | cons b q =>
          simp only [addPolyListF, List.length_cons]
          have := ih q; omega

private theorem len_mulLinearPolyListF {F : Type} [Field F] (u : F) (p : List F) :
    (mulLinearPolyListF u p).length ≤ p.length + 1 := by
  unfold mulLinearPolyListF
  have h := len_addPolyListF (0 :: p) (scalePolyListF (-u) p)
  rw [List.length_cons, len_scalePolyListF] at h
  omega

private theorem evalPolyListF_eq_polyEvalF {F : Type} [Field F] {k : Nat} (p : List F)
    (hlen : p.length ≤ k) (x : F) :
    evalPolyListF p x = polyEvalF (fun j : Fin k => p.getD j.1 0) x := by
  induction k generalizing p with
  | zero =>
      cases p with
      | nil => simp [evalPolyListF, polyEvalF]
      | cons _ _ => simp at hlen
  | succ k ih =>
      cases p with
      | nil =>
          simp only [evalPolyListF, polyEvalF]
          symm
          exact Finset.sum_eq_zero fun r _ => by simp
      | cons c cs =>
          simp only [List.length_cons] at hlen
          rw [evalPolyListF, ih cs (Nat.le_of_succ_le_succ hlen)]
          unfold polyEvalF
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, mul_one, List.getD_cons_zero, Fin.val_succ,
            List.getD_cons_succ, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => by rw [pow_succ]; ring

/-- **Finite-Field Lagrange Interpolation Surjectivity (`polyEvalF_surjective_on_tuples`):**
For any field `F`, any `s ≤ k`, any `s` distinct points `u : Fin s → F`, and any target values
`v : Fin s → F`, there exists a degree-`< k` coefficient vector `a : Fin k → F` with
`∀ i, polyEvalF a (u i) = v i`. -/
theorem polyEvalF_surjective_on_tuples {F : Type} [Field F] [DecidableEq F] {k s : Nat}
    (hs : s ≤ k) (u : Fin s → F) (hu : Function.Injective u) (v : Fin s → F) :
    ∃ a : Fin k → F, ∀ i : Fin s, polyEvalF a (u i) = v i := by
  let buildBasis : Fin s → List (Fin s) → List F := fun j ls =>
    ls.foldl (fun acc r => if r = j then acc else mulLinearPolyListF (u r) acc) [1]
  have hbuild_len : ∀ (j : Fin s) (ls : List (Fin s)),
      (buildBasis j ls).length ≤ ls.length + 1 := by
    intro j ls
    have hgen : ∀ (init : List F) (ls : List (Fin s)),
        (ls.foldl (fun acc r => if r = j then acc else mulLinearPolyListF (u r) acc) init).length ≤
          init.length + ls.length := by
      intro init ls
      induction ls generalizing init with
      | nil => simp
      | cons r rs ih =>
          simp only [List.foldl_cons, List.length_cons]
          split_ifs
          · exact le_trans (ih init) (by omega)
          · exact le_trans (ih _) (by have := len_mulLinearPolyListF (u r) init; omega)
    simpa [buildBasis, Nat.add_comm] using hgen [1] ls
  have hbuild_eval : ∀ (j : Fin s) (ls : List (Fin s)) (x : F),
      evalPolyListF (buildBasis j ls) x =
        (ls.map (fun r => if r = j then (1 : F) else x - u r)).prod := by
    intro j ls x
    have hgen : ∀ (init : List F) (ls : List (Fin s)),
        evalPolyListF
          (ls.foldl (fun acc r => if r = j then acc else mulLinearPolyListF (u r) acc) init) x =
          evalPolyListF init x * (ls.map (fun r => if r = j then (1 : F) else x - u r)).prod := by
      intro init ls
      induction ls generalizing init with
      | nil => simp
      | cons r rs ih =>
          simp only [List.foldl_cons, List.map_cons, List.prod_cons]
          rw [ih]
          split_ifs
          · ring
          · rw [eval_mulLinearPolyListF]; ring
    simpa [buildBasis, evalPolyListF] using hgen [1] ls
  have hbuild_len_tight : ∀ (j : Fin s), (buildBasis j (List.finRange s)).length ≤ s := by
    intro j
    have hgen : ∀ (init : List F) (ls : List (Fin s)), j ∈ ls →
        (ls.foldl (fun acc r => if r = j then acc else mulLinearPolyListF (u r) acc) init).length ≤
          init.length + ls.length - 1 := by
      intro init ls hm
      induction ls generalizing init with
      | nil => cases hm
      | cons r rs ih =>
          simp only [List.foldl_cons, List.length_cons]
          by_cases hrj : r = j
          · simp only [hrj, ↓reduceIte]
            have h := hbuild_len j rs
            -- General length bound on `rs` starting from `init`
            have h2 : ∀ (init' : List F) (l : List (Fin s)),
                (l.foldl (fun acc r => if r = j then acc else mulLinearPolyListF (u r) acc) init').length ≤
                  init'.length + l.length := by
              intro init' l
              induction l generalizing init' with
              | nil => simp
              | cons a as ih' =>
                  simp only [List.foldl_cons, List.length_cons]
                  split_ifs
                  · exact le_trans (ih' init') (by omega)
                  · exact le_trans (ih' _) (by have := len_mulLinearPolyListF (u a) init'; omega)
            have := h2 init rs; omega
          · simp only [hrj, ↓reduceIte]
            have hm' : j ∈ rs := by
              rcases List.mem_cons.mp hm with rfl | hmem
              · exact absurd rfl hrj
              · exact hmem
            have h1 := ih (mulLinearPolyListF (u r) init) hm'
            have h2 := len_mulLinearPolyListF (u r) init
            have h3 : 1 ≤ rs.length := List.length_pos_of_mem hm'
            omega
    have := hgen [1] (List.finRange s) (List.mem_finRange j)
    simpa [buildBasis] using this
  let denom (j : Fin s) : F := evalPolyListF (buildBasis j (List.finRange s)) (u j)
  have hdenom_ne : ∀ j : Fin s, denom j ≠ 0 := by
    intro j
    dsimp only [denom]
    rw [hbuild_eval]
    have hprod_ne : ∀ l : List F, (∀ x ∈ l, x ≠ 0) → l.prod ≠ 0 := by
      intro l
      induction l with
      | nil => intro _; exact one_ne_zero
      | cons a as ih =>
          intro hall
          rw [List.prod_cons]
          exact mul_ne_zero (hall a List.mem_cons_self)
            (ih fun x hx => hall x (List.mem_cons_of_mem a hx))
    refine hprod_ne _ fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    by_cases hrj : r = j
    · simp [hrj]
    · simp only [hrj, ↓reduceIte]
      intro hsub
      exact hrj (hu (sub_eq_zero.mp hsub).symm)
  let L (j : Fin s) : List F := scalePolyListF (v j * (denom j)⁻¹) (buildBasis j (List.finRange s))
  have hL_len : ∀ j : Fin s, (L j).length ≤ s := fun j => by
    dsimp only [L]; rw [len_scalePolyListF]; exact hbuild_len_tight j
  have hL_eval : ∀ j i : Fin s, evalPolyListF (L j) (u i) = if i = j then v j else 0 := by
    intro j i
    dsimp only [L]
    rw [eval_scalePolyListF]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      change v i * (denom i)⁻¹ * denom i = v i
      rw [mul_assoc, inv_mul_cancel₀ (hdenom_ne i), mul_one]
    · simp only [hij, ↓reduceIte]
      rw [hbuild_eval]
      have h0 : (0 : F) ∈ (List.finRange s).map (fun r => if r = j then (1 : F) else u i - u r) := by
        refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
        simp [hij]
      rw [List.prod_eq_zero h0, mul_zero]
  let total : List F := (List.finRange s).foldl (fun acc j => addPolyListF acc (L j)) []
  have htotal_len : total.length ≤ s := by
    have hgen : ∀ (init : List F) (ls : List (Fin s)), init.length ≤ s →
        (ls.foldl (fun acc j => addPolyListF acc (L j)) init).length ≤ s := by
      intro init ls hi
      induction ls generalizing init with
      | nil => exact hi
      | cons j js ih =>
          simp only [List.foldl_cons]
          exact ih _ (le_trans (len_addPolyListF _ _) (max_le hi (hL_len j)))
    exact hgen [] (List.finRange s) (Nat.zero_le _)
  have htotal_eval : ∀ x : F, evalPolyListF total x = ∑ j : Fin s, evalPolyListF (L j) x := by
    intro x
    have hgen : ∀ (init : List F) (ls : List (Fin s)),
        evalPolyListF (ls.foldl (fun acc j => addPolyListF acc (L j)) init) x =
          evalPolyListF init x + (ls.map (fun j => evalPolyListF (L j) x)).sum := by
      intro init ls
      induction ls generalizing init with
      | nil => simp
      | cons j js ih =>
          simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, eval_addPolyListF]; ring
    have h := hgen [] (List.finRange s)
    simp only [evalPolyListF, zero_add] at h
    rw [h]
    exact (Fin.sum_univ_def (fun j : Fin s => evalPolyListF (L j) x)).symm
  refine ⟨fun r : Fin k => total.getD r.1 0, fun i => ?_⟩
  rw [← evalPolyListF_eq_polyEvalF total (le_trans htotal_len hs), htotal_eval]
  simp_rw [hL_eval]
  rw [Finset.sum_ite_eq Finset.univ i v]
  simp

/-- **Exact `k`-Wise Uniformity of Polynomial Evaluation over Any Finite Field `F`:**
Evaluating a uniformly random degree-`< k` polynomial over `[Field F] [Fintype F]` at any `s ≤ k`
distinct points yields `unifDist (Fin s → F)`. -/
theorem kWisePolyF_uniform_on_tuples {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k s : Nat} (hs : s ≤ k) (u : Fin s → F) (hu : Function.Injective u) :
    mapDist (fun a : Fin k → F => fun i : Fin s => polyEvalF a (u i))
      (unifDist (Fin k → F)) = unifDist (Fin s → F) := by
  let φ : (Fin k → F) → (Fin s → F) := fun a i => polyEvalF a (u i)
  have hadd : ∀ a b : Fin k → F, φ (a + b) = φ a + φ b := by
    intro a b; funext i
    simp only [φ, polyEvalF, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hsurj : ∀ v : Fin s → F, ∃ a : Fin k → F, φ a = v := fun v => by
    obtain ⟨a, ha⟩ := polyEvalF_surjective_on_tuples hs u hu v
    exact ⟨a, funext ha⟩
  let kerCard : Nat := (Finset.univ.filter (fun a : Fin k → F => φ a = 0)).card
  refine mapDist_unif_of_regular φ kerCard fun v => ?_
  obtain ⟨a₀, ha₀⟩ := hsurj v
  refine Finset.card_bij (fun a _ => a - a₀) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have hsub : φ (a - a₀) + φ a₀ = φ a := by rw [← hadd, sub_add_cancel]
    rw [ha, ha₀] at hsub
    exact add_right_cancel (by rwa [zero_add] : φ (a - a₀) + v = 0 + v)
  · intro a₁ _ a₂ _ heq; exact sub_left_inj.mp heq
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine ⟨a + a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right a a₀⟩
    rw [hadd, ha, ha₀, zero_add]

/-- Canonical `Fact (Nat.Prime 2)` instance for `GaloisField 2 m`. -/
instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

-- `Fintype` instance on `GaloisField 2 m` derived from `Finite (GaloisField 2 m)`.
noncomputable instance fintypeGaloisFieldTwo (m : Nat) : Fintype (GaloisField 2 m) :=
  Fintype.ofFinite (GaloisField 2 m)

/-- Cardinality of `GaloisField 2 m` is `2 ^ m` for every `1 ≤ m`. -/
theorem card_galoisFieldTwo {m : Nat} (hm : 1 ≤ m) :
    Fintype.card (GaloisField 2 m) = 2 ^ m := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (n := m) (Nat.ne_of_gt hm)

/-- Canonical bijection `GaloisField 2 m ≃ Fin (2 ^ m)` for `1 ≤ m`. -/
noncomputable def gfEquivFin (m : Nat) (hm : 1 ≤ m) : GaloisField 2 m ≃ Fin (2 ^ m) :=
  Fintype.equivOfCardEq (by rw [card_galoisFieldTwo hm, Fintype.card_fin])

/-- Balanced half-space bit projection `GaloisField 2 m → Bool`: returns `true` on the lower
`2 ^ (m - 1)` elements and `false` on the upper `2 ^ (m - 1)` elements. -/
noncomputable def gfBit (m : Nat) (hm : 1 ≤ m) (z : GaloisField 2 m) : Bool :=
  decide ((gfEquivFin m hm z).1 < 2 ^ (m - 1))

/-- Each bit value `b : Bool` has exact fiber cardinality `2 ^ (m - 1)` under `gfBit m hm`. -/
theorem card_gfBit_fiber {m : Nat} (hm : 1 ≤ m) (b : Bool) :
    (Finset.univ.filter (fun z : GaloisField 2 m => gfBit m hm z = b)).card = 2 ^ (m - 1) := by
  have h2m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    have h : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [h, Nat.pow_succ, Nat.mul_two]
  cases b
  · let e : Fin (2 ^ (m - 1)) ≃
        {z : GaloisField 2 m // gfBit m hm z = false} :=
      { toFun := fun r =>
          ⟨(gfEquivFin m hm).symm ⟨2 ^ (m - 1) + r.1, by omega⟩, by
            unfold gfBit; simp only [Equiv.apply_symm_apply]; exact decide_eq_false (by omega)⟩
        invFun := fun z => ⟨(gfEquivFin m hm z.1).1 - 2 ^ (m - 1), by
          have hz := z.2
          unfold gfBit at hz
          have hge : 2 ^ (m - 1) ≤ (gfEquivFin m hm z.1).1 :=
            Nat.le_of_not_lt (of_decide_eq_false hz)
          have hlt := (gfEquivFin m hm z.1).isLt
          omega⟩
        left_inv := fun r => by ext; simp
        right_inv := fun z => by
          apply Subtype.ext
          have hz := z.2; unfold gfBit at hz
          have hge : 2 ^ (m - 1) ≤ (gfEquivFin m hm z.1).1 :=
            Nat.le_of_not_lt (of_decide_eq_false hz)
          dsimp only
          have hfin : (⟨2 ^ (m - 1) + ((gfEquivFin m hm z.1).1 - 2 ^ (m - 1)), by omega⟩ :
              Fin (2 ^ m)) = gfEquivFin m hm z.1 := Fin.ext (by dsimp only; omega)
          rw [hfin, Equiv.symm_apply_apply] }
    rw [show (Finset.univ.filter (fun z : GaloisField 2 m => gfBit m hm z = false)).card =
        Fintype.card {z : GaloisField 2 m // gfBit m hm z = false} from
      (Fintype.card_subtype _).symm, ← Fintype.card_congr e, Fintype.card_fin]
  · let e : Fin (2 ^ (m - 1)) ≃
        {z : GaloisField 2 m // gfBit m hm z = true} :=
      { toFun := fun r =>
          ⟨(gfEquivFin m hm).symm ⟨r.1, by omega⟩, by
            unfold gfBit; simp only [Equiv.apply_symm_apply]; exact decide_eq_true r.isLt⟩
        invFun := fun z => ⟨(gfEquivFin m hm z.1).1, by
          have hz := z.2; unfold gfBit at hz; exact of_decide_eq_true hz⟩
        left_inv := fun r => by ext; simp
        right_inv := fun z => by
          apply Subtype.ext
          dsimp only
          have hfin : (⟨(gfEquivFin m hm z.1).1, by
              have hz := z.2; unfold gfBit at hz
              have hlt := of_decide_eq_true hz; omega⟩ : Fin (2 ^ m)) = gfEquivFin m hm z.1 :=
            Fin.ext rfl
          rw [hfin, Equiv.symm_apply_apply] }
    rw [show (Finset.univ.filter (fun z : GaloisField 2 m => gfBit m hm z = true)).card =
        Fintype.card {z : GaloisField 2 m // gfBit m hm z = true} from
      (Fintype.card_subtype _).symm, ← Fintype.card_congr e, Fintype.card_fin]

/-- Bijection identifying `k * m` seed bits with `k` coefficients in `GaloisField 2 m`. -/
noncomputable def seedToPolyEquiv (m k : Nat) (hm : 1 ≤ m) :
    (Fin (k * m) → Bool) ≃ (Fin k → GaloisField 2 m) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_pi, Fintype.card_bool, card_galoisFieldTwo hm, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.pow_mul, Nat.mul_comm])

/-- **Explicit Zero-Bias `k`-Wise Independent Binary Generator (`kWiseBitGen`):**
Maps `k * m` seed bits (`1 ≤ m`, `n ≤ 2 ^ m`) to `n` output bits by evaluating a degree-`< k`
polynomial over `GaloisField 2 m` at `n` distinct points and taking the balanced bit `gfBit`. -/
noncomputable def kWiseBitGen (m k n : Nat) (hm : 1 ≤ m) (hn : n ≤ 2 ^ m)
    (seed : Fin (k * m) → Bool) (i : Fin n) : Bool :=
  gfBit m hm
    (polyEvalF (seedToPolyEquiv m k hm seed)
      ((gfEquivFin m hm).symm ⟨i.1, lt_of_lt_of_le i.isLt hn⟩))

/-- **Exact `k`-Wise Independence of `kWiseBitGen`:**
Pushing `unifDist (Fin (k * m) → Bool)` through `kWiseBitGen m k n hm hn` yields an exact
`k`-wise independent distribution on `Fin n → Bool`. -/
theorem kWiseBitGen_isKWiseIndep (m k n : Nat) (hm : 1 ≤ m) (hn : n ≤ 2 ^ m) :
    KWiseIndep
      (mapDist (kWiseBitGen m k n hm hn) (unifDist (Fin (k * m) → Bool))) k := by
  classical
  intro S hSk a
  let s := S.card
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let u : Fin s → GaloisField 2 m := fun r =>
    (gfEquivFin m hm).symm ⟨(eS r).1.1, lt_of_lt_of_le (eS r).1.isLt hn⟩
  have hu : Function.Injective u := by
    intro r₁ r₂ heq
    have h1 := (gfEquivFin m hm).symm.injective heq
    have h2 : (eS r₁).1 = (eS r₂).1 := Fin.ext (by simpa using congrArg Fin.val h1)
    exact eS.injective (Subtype.ext h2)
  let evalU : (Fin k → GaloisField 2 m) → (Fin s → GaloisField 2 m) :=
    fun coeffs r => polyEvalF coeffs (u r)
  have hpush_seed :
      mapDist (seedToPolyEquiv m k hm) (unifDist (Fin (k * m) → Bool)) =
        unifDist (Fin k → GaloisField 2 m) := by
    refine mapDist_unif_of_regular (seedToPolyEquiv m k hm) 1 fun y => ?_
    have hfilt : Finset.univ.filter (fun x => seedToPolyEquiv m k hm x = y) =
        {(seedToPolyEquiv m k hm).symm y} := by
      ext x; simp [Equiv.eq_symm_apply]
    rw [hfilt, Finset.card_singleton]
  have hpush_eval :
      mapDist evalU (unifDist (Fin k → GaloisField 2 m)) =
        unifDist (Fin s → GaloisField 2 m) :=
    kWisePolyF_uniform_on_tuples hSk u hu
  let evVec : (Fin s → GaloisField 2 m) → Bool :=
    fun v => decide (∀ r : Fin s, gfBit m hm (v r) = a (eS r).1)
  have hmatch : ∀ seed : Fin (k * m) → Bool,
      decide (∀ i ∈ S, kWiseBitGen m k n hm hn seed i = a i) =
        evVec (evalU (seedToPolyEquiv m k hm seed)) := by
    intro seed
    have hiff : (∀ i ∈ S, kWiseBitGen m k n hm hn seed i = a i) ↔
        (∀ r : Fin s, gfBit m hm (evalU (seedToPolyEquiv m k hm seed) r) = a (eS r).1) := by
      constructor
      · intro h r; exact h (eS r).1 (eS r).2
      · intro h i hi
        have := h (eS.symm ⟨i, hi⟩)
        simpa [kWiseBitGen, evalU, u] using this
    dsimp only [evVec]
    by_cases hc : ∀ r : Fin s, gfBit m hm (evalU (seedToPolyEquiv m k hm seed) r) = a (eS r).1
    · rw [decide_eq_true (hiff.mpr hc), decide_eq_true hc]
    · rw [decide_eq_false (mt hiff.mp hc), decide_eq_false hc]
  have hprob_eq :
      probEvent (mapDist (kWiseBitGen m k n hm hn) (unifDist (Fin (k * m) → Bool)))
        (fun x => decide (∀ i ∈ S, x i = a i)) =
      probEvent (unifDist (Fin s → GaloisField 2 m)) evVec := by
    rw [probEvent_mapDist]
    simp_rw [hmatch]
    rw [← probEvent_mapDist (seedToPolyEquiv m k hm) (unifDist (Fin (k * m) → Bool))
          (fun coeffs => evVec (evalU coeffs)),
      hpush_seed,
      ← probEvent_mapDist evalU (unifDist (Fin k → GaloisField 2 m)) evVec,
      hpush_eval]
  rw [hprob_eq]
  unfold probEvent unifDist
  dsimp only
  have hcard_dom : Fintype.card (Fin s → GaloisField 2 m) = (2 ^ m) ^ s := by
    simp [Fintype.card_pi, card_galoisFieldTwo hm]
  have hcard_hits :
      (Finset.univ.filter (fun v : Fin s → GaloisField 2 m => evVec v = true)).card =
        (2 ^ (m - 1)) ^ s := by
    have hfilt : Finset.univ.filter (fun v : Fin s → GaloisField 2 m => evVec v = true) =
        Fintype.piFinset (fun r : Fin s =>
          Finset.univ.filter (fun z : GaloisField 2 m => gfBit m hm z = a (eS r).1)) := by
      ext v
      simp [evVec, Fintype.mem_piFinset]
    rw [hfilt, Fintype.card_piFinset]
    simp_rw [card_gfBit_fiber hm]
    simp
  have hsum_eq :
      (∑ v : Fin s → GaloisField 2 m,
        if evVec v = true then ((Fintype.card (Fin s → GaloisField 2 m) : ℚ))⁻¹ else 0) =
      ((Finset.univ.filter (fun v : Fin s → GaloisField 2 m => evVec v = true)).card : ℚ) /
        (Fintype.card (Fin s → GaloisField 2 m) : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum_eq, hcard_hits, hcard_dom]
  have h2m : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) := by
    have h : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [h, pow_succ, mul_comm]
  push_cast
  rw [h2m, mul_pow]
  have hne : ((2 : ℚ) ^ (m - 1)) ^ s ≠ 0 := by positivity
  have h2s : (2 : ℚ) ^ s ≠ 0 := by positivity
  change ((2 : ℚ) ^ (m - 1)) ^ s / ((2 : ℚ) ^ s * ((2 : ℚ) ^ (m - 1)) ^ s) = 1 / (2 : ℚ) ^ s
  field_simp

end KWiseBitGenerator

/-! ## Section 3: Explicit Meka–Zuckerman PRG (`mzPRG`) & Injective-Hash Conditioning -/

section MZGeneratorAndConditioning

/-- Coordinate bit-width `m(n) = max 1 (Nat.clog 2 n)` ensuring `1 ≤ m(n)` and `n ≤ 2 ^ m(n)`. -/
def mzBitWidth (n : Nat) : Nat :=
  max 1 (Nat.clog 2 n)

/-- `1 ≤ mzBitWidth n`. -/
theorem mzBitWidth_pos (n : Nat) : 1 ≤ mzBitWidth n :=
  le_max_left 1 _

/-- `n ≤ 2 ^ mzBitWidth n`. -/
theorem le_two_pow_mzBitWidth (n : Nat) : n ≤ 2 ^ mzBitWidth n :=
  le_trans (Nat.le_pow_clog (by decide : 1 < 2) n)
    (Nat.pow_le_pow_right (by decide) (le_max_right 1 _))

/-- Explicit seed length (in bits) of the Meka–Zuckerman hash-partition + `k`-wise generator:
`t * mzBitWidth n + 2 ^ t * (k * mzBitWidth n)`. -/
def mzSeedLen (n t k : Nat) : Nat :=
  t * mzBitWidth n + 2 ^ t * (k * mzBitWidth n)

/-- Bijection splitting an `mzSeedLen n t k`-bit seed into one hash seed (`t * m` bits) and
`2 ^ t` independent bucket seeds (`k * m` bits each). -/
noncomputable def mzSeedEquiv (n t k : Nat) :
    (Fin (mzSeedLen n t k) → Bool) ≃
      ((Fin (t * mzBitWidth n) → Bool) × (Fin (2 ^ t) → (Fin (k * mzBitWidth n) → Bool))) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    dsimp only [mzSeedLen]
    rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm (k * mzBitWidth n) (2 ^ t)])

/-- **Explicit Meka–Zuckerman Pseudorandom Generator (`mzPRG`):**
Splits an `mzSeedLen n t k`-bit seed into a pairwise-independent binary linear bucket hash
`h : Fin n → Fin (2 ^ t)` and `2 ^ t` independent `k`-wise independent binary generators
`kWiseBitGen`, and outputs bit `i` from bucket `h i`. -/
noncomputable def mzPRG (n t k : Nat) (seed : Fin (mzSeedLen n t k) → Bool) : Fin n → Bool :=
  let pair := mzSeedEquiv n t k seed
  let h := linearBucketHash n (mzBitWidth n) t pair.1
  combineBuckets h (fun b =>
    kWiseBitGen (mzBitWidth n) k n (mzBitWidth_pos n) (le_two_pow_mzBitWidth n) (pair.2 b))

/-- Output distribution of `mzPRG n t k` on a uniformly random seed. -/
noncomputable def mzDist (n t k : Nat) : FinDist (Fin n → Bool) :=
  mapDist (mzPRG n t k) (unifDist (Fin (mzSeedLen n t k) → Bool))

/-- Single-bucket `k`-wise independent distribution used inside `mzPRG`. -/
noncomputable def mzBucketDist (n k : Nat) : FinDist (Fin n → Bool) :=
  mapDist (kWiseBitGen (mzBitWidth n) k n (mzBitWidth_pos n) (le_two_pow_mzBitWidth n))
    (unifDist (Fin (k * mzBitWidth n) → Bool))

/-- Every bucket distribution `mzBucketDist n k` is `k`-wise independent. -/
theorem mzBucketDist_isKWiseIndep (n k : Nat) :
    KWiseIndep (mzBucketDist n k) k :=
  kWiseBitGen_isKWiseIndep (mzBitWidth n) k n (mzBitWidth_pos n) (le_two_pow_mzBitWidth n)

private theorem expectR_piDist_mapDist {L : Nat} {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] (g : α → β) (D : Fin L → FinDist α) (f : (Fin L → β) → ℝ) :
    expectR (piDist (fun b => mapDist g (D b))) f =
      expectR (piDist D) (fun xs => f (fun b => g (xs b))) := by
  unfold expectR piDist mapDist
  dsimp only
  let push : (Fin L → α) → (Fin L → β) := fun xs b => g (xs b)
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin L → α))) (g := push)]
  refine Finset.sum_congr rfl fun ys _ => ?_
  have hconst : ∀ xs ∈ Finset.univ.filter (fun xs : Fin L → α => push xs = ys),
      ((∏ b : Fin L, (D b).p (xs b) : ℚ) : ℝ) * f (push xs) =
        ((∏ b : Fin L, (D b).p (xs b) : ℚ) : ℝ) * f ys := fun xs hx => by
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
  congr 1
  push_cast
  have hprod_sum :
      (∏ b : Fin L, ∑ a : α, if g a = ys b then ((D b).p a : ℝ) else 0) =
      ∑ xs : Fin L → α, ∏ b : Fin L, if g (xs b) = ys b then ((D b).p (xs b) : ℝ) else 0 :=
    Fintype.prod_sum (fun b a => if g a = ys b then ((D b).p a : ℝ) else 0)
  have hrhs_prod :
      (∑ xs : Fin L → α, ∏ b : Fin L, if g (xs b) = ys b then ((D b).p (xs b) : ℝ) else 0) =
      ∑ xs ∈ Finset.univ.filter (fun xs : Fin L → α => push xs = ys),
        ∏ b : Fin L, ((D b).p (xs b) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun xs _ => ?_
    by_cases hpush : push xs = ys
    · simp only [hpush, ↓reduceIte]
      refine Finset.prod_congr rfl fun b _ => ?_
      have hb : g (xs b) = ys b := congrFun hpush b
      simp [hb]
    · simp only [hpush, ↓reduceIte]
      have hex : ∃ b : Fin L, g (xs b) ≠ ys b := by
        by_contra hall; push Not at hall; exact hpush (funext hall)
      obtain ⟨b₀, hb₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])
  rw [← hrhs_prod, ← hprod_sum]
  refine Finset.prod_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- **Exact Hash-Mixture Decomposition of `mzDist`:**
Expectations under `mzDist n t k` equal the uniform average over hash seeds `sHash` of
expectations under `blockDist (linearBucketHash n (mzBitWidth n) t sHash) (fun _ => mzBucketDist n k)`. -/
theorem expectR_mzDist_eq_avg_blockDist (n t k : Nat) (f : (Fin n → Bool) → ℝ) :
    expectR (mzDist n t k) f =
      expectR (unifDist (Fin (t * mzBitWidth n) → Bool)) (fun sHash =>
        expectR (blockDist (linearBucketHash n (mzBitWidth n) t sHash)
          (fun _ => mzBucketDist n k)) f) := by
  unfold mzDist mzPRG
  rw [expectR_mapDist]
  have hpush : mapDist (mzSeedEquiv n t k) (unifDist (Fin (mzSeedLen n t k) → Bool)) =
      prodDist (unifDist (Fin (t * mzBitWidth n) → Bool))
        (piDist (fun _ : Fin (2 ^ t) => unifDist (Fin (k * mzBitWidth n) → Bool))) := by
    rw [piDist_unif, prodDist_unif]
    refine mapDist_unif_of_regular (mzSeedEquiv n t k) 1 fun y => ?_
    have hfilt : Finset.univ.filter (fun x => mzSeedEquiv n t k x = y) =
        {(mzSeedEquiv n t k).symm y} := by
      ext x; simp [Equiv.eq_symm_apply]
    rw [hfilt, Finset.card_singleton]
  let gPair : ((Fin (t * mzBitWidth n) → Bool) × (Fin (2 ^ t) → (Fin (k * mzBitWidth n) → Bool))) → ℝ :=
    fun pair =>
      f (combineBuckets (linearBucketHash n (mzBitWidth n) t pair.1)
        (fun b => kWiseBitGen (mzBitWidth n) k n (mzBitWidth_pos n) (le_two_pow_mzBitWidth n)
          (pair.2 b)))
  have h1 : expectR (unifDist (Fin (mzSeedLen n t k) → Bool)) (fun seed => gPair (mzSeedEquiv n t k seed)) =
      expectR (mapDist (mzSeedEquiv n t k) (unifDist (Fin (mzSeedLen n t k) → Bool))) gPair :=
    (expectR_mapDist (mzSeedEquiv n t k) (unifDist (Fin (mzSeedLen n t k) → Bool)) gPair).symm
  change expectR (unifDist (Fin (mzSeedLen n t k) → Bool)) (fun seed => gPair (mzSeedEquiv n t k seed)) = _
  rw [h1, hpush, expectR_prodDist]
  refine congrArg (expectR _) (funext fun sHash => ?_)
  unfold blockDist mzBucketDist
  rw [expectR_mapDist]
  exact (expectR_piDist_mapDist
    (kWiseBitGen (mzBitWidth n) k n (mzBitWidth_pos n) (le_two_pow_mzBitWidth n))
    (fun _ : Fin (2 ^ t) => unifDist (Fin (k * mzBitWidth n) → Bool))
    (fun xs => f (combineBuckets (linearBucketHash n (mzBitWidth n) t sHash) xs))).symm

/-- **Coordinate-Conditioned & Resampled Bucket Distribution (`condBucketResampled`):**
Given a `1`-wise independent distribution `D` on `Fin n → Bool`, a coordinate `i₀ : Fin n`, and
a fixed bit `v : Bool`, defines `p'(y) = D.p (Function.update y i₀ v)`.
This equals conditioning `D` on `x i₀ = v` and independently resampling coordinate `i₀` uniformly:
it preserves full `(k - 1)`-wise independence on ALL of `Fin n` while matching `D | (x i₀ = v)` on
all coordinates other than `i₀`! -/
def condBucketResampled {n : Nat} (D : FinDist (Fin n → Bool))
    (h1 : KWiseIndep D 1) (i₀ : Fin n) (v : Bool) : FinDist (Fin n → Bool) where
  p y := D.p (Function.update y i₀ v)
  nonneg y := D.nonneg _
  sum_one := by
    let U0 := Finset.univ.filter (fun y : Fin n → Bool => y i₀ = v)
    let U1 := Finset.univ.filter (fun y : Fin n → Bool => y i₀ ≠ v)
    have hunion : (Finset.univ : Finset (Fin n → Bool)) = U0 ∪ U1 := by
      ext y; simp [U0, U1, em]
    have hdisj : Disjoint U0 U1 := by
      rw [Finset.disjoint_left]; intro y h0 h1'
      exact (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h0).2
    have hhalf : ∑ y ∈ U0, D.p y = (1 : ℚ) / 2 := by
      have hk := h1 {i₀} (by simp) (fun _ => v)
      simp only [Finset.card_singleton, pow_one] at hk
      rw [← hk]
      unfold probEvent
      have hite : ∀ y : Fin n → Bool,
          (if decide (∀ i ∈ ({i₀} : Finset (Fin n)), y i = v) = true then D.p y else 0) =
            if y ∈ U0 then D.p y else 0 := fun y => by
        by_cases hy : y i₀ = v
        · simp [U0, hy]
        · simp [U0, hy]
      simp_rw [hite, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun y : Fin n → Bool => y ∈ U0) = U0 := by ext y; simp
      rw [hf]
    have h0 : ∑ y ∈ U0, D.p (Function.update y i₀ v) = ∑ y ∈ U0, D.p y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyv : y i₀ = v := (Finset.mem_filter.mp hy).2
      have hupd : Function.update y i₀ v = y := by
        funext j
        by_cases h : j = i₀
        · subst h; simp [hyv]
        · exact Function.update_of_ne h v y
      rw [hupd]
    have h1s : ∑ y ∈ U1, D.p (Function.update y i₀ v) = ∑ y ∈ U0, D.p y := by
      refine Finset.sum_bij (fun y _ => Function.update y i₀ v)
        (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun y₁ hy₁ y₂ hy₂ heq => by
          funext j
          by_cases h : j = i₀
          · subst h
            have hne1 : y₁ j ≠ v := (Finset.mem_filter.mp hy₁).2
            have hne2 : y₂ j ≠ v := (Finset.mem_filter.mp hy₂).2
            cases h1' : y₁ j <;> cases h2' : y₂ j <;> cases v <;> simp_all
          · have := congrFun heq j; simpa [Function.update_of_ne h] using this)
        (fun y hy => ⟨Function.update y i₀ (!v),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          by
            funext j
            by_cases h : j = i₀
            · subst h; simp [(Finset.mem_filter.mp hy).2]
            · simp [Function.update_of_ne h]⟩)
        (fun _ _ => rfl)
    conv_lhs => rw [hunion, Finset.sum_union hdisj]
    rw [h0, h1s, hhalf]; norm_num

/-- **Full `(k - 1)`-Wise Independence of `condBucketResampled`:**
If `D` is `k`-wise independent (`1 ≤ k`), then `condBucketResampled D h1 i₀ v` is `(k - 1)`-wise
independent on ALL of `Fin n`. -/
theorem condBucketResampled_kWiseIndep {n k : Nat} {D : FinDist (Fin n → Bool)}
    (hk : KWiseIndep D k) (h1 : 1 ≤ k) (i₀ : Fin n) (v : Bool) :
    KWiseIndep (condBucketResampled D (kWiseIndep_mono hk h1) i₀ v) (k - 1) := by
  intro S hSk a
  unfold probEvent condBucketResampled
  dsimp only
  by_cases hi₀ : i₀ ∈ S
  · -- Coordinate `i₀` is fixed to `a i₀`: unique preimage for each `y'` with `y' i₀ = v`.
    let U := Finset.univ.filter (fun y : Fin n → Bool => ∀ i ∈ S, y i = a i)
    let V := Finset.univ.filter (fun y : Fin n → Bool =>
      ∀ i ∈ S, y i = (Function.update a i₀ v) i)
    have hsumU : (∑ y : Fin n → Bool,
        if decide (∀ i ∈ S, y i = a i) = true then D.p (Function.update y i₀ v) else 0) =
        ∑ y ∈ U, D.p (Function.update y i₀ v) := by
      have hite : ∀ y : Fin n → Bool,
          (if decide (∀ i ∈ S, y i = a i) = true then D.p (Function.update y i₀ v) else 0) =
            if y ∈ U then D.p (Function.update y i₀ v) else 0 := fun y => by
        by_cases h : ∀ i ∈ S, y i = a i <;> simp [U, h]
      simp_rw [hite, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun y : Fin n → Bool => y ∈ U) = U := by ext y; simp
      rw [hf]
    have hbij : ∑ y ∈ U, D.p (Function.update y i₀ v) = ∑ y ∈ V, D.p y := by
      refine Finset.sum_bij (fun y _ => Function.update y i₀ v)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
          by_cases h : i = i₀
          · subst h; simp
          · rw [Function.update_of_ne h, Function.update_of_ne h]
            exact (Finset.mem_filter.mp hy).2 i hi⟩)
        (fun y₁ hy₁ y₂ hy₂ heq => by
          funext j
          by_cases h : j = i₀
          · subst h
            rw [(Finset.mem_filter.mp hy₁).2 j hi₀, (Finset.mem_filter.mp hy₂).2 j hi₀]
          · have := congrFun heq j; simpa [Function.update_of_ne h] using this)
        (fun y hy => ⟨Function.update y i₀ (a i₀),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
            by_cases h : i = i₀
            · subst h; simp
            · rw [Function.update_of_ne h]
              have := (Finset.mem_filter.mp hy).2 i hi
              rwa [Function.update_of_ne h] at this⟩,
          by
            funext j
            by_cases h : j = i₀
            · subst h
              have := (Finset.mem_filter.mp hy).2 j hi₀
              simpa using this.symm
            · simp [Function.update_of_ne h]⟩)
        (fun _ _ => rfl)
    rw [hsumU, hbij]
    have hkS := hk S (by omega) (Function.update a i₀ v)
    rw [← hkS]; unfold probEvent
    have hite : ∀ y : Fin n → Bool,
        (if decide (∀ i ∈ S, y i = Function.update a i₀ v i) = true then D.p y else 0) =
          if y ∈ V then D.p y else 0 := fun y => by
      by_cases h : ∀ i ∈ S, y i = Function.update a i₀ v i <;> simp [V, h]
    simp_rw [hite, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun y : Fin n → Bool => y ∈ V) = V := by ext y; simp
    rw [hf]
  · -- Coordinate `i₀ ∉ S`: each `y'` matching `a` on `S` and `v` at `i₀` is hit twice.
    let S' := insert i₀ S
    have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hi₀
    let U0 := Finset.univ.filter (fun y : Fin n → Bool => (∀ i ∈ S, y i = a i) ∧ y i₀ = v)
    let U1 := Finset.univ.filter (fun y : Fin n → Bool => (∀ i ∈ S, y i = a i) ∧ y i₀ ≠ v)
    have hdisj : Disjoint U0 U1 := by
      rw [Finset.disjoint_left]; intro y h0 h1'
      exact (Finset.mem_filter.mp h1').2.2 (Finset.mem_filter.mp h0).2.2
    have hsum_split :
        (∑ y : Fin n → Bool,
          if decide (∀ i ∈ S, y i = a i) = true then D.p (Function.update y i₀ v) else 0) =
        (∑ y ∈ U0, D.p (Function.update y i₀ v)) + ∑ y ∈ U1, D.p (Function.update y i₀ v) := by
      rw [← Finset.sum_union hdisj]
      have hite : ∀ y : Fin n → Bool,
          (if decide (∀ i ∈ S, y i = a i) = true then D.p (Function.update y i₀ v) else 0) =
            if y ∈ U0 ∪ U1 then D.p (Function.update y i₀ v) else 0 := fun y => by
        by_cases h : ∀ i ∈ S, y i = a i
        · have hm : y ∈ U0 ∪ U1 := by
            by_cases hv : y i₀ = v
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hv⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hv⟩)
          rw [decide_eq_true h, ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
            ite_eq_left_iff.mpr (fun hn => absurd hm hn)]
        · have hnm : y ∉ U0 ∪ U1 := by
            intro hm; rcases Finset.mem_union.mp hm with hm | hm
            · exact h (Finset.mem_filter.mp hm).2.1
            · exact h (Finset.mem_filter.mp hm).2.1
          rw [decide_eq_false h, ite_eq_right_iff.mpr (fun hn => absurd hn Bool.false_ne_true),
            ite_eq_right_iff.mpr (fun hn => absurd hn hnm)]
      simp_rw [hite, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun y : Fin n → Bool => y ∈ U0 ∪ U1) = U0 ∪ U1 := by ext y; simp
      rw [hf]
    have h0 : ∑ y ∈ U0, D.p (Function.update y i₀ v) = ∑ y ∈ U0, D.p y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyv : y i₀ = v := (Finset.mem_filter.mp hy).2.2
      have hupd : Function.update y i₀ v = y := by
        funext j
        by_cases h : j = i₀
        · subst h; simp [hyv]
        · exact Function.update_of_ne h v y
      rw [hupd]
    have h1s : ∑ y ∈ U1, D.p (Function.update y i₀ v) = ∑ y ∈ U0, D.p y := by
      refine Finset.sum_bij (fun y _ => Function.update y i₀ v)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun i hi => by
            have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
            rw [Function.update_of_ne hne]; exact (Finset.mem_filter.mp hy).2.1 i hi,
           by simp⟩⟩)
        (fun y₁ hy₁ y₂ hy₂ heq => by
          funext j
          by_cases h : j = i₀
          · subst h
            have hne1 : y₁ j ≠ v := (Finset.mem_filter.mp hy₁).2.2
            have hne2 : y₂ j ≠ v := (Finset.mem_filter.mp hy₂).2.2
            cases h1' : y₁ j <;> cases h2' : y₂ j <;> cases v <;> simp_all
          · have := congrFun heq j; simpa [Function.update_of_ne h] using this)
        (fun y hy => ⟨Function.update y i₀ (!v),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨fun i hi => by
              have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
              rw [Function.update_of_ne hne]; exact (Finset.mem_filter.mp hy).2.1 i hi,
             by simp⟩⟩,
          by
            funext j
            by_cases h : j = i₀
            · subst h; simp [(Finset.mem_filter.mp hy).2.2]
            · simp [Function.update_of_ne h]⟩)
        (fun _ _ => rfl)
    have hU0_prob : ∑ y ∈ U0, D.p y = (1 : ℚ) / (2 : ℚ) ^ (S.card + 1) := by
      have hkS' := hk S' (by omega) (Function.update a i₀ v)
      rw [hS'_card] at hkS'
      rw [← hkS']; unfold probEvent
      have hite : ∀ y : Fin n → Bool,
          (if decide (∀ i ∈ S', y i = Function.update a i₀ v i) = true then D.p y else 0) =
            if y ∈ U0 then D.p y else 0 := fun y => by
        have hiff : (∀ i ∈ S', y i = Function.update a i₀ v i) ↔ y ∈ U0 := by
          simp only [S', U0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hall
            refine ⟨fun i hi => ?_, by simpa using hall i₀ (Or.inl rfl)⟩
            have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
            have := hall i (Or.inr hi)
            rwa [Function.update_of_ne hne] at this
          · rintro ⟨hS, hv⟩ i (rfl | hi)
            · simpa using hv
            · have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
              rw [Function.update_of_ne hne]; exact hS i hi
        by_cases h : y ∈ U0
        · rw [decide_eq_true (hiff.mpr h)]; simp [h]
        · rw [decide_eq_false (mt hiff.mp h)]; simp [h]
      simp_rw [hite, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun y : Fin n → Bool => y ∈ U0) = U0 := by ext y; simp
      rw [hf]
    rw [hsum_split, h0, h1s, hU0_prob, pow_succ]
    have hne : (2 : ℚ) ^ S.card ≠ 0 := by positivity
    field_simp; ring

/-- Bucket-wise conditioned & resampled family for `blockDist h buckets` given an assignment `a`
on a subset `H : Finset (Fin n)` on which `h` is injective. -/
noncomputable def condBucketsResampled {n L : Nat} (h : Fin n → Fin L) (H : Finset (Fin n))
    (buckets : Fin L → FinDist (Fin n → Bool))
    (h1 : ∀ b : Fin L, KWiseIndep (buckets b) 1)
    (a : Fin n → Bool) : Fin L → FinDist (Fin n → Bool) := fun b =>
  letI := Classical.dec (∃ i ∈ H, h i = b)
  if hex : ∃ i ∈ H, h i = b then
    condBucketResampled (buckets b) (h1 b) hex.choose (a hex.choose)
  else buckets b

/-- Every bucket of `condBucketsResampled` is `(k - 1)`-wise independent when every bucket of
`buckets` is `k`-wise independent (`1 ≤ k`). -/
theorem condBucketsResampled_kWiseIndep {n L k : Nat} (h : Fin n → Fin L) (H : Finset (Fin n))
    (buckets : Fin L → FinDist (Fin n → Bool))
    (hk : ∀ b : Fin L, KWiseIndep (buckets b) k) (h1 : 1 ≤ k) (a : Fin n → Bool) (b : Fin L) :
    KWiseIndep (condBucketsResampled h H buckets (fun b => kWiseIndep_mono (hk b) h1) a b)
      (k - 1) := by
  unfold condBucketsResampled
  split_ifs with hex
  · exact condBucketResampled_kWiseIndep (hk b) h1 hex.choose (a hex.choose)
  · exact kWiseIndep_mono (hk b) (Nat.sub_le k 1)

/-- **Injective-Hash Conditioning & Resampling Identity (`blockDist_cond_eq_of_injOn`):**
If `h : Fin n → Fin L` is injective on `H : Finset (Fin n)`, every bucket `buckets b` is `1`-wise
independent, and `f : (Fin n → Bool) → ℝ` does NOT depend on coordinates in `H`, then for every
assignment `a : Fin n → Bool`:
`𝔼_{blockDist h buckets}[1_{x|_H = a|_H} · f(x)] = (2^|H|)⁻¹ · 𝔼_{blockDist h (condBucketsResampled ...)}[f(x)]`. -/
theorem blockDist_cond_eq_of_injOn {n L : Nat} (h : Fin n → Fin L) (H : Finset (Fin n))
    (hinj : Set.InjOn h (SetLike.coe H))
    (buckets : Fin L → FinDist (Fin n → Bool))
    (h1 : ∀ b : Fin L, KWiseIndep (buckets b) 1)
    (a : Fin n → Bool) (f : (Fin n → Bool) → ℝ)
    (hfindep : ∀ x y : Fin n → Bool, (∀ i : Fin n, i ∉ H → x i = y i) → f x = f y) :
    expectR (blockDist h buckets)
      (fun x => (if decide (∀ i ∈ H, x i = a i) = true then (1 : ℝ) else 0) * f x) =
      ((2 : ℝ) ^ H.card)⁻¹ *
        expectR (blockDist h (condBucketsResampled h H buckets h1 a)) f := by
  classical
  let hitB : Finset (Fin L) := H.image h
  have hhit_card : hitB.card = H.card := Finset.card_image_of_injOn hinj
  have hmem_hit : ∀ b : Fin L, b ∈ hitB ↔ ∃ i ∈ H, h i = b := fun b => Finset.mem_image
  -- For each `b ∈ hitB`, `hex.choose` is the UNIQUE element of `H` hashing to `b`.
  let upd : (Fin L → Fin n → Bool) → (Fin L → Fin n → Bool) := fun xs b =>
    if hex : ∃ i ∈ H, h i = b then Function.update (xs b) hex.choose (a hex.choose) else xs b
  have hcombine_agree : ∀ xs : Fin L → Fin n → Bool, ∀ i : Fin n, i ∉ H →
      combineBuckets h (upd xs) i = combineBuckets h xs i := by
    intro xs i hi
    unfold combineBuckets
    dsimp only [upd]
    split_ifs with hex
    · have hne : i ≠ hex.choose := fun heq => hi (heq ▸ hex.choose_spec.1)
      exact Function.update_of_ne hne _ _
    · rfl
  have hf_upd : ∀ xs : Fin L → Fin n → Bool,
      f (combineBuckets h (upd xs)) = f (combineBuckets h xs) := fun xs =>
    hfindep _ _ (hcombine_agree xs)
  -- Express both sides over `Fin L → Fin n → Bool`!
  unfold blockDist
  rw [expectR_mapDist, expectR_mapDist]
  unfold expectR piDist
  dsimp only
  -- On the RHS, group by `ys = upd xs`; every `ys` matching `a` on `H` has exactly `2 ^ |hitB|` preimages `xs`!
  let Good : Finset (Fin L → Fin n → Bool) :=
    Finset.univ.filter (fun ys => ∀ i ∈ H, combineBuckets h ys i = a i)
  have hupd_mem_good : ∀ xs : Fin L → Fin n → Bool, upd xs ∈ Good := by
    intro xs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    unfold combineBuckets
    dsimp only [upd]
    have hex : ∃ j ∈ H, h j = h i := ⟨i, hi, rfl⟩
    simp only [hex, ↓reduceDIte]
    have heq : hex.choose = i := hinj hex.choose_spec.1 hi hex.choose_spec.2
    rw [heq, Function.update_self]
  have hprod_cond : ∀ xs : Fin L → Fin n → Bool,
      (∏ b : Fin L, (condBucketsResampled h H buckets h1 a b).p (xs b)) =
        ∏ b : Fin L, (buckets b).p (upd xs b) := by
    intro xs
    refine Finset.prod_congr rfl fun b _ => ?_
    unfold condBucketsResampled
    dsimp only [upd]
    split_ifs with hex
    · rfl
    · rfl
  have hfiber_card : ∀ ys ∈ Good,
      (Finset.univ.filter (fun xs : Fin L → Fin n → Bool => upd xs = ys)).card = 2 ^ H.card := by
    intro ys hys
    have hgood := (Finset.mem_filter.mp hys).2
    rw [← hhit_card]
    let e : (hitB → Bool) ≃ {xs : Fin L → Fin n → Bool // upd xs = ys} :=
      { toFun := fun bits =>
          ⟨fun b =>
            if hb : b ∈ hitB then
              let hex : ∃ i ∈ H, h i = b := (hmem_hit b).mp hb
              Function.update (ys b) hex.choose (bits ⟨b, hb⟩)
            else ys b,
           by
            funext b
            dsimp only [upd]
            by_cases hex : ∃ i ∈ H, h i = b
            · have hb : b ∈ hitB := (hmem_hit b).mpr hex
              simp only [hex, hb, ↓reduceDIte, Function.update_idem]
              have hEq : ys b hex.choose = a hex.choose := by
                have := hgood hex.choose hex.choose_spec.1
                unfold combineBuckets at this
                rwa [hex.choose_spec.2] at this
              funext j
              by_cases hj : j = hex.choose
              · subst hj; simp [hEq]
              · exact Function.update_of_ne hj _ _
            · have hnb : b ∉ hitB := fun hb => hex ((hmem_hit b).mp hb)
              simp only [hex, hnb, ↓reduceDIte]⟩
        invFun := fun ⟨xs, _⟩ b =>
          let hex : ∃ i ∈ H, h i = b.1 := (hmem_hit b.1).mp b.2
          xs b.1 hex.choose
        left_inv := fun bits => by
          funext ⟨b, hb⟩
          simp [hb]
        right_inv := fun ⟨xs, hxs⟩ => by
          apply Subtype.ext
          funext b j
          by_cases hb : b ∈ hitB
          · have hex : ∃ i ∈ H, h i = b := (hmem_hit b).mp hb
            simp only [hb, ↓reduceDIte]
            by_cases hj : j = hex.choose
            · subst hj; simp
            · rw [Function.update_of_ne hj]
              have hys_b := congrFun (congrFun hxs b) j
              dsimp only [upd] at hys_b
              simp only [hex, ↓reduceDIte, Function.update_of_ne hj] at hys_b
              exact hys_b.symm
          · have hnex : ¬ ∃ i ∈ H, h i = b := fun hex => hb ((hmem_hit b).mpr hex)
            simp only [hb, ↓reduceDIte]
            have hys_b := congrFun (congrFun hxs b) j
            dsimp only [upd] at hys_b
            simp only [hnex, ↓reduceDIte] at hys_b
            exact hys_b.symm }
    rw [show (Finset.univ.filter (fun xs : Fin L → Fin n → Bool => upd xs = ys)).card =
        Fintype.card {xs : Fin L → Fin n → Bool // upd xs = ys} from
      (Fintype.card_subtype _).symm, ← Fintype.card_congr e]
    simp [Fintype.card_pi]
  -- Evaluate RHS via fiberwise sum over `upd : _ → Good`:
  have hrhs_eq :
      (∑ xs : Fin L → Fin n → Bool,
        ((∏ b : Fin L, (condBucketsResampled h H buckets h1 a b).p (xs b) : ℚ) : ℝ) *
          f (combineBuckets h xs)) =
      ((2 : ℝ) ^ H.card) *
        ∑ ys ∈ Good, ((∏ b : Fin L, (buckets b).p (ys b) : ℚ) : ℝ) * f (combineBuckets h ys) := by
    simp_rw [hprod_cond]
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin L → Fin n → Bool))) (g := upd)]
    have hsplit_zero :
        (∑ ys : Fin L → Fin n → Bool,
          ∑ xs ∈ Finset.univ.filter (fun xs => upd xs = ys),
            ((∏ b : Fin L, (buckets b).p (upd xs b) : ℚ) : ℝ) * f (combineBuckets h xs)) =
        ∑ ys ∈ Good,
          ∑ xs ∈ Finset.univ.filter (fun xs => upd xs = ys),
            ((∏ b : Fin L, (buckets b).p (upd xs b) : ℚ) : ℝ) * f (combineBuckets h xs) := by
      refine (Finset.sum_subset (Finset.subset_univ Good) fun ys _ hng => ?_).symm
      refine Finset.sum_eq_zero fun xs hxs => ?_
      have heq : upd xs = ys := (Finset.mem_filter.mp hxs).2
      exact absurd (heq ▸ hupd_mem_good xs) hng
    rw [hsplit_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ys hys => ?_
    have hconst : ∀ xs ∈ Finset.univ.filter (fun xs => upd xs = ys),
        ((∏ b : Fin L, (buckets b).p (upd xs b) : ℚ) : ℝ) * f (combineBuckets h xs) =
          ((∏ b : Fin L, (buckets b).p (ys b) : ℚ) : ℝ) * f (combineBuckets h ys) := by
      intro xs hxs
      have heq : upd xs = ys := (Finset.mem_filter.mp hxs).2
      rw [← hf_upd xs, heq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber_card ys hys, nsmul_eq_mul]
    push_cast; rfl
  -- Evaluate LHS directly as sum over `Good`:
  have hlhs_eq :
      (∑ xs : Fin L → Fin n → Bool,
        ((∏ b : Fin L, (buckets b).p (xs b) : ℚ) : ℝ) *
          ((if decide (∀ i ∈ H, combineBuckets h xs i = a i) = true then (1 : ℝ) else 0) *
            f (combineBuckets h xs))) =
      ∑ ys ∈ Good, ((∏ b : Fin L, (buckets b).p (ys b) : ℚ) : ℝ) * f (combineBuckets h ys) := by
    have hite : ∀ xs : Fin L → Fin n → Bool,
        ((∏ b : Fin L, (buckets b).p (xs b) : ℚ) : ℝ) *
          ((if decide (∀ i ∈ H, combineBuckets h xs i = a i) = true then (1 : ℝ) else 0) *
            f (combineBuckets h xs)) =
        if xs ∈ Good then
          ((∏ b : Fin L, (buckets b).p (xs b) : ℚ) : ℝ) * f (combineBuckets h xs)
        else 0 := fun xs => by
      by_cases hg : ∀ i ∈ H, combineBuckets h xs i = a i
      · simp [Good, hg]
      · simp [Good, hg]
    simp_rw [hite, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun xs : Fin L → Fin n → Bool => xs ∈ Good) = Good := by
      ext xs; simp
    rw [hf]
  rw [hlhs_eq, hrhs_eq]
  have hne : ((2 : ℝ) ^ H.card) ≠ 0 := by positivity
  field_simp

/-- **Exact Uniform Marginal on `H` Under Injective Hash (`blockDist_marginal_unif_of_injOn`):**
If `h : Fin n → Fin L` is injective on `H : Finset (Fin n)` and every bucket is `1`-wise
independent, then `blockDist h buckets` has exact uniform marginal `1 / 2 ^ |H|` on `H`. -/
theorem blockDist_marginal_unif_of_injOn {n L : Nat} (h : Fin n → Fin L) (H : Finset (Fin n))
    (hinj : Set.InjOn h (SetLike.coe H))
    (buckets : Fin L → FinDist (Fin n → Bool))
    (h1 : ∀ b : Fin L, KWiseIndep (buckets b) 1) (a : Fin n → Bool) :
    probEvent (blockDist h buckets) (fun x => decide (∀ i ∈ H, x i = a i)) =
      (1 : ℚ) / (2 : ℚ) ^ H.card := by
  have hreal := blockDist_cond_eq_of_injOn h H hinj buckets h1 a (fun _ => (1 : ℝ)) (fun _ _ _ => rfl)
  simp only [mul_one, expectR_const] at hreal
  rw [← probEventR_eq_expectR] at hreal
  unfold probEventR at hreal
  have hcast : ((probEvent (blockDist h buckets) (fun x => decide (∀ i ∈ H, x i = a i)) : ℚ) : ℝ) =
      (((1 : ℚ) / (2 : ℚ) ^ H.card : ℚ) : ℝ) := by
    rw [hreal]; push_cast; ring
  exact Rat.cast_injective hcast

/-- **Injective-Hash `HeadUnifTailSecondMoment` Theorem (`blockDist_headUnifTailSecondMoment`):**
If `h : Fin n → Fin L` is injective on `H : Finset (Fin n)` and every bucket is `k`-wise
independent with `3 ≤ k`, then `blockDist h buckets` satisfies `HeadUnifTailSecondMoment` on `H`
for EVERY weight vector `w : Fin n → ℝ`! -/
theorem blockDist_headUnifTailSecondMoment {n L k : Nat} (h : Fin n → Fin L) (H : Finset (Fin n))
    (hinj : Set.InjOn h (SetLike.coe H))
    (buckets : Fin L → FinDist (Fin n → Bool))
    (hk : ∀ b : Fin L, KWiseIndep (buckets b) k) (h3 : 3 ≤ k) (w : Fin n → ℝ) :
    HeadUnifTailSecondMoment (blockDist h buckets) H w := by
  have h1 : ∀ b : Fin L, KWiseIndep (buckets b) 1 := fun b => kWiseIndep_mono (hk b) (by omega)
  refine ⟨blockDist_marginal_unif_of_injOn h H hinj buckets h1, fun a => ?_⟩
  let wTail : Fin n → ℝ := fun i => if i ∈ H then 0 else w i
  have hlin_eq : ∀ x : Fin n → Bool,
      (∑ i ∈ Finset.univ \ H, w i * pm (x i)) = ∑ i : Fin n, wTail i * pm (x i) := fun x => by
    have hite : ∀ i : Fin n, wTail i * pm (x i) =
        if i ∈ Finset.univ \ H then w i * pm (x i) else 0 := fun i => by
      dsimp only [wTail]; by_cases hi : i ∈ H <;> simp [hi]
    simp_rw [hite, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun i : Fin n => i ∈ Finset.univ \ H) = Finset.univ \ H := by
      ext i; simp
    rw [hf]
  have hcond := blockDist_cond_eq_of_injOn h H hinj buckets h1 a
    (fun x => (∑ i ∈ Finset.univ \ H, w i * pm (x i)) ^ 2)
    (fun x y hxy => by
      congr 1
      refine Finset.sum_congr rfl fun i hi => by
        rw [hxy i (Finset.mem_sdiff.mp hi).2])
  rw [hcond]
  congr 1
  simp_rw [hlin_eq]
  have h2 : ∀ b : Fin L, KWiseIndep (condBucketsResampled h H buckets h1 a b) 2 := fun b =>
    kWiseIndep_mono (condBucketsResampled_kWiseIndep h H buckets hk (by omega) a b) (by omega)
  have hblk2 : KWiseIndep (blockDist h (condBucketsResampled h H buckets h1 a)) 2 :=
    kWiseIndep_blockDist h _ h2
  rw [kWiseIndep_linForm_moment_eq hblk2 le_rfl wTail, expectR_unif_linForm_sq wTail]
  have hsq : ∀ i : Fin n, (wTail i) ^ 2 = if i ∈ Finset.univ \ H then (w i) ^ 2 else 0 := fun i => by
    dsimp only [wTail]; by_cases hi : i ∈ H <;> simp [hi]
  simp_rw [hsq, ← Finset.sum_filter]
  have hf : Finset.univ.filter (fun i : Fin n => i ∈ Finset.univ \ H) = Finset.univ \ H := by
    ext i; simp
  rw [hf]

end MZGeneratorAndConditioning

/-! ## Section 4: Headline Fooling Theorems (Halfspaces & Regular Degree-`d` PTFs) -/

section HeadlineFoolingTheorems

/-- **Per-Hash `τ`-Regular Halfspace Fooling (`blockDist_fools_regular_halfspace`):**
For any hash `h_part : Fin n → Fin L`, any `4`-wise independent bucket distributions `buckets`,
any `τ`-regular halfspace `h : Halfspace n` (`0 ≤ τ`), and any smoothing width `δ > 0`:
if `h.sqNorm = 0` the error is `0`; otherwise, letting `w' i = h.w i / √(h.sqNorm)`,
`|Pr_{blockDist}[h] - Pr_U[h]| ≤ 5 * δ + (280 / δ^4) * τ^2 + (210 / δ^4) * ∑_b (∑_{h_part i = b} (w' i)^2)^2`. -/
theorem blockDist_fools_regular_halfspace {n L : Nat} (h_part : Fin n → Fin L)
    (buckets : Fin L → FinDist (Fin n → Bool))
    (h4 : ∀ b : Fin L, KWiseIndep (buckets b) 4)
    (h : Halfspace n) {τ δ : ℝ} (hreg : IsRegularHalfspace h τ) (hδ : 0 < δ) :
    let w' : Fin n → ℝ := fun i =>
      if h.sqNorm = 0 then 0 else h.w i / Real.sqrt h.sqNorm
    |probEventR (blockDist h_part buckets) h.eval -
      probEventR (unifDist (Fin n → Bool)) h.eval| ≤
      5 * δ + (280 / δ ^ 4) * τ ^ 2 +
        (210 / δ ^ 4) *
          ∑ b : Fin L, (∑ i ∈ Finset.univ.filter (fun i => h_part i = b), (w' i) ^ 2) ^ 2 := by
  let w' : Fin n → ℝ := fun i => if h.sqNorm = 0 then 0 else h.w i / Real.sqrt h.sqNorm
  by_cases hW0 : h.sqNorm = 0
  · have hw0 : ∀ i : Fin n, h.w i = 0 := by
      intro i
      have hle := Finset.single_le_sum (f := fun j : Fin n => (h.w j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      unfold Halfspace.sqNorm at hW0
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hconst : ∀ x : Fin n → Bool, h.eval x = decide (h.θ ≤ 0) := fun x => by
      unfold Halfspace.eval Halfspace.linForm
      have : ∑ i : Fin n, h.w i * pm (x i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hw0 i, zero_mul]
      rw [this]
    have hpeq : probEventR (blockDist h_part buckets) h.eval =
        probEventR (unifDist (Fin n → Bool)) h.eval := by
      rw [probEventR_eq_expectR, probEventR_eq_expectR]
      simp_rw [hconst, expectR_const]
    change |probEventR (blockDist h_part buckets) h.eval -
      probEventR (unifDist (Fin n → Bool)) h.eval| ≤ _
    rw [hpeq, sub_self, abs_zero]
    have hsum_nn : 0 ≤ ∑ b : Fin L,
        (∑ i ∈ Finset.univ.filter (fun i => h_part i = b), (w' i) ^ 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : 0 ≤ 5 * δ := by linarith
    have h2 : 0 ≤ (280 / δ ^ 4) * τ ^ 2 := by positivity
    have h3 : 0 ≤ (210 / δ ^ 4) * ∑ b : Fin L,
        (∑ i ∈ Finset.univ.filter (fun i => h_part i = b), (w' i) ^ 2) ^ 2 :=
      mul_nonneg (by positivity) hsum_nn
    linarith
  · have hW_nn : 0 ≤ h.sqNorm := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hW_pos : 0 < h.sqNorm := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    have hsq_pos : 0 < Real.sqrt h.sqNorm := Real.sqrt_pos.mpr hW_pos
    let h' : Halfspace n := ⟨w', h.θ / Real.sqrt h.sqNorm⟩
    have hw'_eq : ∀ i : Fin n, w' i = h.w i / Real.sqrt h.sqNorm := fun i => by
      simp [w', hW0]
    have hnorm : ∑ i : Fin n, (w' i) ^ 2 = 1 := by
      simp_rw [hw'_eq, div_pow, Real.sq_sqrt hW_nn]
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hW_pos)
    have hreg' : ∀ i : Fin n, (w' i) ^ 2 ≤ τ ^ 2 := fun i => by
      rw [hw'_eq, div_pow, Real.sq_sqrt hW_nn, div_le_iff₀ hW_pos]
      exact hreg i
    have heval_eq : h'.eval = h.eval := by
      funext x
      unfold Halfspace.eval Halfspace.linForm
      dsimp only [h']
      have hlin : (∑ i : Fin n, w' i * pm (x i)) = (∑ i : Fin n, h.w i * pm (x i)) / Real.sqrt h.sqNorm := by
        simp_rw [hw'_eq, div_mul_eq_mul_div, ← Finset.sum_div]
      rw [hlin]
      have hiff : h.θ / Real.sqrt h.sqNorm ≤ (∑ i : Fin n, h.w i * pm (x i)) / Real.sqrt h.sqNorm ↔
          h.θ ≤ ∑ i : Fin n, h.w i * pm (x i) := div_le_div_iff_of_pos_right hsq_pos
      by_cases hc : h.θ ≤ ∑ i : Fin n, h.w i * pm (x i)
      · rw [decide_eq_true (hiff.mpr hc), decide_eq_true hc]
      · rw [decide_eq_false (mt hiff.mp hc), decide_eq_false hc]
    let f : PTF n 1 := h'.toPTF
    have hfeval : f.eval = h.eval := by
      rw [← heval_eq]; funext x; exact h'.toPTF_eval_bool x
    let S := ∑ b : Fin L, (∑ i ∈ Finset.univ.filter (fun i => h_part i = b), (w' i) ^ 2) ^ 2
    have hsm : ∀ a : ℝ,
        |expectR (blockDist h_part buckets) (fun x => (smoothStepTest (a := a) hδ).f (f.p.eval x)) -
          expectR (unifDist (Fin n → Bool)) (fun x => (smoothStepTest (a := a) hδ).f (f.p.eval x))| ≤
          (210 / δ ^ 4) * S := fun a => by
      have hpeval : ∀ x, f.p.eval x = ∑ i : Fin n, w' i * pm (x i) := fun x => h'.toPTF_eval x
      simp_rw [hpeval]
      have hl := lindeberg_block_linForm h_part buckets h4 w' (smoothStepTest (a := a) hδ)
      refine le_trans hl ?_
      change 6 * (35 / δ ^ 4) * S ≤ (210 / δ ^ 4) * S
      have : 6 * (35 / δ ^ 4) = 210 / δ ^ 4 := by ring
      rw [this]
    have ha1 : letI := Classical.decPred (fun x : Fin n → Bool =>
          f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)
        probEventR (unifDist (Fin n → Bool))
          (fun x => decide (f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)) ≤
          5 * δ + (280 / δ ^ 4) * τ ^ 2 := by
      have h := regular_linForm_anticonc w' hnorm hreg' (f.θ - δ) hδ
      have hpeval : ∀ x, f.p.eval x = ∑ i : Fin n, w' i * pm (x i) := fun x => h'.toPTF_eval x
      convert h using 2
      funext x
      have hsub : f.θ - δ + δ = f.θ := by ring
      simp only [hpeval, hsub]
    have ha2 : letI := Classical.decPred (fun x : Fin n → Bool =>
          f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)
        probEventR (unifDist (Fin n → Bool))
          (fun x => decide (f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)) ≤
          5 * δ + (280 / δ ^ 4) * τ ^ 2 := by
      have h := regular_linForm_anticonc w' hnorm hreg' f.θ hδ
      have hpeval : ∀ x, f.p.eval x = ∑ i : Fin n, w' i * pm (x i) := fun x => h'.toPTF_eval x
      convert h using 2
      funext x
      simp only [hpeval]
      congr 1
    have hs := smooth_sandwich_ptf_fooling (blockDist h_part buckets) f hδ
      (hsm (f.θ - δ)) (hsm f.θ) ha1 ha2
    rw [hfeval] at hs
    change |probEventR (blockDist h_part buckets) h.eval -
      probEventR (unifDist (Fin n → Bool)) h.eval| ≤
      5 * δ + (280 / δ ^ 4) * τ ^ 2 + (210 / δ ^ 4) * S
    linarith

/-- **Meka–Zuckerman PRG Fools Regular Halfspaces (`mz13_prg_fools_regular_halfspaces`):**
For every `n t k : Nat` with `4 ≤ k`, every `τ`-regular `h : Halfspace n`, and every `δ > 0`:
`|Pr_{mzDist n t k}[h] - Pr_U[h]| ≤ 5 * δ + (490 / δ^4) * τ^2 + (210 / δ^4) / 2^t`. -/
theorem mz13_prg_fools_regular_halfspaces {n t k : Nat} (hk : 4 ≤ k)
    (h : Halfspace n) {τ δ : ℝ} (hreg : IsRegularHalfspace h τ) (hδ : 0 < δ) :
    |probEventR (mzDist n t k) h.eval - probEventR (unifDist (Fin n → Bool)) h.eval| ≤
      5 * δ + (490 / δ ^ 4) * τ ^ 2 + (210 / δ ^ 4) / (2 : ℝ) ^ t := by
  let s := mzBitWidth n
  let h4 : ∀ _ : Fin (2 ^ t), KWiseIndep (mzBucketDist n k) 4 := fun _ =>
    kWiseIndep_mono (mzBucketDist_isKWiseIndep n k) hk
  let w' : Fin n → ℝ := fun i => if h.sqNorm = 0 then 0 else h.w i / Real.sqrt h.sqNorm
  let ind : (Fin n → Bool) → ℝ := fun x => if h.eval x = true then 1 else 0
  rw [probEventR_eq_expectR, probEventR_eq_expectR]
  change |expectR (mzDist n t k) ind - expectR (unifDist (Fin n → Bool)) ind| ≤ _
  rw [expectR_mzDist_eq_avg_blockDist]
  have hsub_avg :
      expectR (unifDist (Fin (t * s) → Bool))
          (fun sHash => expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n k)) ind) -
        expectR (unifDist (Fin n → Bool)) ind =
      expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
        expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n k)) ind -
          expectR (unifDist (Fin n → Bool)) ind) := by
    rw [expectR_sub, expectR_const]
  rw [hsub_avg]
  have habs_le :
      |expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
        expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n k)) ind -
          expectR (unifDist (Fin n → Bool)) ind)| ≤
      expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
        |expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n k)) ind -
          expectR (unifDist (Fin n → Bool)) ind|) := by
    unfold expectR
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun sHash _ => ?_)
    rw [abs_mul, abs_of_nonneg (Rat.cast_nonneg.mpr ((unifDist _).nonneg sHash))]
  have hpw : ∀ sHash : Fin (t * s) → Bool,
      |expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n k)) ind -
        expectR (unifDist (Fin n → Bool)) ind| ≤
      5 * δ + (280 / δ ^ 4) * τ ^ 2 +
        (210 / δ ^ 4) *
          ∑ b : Fin (2 ^ t),
            (∑ i ∈ Finset.univ.filter (fun i => linearBucketHash n s t sHash i = b), (w' i) ^ 2) ^ 2 := by
    intro sHash
    have hb := blockDist_fools_regular_halfspace (linearBucketHash n s t sHash)
      (fun _ => mzBucketDist n k) h4 h hreg hδ
    rw [probEventR_eq_expectR, probEventR_eq_expectR] at hb
    exact hb
  have havg_bound :
      expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
        |expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n k)) ind -
          expectR (unifDist (Fin n → Bool)) ind|) ≤
      5 * δ + (280 / δ ^ 4) * τ ^ 2 +
        (210 / δ ^ 4) *
          expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
            ∑ b : Fin (2 ^ t),
              (∑ i ∈ Finset.univ.filter (fun i => linearBucketHash n s t sHash i = b), (w' i) ^ 2) ^ 2) := by
    calc
      _ ≤ expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
            (5 * δ + (280 / δ ^ 4) * τ ^ 2) +
              (210 / δ ^ 4) *
                ∑ b : Fin (2 ^ t),
                  (∑ i ∈ Finset.univ.filter (fun i => linearBucketHash n s t sHash i = b), (w' i) ^ 2) ^ 2) :=
          expectR_mono _ hpw
      _ = 5 * δ + (280 / δ ^ 4) * τ ^ 2 +
            (210 / δ ^ 4) * expectR (unifDist (Fin (t * s) → Bool)) _ := by
          rw [expectR_add, expectR_const, expectR_const_mul]
  have hsq_exp := linearBucketHash_expected_bucket_sq (t := t) (le_two_pow_mzBitWidth n)
    (fun i => (w' i) ^ 2) (fun i => sq_nonneg _)
  have hsum_w4 : (∑ i : Fin n, ((w' i) ^ 2) ^ 2) + (1 / (2 : ℝ) ^ t) * (∑ i : Fin n, (w' i) ^ 2) ^ 2 ≤
      τ ^ 2 + 1 / (2 : ℝ) ^ t := by
    by_cases hW0 : h.sqNorm = 0
    · have hw'0 : ∀ i : Fin n, w' i = 0 := fun i => by simp [w', hW0]
      simp_rw [hw'0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero, add_zero]
      positivity
    · have hW_nn : 0 ≤ h.sqNorm := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hW_pos : 0 < h.sqNorm := lt_of_le_of_ne hW_nn (Ne.symm hW0)
      have hw'_eq : ∀ i : Fin n, w' i = h.w i / Real.sqrt h.sqNorm := fun i => by simp [w', hW0]
      have hnorm : ∑ i : Fin n, (w' i) ^ 2 = 1 := by
        simp_rw [hw'_eq, div_pow, Real.sq_sqrt hW_nn, ← Finset.sum_div]
        exact div_self (ne_of_gt hW_pos)
      have hreg' : ∀ i : Fin n, (w' i) ^ 2 ≤ τ ^ 2 := fun i => by
        rw [hw'_eq, div_pow, Real.sq_sqrt hW_nn, div_le_iff₀ hW_pos]; exact hreg i
      have h4le : ∑ i : Fin n, ((w' i) ^ 2) ^ 2 ≤ τ ^ 2 := by
        calc
          ∑ i : Fin n, ((w' i) ^ 2) ^ 2
              ≤ ∑ i : Fin n, τ ^ 2 * (w' i) ^ 2 := Finset.sum_le_sum fun i _ => by
                  rw [sq]; exact mul_le_mul_of_nonneg_right (hreg' i) (sq_nonneg _)
          _ = τ ^ 2 * ∑ i : Fin n, (w' i) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = τ ^ 2 := by rw [hnorm, mul_one]
      rw [hnorm, one_pow, mul_one]
      linarith
  have hfinal := le_trans habs_le (le_trans havg_bound
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_trans hsq_exp hsum_w4)
      (by positivity : (0 : ℝ) ≤ 210 / δ ^ 4))))
  have halg : 5 * δ + (280 / δ ^ 4) * τ ^ 2 + (210 / δ ^ 4) * (τ ^ 2 + 1 / (2 : ℝ) ^ t) =
      5 * δ + (490 / δ ^ 4) * τ ^ 2 + (210 / δ ^ 4) / (2 : ℝ) ^ t := by ring
  linarith

/-- Explicit regularity parameter `τ(ε) = ε^3 / 50000` for unconditional halfspace fooling. -/
noncomputable def mzHalfspaceTau (ε : ℝ) : ℝ :=
  ε ^ 3 / 50000

/-- Explicit number of hash bits `t(ε)` (yielding `L = 2 ^ t(ε)` buckets, independent of `n` and
`h`) for unconditional halfspace fooling by `mzPRG n (mzHalfspaceHashBits ε) 5`. -/
noncomputable def mzHalfspaceHashBits (ε : ℝ) : Nat :=
  let τ := mzHalfspaceTau ε
  let δ := ε / 30
  let K := criticalCutoff τ (ε / 2)
  Nat.clog 2 (max 1 (max (Nat.ceil (2 * (K : ℝ) ^ 2 / ε)) (Nat.ceil (1260 / (δ ^ 4 * ε)))))

/-- **Headline Theorem — Meka–Zuckerman PRG Unconditionally Fools ALL Halfspaces
(`mz13_prg_fools_halfspaces`):**
For EVERY dimension `n : Nat`, EVERY accuracy `0 < ε ≤ 1`, and EVERY linear threshold function
`h : Halfspace n` (with **arbitrary** real weights and threshold — ZERO regularity or weight-size
assumption!), the single explicit oblivious PRG `mzPRG n (mzHalfspaceHashBits ε) 5` `ε`-fools `h`
with explicit seed length `mzSeedLen n (mzHalfspaceHashBits ε) 5`. -/
theorem mz13_prg_fools_halfspaces (n : Nat) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h : Halfspace n) :
    let t := mzHalfspaceHashBits ε
    |probEventR (mzDist n t 5) h.eval - probEventR (unifDist (Fin n → Bool)) h.eval| ≤ ε := by
  classical
  let τ : ℝ := mzHalfspaceTau ε
  let δ : ℝ := ε / 30
  let K : Nat := criticalCutoff τ (ε / 2)
  let t : Nat := mzHalfspaceHashBits ε
  let s : Nat := mzBitWidth n
  have hτ0 : 0 < τ := by dsimp only [τ, mzHalfspaceTau]; positivity
  have hτ1 : τ ≤ 1 / 2 := by
    dsimp only [τ, mzHalfspaceTau]
    have hε3 : ε ^ 3 ≤ 1 := by nlinarith [sq_nonneg ε]
    linarith
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h2t_ge_K : 2 * (K : ℝ) ^ 2 / ε ≤ (2 : ℝ) ^ t := by
    have h1 : max 1 (max (Nat.ceil (2 * (K : ℝ) ^ 2 / ε)) (Nat.ceil (1260 / (δ ^ 4 * ε)))) ≤ 2 ^ t :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have h2 : 2 * (K : ℝ) ^ 2 / ε ≤ (Nat.ceil (2 * (K : ℝ) ^ 2 / ε) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (2 * (K : ℝ) ^ 2 / ε) : ℝ) ≤ (2 : ℝ) ^ t := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) h1
    linarith
  have h2t_ge_L : 1260 / (δ ^ 4 * ε) ≤ (2 : ℝ) ^ t := by
    have h1 : max 1 (max (Nat.ceil (2 * (K : ℝ) ^ 2 / ε)) (Nat.ceil (1260 / (δ ^ 4 * ε)))) ≤ 2 ^ t :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have h2 : 1260 / (δ ^ 4 * ε) ≤ (Nat.ceil (1260 / (δ ^ 4 * ε)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (1260 / (δ ^ 4 * ε)) : ℝ) ≤ (2 : ℝ) ^ t := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right 1 _)) h1
    linarith
  have hcoll_bound : (K : ℝ) ^ 2 / (2 * (2 : ℝ) ^ t) ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ t)]
    have hmul : 2 * (K : ℝ) ^ 2 ≤ (2 : ℝ) ^ t * ε := (div_le_iff₀ hε0).mp h2t_ge_K
    linarith
  have hL_bound : (210 / δ ^ 4) / (2 : ℝ) ^ t ≤ ε / 6 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)]
    have hmul : 1260 ≤ (2 : ℝ) ^ t * (δ ^ 4 * ε) := (div_le_iff₀ (by positivity)).mp h2t_ge_L
    have hdiv : 210 / δ ^ 4 ≤ ε / 6 * (2 : ℝ) ^ t := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < δ ^ 4)]
      linarith
    exact hdiv
  have hτ_bound : (490 / δ ^ 4) * τ ^ 2 ≤ ε / 6 := by
    dsimp only [τ, δ, mzHalfspaceTau]
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hne : ε ≠ 0 := ne_of_gt hε0
    have hsimp : (490 / (ε / 30) ^ 4) * (ε ^ 3 / 50000) ^ 2 = (3969 / 25000 : ℝ) * ε ^ 2 := by
      field_simp; ring
    rw [hsimp]
    nlinarith
  let ind : (Fin n → Bool) → ℝ := fun x => if h.eval x = true then 1 else 0
  have hdiff_le_one : ∀ D : FinDist (Fin n → Bool),
      |expectR D ind - expectR (unifDist (Fin n → Bool)) ind| ≤ 1 := fun D => by
    have h0 : ∀ Q : FinDist (Fin n → Bool), 0 ≤ expectR Q ind ∧ expectR Q ind ≤ 1 := fun Q => by
      refine ⟨?_, ?_⟩
      · calc
          (0 : ℝ) = expectR Q (fun _ => 0) := (expectR_const Q 0).symm
          _ ≤ expectR Q ind := expectR_mono Q fun x => by dsimp only [ind]; split_ifs <;> norm_num
      · calc
          expectR Q ind ≤ expectR Q (fun _ => 1) :=
            expectR_mono Q fun x => by dsimp only [ind]; split_ifs <;> norm_num
          _ = 1 := expectR_const Q 1
    have hD := h0 D; have hU := h0 (unifDist (Fin n → Bool))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change |probEventR (mzDist n t 5) h.eval - probEventR (unifDist (Fin n → Bool)) h.eval| ≤ ε
  rw [probEventR_eq_expectR, probEventR_eq_expectR]
  change |expectR (mzDist n t 5) ind - expectR (unifDist (Fin n → Bool)) ind| ≤ ε
  rw [expectR_mzDist_eq_avg_blockDist]
  have hsub_avg :
      expectR (unifDist (Fin (t * s) → Bool))
          (fun sHash => expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n 5)) ind) -
        expectR (unifDist (Fin n → Bool)) ind =
      expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
        expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n 5)) ind -
          expectR (unifDist (Fin n → Bool)) ind) := by
    rw [expectR_sub, expectR_const]
  rw [hsub_avg]
  have habs_le :
      |expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
        expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n 5)) ind -
          expectR (unifDist (Fin n → Bool)) ind)| ≤
      expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
        |expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n 5)) ind -
          expectR (unifDist (Fin n → Bool)) ind|) := by
    unfold expectR
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun sHash _ => ?_)
    rw [abs_mul, abs_of_nonneg (Rat.cast_nonneg.mpr ((unifDist _).nonneg sHash))]
  refine le_trans habs_le ?_
  -- Branch on the critical-index dichotomy from M2 (`K ≤ κ` vs. `κ < K`)!
  by_cases hκ : K ≤ criticalIndexOf h.w τ
  · -- Case A (Large Critical Index): `K ≤ κ`, apply `halfspace_large_criticalIndex_fooled` on good hashes!
    let H := heavyCoords h.w K
    have hH_le : H.card ≤ K := by rw [card_heavyCoords]; exact min_le_left K n
    have hpw : ∀ sHash : Fin (t * s) → Bool,
        |expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n 5)) ind -
          expectR (unifDist (Fin n → Bool)) ind| ≤
        (if decide (¬ Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H)) = true
          then (1 : ℝ) else 0) + ε / 2 := by
      intro sHash
      by_cases hinj : Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H)
      · have hnot : ¬ (¬ Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H)) := not_not.mpr hinj
        rw [decide_eq_false hnot, ite_eq_right_iff.mpr (fun hn => absurd hn Bool.false_ne_true), zero_add]
        have hHT := blockDist_headUnifTailSecondMoment (linearBucketHash n s t sHash) H hinj
          (fun _ => mzBucketDist n 5) (fun _ => mzBucketDist_isKWiseIndep n 5) (by decide) h.w
        have hf := halfspace_large_criticalIndex_fooled h hτ0 hτ1 (by linarith : 0 < ε / 2) hκ
          (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n 5)) hHT
        rw [probEventR_eq_expectR, probEventR_eq_expectR] at hf
        exact hf
      · rw [decide_eq_true hinj, ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        linarith [hdiff_le_one (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n 5))]
    calc
      expectR (unifDist (Fin (t * s) → Bool)) _
          ≤ expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
              (if decide (¬ Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H)) = true
                then (1 : ℝ) else 0) + ε / 2) := expectR_mono _ hpw
      _ = probEventR (unifDist (Fin (t * s) → Bool))
            (fun sHash => decide (¬ Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H))) +
          ε / 2 := by rw [expectR_add, expectR_const, probEventR_eq_expectR]
      _ ≤ (H.card : ℝ) ^ 2 / (2 * (2 : ℝ) ^ t) + ε / 2 := by
          have hni := linearBucketHash_not_injOn_prob_le (s := s) (t := t) (le_two_pow_mzBitWidth n) H
          have hni' : probEventR (unifDist (Fin (t * s) → Bool))
              (fun sHash => decide (¬ Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H))) ≤
              (H.card : ℝ) ^ 2 / (2 * (2 : ℝ) ^ t) := by convert hni
          linarith
      _ ≤ (K : ℝ) ^ 2 / (2 * (2 : ℝ) ^ t) + ε / 2 := by
          have hHK : (H.card : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
            have : (H.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hH_le
            nlinarith
          linarith [div_le_div_of_nonneg_right hHK (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ t)]
      _ ≤ ε := by linarith [hcoll_bound]
  · -- Case B (Small Critical Index): `κ < K`, condition on `H = heavyCoords h.w κ`!
    let κ := criticalIndexOf h.w τ
    let H := heavyCoords h.w κ
    have hH_le : H.card ≤ K := by
      rw [card_heavyCoords]
      exact le_trans (min_le_left κ n) (Nat.le_of_not_ge hκ)
    -- Residual weight vector `wTail` is independent of the assignment `a` on `H`!
    let hTail0 : Halfspace n := restrictHalfspace h H (fun _ => false)
    let w' : Fin n → ℝ := fun i =>
      if hTail0.sqNorm = 0 then 0 else hTail0.w i / Real.sqrt hTail0.sqNorm
    let extA : (H → Bool) → (Fin n → Bool) := fun a i => if hi : i ∈ H then a ⟨i, hi⟩ else false
    have hgood_bound : ∀ sHash : Fin (t * s) → Bool,
        Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H) →
        |expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n 5)) ind -
          expectR (unifDist (Fin n → Bool)) ind| ≤
        5 * δ + (280 / δ ^ 4) * τ ^ 2 +
          (210 / δ ^ 4) *
            ∑ b : Fin (2 ^ t),
              (∑ i ∈ Finset.univ.filter (fun i => linearBucketHash n s t sHash i = b), (w' i) ^ 2) ^ 2 := by
      intro sHash hinj
      let h_part := linearBucketHash n s t sHash
      let B := blockDist h_part (fun _ => mzBucketDist n 5)
      let U := unifDist (Fin n → Bool)
      have h1b : ∀ _ : Fin (2 ^ t), KWiseIndep (mzBucketDist n 5) 1 := fun _ =>
        kWiseIndep_mono (mzBucketDist_isKWiseIndep n 5) (by decide)
      -- Partition `expectR Q ind` across all `2 ^ |H|` assignments `a : H → Bool`:
      have hpart_ind : ∀ (Q : FinDist (Fin n → Bool)),
          expectR Q ind =
            ∑ a : H → Bool, expectR Q (fun x =>
              (if decide (∀ i ∈ H, x i = extA a i) = true then (1 : ℝ) else 0) *
                (if (restrictHalfspace h H (extA a)).eval x = true then 1 else 0)) := by
        intro Q
        rw [← expectR_sum]
        refine congrArg (expectR Q) (funext fun x => ?_)
        let a₀ : H → Bool := fun i => x i.1
        rw [Finset.sum_eq_single a₀]
        · have hall : ∀ i ∈ H, x i = extA a₀ i := fun i hi => by simp [extA, a₀, hi]
          have heq_eval : (restrictHalfspace h H (extA a₀)).eval x = h.eval x :=
            restrictHalfspace_eval h H (extA a₀) x hall
          rw [decide_eq_true hall, ite_eq_left_iff.mpr (fun hn => absurd rfl hn), one_mul, heq_eval]
        · intro a _ hne
          have hnot : ¬ ∀ i ∈ H, x i = extA a i := by
            intro hall; apply hne; funext ⟨i, hi⟩
            have := hall i hi; simpa [extA, a₀, hi] using this.symm
          rw [decide_eq_false hnot, ite_eq_right_iff.mpr (fun hn => absurd hn Bool.false_ne_true), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ a₀) hm
      rw [hpart_ind B, hpart_ind U, ← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hterm : ∀ a : H → Bool,
          |expectR B (fun x =>
              (if decide (∀ i ∈ H, x i = extA a i) = true then (1 : ℝ) else 0) *
                (if (restrictHalfspace h H (extA a)).eval x = true then 1 else 0)) -
            expectR U (fun x =>
              (if decide (∀ i ∈ H, x i = extA a i) = true then (1 : ℝ) else 0) *
                (if (restrictHalfspace h H (extA a)).eval x = true then 1 else 0))| ≤
          ((2 : ℝ) ^ H.card)⁻¹ *
            (5 * δ + (280 / δ ^ 4) * τ ^ 2 +
              (210 / δ ^ 4) *
                ∑ b : Fin (2 ^ t),
                  (∑ i ∈ Finset.univ.filter (fun i => h_part i = b), (w' i) ^ 2) ^ 2) := by
        intro a
        let ha := restrictHalfspace h H (extA a)
        have hfindep : ∀ x y : Fin n → Bool, (∀ i : Fin n, i ∉ H → x i = y i) →
            (if ha.eval x = true then (1 : ℝ) else 0) =
              if ha.eval y = true then (1 : ℝ) else 0 := by
          intro x y hxy
          have hlin : ha.linForm x = ha.linForm y := by
            unfold Halfspace.linForm
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [ha, restrictHalfspace]
            by_cases hi : i ∈ H
            · simp [hi]
            · simp [hi, hxy i hi]
          have he : ha.eval x = ha.eval y := by unfold Halfspace.eval; rw [hlin]
          rw [he]
        have hBcond := blockDist_cond_eq_of_injOn h_part H hinj
          (fun _ => mzBucketDist n 5) h1b (extA a)
          (fun x => if ha.eval x = true then (1 : ℝ) else 0) hfindep
        have hUcond :
            expectR U (fun x =>
              (if decide (∀ i ∈ H, x i = extA a i) = true then (1 : ℝ) else 0) *
                (if ha.eval x = true then (1 : ℝ) else 0)) =
            ((2 : ℝ) ^ H.card)⁻¹ * expectR U (fun x => if ha.eval x = true then (1 : ℝ) else 0) := by
          have h1u : ∀ _ : Fin (2 ^ t), KWiseIndep (unifDist (Fin n → Bool)) 1 :=
            fun _ => kWiseIndep_unif n 1
          have hc := blockDist_cond_eq_of_injOn h_part H hinj
            (fun _ => unifDist (Fin n → Bool)) h1u (extA a)
            (fun x => if ha.eval x = true then (1 : ℝ) else 0) hfindep
          have hcond_unif :
              condBucketsResampled h_part H (fun _ => unifDist (Fin n → Bool)) h1u (extA a) =
                fun _ => unifDist (Fin n → Bool) := funext fun b => by
            unfold condBucketsResampled
            split_ifs with hex
            · ext y; simp [condBucketResampled, unifDist]
            · rfl
          rw [hcond_unif, blockDist_unif] at hc
          exact hc
        rw [hBcond, hUcond, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h4c : ∀ b : Fin (2 ^ t),
            KWiseIndep (condBucketsResampled h_part H (fun _ => mzBucketDist n 5) h1b (extA a) b) 4 :=
          fun b => condBucketsResampled_kWiseIndep h_part H (fun _ => mzBucketDist n 5)
            (fun _ => mzBucketDist_isKWiseIndep n 5) (by decide) (extA a) b
        have hreg_a : IsRegularHalfspace ha τ := restrictHalfspace_regular_of_criticalIndex h τ (extA a)
        have hbound := blockDist_fools_regular_halfspace h_part
          (condBucketsResampled h_part H (fun _ => mzBucketDist n 5) h1b (extA a)) h4c ha hreg_a hδ
        rw [probEventR_eq_expectR, probEventR_eq_expectR] at hbound
        have hw_same : ha.w = hTail0.w := rfl
        have hsq_same : ha.sqNorm = hTail0.sqNorm := by unfold Halfspace.sqNorm; rw [hw_same]
        simpa [w', hw_same, hsq_same] using hbound
      calc
        ∑ a : H → Bool, _
            ≤ ∑ _a : H → Bool, ((2 : ℝ) ^ H.card)⁻¹ *
                (5 * δ + (280 / δ ^ 4) * τ ^ 2 +
                  (210 / δ ^ 4) *
                    ∑ b : Fin (2 ^ t),
                      (∑ i ∈ Finset.univ.filter (fun i => h_part i = b), (w' i) ^ 2) ^ 2) :=
              Finset.sum_le_sum fun a _ => hterm a
        _ = 5 * δ + (280 / δ ^ 4) * τ ^ 2 +
              (210 / δ ^ 4) *
                ∑ b : Fin (2 ^ t),
                  (∑ i ∈ Finset.univ.filter (fun i => h_part i = b), (w' i) ^ 2) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
              Finset.prod_const, Fintype.card_coe, nsmul_eq_mul]
            push_cast
            have hne : ((2 : ℝ) ^ H.card) ≠ 0 := by positivity
            field_simp
    have hpw : ∀ sHash : Fin (t * s) → Bool,
        |expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n 5)) ind -
          expectR (unifDist (Fin n → Bool)) ind| ≤
        (if decide (¬ Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H)) = true
          then (1 : ℝ) else 0) +
        (5 * δ + (280 / δ ^ 4) * τ ^ 2) +
        (210 / δ ^ 4) *
          ∑ b : Fin (2 ^ t),
            (∑ i ∈ Finset.univ.filter (fun i => linearBucketHash n s t sHash i = b), (w' i) ^ 2) ^ 2 := by
      intro sHash
      by_cases hinj : Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H)
      · have hnot : ¬ (¬ Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H)) := not_not.mpr hinj
        rw [decide_eq_false hnot, ite_eq_right_iff.mpr (fun hn => absurd hn Bool.false_ne_true), zero_add]
        exact hgood_bound sHash hinj
      · rw [decide_eq_true hinj, ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        have h1 := hdiff_le_one (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n 5))
        have hS_nn : 0 ≤ ∑ b : Fin (2 ^ t),
            (∑ i ∈ Finset.univ.filter (fun i => linearBucketHash n s t sHash i = b), (w' i) ^ 2) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2 : 0 ≤ 5 * δ + (280 / δ ^ 4) * τ ^ 2 := by positivity
        have h3 : 0 ≤ (210 / δ ^ 4) * ∑ b : Fin (2 ^ t),
            (∑ i ∈ Finset.univ.filter (fun i => linearBucketHash n s t sHash i = b), (w' i) ^ 2) ^ 2 :=
          mul_nonneg (by positivity) hS_nn
        linarith
    have hsq_exp := linearBucketHash_expected_bucket_sq (t := t) (le_two_pow_mzBitWidth n)
      (fun i => (w' i) ^ 2) (fun i => sq_nonneg _)
    have hreg_tail0 : IsRegularHalfspace hTail0 τ :=
      restrictHalfspace_regular_of_criticalIndex h τ (fun _ => false)
    have hsum_w4 : (∑ i : Fin n, ((w' i) ^ 2) ^ 2) + (1 / (2 : ℝ) ^ t) * (∑ i : Fin n, (w' i) ^ 2) ^ 2 ≤
        τ ^ 2 + 1 / (2 : ℝ) ^ t := by
      by_cases hW0 : hTail0.sqNorm = 0
      · have hw'0 : ∀ i : Fin n, w' i = 0 := fun i => by simp [w', hW0]
        simp_rw [hw'0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
          mul_zero, add_zero]
        positivity
      · have hW_nn : 0 ≤ hTail0.sqNorm := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hW_pos : 0 < hTail0.sqNorm := lt_of_le_of_ne hW_nn (Ne.symm hW0)
        have hw'_eq : ∀ i : Fin n, w' i = hTail0.w i / Real.sqrt hTail0.sqNorm := fun i => by
          simp [w', hW0]
        have hnorm : ∑ i : Fin n, (w' i) ^ 2 = 1 := by
          simp_rw [hw'_eq, div_pow, Real.sq_sqrt hW_nn, ← Finset.sum_div]
          exact div_self (ne_of_gt hW_pos)
        have hreg' : ∀ i : Fin n, (w' i) ^ 2 ≤ τ ^ 2 := fun i => by
          rw [hw'_eq, div_pow, Real.sq_sqrt hW_nn, div_le_iff₀ hW_pos]; exact hreg_tail0 i
        have h4le : ∑ i : Fin n, ((w' i) ^ 2) ^ 2 ≤ τ ^ 2 := by
          calc
            ∑ i : Fin n, ((w' i) ^ 2) ^ 2
                ≤ ∑ i : Fin n, τ ^ 2 * (w' i) ^ 2 := Finset.sum_le_sum fun i _ => by
                    rw [sq]; exact mul_le_mul_of_nonneg_right (hreg' i) (sq_nonneg _)
            _ = τ ^ 2 * ∑ i : Fin n, (w' i) ^ 2 := (Finset.mul_sum _ _ _).symm
            _ = τ ^ 2 := by rw [hnorm, mul_one]
        rw [hnorm, one_pow, mul_one]
        linarith
    have hni := linearBucketHash_not_injOn_prob_le (s := s) (t := t) (le_two_pow_mzBitWidth n) H
    have hni' : probEventR (unifDist (Fin (t * s) → Bool))
        (fun sHash => decide (¬ Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H))) ≤
        (K : ℝ) ^ 2 / (2 * (2 : ℝ) ^ t) := by
      have hHK : (H.card : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
        have : (H.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hH_le
        nlinarith
      refine le_trans (by convert hni) (div_le_div_of_nonneg_right hHK (by positivity))
    calc
      expectR (unifDist (Fin (t * s) → Bool)) _
          ≤ expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
              ((if decide (¬ Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H)) = true
                  then (1 : ℝ) else 0) + (5 * δ + (280 / δ ^ 4) * τ ^ 2)) +
                (210 / δ ^ 4) *
                  ∑ b : Fin (2 ^ t),
                    (∑ i ∈ Finset.univ.filter (fun i => linearBucketHash n s t sHash i = b), (w' i) ^ 2) ^ 2) :=
            expectR_mono _ hpw
      _ = probEventR (unifDist (Fin (t * s) → Bool))
            (fun sHash => decide (¬ Set.InjOn (linearBucketHash n s t sHash) (SetLike.coe H))) +
          (5 * δ + (280 / δ ^ 4) * τ ^ 2) +
          (210 / δ ^ 4) * expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
            ∑ b : Fin (2 ^ t),
              (∑ i ∈ Finset.univ.filter (fun i => linearBucketHash n s t sHash i = b), (w' i) ^ 2) ^ 2) := by
          rw [expectR_add, expectR_add, expectR_const, expectR_const_mul, probEventR_eq_expectR]
      _ ≤ (K : ℝ) ^ 2 / (2 * (2 : ℝ) ^ t) + (5 * δ + (280 / δ ^ 4) * τ ^ 2) +
          (210 / δ ^ 4) * (τ ^ 2 + 1 / (2 : ℝ) ^ t) := by
          have hmul := mul_le_mul_of_nonneg_left (le_trans hsq_exp hsum_w4)
            (by positivity : 0 ≤ (210 : ℝ) / δ ^ 4)
          linarith
      _ = (K : ℝ) ^ 2 / (2 * (2 : ℝ) ^ t) + 5 * δ + (490 / δ ^ 4) * τ ^ 2 +
          (210 / δ ^ 4) / (2 : ℝ) ^ t := by ring
      _ ≤ ε / 4 + ε / 6 + ε / 6 + ε / 6 := by
          have h5d : 5 * δ = ε / 6 := by dsimp only [δ]; ring
          linarith [hcoll_bound, hτ_bound, hL_bound]
      _ ≤ ε := by linarith

/-- **Unconditional Smooth-Test Fooling for `τ`-Regular Degree-`d` Polynomials
(`mz13_prg_fools_regular_poly_smooth`):**
For every `τ`-regular `p : MultilinearPoly n d`, every `SmoothTestFn ψ`, every `t : Nat`, and
every `k ≥ 4 * d`:
`|𝔼_{mzDist n t k}[ψ(p(X))] - 𝔼_U[ψ(p(U))]| ≤ 2 · ψ.C₄ · 9^d · (d · τ^2 + d^2 / 2^t) · Var(p)^2`. -/
theorem mz13_prg_fools_regular_poly_smooth {n d t k : Nat} (hk : 4 * d ≤ k)
    (p : MultilinearPoly n d) {τ : ℝ} (hreg : IsRegularPoly p τ) (ψ : SmoothTestFn) :
    |expectR (mzDist n t k) (fun x => ψ.f (p.eval x)) -
      expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (p.eval x))| ≤
      2 * ψ.C₄ * (9 : ℝ) ^ d * ((d : ℝ) * τ ^ 2 + (d : ℝ) ^ 2 / (2 : ℝ) ^ t) * p.variance ^ 2 := by
  let s := mzBitWidth n
  let h4d : ∀ _ : Fin (2 ^ t), KWiseIndep (mzBucketDist n k) (4 * d) := fun _ =>
    kWiseIndep_mono (mzBucketDist_isKWiseIndep n k) hk
  rw [expectR_mzDist_eq_avg_blockDist]
  have hsub_avg :
      expectR (unifDist (Fin (t * s) → Bool))
          (fun sHash => expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n k))
            (fun x => ψ.f (p.eval x))) -
        expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (p.eval x)) =
      expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
        expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n k))
            (fun x => ψ.f (p.eval x)) -
          expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (p.eval x))) := by
    rw [expectR_sub, expectR_const]
  rw [hsub_avg]
  have habs_le :
      |expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
        expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n k))
            (fun x => ψ.f (p.eval x)) -
          expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (p.eval x)))| ≤
      expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
        |expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n k))
            (fun x => ψ.f (p.eval x)) -
          expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (p.eval x))|) := by
    unfold expectR
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun sHash _ => ?_)
    rw [abs_mul, abs_of_nonneg (Rat.cast_nonneg.mpr ((unifDist _).nonneg sHash))]
  have hpw : ∀ sHash : Fin (t * s) → Bool,
      |expectR (blockDist (linearBucketHash n s t sHash) (fun _ => mzBucketDist n k))
          (fun x => ψ.f (p.eval x)) -
        expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (p.eval x))| ≤
      (2 * ψ.C₄ * (9 : ℝ) ^ d) *
        ∑ b : Fin (2 ^ t),
          (∑ i ∈ Finset.univ.filter (fun i => linearBucketHash n s t sHash i = b), p.influence i) ^ 2 :=
    fun sHash => lindeberg_block_poly_degree_d (linearBucketHash n s t sHash)
      (fun _ => mzBucketDist n k) h4d p ψ
  have hsq_exp := linearBucketHash_expected_bucket_sq (t := t) (le_two_pow_mzBitWidth n)
    p.influence p.influence_nonneg
  have hsum_inf2 : ∑ i : Fin n, (p.influence i) ^ 2 ≤ (d : ℝ) * τ ^ 2 * p.variance ^ 2 := by
    have h := sum_influence_sq_le_of_regular hreg
    linarith [show τ ^ 2 * (d : ℝ) * p.variance ^ 2 = (d : ℝ) * τ ^ 2 * p.variance ^ 2 by ring]
  have htot_sq : (∑ i : Fin n, p.influence i) ^ 2 ≤ (d : ℝ) ^ 2 * p.variance ^ 2 := by
    have h1 := p.totalInfluence_le_deg_mul_variance
    have hnn := p.totalInfluence_nonneg
    unfold MultilinearPoly.totalInfluence at h1 hnn
    have h2 : (∑ i : Fin n, p.influence i) ^ 2 ≤ ((d : ℝ) * p.variance) ^ 2 := by
      nlinarith
    linarith [show ((d : ℝ) * p.variance) ^ 2 = (d : ℝ) ^ 2 * p.variance ^ 2 by ring]
  have hcoeff_nn : 0 ≤ 2 * ψ.C₄ * (9 : ℝ) ^ d := by
    have := ψ.C₄_nonneg; positivity
  calc
    |expectR (unifDist (Fin (t * s) → Bool)) _|
        ≤ expectR (unifDist (Fin (t * s) → Bool)) (fun sHash =>
            (2 * ψ.C₄ * (9 : ℝ) ^ d) *
              ∑ b : Fin (2 ^ t),
                (∑ i ∈ Finset.univ.filter (fun i => linearBucketHash n s t sHash i = b), p.influence i) ^ 2) :=
          le_trans habs_le (expectR_mono _ hpw)
    _ = (2 * ψ.C₄ * (9 : ℝ) ^ d) * expectR (unifDist (Fin (t * s) → Bool)) _ := expectR_const_mul _ _ _
    _ ≤ (2 * ψ.C₄ * (9 : ℝ) ^ d) *
          ((∑ i : Fin n, (p.influence i) ^ 2) + (1 / (2 : ℝ) ^ t) * (∑ i : Fin n, p.influence i) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_exp hcoeff_nn
    _ ≤ (2 * ψ.C₄ * (9 : ℝ) ^ d) *
          ((d : ℝ) * τ ^ 2 * p.variance ^ 2 + (1 / (2 : ℝ) ^ t) * ((d : ℝ) ^ 2 * p.variance ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
          exact add_le_add hsum_inf2 (mul_le_mul_of_nonneg_left htot_sq (by positivity))
    _ = 2 * ψ.C₄ * (9 : ℝ) ^ d * ((d : ℝ) * τ ^ 2 + (d : ℝ) ^ 2 / (2 : ℝ) ^ t) * p.variance ^ 2 := by
          ring

/-- **Meka–Zuckerman PRG Fools `τ`-Regular Degree-`d` PTFs (`mz13_prg_fools_regular_ptfs`):**
Combines `mz13_prg_fools_regular_poly_smooth` with `smooth_sandwich_ptf_fooling`: for every
`τ`-regular degree-`d` PTF `f`, `k ≥ 4 * d`, smoothing width `δ > 0`, and uniform
anti-concentration bound `errA` on `[f.θ - δ, f.θ]` and `[f.θ, f.θ + δ]`:
`|Pr_{mzDist n t k}[f] - Pr_U[f]| ≤ (70 / δ^4) * 9^d * (d * τ^2 + d^2 / 2^t) * Var(f.p)^2 + errA`. -/
theorem mz13_prg_fools_regular_ptfs {n d t k : Nat} (hk : 4 * d ≤ k)
    (f : PTF n d) {τ δ errA : ℝ} (hreg : IsRegularPoly f.p τ) (hδ : 0 < δ)
    (ha1 : letI := Classical.decPred (fun x : Fin n → Bool =>
        f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)
      probEventR (unifDist (Fin n → Bool))
        (fun x => decide (f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)) ≤ errA)
    (ha2 : letI := Classical.decPred (fun x : Fin n → Bool =>
        f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)
      probEventR (unifDist (Fin n → Bool))
        (fun x => decide (f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)) ≤ errA) :
    |probEventR (mzDist n t k) f.eval - probEventR (unifDist (Fin n → Bool)) f.eval| ≤
      (70 / δ ^ 4) * (9 : ℝ) ^ d * ((d : ℝ) * τ ^ 2 + (d : ℝ) ^ 2 / (2 : ℝ) ^ t) *
        f.p.variance ^ 2 + errA := by
  have hsm : ∀ a : ℝ,
      |expectR (mzDist n t k) (fun x => (smoothStepTest (a := a) hδ).f (f.p.eval x)) -
        expectR (unifDist (Fin n → Bool)) (fun x => (smoothStepTest (a := a) hδ).f (f.p.eval x))| ≤
      (70 / δ ^ 4) * (9 : ℝ) ^ d * ((d : ℝ) * τ ^ 2 + (d : ℝ) ^ 2 / (2 : ℝ) ^ t) *
        f.p.variance ^ 2 := fun a => by
    have h := mz13_prg_fools_regular_poly_smooth (t := t) hk f.p hreg (smoothStepTest (a := a) hδ)
    refine le_trans h ?_
    change 2 * (35 / δ ^ 4) * (9 : ℝ) ^ d * ((d : ℝ) * τ ^ 2 + (d : ℝ) ^ 2 / (2 : ℝ) ^ t) *
        f.p.variance ^ 2 ≤ _
    have : 2 * (35 / δ ^ 4) = 70 / δ ^ 4 := by ring
    rw [this]
  exact smooth_sandwich_ptf_fooling (mzDist n t k) f hδ (hsm (f.θ - δ)) (hsm f.θ) ha1 ha2

/-- **Carbery–Wright Instantiation of `mz13_prg_fools_regular_ptfs`:**
Assuming an explicit Carbery–Wright anti-concentration modulus
`∀ a (η > 0), Pr_U[f.p(x) ∈ [a, a + η^d · √Var(f.p)]] ≤ C_cw · d · η` on a `τ`-regular
degree-`d` PTF `f` (`1 ≤ d`, `0 < Var(f.p)`), explicit `(τ, t)` with `k = 4 * d` yield
`|Pr_{mzDist n t (4 * d)}[f] - Pr_U[f]| ≤ ε`. -/
theorem mz13_prg_fools_regular_ptfs_carbery_wright {n d : Nat} (hd : 1 ≤ d) (f : PTF n d)
    (hvar : 0 < f.p.variance) {C_cw ε τ : ℝ} (hC : 0 < C_cw) (hε : 0 < ε)
    (hcw : ∀ (a : ℝ) {η : ℝ}, 0 < η →
      letI := Classical.decPred (fun x : Fin n → Bool =>
        a ≤ f.p.eval x ∧ f.p.eval x ≤ a + η ^ d * Real.sqrt f.p.variance)
      probEventR (unifDist (Fin n → Bool))
        (fun x => decide (a ≤ f.p.eval x ∧ f.p.eval x ≤ a + η ^ d * Real.sqrt f.p.variance)) ≤
        C_cw * (d : ℝ) * η)
    (hreg : IsRegularPoly f.p τ)
    (hτ : let η := ε / (2 * C_cw * (d : ℝ))
      (70 / (η ^ d) ^ 4) * (9 : ℝ) ^ d * (d : ℝ) * τ ^ 2 ≤ ε / 4)
    {t : Nat}
    (ht : let η := ε / (2 * C_cw * (d : ℝ))
      (70 / (η ^ d) ^ 4) * (9 : ℝ) ^ d * (d : ℝ) ^ 2 / (2 : ℝ) ^ t ≤ ε / 4) :
    |probEventR (mzDist n t (4 * d)) f.eval - probEventR (unifDist (Fin n → Bool)) f.eval| ≤ ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let η : ℝ := ε / (2 * C_cw * (d : ℝ))
  have hη : 0 < η := by dsimp only [η]; positivity
  let δ : ℝ := η ^ d * Real.sqrt f.p.variance
  have hsq_pos : 0 < Real.sqrt f.p.variance := Real.sqrt_pos.mpr hvar
  have hδ : 0 < δ := mul_pos (pow_pos hη d) hsq_pos
  have ha1 : letI := Classical.decPred (fun x : Fin n → Bool =>
        f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)
      probEventR (unifDist (Fin n → Bool))
        (fun x => decide (f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)) ≤ ε / 2 := by
    have h := hcw (f.θ - δ) hη
    have hbound : C_cw * (d : ℝ) * η = ε / 2 := by dsimp only [η]; field_simp
    rw [hbound] at h
    convert h using 2
    funext x
    have hsub : f.θ - δ + η ^ d * Real.sqrt f.p.variance = f.θ := by dsimp only [δ]; ring
    simp only [hsub]
    congr 1
  have ha2 : letI := Classical.decPred (fun x : Fin n → Bool =>
        f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)
      probEventR (unifDist (Fin n → Bool))
        (fun x => decide (f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)) ≤ ε / 2 := by
    have h := hcw f.θ hη
    have hbound : C_cw * (d : ℝ) * η = ε / 2 := by dsimp only [η]; field_simp
    rw [hbound] at h
    exact h
  have hmain := mz13_prg_fools_regular_ptfs (t := t) (k := 4 * d) le_rfl f hreg hδ ha1 ha2
  have hδ4 : δ ^ 4 = (η ^ d) ^ 4 * f.p.variance ^ 2 := by
    dsimp only [δ]
    rw [mul_pow]
    have hsq4 : (Real.sqrt f.p.variance) ^ 4 = f.p.variance ^ 2 := by
      have := Real.sq_sqrt (le_of_lt hvar)
      calc
        (Real.sqrt f.p.variance) ^ 4 = ((Real.sqrt f.p.variance) ^ 2) ^ 2 := by ring
        _ = f.p.variance ^ 2 := by rw [this]
    rw [hsq4]
  have hcancel : (70 / δ ^ 4) * (9 : ℝ) ^ d * ((d : ℝ) * τ ^ 2 + (d : ℝ) ^ 2 / (2 : ℝ) ^ t) *
      f.p.variance ^ 2 =
      (70 / (η ^ d) ^ 4) * (9 : ℝ) ^ d * (d : ℝ) * τ ^ 2 +
        (70 / (η ^ d) ^ 4) * (9 : ℝ) ^ d * (d : ℝ) ^ 2 / (2 : ℝ) ^ t := by
    rw [hδ4]
    have hvne : f.p.variance ^ 2 ≠ 0 := by positivity
    have hηne : (η ^ d) ^ 4 ≠ 0 := by positivity
    field_simp
  rw [hcancel] at hmain
  linarith

end HeadlineFoolingTheorems

/-! ## Section 5: Concrete Non-Vacuity (`MAJ_n`) & Sharpness (`2`-Wise / `3`-Wise Counterexamples) -/

section NonVacuityAndSharpness

/-- The `n`-bit Majority halfspace `MAJ_n(x) = [∑_{i : Fin n} pm(x_i) ≥ 0]`. -/
def majorityHalfspace (n : Nat) : Halfspace n where
  w _ := 1
  θ := 0

/-- `MAJ_n` is `(1 / √n)`-regular for every `1 ≤ n`. -/
theorem majorityHalfspace_isRegular {n : Nat} (hn : 1 ≤ n) :
    IsRegularHalfspace (majorityHalfspace n) (1 / Real.sqrt n) := by
  intro i
  unfold majorityHalfspace Halfspace.sqNorm
  dsimp only
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  rw [div_mul_cancel₀ _ hne]

/-- Non-vacuity witness: `mzPRG n (mzHalfspaceHashBits ε) 5` unconditionally `ε`-fools `MAJ_n`. -/
theorem mz13_prg_fools_majority (n : Nat) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |probEventR (mzDist n (mzHalfspaceHashBits ε) 5) (majorityHalfspace n).eval -
      probEventR (unifDist (Fin n → Bool)) (majorityHalfspace n).eval| ≤ ε :=
  mz13_prg_fools_halfspaces n hε0 hε1 (majorityHalfspace n)

/-- Boolean XOR-parity of a bit vector `x : Fin n → Bool`. -/
def bitParity {n : Nat} (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i)) false

/-- Flipping coordinate `i₀` negates `bitParity x`. -/
theorem bitParity_flip {n : Nat} (x : Fin n → Bool) (i₀ : Fin n) :
    bitParity (Function.update x i₀ (!(x i₀))) = !(bitParity x) := by
  unfold bitParity
  have hfn : ∀ i : Fin n,
      Function.update x i₀ (!(x i₀)) i = if i = i₀ then xor (x i) true else x i := fun i => by
    by_cases h : i = i₀
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  simp_rw [hfn]
  rw [foldl_xor_flip_mem (List.nodup_finRange n) (List.mem_finRange i₀) x true false, Bool.xor_true]

/-- Number of odd-parity strings in `Fin n → Bool` is `2 ^ (n - 1)` for `1 ≤ n`. -/
theorem card_oddParity {n : Nat} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun x : Fin n → Bool => bitParity x = true)).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e : ({i : Fin n // i ≠ i₀} → Bool) ≃ {x : Fin n → Bool // bitParity x = true} :=
    { toFun := fun y =>
        let base : Fin n → Bool := fun i => if h : i = i₀ then false else y ⟨i, h⟩
        let b₀ : Bool := !(bitParity base)
        ⟨Function.update base i₀ b₀, by
          cases hb : bitParity base
          · dsimp only [b₀]; rw [hb]
            change bitParity (Function.update base i₀ true) = true
            have h1 : Function.update base i₀ true = Function.update base i₀ (!(base i₀)) := by
              simp [base]
            rw [h1, bitParity_flip, hb]; rfl
          · dsimp only [b₀]; rw [hb]
            change bitParity (Function.update base i₀ false) = true
            have hupd : Function.update base i₀ false = base := by
              funext j
              by_cases h : j = i₀
              · subst h; simp [base]
              · exact Function.update_of_ne h _ _
            rw [hupd, hb]⟩
      invFun := fun x i => x.1 i.1
      left_inv := fun y => by
        funext ⟨i, hi⟩; simp [Function.update_of_ne hi, hi]
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        funext j
        by_cases h : j = i₀
        · subst h
          simp only [Function.update_self]
          set base : Fin n → Bool := fun i => if h : i = i₀ then false else x i
          cases hxj : x i₀
          · have hbase_eq : base = x := by
              funext i
              by_cases hi : i = i₀
              · subst hi; simp [base, hxj]
              · simp [base, hi]
            rw [hbase_eq, hx]; rfl
          · have hbase_eq : base = Function.update x i₀ (!(x i₀)) := by
              funext i
              by_cases hi : i = i₀
              · subst hi; simp [base, hxj]
              · simp [base, hi, Function.update_of_ne hi]
            rw [hbase_eq, bitParity_flip, hx]; rfl
        · simp [Function.update_of_ne h, h] }
  rw [show (Finset.univ.filter (fun x : Fin n → Bool => bitParity x = true)).card =
      Fintype.card {x : Fin n → Bool // bitParity x = true} from (Fintype.card_subtype _).symm,
    ← Fintype.card_congr e]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ]
  have hsub : Fintype.card {i : Fin n // i ≠ i₀} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {i : Fin n // i = i₀} = 1 := Fintype.card_unique
    omega
  rw [hsub]

/-- Uniform distribution over odd-parity strings `{x : Fin n → Bool | bitParity x = true}`
(`1 ≤ n`). -/
def oddParityDist (n : Nat) (hn : 1 ≤ n) : FinDist (Fin n → Bool) where
  p x := if bitParity x = true then (1 : ℚ) / (2 : ℚ) ^ (n - 1) else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    rw [← Finset.sum_filter, Finset.sum_const, card_oddParity hn, nsmul_eq_mul]
    push_cast
    have hne : (2 : ℚ) ^ (n - 1) ≠ 0 := by positivity
    field_simp

/-- **Exact `(n - 1)`-Wise Independence of `oddParityDist n`:**
For every `1 ≤ n`, `oddParityDist n hn` is `(n - 1)`-wise independent. -/
theorem oddParityDist_kWiseIndep {n : Nat} (hn : 1 ≤ n) :
    KWiseIndep (oddParityDist n hn) (n - 1) := by
  intro S hS a
  have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let Rem : Finset (Fin n) := Finset.univ \ insert i₀ S
  have hRem_card : Rem.card = n - 1 - S.card := by
    have hsub : insert i₀ S ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hi₀]
    omega
  let e : (Rem → Bool) ≃
      {x : Fin n → Bool // bitParity x = true ∧ ∀ i ∈ S, x i = a i} :=
    { toFun := fun y =>
        let base : Fin n → Bool := fun i =>
          if hi : i ∈ S then a i
          else if h0 : i = i₀ then false
          else y ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp only [Finset.mem_insert, not_or]; exact ⟨h0, hi⟩⟩⟩
        let b₀ : Bool := !(bitParity base)
        ⟨Function.update base i₀ b₀, ⟨by
          cases hb : bitParity base
          · dsimp only [b₀]; rw [hb]
            change bitParity (Function.update base i₀ true) = true
            have h1 : Function.update base i₀ true = Function.update base i₀ (!(base i₀)) := by
              simp [base, hi₀]
            rw [h1, bitParity_flip, hb]; rfl
          · dsimp only [b₀]; rw [hb]
            change bitParity (Function.update base i₀ false) = true
            have hupd : Function.update base i₀ false = base := by
              funext j
              by_cases h : j = i₀
              · subst h; simp [base, hi₀]
              · exact Function.update_of_ne h _ _
            rw [hupd, hb],
          fun i hi => by
            have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
            rw [Function.update_of_ne hne]
            simp [base, hi]⟩⟩
      invFun := fun x i => x.1 i.1
      left_inv := fun y => by
        funext ⟨i, hi⟩
        have hnin : i ∉ insert i₀ S := (Finset.mem_sdiff.mp hi).2
        have hne : i ≠ i₀ := fun heq => hnin (Finset.mem_insert_self i₀ S |> fun h => heq ▸ h)
        have hniS : i ∉ S := fun hm => hnin (Finset.mem_insert_of_mem hm)
        simp [Function.update_of_ne hne, hne, hniS]
      right_inv := fun ⟨x, hxP, hxS⟩ => by
        apply Subtype.ext
        funext j
        by_cases hj : j = i₀
        · subst hj
          simp only [Function.update_self]
          set base : Fin n → Bool := fun i =>
            if hi : i ∈ S then a i
            else if h0 : i = j then false
            else x i
          cases hxj : x j
          · have hbase_eq : base = x := by
              funext i
              by_cases hi : i ∈ S
              · simp [base, hi, hxS i hi]
              · by_cases h0 : i = j
                · subst h0; simp [base, hi, hxj]
                · simp [base, hi, h0]
            rw [hbase_eq, hxP]; rfl
          · have hbase_eq : base = Function.update x j (!(x j)) := by
              funext i
              by_cases hi : i ∈ S
              · have hne : i ≠ j := fun heq => hi₀ (heq ▸ hi)
                simp [base, hi, hxS i hi, Function.update_of_ne hne]
              · by_cases h0 : i = j
                · subst h0; simp [base, hi, hxj]
                · simp [base, hi, h0, Function.update_of_ne h0]
            rw [hbase_eq, bitParity_flip, hxP]; rfl
        · dsimp only
          rw [Function.update_of_ne hj]
          by_cases hi : j ∈ S
          · simp [hi, hxS j hi]
          · simp [hi, hj] }
  unfold probEvent oddParityDist
  dsimp only
  have hite : ∀ x : Fin n → Bool,
      (if decide (∀ i ∈ S, x i = a i) = true then
        if bitParity x = true then (1 : ℚ) / (2 : ℚ) ^ (n - 1) else 0
      else 0) =
      if bitParity x = true ∧ ∀ i ∈ S, x i = a i then (1 : ℚ) / (2 : ℚ) ^ (n - 1) else 0 := by
    intro x
    by_cases h1 : ∀ i ∈ S, x i = a i <;> by_cases h2 : bitParity x = true <;> simp [h1, h2]
  simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun x : Fin n → Bool =>
      bitParity x = true ∧ ∀ i ∈ S, x i = a i)).card = 2 ^ (n - 1 - S.card) := by
    rw [show (Finset.univ.filter (fun x : Fin n → Bool =>
        bitParity x = true ∧ ∀ i ∈ S, x i = a i)).card =
        Fintype.card {x : Fin n → Bool // bitParity x = true ∧ ∀ i ∈ S, x i = a i} from
      (Fintype.card_subtype _).symm, ← Fintype.card_congr e]
    simp [Fintype.card_pi, hRem_card]
  rw [hcard]
  have hpow : (2 : ℚ) ^ (n - 1) = (2 : ℚ) ^ (n - 1 - S.card) * (2 : ℚ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hS]
  push_cast
  rw [hpow]
  have h1 : (2 : ℚ) ^ (n - 1 - S.card) ≠ 0 := by positivity
  have h2 : (2 : ℚ) ^ S.card ≠ 0 := by positivity
  field_simp

private def fin3BoolEquiv : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) where
  toFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private def fin4BoolEquiv : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) where
  toFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2.1
    | ⟨3, _⟩ => p.2.2.2
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

/-- **Sharpness — `2`-Wise Independence Fails to Fool Halfspaces (`twoWise_fails_to_fool_halfspaces`):**
On `n = 3`, `oddParityDist 3` is `2`-wise independent yet `MAJ_3` distinguishes it from uniform
with bias exactly `1 / 4` (`1 / 4` vs. `1 / 2`). -/
theorem twoWise_fails_to_fool_halfspaces :
    ∃ D : FinDist (Fin 3 → Bool), KWiseIndep D 2 ∧
      |probEventR D (majorityHalfspace 3).eval -
        probEventR (unifDist (Fin 3 → Bool)) (majorityHalfspace 3).eval| = 1 / 4 := by
  refine ⟨oddParityDist 3 (by decide), oddParityDist_kWiseIndep (n := 3) (by decide), ?_⟩
  have hmaj_eval : ∀ x : Fin 3 → Bool,
      (majorityHalfspace 3).eval x =
        decide ((0 : ℝ) ≤ pm (x 0) + pm (x 1) + pm (x 2)) := fun x => by
    unfold Halfspace.eval Halfspace.linForm majorityHalfspace
    dsimp only
    rw [Fin.sum_univ_three]
    simp [one_mul]
  have hmaj_dec : ∀ x : Fin 3 → Bool,
      (majorityHalfspace 3).eval x =
        ((x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) := fun x => by
    rw [hmaj_eval]
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> norm_num [pm]
  have hmaj_fn : (majorityHalfspace 3).eval =
      fun x => ((x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) := funext hmaj_dec
  have hD : probEvent (oddParityDist 3 (by decide)) (majorityHalfspace 3).eval = 1 / 4 := by
    rw [hmaj_fn]
    unfold probEvent
    rw [← Equiv.sum_comp fin3BoolEquiv]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, fin3BoolEquiv, Equiv.coe_fn_mk,
      oddParityDist, bitParity, List.finRange]
    norm_num
  have hU : probEvent (unifDist (Fin 3 → Bool)) (majorityHalfspace 3).eval = 1 / 2 := by
    rw [hmaj_fn]
    unfold probEvent
    rw [← Equiv.sum_comp fin3BoolEquiv]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, fin3BoolEquiv, Equiv.coe_fn_mk,
      unifDist, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  unfold probEventR
  rw [hD, hU]
  norm_num

/-- Explicit degree-2 PTF on `n = 3` variables: `[pm(x_0) * pm(x_1) - pm(x_2) ≥ 1]`. -/
def deg2Counterexample3 : PTF 3 2 where
  p :=
    { coeff := fun S =>
        if S = ({0, 1} : Finset (Fin 3)) then 1
        else if S = ({2} : Finset (Fin 3)) then -1
        else 0
      deg_le := fun S hS => by
        split_ifs with h1 h2
        · subst h1; exfalso; revert hS; decide
        · subst h2; exfalso; revert hS; decide
        · rfl }
  θ := 1

/-- **Sharpness — `2`-Wise Independence Fails to Fool Degree-2 PTFs (`twoWise_fails_to_fool_degree2_ptf`):**
On `n = 3`, `oddParityDist 3` is `2`-wise independent yet `deg2Counterexample3` distinguishes it
from uniform with bias exactly `1 / 4` (`0` vs. `1 / 4`). -/
theorem twoWise_fails_to_fool_degree2_ptf :
    ∃ D : FinDist (Fin 3 → Bool), KWiseIndep D 2 ∧
      |probEventR D deg2Counterexample3.eval -
        probEventR (unifDist (Fin 3 → Bool)) deg2Counterexample3.eval| = 1 / 4 := by
  refine ⟨oddParityDist 3 (by decide), oddParityDist_kWiseIndep (n := 3) (by decide), ?_⟩
  have heval_p : ∀ x : Fin 3 → Bool,
      deg2Counterexample3.p.eval x = pm (x 0) * pm (x 1) - pm (x 2) := fun x => by
    unfold MultilinearPoly.eval deg2Counterexample3
    dsimp only
    let S1 : Finset (Fin 3) := {0, 1}
    let S2 : Finset (Fin 3) := {2}
    have hne : S1 ≠ S2 := by decide
    have hsplit : (∑ S : Finset (Fin 3),
        (if S = S1 then (1 : ℝ) else if S = S2 then -1 else 0) * chi S x) =
        1 * chi S1 x + (-1) * chi S2 x := by
      rw [Finset.sum_eq_add S1 S2 hne (fun S _ ⟨h1, h2⟩ => by simp [h1, h2])
        (fun h => absurd (Finset.mem_univ S1) h) (fun h => absurd (Finset.mem_univ S2) h)]
      simp [hne.symm]
    rw [hsplit]
    have hc1 : chi S1 x = pm (x 0) * pm (x 1) := by
      unfold chi S1
      rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    have hc2 : chi S2 x = pm (x 2) := by
      unfold chi S2
      rw [Finset.prod_singleton]
    rw [hc1, hc2]; ring
  have hdec : ∀ x : Fin 3 → Bool,
      deg2Counterexample3.eval x = ((x 0 == x 1) && !(x 2)) := fun x => by
    unfold PTF.eval
    rw [heval_p]
    dsimp only [deg2Counterexample3]
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> norm_num [pm]
  have hdec_fn : deg2Counterexample3.eval = fun x => ((x 0 == x 1) && !(x 2)) := funext hdec
  have hD : probEvent (oddParityDist 3 (by decide)) deg2Counterexample3.eval = 0 := by
    rw [hdec_fn]
    unfold probEvent
    rw [← Equiv.sum_comp fin3BoolEquiv]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, fin3BoolEquiv, Equiv.coe_fn_mk,
      oddParityDist, bitParity, List.finRange]
    norm_num
  have hU : probEvent (unifDist (Fin 3 → Bool)) deg2Counterexample3.eval = 1 / 4 := by
    rw [hdec_fn]
    unfold probEvent
    rw [← Equiv.sum_comp fin3BoolEquiv]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, fin3BoolEquiv, Equiv.coe_fn_mk,
      unifDist, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  unfold probEventR
  rw [hD, hU]
  norm_num

/-- Explicit degree-2 PTF on `n = 4` variables: `[pm(x_0) * pm(x_1) + pm(x_2) * pm(x_3) ≥ 1]`. -/
def deg2Counterexample4 : PTF 4 2 where
  p :=
    { coeff := fun S =>
        if S = ({0, 1} : Finset (Fin 4)) then 1
        else if S = ({2, 3} : Finset (Fin 4)) then 1
        else 0
      deg_le := fun S hS => by
        split_ifs with h1 h2
        · subst h1; exfalso; revert hS; decide
        · subst h2; exfalso; revert hS; decide
        · rfl }
  θ := 1

/-- **Sharpness — `3`-Wise Independence Fails to Fool Degree-2 PTFs (`threeWise_fails_to_fool_degree2_ptf`):**
On `n = 4`, `oddParityDist 4` is `3`-wise independent yet `deg2Counterexample4` distinguishes it
from uniform with bias exactly `1 / 4` (`0` vs. `1 / 4`). -/
theorem threeWise_fails_to_fool_degree2_ptf :
    ∃ D : FinDist (Fin 4 → Bool), KWiseIndep D 3 ∧
      |probEventR D deg2Counterexample4.eval -
        probEventR (unifDist (Fin 4 → Bool)) deg2Counterexample4.eval| = 1 / 4 := by
  refine ⟨oddParityDist 4 (by decide), oddParityDist_kWiseIndep (n := 4) (by decide), ?_⟩
  have heval_p : ∀ x : Fin 4 → Bool,
      deg2Counterexample4.p.eval x = pm (x 0) * pm (x 1) + pm (x 2) * pm (x 3) := fun x => by
    unfold MultilinearPoly.eval deg2Counterexample4
    dsimp only
    let S1 : Finset (Fin 4) := {0, 1}
    let S2 : Finset (Fin 4) := {2, 3}
    have hne : S1 ≠ S2 := by decide
    have hsplit : (∑ S : Finset (Fin 4),
        (if S = S1 then (1 : ℝ) else if S = S2 then 1 else 0) * chi S x) =
        1 * chi S1 x + 1 * chi S2 x := by
      rw [Finset.sum_eq_add S1 S2 hne (fun S _ ⟨h1, h2⟩ => by simp [h1, h2])
        (fun h => absurd (Finset.mem_univ S1) h) (fun h => absurd (Finset.mem_univ S2) h)]
      simp [hne.symm]
    rw [hsplit]
    have hc1 : chi S1 x = pm (x 0) * pm (x 1) := by
      unfold chi S1
      rw [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]
    have hc2 : chi S2 x = pm (x 2) * pm (x 3) := by
      unfold chi S2
      rw [Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
    rw [hc1, hc2]; ring
  have hdec : ∀ x : Fin 4 → Bool,
      deg2Counterexample4.eval x = ((x 0 == x 1) && (x 2 == x 3)) := fun x => by
    unfold PTF.eval
    rw [heval_p]
    dsimp only [deg2Counterexample4]
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> norm_num [pm]
  have hdec_fn : deg2Counterexample4.eval = fun x => ((x 0 == x 1) && (x 2 == x 3)) := funext hdec
  have hD : probEvent (oddParityDist 4 (by decide)) deg2Counterexample4.eval = 0 := by
    rw [hdec_fn]
    unfold probEvent
    rw [← Equiv.sum_comp fin4BoolEquiv]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, fin4BoolEquiv, Equiv.coe_fn_mk,
      oddParityDist, bitParity, List.finRange]
    norm_num
  have hU : probEvent (unifDist (Fin 4 → Bool)) deg2Counterexample4.eval = 1 / 4 := by
    rw [hdec_fn]
    unfold probEvent
    rw [← Equiv.sum_comp fin4BoolEquiv]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, fin4BoolEquiv, Equiv.coe_fn_mk,
      unifDist, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  unfold probEventR
  rw [hD, hU]
  norm_num

end NonVacuityAndSharpness

end PNP.MZ13PRGForPTFTheorem
