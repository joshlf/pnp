/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# O'Donnell–Servedio (2007) Monotone Decision Tree Influence Core

This module establishes the foundational Boolean Fourier analysis, coordinate and total influence
identities, finite Boolean decision tree model, and the landmark total-influence upper bounds of
Ryan O'Donnell and Rocco A. Servedio, *"Learning Monotone Decision Trees in Polynomial Time"*,
*SIAM Journal on Computing* 37(3):827–844 (2007), `doi:10.1137/060669309` (preliminary
*CCC 2006*, pp. 213–225, `doi:10.1109/ccc.2006.25`).

## Main Results

1. **Exact Boolean Fourier Analysis (`BoolInput n → ℝ`):**
   - Orthonormality of Walsh–Fourier characters `chi S x = ∏ i ∈ S, boolToPM (x i)`
     (`chi_orthonormal`), exact Fourier inversion (`fourier_inversion`), Plancherel (`plancherel`),
     Parseval (`parseval`, `parseval_bool`), and variance decomposition (`variance_eq_sum_nonempty`,
     `variance_sgnFn_eq`).
2. **Coordinate & Total Influence Identities:**
   - Exact Fourier formulas `coordInf_eq_fourier` (`Inf_i(f) = ∑_{S ∋ i} f̂(S)²`) and
     `totalInf_eq_fourier` (`I(f) = ∑_S |S| f̂(S)²`), Poincaré inequality (`poincare_inequality`),
     and the exact monotone identity `Inf_i(f) = f̂({i})` (`coordInf_eq_fourier_singleton_of_monotone`,
     `totalInf_eq_sum_deg1_of_monotone`).
3. **Boolean Decision Trees (`DecTree n`), Simplification, and Entropy Depth Bound:**
   - Structural restriction `restrictTree` and irredundant simplification `simplify` eliminating
     repeated queries along root-to-leaf paths without increasing `leafSize`, `depth`, `avgDepth`,
     or variable reveal probabilities `revealProb`.
   - General influence bounds `dt_influence_le_avgDepth` (`I(T) ≤ avgDepth T ≤ depth T`) and the
     AM-GM entropy bound `dt_avgDepth_le_log2_leafSize` (`avgDepth T ≤ log₂ (leafSize T)`).
4. **O'Donnell–Servedio Total-Influence Bounds for Monotone Decision Trees:**
   - Exact `4 p (1 - p) = 2 p₀(1 - p₀) + 2 p₁(1 - p₁) + (p₁ - p₀)²` three-term Cauchy–Schwarz
     induction proving `I(T) ≤ 2 √(p (1 - p) · leafSize T) ≤ √(leafSize T)`
     (`os07_monotone_dt_influence_le_two_sqrt_var_size`,
     `os07_monotone_dt_influence_le_sqrt_size`).
   - Exact path-bias martingale identity (`unifExpect_pathBias_sq_eq_avgDepth`) and Cauchy–Schwarz
     proving the sharper O'Donnell–Servedio bound
     `I(T) ≤ 2 √(p (1 - p) · avgDepth T) ≤ √(avgDepth T) ≤ √(log₂ (leafSize T))`
     (`os07_monotone_dt_influence_le_two_sqrt_var_avgDepth`,
     `os07_monotone_dt_influence_le_sqrt_log2_size`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace PNP.OS07MonotoneDT

open Finset

/-! ## Section 1: Boolean Cube, Uniform Expectation, and Coordinate Conditioning -/

/-- A Boolean input vector of length `n`. -/
abbrev BoolInput (n : ℕ) := Fin n → Bool

/-- Flip coordinate `i` of a Boolean input vector `x`. -/
def flipBit {n : ℕ} (x : BoolInput n) (i : Fin n) : BoolInput n :=
  Function.update x i (!x i)

/-- Set coordinate `i` of a Boolean input vector `x` to Boolean value `b`. -/
def setBit {n : ℕ} (x : BoolInput n) (i : Fin n) (b : Bool) : BoolInput n :=
  Function.update x i b

/-- Convert a Boolean value to `±1` (`false ↦ -1`, `true ↦ +1`) so `false ≤ true` aligns with
`-1 ≤ +1` on `ℝ`. -/
def boolToPM (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The `±1`-valued representation of a Boolean function `f`. -/
def sgnFn {n : ℕ} (f : BoolInput n → Bool) (x : BoolInput n) : ℝ :=
  boolToPM (f x)

/-- Uniform expectation of a real-valued function on the Boolean cube `{0, 1}^n`. -/
noncomputable def unifExpect {n : ℕ} (g : BoolInput n → ℝ) : ℝ :=
  (∑ x : BoolInput n, g x) / (2 : ℝ) ^ n

/-- Uniform acceptance probability `Pr_x[f(x) = true]` of a Boolean function `f`. -/
noncomputable def acceptProb {n : ℕ} (f : BoolInput n → Bool) : ℝ :=
  unifExpect (fun x => if f x then (1 : ℝ) else 0)

/-- A Boolean function `f` is monotone if flipping any input bits from `false` to `true` never
decreases its output. -/
def IsMonotone {n : ℕ} (f : BoolInput n → Bool) : Prop :=
  ∀ x y : BoolInput n, (∀ i : Fin n, x i ≤ y i) → f x ≤ f y

/-- Restrict a Boolean function `f` by fixing coordinate `i` to Boolean value `b`. -/
def restrictFn {n : ℕ} (f : BoolInput n → Bool) (i : Fin n) (b : Bool) : BoolInput n → Bool :=
  fun x => f (setBit x i b)

/-- Flipping coordinate `i` twice returns the original vector. -/
@[simp] theorem flipBit_flipBit {n : ℕ} (x : BoolInput n) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipBit]
  · simp [flipBit, h]

/-- Evaluating `flipBit x i` at coordinate `i` negates `x i`. -/
@[simp] theorem flipBit_self {n : ℕ} (x : BoolInput n) (i : Fin n) :
    flipBit x i i = !x i := by
  simp [flipBit]

/-- Evaluating `flipBit x i` at coordinate `j ≠ i` leaves `x j` unchanged. -/
theorem flipBit_ne {n : ℕ} (x : BoolInput n) {i j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, h]

/-- Evaluating `setBit x i b` at coordinate `i` returns `b`. -/
@[simp] theorem setBit_self {n : ℕ} (x : BoolInput n) (i : Fin n) (b : Bool) :
    setBit x i b i = b := by
  simp [setBit]

/-- Evaluating `setBit x i b` at coordinate `j ≠ i` leaves `x j` unchanged. -/
theorem setBit_ne {n : ℕ} (x : BoolInput n) {i j : Fin n} (b : Bool) (h : j ≠ i) :
    setBit x i b j = x j := by
  simp [setBit, h]

/-- Setting coordinate `i` to its current value `x i` is the identity. -/
@[simp] theorem setBit_same {n : ℕ} (x : BoolInput n) (i : Fin n) :
    setBit x i (x i) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [setBit]
  · simp [setBit, h]

/-- Setting coordinate `i` twice retains the outer value. -/
@[simp] theorem setBit_setBit_same {n : ℕ} (x : BoolInput n) (i : Fin n) (b₁ b₂ : Bool) :
    setBit (setBit x i b₁) i b₂ = setBit x i b₂ := by
  funext j
  by_cases h : j = i
  · subst h; simp [setBit]
  · simp [setBit, h]

/-- Setting coordinate `i` after flipping coordinate `i` ignores the flip. -/
@[simp] theorem setBit_flipBit_same {n : ℕ} (x : BoolInput n) (i : Fin n) (b : Bool) :
    setBit (flipBit x i) i b = setBit x i b := by
  funext j
  by_cases h : j = i
  · subst h; simp [setBit, flipBit]
  · simp [setBit, flipBit, h]

/-- Setting distinct coordinates commutes. -/
theorem setBit_comm {n : ℕ} (x : BoolInput n) {i j : Fin n} (h : i ≠ j) (a b : Bool) :
    setBit (setBit x i a) j b = setBit (setBit x j b) i a := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [setBit, h]
  · by_cases hkj : k = j
    · subst hkj; simp [setBit, hki]
    · simp [setBit, hki, hkj]

/-- Flipping coordinate `j` and setting coordinate `i ≠ j` commute. -/
theorem setBit_flipBit_comm {n : ℕ} (x : BoolInput n) {i j : Fin n} (h : i ≠ j) (b : Bool) :
    setBit (flipBit x j) i b = flipBit (setBit x i b) j := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [setBit, flipBit, h]
  · by_cases hkj : k = j
    · subst hkj; simp [setBit, flipBit, hki]
    · simp [setBit, flipBit, hki, hkj]

/-- The square of `boolToPM b` is always `1`. -/
@[simp] theorem boolToPM_sq (b : Bool) : (boolToPM b) ^ 2 = 1 := by
  cases b <;> norm_num [boolToPM]

/-- The product `boolToPM b * boolToPM b` is always `1`. -/
@[simp] theorem boolToPM_mul_self (b : Bool) : boolToPM b * boolToPM b = 1 := by
  cases b <;> norm_num [boolToPM]

/-- Negating a Boolean negates its `±1` encoding. -/
@[simp] theorem boolToPM_not (b : Bool) : boolToPM (!b) = -boolToPM b := by
  cases b <;> norm_num [boolToPM]

/-- The absolute value of `boolToPM b` is always `1`. -/
@[simp] theorem abs_boolToPM (b : Bool) : |boolToPM b| = 1 := by
  cases b <;> norm_num [boolToPM]

/-- Express `boolToPM b` linearly in terms of the `{0, 1}` indicator. -/
theorem boolToPM_eq_two_ite_sub_one (b : Bool) :
    boolToPM b = 2 * (if b then (1 : ℝ) else 0) - 1 := by
  cases b <;> norm_num [boolToPM]

/-- The square of `sgnFn f x` is always `1`. -/
@[simp] theorem sgnFn_sq {n : ℕ} (f : BoolInput n → Bool) (x : BoolInput n) :
    (sgnFn f x) ^ 2 = 1 :=
  boolToPM_sq (f x)

/-- The cardinality of `BoolInput n` is `2 ^ n`. -/
theorem card_boolInput (n : ℕ) : Fintype.card (BoolInput n) = 2 ^ n := by
  simp [BoolInput]

/-- Uniform expectation of a constant function equals the constant. -/
@[simp] theorem unifExpect_const {n : ℕ} (c : ℝ) :
    unifExpect (fun _ : BoolInput n => c) = c := by
  unfold unifExpect
  rw [Finset.sum_const, Finset.card_univ, card_boolInput, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpos]

/-- Uniform expectation is additive. -/
theorem unifExpect_add {n : ℕ} (g h : BoolInput n → ℝ) :
    unifExpect (fun x => g x + h x) = unifExpect g + unifExpect h := by
  unfold unifExpect
  rw [Finset.sum_add_distrib, add_div]

/-- Uniform expectation respects subtraction. -/
theorem unifExpect_sub {n : ℕ} (g h : BoolInput n → ℝ) :
    unifExpect (fun x => g x - h x) = unifExpect g - unifExpect h := by
  unfold unifExpect
  rw [Finset.sum_sub_distrib, sub_div]

/-- Uniform expectation pulls out constant scalar factors. -/
theorem unifExpect_const_mul {n : ℕ} (c : ℝ) (g : BoolInput n → ℝ) :
    unifExpect (fun x => c * g x) = c * unifExpect g := by
  unfold unifExpect
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Uniform expectation commutes with finite sums. -/
theorem unifExpect_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → BoolInput n → ℝ) :
    unifExpect (fun x => ∑ k ∈ s, g k x) = ∑ k ∈ s, unifExpect (g k) := by
  unfold unifExpect
  rw [Finset.sum_comm, Finset.sum_div]

/-- Uniform expectation of a pointwise nonnegative function is nonnegative. -/
theorem unifExpect_nonneg {n : ℕ} {g : BoolInput n → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ unifExpect g := by
  unfold unifExpect
  exact div_nonneg (Finset.sum_nonneg fun x _ => hg x) (by positivity)

/-- Uniform expectation is monotone in the integrand. -/
theorem unifExpect_mono {n : ℕ} {g h : BoolInput n → ℝ} (hgh : ∀ x, g x ≤ h x) :
    unifExpect g ≤ unifExpect h := by
  unfold unifExpect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hgh x) (by positivity)

/-- Uniform expectation is invariant under flipping coordinate `i`. -/
theorem unifExpect_flipBit {n : ℕ} (g : BoolInput n → ℝ) (i : Fin n) :
    unifExpect (fun x => g (flipBit x i)) = unifExpect g := by
  unfold unifExpect
  congr 1
  refine Finset.sum_bij (fun x _ => flipBit x i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x₁ _ x₂ _ h
    have := congrArg (fun z => flipBit z i) h
    simpa [flipBit_flipBit] using this
  · intro y _
    exact ⟨flipBit y i, Finset.mem_univ _, flipBit_flipBit y i⟩
  · intro x _
    rfl

/-- Exact conditioning identity for uniform expectation along coordinate `i`:
`𝔼[g(x)] = (𝔼[g(setBit x i false)] + 𝔼[g(setBit x i true)]) / 2`. -/
theorem unifExpect_cond {n : ℕ} (g : BoolInput n → ℝ) (i : Fin n) :
    unifExpect g =
      (unifExpect (fun x => g (setBit x i false)) +
       unifExpect (fun x => g (setBit x i true))) / 2 := by
  have h1 : ∀ x : BoolInput n,
      g (setBit x i false) + g (setBit x i true) = g x + g (flipBit x i) := by
    intro x
    cases hx : x i
    · have hsf : setBit x i false = x := by rw [← hx, setBit_same]
      have hst : setBit x i true = flipBit x i := by
        funext j; by_cases hj : j = i
        · subst hj; simp [setBit, flipBit, hx]
        · simp [setBit, flipBit, hj]
      rw [hsf, hst]
    · have hst : setBit x i true = x := by rw [← hx, setBit_same]
      have hsf : setBit x i false = flipBit x i := by
        funext j; by_cases hj : j = i
        · subst hj; simp [setBit, flipBit, hx]
        · simp [setBit, flipBit, hj]
      rw [hsf, hst, add_comm]
  have hsum :
      unifExpect (fun x => g (setBit x i false)) + unifExpect (fun x => g (setBit x i true)) =
        unifExpect g + unifExpect (fun x => g (flipBit x i)) := by
    rw [← unifExpect_add, ← unifExpect_add]
    congr 1; funext x; exact h1 x
  rw [unifExpect_flipBit] at hsum
  linarith

/-- Uniform expectation of `sgnFn f` equals `2 * acceptProb f - 1`. -/
theorem unifExpect_sgnFn {n : ℕ} (f : BoolInput n → Bool) :
    unifExpect (sgnFn f) = 2 * acceptProb f - 1 := by
  have h : sgnFn f = fun x => 2 * (if f x then (1 : ℝ) else 0) - 1 := by
    funext x; exact boolToPM_eq_two_ite_sub_one (f x)
  rw [h, unifExpect_sub, unifExpect_const_mul, unifExpect_const]
  rfl

/-- Acceptance probability lies in `[0, 1]`. -/
theorem acceptProb_nonneg {n : ℕ} (f : BoolInput n → Bool) : 0 ≤ acceptProb f :=
  unifExpect_nonneg fun x => by split_ifs <;> norm_num

/-- Acceptance probability is at most `1`. -/
theorem acceptProb_le_one {n : ℕ} (f : BoolInput n → Bool) : acceptProb f ≤ 1 := by
  calc acceptProb f ≤ unifExpect (fun _ : BoolInput n => (1 : ℝ)) :=
        unifExpect_mono fun x => by split_ifs <;> norm_num
    _ = 1 := unifExpect_const 1

/-- Acceptance probability averages over the two restrictions along coordinate `i`. -/
theorem acceptProb_cond {n : ℕ} (f : BoolInput n → Bool) (i : Fin n) :
    acceptProb f = (acceptProb (restrictFn f i false) + acceptProb (restrictFn f i true)) / 2 :=
  unifExpect_cond (fun x => if f x then (1 : ℝ) else 0) i

/-- Monotonicity implies `f (setBit x i false) ≤ f (setBit x i true)` pointwise. -/
theorem isMonotone_setBit_le {n : ℕ} {f : BoolInput n → Bool} (hf : IsMonotone f)
    (x : BoolInput n) (i : Fin n) :
    f (setBit x i false) ≤ f (setBit x i true) := by
  apply hf
  intro j
  by_cases hj : j = i
  · subst hj; simp [setBit]
  · simp [setBit, hj]

/-- Restricting a monotone function preserves monotonicity. -/
theorem isMonotone_restrictFn {n : ℕ} {f : BoolInput n → Bool} (hf : IsMonotone f)
    (i : Fin n) (b : Bool) : IsMonotone (restrictFn f i b) := by
  intro x y hxy
  apply hf
  intro j
  by_cases hj : j = i
  · subst hj; simp [setBit]
  · simpa [setBit, hj] using hxy j

/-- Monotonicity gives `acceptProb (restrictFn f i false) ≤ acceptProb (restrictFn f i true)`. -/
theorem acceptProb_restrict_le_of_monotone {n : ℕ} {f : BoolInput n → Bool}
    (hf : IsMonotone f) (i : Fin n) :
    acceptProb (restrictFn f i false) ≤ acceptProb (restrictFn f i true) := by
  apply unifExpect_mono
  intro x
  have hle := isMonotone_setBit_le hf x i
  dsimp only [restrictFn]
  rcases Bool.eq_false_or_eq_true (f (setBit x i false)) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (f (setBit x i true)) with h1 | h1 <;>
    simp_all
  exact absurd hle (by decide)

/-- Cauchy–Schwarz inequality for uniform expectation on `{0, 1}^n`:
`(𝔼[g · h])² ≤ 𝔼[g²] · 𝔼[h²]`. -/
theorem unifExpect_mul_sq_le {n : ℕ} (g h : BoolInput n → ℝ) :
    (unifExpect (fun x => g x * h x)) ^ 2 ≤
      unifExpect (fun x => (g x) ^ 2) * unifExpect (fun x => (h x) ^ 2) := by
  unfold unifExpect
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BoolInput n)) g h
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := by positivity
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs hpos.le

/-! ## Section 2: Exact Boolean Fourier Expansion, Plancherel, Parseval, and Variance -/

/-- The Walsh–Fourier parity character `χ_S(x) = ∏_{i ∈ S} boolToPM (x i)`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : BoolInput n) : ℝ :=
  ∏ i ∈ S, boolToPM (x i)

/-- The Fourier coefficient `ĝ(S) = 𝔼_x[g(x) χ_S(x)]`. -/
noncomputable def fourierCoeff {n : ℕ} (g : BoolInput n → ℝ) (S : Finset (Fin n)) : ℝ :=
  unifExpect (fun x => g x * chi S x)

/-- The uniform variance `Var(g) = 𝔼_x[(g(x) - 𝔼[g])²]`. -/
noncomputable def variance {n : ℕ} (g : BoolInput n → ℝ) : ℝ :=
  unifExpect (fun x => (g x - unifExpect g) ^ 2)

/-- The empty parity character is identically `1`. -/
@[simp] theorem chi_empty {n : ℕ} (x : BoolInput n) : chi (∅ : Finset (Fin n)) x = 1 := by
  simp [chi]

/-- The singleton parity character evaluates to `boolToPM (x i)`. -/
@[simp] theorem chi_singleton {n : ℕ} (i : Fin n) (x : BoolInput n) :
    chi ({i} : Finset (Fin n)) x = boolToPM (x i) := by
  simp [chi]

/-- Multiplying two parity characters yields the character of their symmetric difference. -/
theorem chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : BoolInput n) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have hdS : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hdT : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have hsym : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hdsym : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have h1 : ∏ i ∈ S, boolToPM (x i) =
      (∏ i ∈ S \ T, boolToPM (x i)) * ∏ i ∈ S ∩ T, boolToPM (x i) := by
    rw [← Finset.prod_union hdS, Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ T, boolToPM (x i) =
      (∏ i ∈ T \ S, boolToPM (x i)) * ∏ i ∈ S ∩ T, boolToPM (x i) := by
    rw [← Finset.prod_union hdT, Finset.inter_comm, Finset.sdiff_union_inter]
  rw [h1, h2, hsym, Finset.prod_union hdsym]
  have hsq : (∏ i ∈ S ∩ T, boolToPM (x i)) * (∏ i ∈ S ∩ T, boolToPM (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => boolToPM_mul_self (x i)
  calc
    (∏ i ∈ S \ T, boolToPM (x i)) * (∏ i ∈ S ∩ T, boolToPM (x i)) *
        ((∏ i ∈ T \ S, boolToPM (x i)) * (∏ i ∈ S ∩ T, boolToPM (x i)))
      = ((∏ i ∈ S \ T, boolToPM (x i)) * (∏ i ∈ T \ S, boolToPM (x i))) *
        ((∏ i ∈ S ∩ T, boolToPM (x i)) * (∏ i ∈ S ∩ T, boolToPM (x i))) := by ring
    _ = (∏ i ∈ S \ T, boolToPM (x i)) * (∏ i ∈ T \ S, boolToPM (x i)) := by rw [hsq, mul_one]

/-- Flipping bit `i` negates `chi S x` if `i ∈ S` and leaves it unchanged otherwise. -/
theorem chi_flipBit {n : ℕ} (S : Finset (Fin n)) (x : BoolInput n) (i : Fin n) :
    chi S (flipBit x i) = if i ∈ S then -chi S x else chi S x := by
  unfold chi
  split_ifs with hi
  · rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
    rw [flipBit_self, boolToPM_not]
    have heq : ∏ j ∈ S.erase i, boolToPM (flipBit x i j) = ∏ j ∈ S.erase i, boolToPM (x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [flipBit_ne x (Finset.ne_of_mem_erase hj)]
    rw [heq]; ring
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    rw [flipBit_ne x hne]

/-- Every nonempty character has uniform expectation zero. -/
theorem unifExpect_chi_eq_zero {n : ℕ} {S : Finset (Fin n)} (hS : S ≠ ∅) :
    unifExpect (chi S) = 0 := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  have hflip := unifExpect_flipBit (chi S) i
  have hneg : unifExpect (fun x => chi S (flipBit x i)) = -unifExpect (chi S) := by
    have hfun : (fun x => chi S (flipBit x i)) = fun x => (-1 : ℝ) * chi S x := by
      funext x
      rw [chi_flipBit]; simp [hi]
    rw [hfun, unifExpect_const_mul]; ring
  linarith

/-- Orthonormality of the Walsh–Fourier basis `{χ_S}` under uniform expectation. -/
theorem chi_orthonormal {n : ℕ} (S T : Finset (Fin n)) :
    unifExpect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have h : (fun x => chi S x * chi T x) = chi (symmDiff S T) := by
    funext x; exact chi_mul_chi S T x
  rw [h]
  by_cases hST : S = T
  · subst hST
    simp only [symmDiff_self, Finset.bot_eq_empty, ↓reduceIte]
    have h1 : chi (∅ : Finset (Fin n)) = fun _ => (1 : ℝ) := by funext x; exact chi_empty x
    rw [h1, unifExpect_const]
  · simp only [hST, ↓reduceIte]
    exact unifExpect_chi_eq_zero fun he => hST (symmDiff_eq_bot.mp (by simpa using he))

/-- Summing `χ_S(x) χ_S(y)` over all subsets `S` yields `2^n` when `x = y` and `0` otherwise. -/
theorem sum_chi_mul_chi {n : ℕ} (x y : BoolInput n) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have hprod :
      ∏ i : Fin n, (1 + boolToPM (x i) * boolToPM (y i)) =
        ∑ S : Finset (Fin n), chi S x * chi S y := by
    rw [Finset.prod_add (f := fun _ => (1 : ℝ)) (g := fun i => boolToPM (x i) * boolToPM (y i))]
    have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
      ext S; simp
    rw [hpow]
    refine Finset.sum_bij (fun S _ => Sᶜ) (fun _ _ => Finset.mem_univ _)
      (fun S₁ _ S₂ _ h => compl_injective h)
      (fun S _ => ⟨Sᶜ, Finset.mem_univ _, compl_compl S⟩) fun S _ => ?_
    simp only [Finset.prod_const_one, one_mul, chi, Finset.prod_mul_distrib, Finset.sdiff_eq_inter_compl,
      Finset.univ_inter]
  rw [← hprod]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hterm : ∀ i : Fin n, 1 + boolToPM (x i) * boolToPM (x i) = (2 : ℝ) := fun i => by
      rw [boolToPM_mul_self]; norm_num
    rw [Finset.prod_congr rfl fun i _ => hterm i]
    simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (y i) with hy | hy <;>
      simp_all [boolToPM]

/-- Exact Boolean Fourier inversion: every `g : BoolInput n → ℝ` equals `∑ S, ĝ(S) χ_S(x)`. -/
theorem fourier_inversion {n : ℕ} (g : BoolInput n → ℝ) (x : BoolInput n) :
    g x = ∑ S : Finset (Fin n), fourierCoeff g S * chi S x := by
  unfold fourierCoeff unifExpect
  have h1 :
      ∑ S : Finset (Fin n), ((∑ y : BoolInput n, g y * chi S y) / (2 : ℝ) ^ n) * chi S x =
        (∑ y : BoolInput n, g y * (∑ S : Finset (Fin n), chi S y * chi S x)) / (2 : ℝ) ^ n := by
    rw [Finset.sum_div]
    have hmul : ∀ S : Finset (Fin n),
        ((∑ y : BoolInput n, g y * chi S y) / (2 : ℝ) ^ n) * chi S x =
          (∑ y : BoolInput n, g y * (chi S y * chi S x)) / (2 : ℝ) ^ n := fun S => by
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hmul, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
  rw [h1]
  have hdelta :
      ∑ y : BoolInput n, g y * (∑ S : Finset (Fin n), chi S y * chi S x) =
        g x * (2 : ℝ) ^ n := by
    have hsimp : ∀ y : BoolInput n,
        g y * (∑ S : Finset (Fin n), chi S y * chi S x) =
          if y = x then g x * (2 : ℝ) ^ n else 0 := fun y => by
      rw [sum_chi_mul_chi]
      split_ifs with hy
      · subst hy; rfl
      · ring
    simp_rw [hsimp]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hdelta]
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpos]

/-- Linearity of Fourier coefficients under addition. -/
theorem fourierCoeff_add {n : ℕ} (g h : BoolInput n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => g x + h x) S = fourierCoeff g S + fourierCoeff h S := by
  unfold fourierCoeff
  have hfun : (fun x => (g x + h x) * chi S x) = fun x => g x * chi S x + h x * chi S x := by
    funext x; ring
  rw [hfun, unifExpect_add]

/-- Linearity of Fourier coefficients under subtraction. -/
theorem fourierCoeff_sub {n : ℕ} (g h : BoolInput n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => g x - h x) S = fourierCoeff g S - fourierCoeff h S := by
  unfold fourierCoeff
  have hfun : (fun x => (g x - h x) * chi S x) = fun x => g x * chi S x - h x * chi S x := by
    funext x; ring
  rw [hfun, unifExpect_sub]

/-- Linearity of Fourier coefficients under scalar multiplication. -/
theorem fourierCoeff_const_mul {n : ℕ} (c : ℝ) (g : BoolInput n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => c * g x) S = c * fourierCoeff g S := by
  unfold fourierCoeff
  have hfun : (fun x => (c * g x) * chi S x) = fun x => c * (g x * chi S x) := by
    funext x; ring
  rw [hfun, unifExpect_const_mul]

/-- The empty-set Fourier coefficient equals the uniform expectation `𝔼[g]`. -/
@[simp] theorem fourierCoeff_empty {n : ℕ} (g : BoolInput n → ℝ) :
    fourierCoeff g ∅ = unifExpect g := by
  simp [fourierCoeff]

/-- Exact Plancherel identity: `𝔼[g · h] = ∑ S, ĝ(S) ĥ(S)`. -/
theorem plancherel {n : ℕ} (g h : BoolInput n → ℝ) :
    unifExpect (fun x => g x * h x) = ∑ S : Finset (Fin n), fourierCoeff g S * fourierCoeff h S := by
  have hexp : (fun x => g x * h x) =
      fun x => ∑ S : Finset (Fin n), fourierCoeff g S * (h x * chi S x) := by
    funext x
    conv_lhs => rw [fourier_inversion g x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hexp, unifExpect_finset_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [unifExpect_const_mul]; rfl

/-- Exact Parseval identity: `𝔼[g²] = ∑ S, ĝ(S)²`. -/
theorem parseval {n : ℕ} (g : BoolInput n → ℝ) :
    unifExpect (fun x => (g x) ^ 2) = ∑ S : Finset (Fin n), (fourierCoeff g S) ^ 2 := by
  have h1 : (fun x => (g x) ^ 2) = fun x => g x * g x := by funext x; ring
  rw [h1, plancherel]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- Parseval identity for Boolean functions: `∑ S, f̂(S)² = 1`. -/
theorem parseval_bool {n : ℕ} (f : BoolInput n → Bool) :
    ∑ S : Finset (Fin n), (fourierCoeff (sgnFn f) S) ^ 2 = 1 := by
  rw [← parseval (sgnFn f)]
  have h1 : (fun x => (sgnFn f x) ^ 2) = fun _ => (1 : ℝ) := by funext x; exact sgnFn_sq f x
  rw [h1, unifExpect_const]

/-- Variance equals `𝔼[g²] - (𝔼[g])²`. -/
theorem variance_eq_expect_sq_sub_sq {n : ℕ} (g : BoolInput n → ℝ) :
    variance g = unifExpect (fun x => (g x) ^ 2) - (unifExpect g) ^ 2 := by
  unfold variance
  have h : (fun x => (g x - unifExpect g) ^ 2) =
      fun x => (g x) ^ 2 - 2 * unifExpect g * g x + (unifExpect g) ^ 2 := by
    funext x; ring
  rw [h, unifExpect_add, unifExpect_sub, unifExpect_const_mul, unifExpect_const]
  ring

/-- Variance equals the sum of squared nonempty Fourier coefficients. -/
theorem variance_eq_sum_nonempty {n : ℕ} (g : BoolInput n → ℝ) :
    variance g = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff g S) ^ 2 := by
  rw [variance_eq_expect_sq_sub_sq, parseval, ← fourierCoeff_empty g]
  have hadd := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
    (fun S => (fourierCoeff g S) ^ 2) (Finset.mem_univ ∅)
  linarith

/-- Variance is always nonnegative. -/
theorem variance_nonneg {n : ℕ} (g : BoolInput n → ℝ) : 0 ≤ variance g :=
  unifExpect_nonneg fun _ => sq_nonneg _

/-- Exact Boolean variance formula: `Var(sgnFn f) = 4 p (1 - p)` where `p = acceptProb f`. -/
theorem variance_sgnFn_eq {n : ℕ} (f : BoolInput n → Bool) :
    variance (sgnFn f) = 4 * acceptProb f * (1 - acceptProb f) := by
  rw [variance_eq_expect_sq_sub_sq]
  have hsq : unifExpect (fun x => (sgnFn f x) ^ 2) = 1 := by
    have h1 : (fun x => (sgnFn f x) ^ 2) = fun _ => (1 : ℝ) := by funext x; exact sgnFn_sq f x
    rw [h1, unifExpect_const]
  rw [hsq, unifExpect_sgnFn]
  ring

/-- Exact variance conditioning identity:
`4 p (1 - p) = 2 p₀ (1 - p₀) + 2 p₁ (1 - p₁) + (p₁ - p₀)²` when `p = (p₀ + p₁) / 2`. -/
theorem four_p_one_sub_p_identity (p₀ p₁ : ℝ) :
    4 * ((p₀ + p₁) / 2) * (1 - (p₀ + p₁) / 2) =
      2 * p₀ * (1 - p₀) + 2 * p₁ * (1 - p₁) + (p₁ - p₀) ^ 2 := by
  ring

/-- Exact variance decomposition of a Boolean function along coordinate `i`:
`Var(sgnFn f) = (Var(f₀) + Var(f₁)) / 2 + (acceptProb f₁ - acceptProb f₀)²`. -/
theorem variance_cond_decomp {n : ℕ} (f : BoolInput n → Bool) (i : Fin n) :
    variance (sgnFn f) =
      (variance (sgnFn (restrictFn f i false)) + variance (sgnFn (restrictFn f i true))) / 2 +
        (acceptProb (restrictFn f i true) - acceptProb (restrictFn f i false)) ^ 2 := by
  rw [variance_sgnFn_eq, variance_sgnFn_eq, variance_sgnFn_eq, acceptProb_cond f i]
  have h := four_p_one_sub_p_identity (acceptProb (restrictFn f i false))
    (acceptProb (restrictFn f i true))
  linarith

/-! ## Section 3: Coordinate Influence, Total Influence, and Monotonicity Identities -/

/-- The influence of coordinate `i` on `f`: `Inf_i(f) = Pr_x[f(x) ≠ f(x^{⊕i})]`. -/
noncomputable def coordInf {n : ℕ} (f : BoolInput n → Bool) (i : Fin n) : ℝ :=
  unifExpect (fun x => if f x ≠ f (flipBit x i) then (1 : ℝ) else 0)

/-- The total influence (average sensitivity) of `f`: `I(f) = ∑_i Inf_i(f)`. -/
noncomputable def totalInf {n : ℕ} (f : BoolInput n → Bool) : ℝ :=
  ∑ i : Fin n, coordInf f i

/-- Coordinate influence is nonnegative. -/
theorem coordInf_nonneg {n : ℕ} (f : BoolInput n → Bool) (i : Fin n) : 0 ≤ coordInf f i :=
  unifExpect_nonneg fun x => by split_ifs <;> norm_num

/-- Coordinate influence is at most `1`. -/
theorem coordInf_le_one {n : ℕ} (f : BoolInput n → Bool) (i : Fin n) : coordInf f i ≤ 1 := by
  calc coordInf f i ≤ unifExpect (fun _ : BoolInput n => (1 : ℝ)) :=
        unifExpect_mono fun x => by split_ifs <;> norm_num
    _ = 1 := unifExpect_const 1

/-- Total influence is nonnegative. -/
theorem totalInf_nonneg {n : ℕ} (f : BoolInput n → Bool) : 0 ≤ totalInf f :=
  Finset.sum_nonneg fun i _ => coordInf_nonneg f i

/-- If `f` does not depend on coordinate `i`, then `coordInf f i = 0`. -/
theorem coordInf_eq_zero_of_indep {n : ℕ} {f : BoolInput n → Bool} {i : Fin n}
    (hind : ∀ x, f (flipBit x i) = f x) : coordInf f i = 0 := by
  unfold coordInf
  have h : (fun x => if f x ≠ f (flipBit x i) then (1 : ℝ) else 0) = fun _ => 0 := by
    funext x; simp [hind x]
  rw [h, unifExpect_const]

/-- Exact Fourier formula for coordinate influence: `Inf_i(f) = ∑_{S ∋ i} f̂(S)²`. -/
theorem coordInf_eq_fourier {n : ℕ} (f : BoolInput n → Bool) (i : Fin n) :
    coordInf f i =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S),
        (fourierCoeff (sgnFn f) S) ^ 2 := by
  let d : BoolInput n → ℝ := fun x => (sgnFn f x - sgnFn f (flipBit x i)) / 2
  have hd_sq : ∀ x, (d x) ^ 2 = if f x ≠ f (flipBit x i) then (1 : ℝ) else 0 := by
    intro x
    dsimp only [d, sgnFn]
    cases h1 : f x <;> cases h2 : f (flipBit x i) <;> norm_num [boolToPM]
  have hd_coeff : ∀ S : Finset (Fin n),
      fourierCoeff d S = if i ∈ S then fourierCoeff (sgnFn f) S else 0 := by
    intro S
    have hsub : d = fun x => (1 / 2 : ℝ) * (sgnFn f x - sgnFn f (flipBit x i)) := by
      funext x; dsimp only [d]; ring
    rw [hsub, fourierCoeff_const_mul, fourierCoeff_sub]
    have hflip : fourierCoeff (fun x => sgnFn f (flipBit x i)) S =
        if i ∈ S then -fourierCoeff (sgnFn f) S else fourierCoeff (sgnFn f) S := by
      unfold fourierCoeff
      rw [← unifExpect_flipBit (fun x => sgnFn f (flipBit x i) * chi S x) i]
      have hfn : (fun x => sgnFn f (flipBit (flipBit x i) i) * chi S (flipBit x i)) =
          fun x => (if i ∈ S then (-1 : ℝ) else 1) * (sgnFn f x * chi S x) := by
        funext x; rw [flipBit_flipBit, chi_flipBit]; split_ifs <;> ring
      rw [hfn, unifExpect_const_mul]
      split_ifs <;> ring
    rw [hflip]
    split_ifs <;> ring
  have hparse := parseval d
  have hlhs : unifExpect (fun x => (d x) ^ 2) = coordInf f i := by
    unfold coordInf; congr 1; funext x; exact hd_sq x
  rw [hlhs] at hparse
  rw [hparse]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hd_coeff S]
  split_ifs <;> simp

/-- Exact Fourier formula for total influence: `I(f) = ∑_S |S| f̂(S)²`. -/
theorem totalInf_eq_fourier {n : ℕ} (f : BoolInput n → Bool) :
    totalInf f = ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff (sgnFn f) S) ^ 2 := by
  unfold totalInf
  simp_rw [coordInf_eq_fourier, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun i : Fin n => i ∈ S)) = S := by
    ext i; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]

/-- Discrete Poincaré inequality: `Var(sgnFn f) ≤ I(f)` for every Boolean function `f`. -/
theorem poincare_inequality {n : ℕ} (f : BoolInput n → Bool) :
    variance (sgnFn f) ≤ totalInf f := by
  rw [variance_eq_sum_nonempty, totalInf_eq_fourier]
  calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (fourierCoeff (sgnFn f) S) ^ 2
      ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          (S.card : ℝ) * (fourierCoeff (sgnFn f) S) ^ 2 := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
        have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hsq : 0 ≤ (fourierCoeff (sgnFn f) S) ^ 2 := sq_nonneg _
        nlinarith
    _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff (sgnFn f) S) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun S _ _ => ?_
        positivity

/-- Exact coordinate influence formula for monotone functions: `Inf_i(f) = f̂({i})`. -/
theorem coordInf_eq_fourier_singleton_of_monotone {n : ℕ} {f : BoolInput n → Bool}
    (hf : IsMonotone f) (i : Fin n) :
    coordInf f i = fourierCoeff (sgnFn f) {i} := by
  have h1 : fourierCoeff (sgnFn f) {i} =
      (unifExpect (fun x => sgnFn f (setBit x i true)) -
       unifExpect (fun x => sgnFn f (setBit x i false))) / 2 := by
    unfold fourierCoeff
    rw [unifExpect_cond _ i]
    have hf0 : (fun x => sgnFn f (setBit x i false) * chi {i} (setBit x i false)) =
        fun x => (-1 : ℝ) * sgnFn f (setBit x i false) := by
      funext x; simp [boolToPM]
    have hf1 : (fun x => sgnFn f (setBit x i true) * chi {i} (setBit x i true)) =
        fun x => sgnFn f (setBit x i true) := by
      funext x; simp [boolToPM]
    rw [hf0, hf1, unifExpect_const_mul]
    ring
  have h2 : coordInf f i =
      unifExpect (fun x => (sgnFn f (setBit x i true) - sgnFn f (setBit x i false)) / 2) := by
    unfold coordInf
    rw [unifExpect_cond _ i]
    have hpt : ∀ x : BoolInput n,
        ((if f (setBit x i false) ≠ f (flipBit (setBit x i false) i) then (1 : ℝ) else 0) +
         (if f (setBit x i true) ≠ f (flipBit (setBit x i true) i) then (1 : ℝ) else 0)) / 2 =
          (sgnFn f (setBit x i true) - sgnFn f (setBit x i false)) / 2 := by
      intro x
      have hf_flip : flipBit (setBit x i false) i = setBit x i true := by
        funext j; by_cases hj : j = i
        · subst hj; simp [flipBit, setBit]
        · simp [flipBit, setBit, hj]
      have ht_flip : flipBit (setBit x i true) i = setBit x i false := by
        funext j; by_cases hj : j = i
        · subst hj; simp [flipBit, setBit]
        · simp [flipBit, setBit, hj]
      rw [hf_flip, ht_flip]
      have hle := isMonotone_setBit_le hf x i
      dsimp only [sgnFn]
      rcases Bool.eq_false_or_eq_true (f (setBit x i false)) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (f (setBit x i true)) with h1' | h1' <;>
        simp_all [boolToPM]
      exact absurd hle (by decide)
    have hcomb :
        (unifExpect (fun x => if f (setBit x i false) ≠ f (flipBit (setBit x i false) i)
          then (1 : ℝ) else 0) +
         unifExpect (fun x => if f (setBit x i true) ≠ f (flipBit (setBit x i true) i)
          then (1 : ℝ) else 0)) / 2 =
        unifExpect (fun x =>
          ((if f (setBit x i false) ≠ f (flipBit (setBit x i false) i) then (1 : ℝ) else 0) +
           (if f (setBit x i true) ≠ f (flipBit (setBit x i true) i) then (1 : ℝ) else 0)) / 2) := by
      rw [← unifExpect_add]
      have hdiv : ∀ g : BoolInput n → ℝ, unifExpect g / 2 = unifExpect (fun x => g x / 2) := by
        intro g
        have : (fun x => g x / 2) = fun x => (1 / 2 : ℝ) * g x := by funext x; ring
        rw [this, unifExpect_const_mul]; ring
      rw [hdiv]
    rw [hcomb]
    congr 1; funext x; exact hpt x
  rw [h2, h1]
  have hsub :
      (fun x => (sgnFn f (setBit x i true) - sgnFn f (setBit x i false)) / 2) =
        fun x => (1 / 2 : ℝ) * (sgnFn f (setBit x i true) - sgnFn f (setBit x i false)) := by
    funext x; ring
  rw [hsub, unifExpect_const_mul, unifExpect_sub]
  ring

/-- Exact total influence formula for monotone functions: `I(f) = ∑_i f̂({i})`. -/
theorem totalInf_eq_sum_deg1_of_monotone {n : ℕ} {f : BoolInput n → Bool} (hf : IsMonotone f) :
    totalInf f = ∑ i : Fin n, fourierCoeff (sgnFn f) {i} := by
  unfold totalInf
  refine Finset.sum_congr rfl fun i _ => coordInf_eq_fourier_singleton_of_monotone hf i

/-- For monotone `f`, the influence of coordinate `i` equals `acceptProb f₁ - acceptProb f₀`. -/
theorem coordInf_cond_self_of_monotone {n : ℕ} {f : BoolInput n → Bool}
    (hf : IsMonotone f) (i : Fin n) :
    coordInf f i = acceptProb (restrictFn f i true) - acceptProb (restrictFn f i false) := by
  rw [coordInf_eq_fourier_singleton_of_monotone hf i]
  unfold fourierCoeff
  rw [unifExpect_cond _ i]
  have hf0 : (fun x => sgnFn f (setBit x i false) * chi {i} (setBit x i false)) =
      fun x => (-1 : ℝ) * sgnFn (restrictFn f i false) x := by
    funext x
    simp only [chi_singleton, setBit_self, boolToPM, Bool.false_eq_true, ↓reduceIte]
    change sgnFn f (setBit x i false) * -1 = -1 * sgnFn f (setBit x i false)
    ring
  have hf1 : (fun x => sgnFn f (setBit x i true) * chi {i} (setBit x i true)) =
      fun x => sgnFn (restrictFn f i true) x := by
    funext x
    simp only [chi_singleton, setBit_self, boolToPM, ↓reduceIte, mul_one]
    rfl
  rw [hf0, hf1, unifExpect_const_mul, unifExpect_sgnFn, unifExpect_sgnFn]
  ring

/-- For `j ≠ i`, `Inf_j(f) = (Inf_j(f|_{x_i=0}) + Inf_j(f|_{x_i=1})) / 2`. -/
theorem coordInf_cond_other {n : ℕ} (f : BoolInput n → Bool) {i j : Fin n} (hji : j ≠ i) :
    coordInf f j =
      (coordInf (restrictFn f i false) j + coordInf (restrictFn f i true) j) / 2 := by
  unfold coordInf
  rw [unifExpect_cond _ i]
  congr 1
  congr 1
  · congr 1; funext x
    simp only [restrictFn, setBit_flipBit_comm x hji.symm false]
  · congr 1; funext x
    simp only [restrictFn, setBit_flipBit_comm x hji.symm true]

/-- Exact total influence conditioning recurrence for monotone functions:
`I(f) = (p₁ - p₀) + (I(f₀) + I(f₁)) / 2`. -/
theorem totalInf_cond_of_monotone {n : ℕ} {f : BoolInput n → Bool}
    (hf : IsMonotone f) (i : Fin n) :
    totalInf f =
      (acceptProb (restrictFn f i true) - acceptProb (restrictFn f i false)) +
        (totalInf (restrictFn f i false) + totalInf (restrictFn f i true)) / 2 := by
  have h0i : coordInf (restrictFn f i false) i = 0 :=
    coordInf_eq_zero_of_indep fun x => by simp [restrictFn]
  have h1i : coordInf (restrictFn f i true) i = 0 :=
    coordInf_eq_zero_of_indep fun x => by simp [restrictFn]
  unfold totalInf
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ) (coordInf (restrictFn f i false)) (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ) (coordInf (restrictFn f i true)) (Finset.mem_univ i)]
  rw [h0i, h1i, zero_add, zero_add, coordInf_cond_self_of_monotone hf i]
  congr 1
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact coordInf_cond_other f (Finset.ne_of_mem_erase hj)

/-! ## Section 4: Boolean Decision Trees (`DecTree n`), Simplification, and Entropy Depth Bound -/

/-- A finite Boolean decision tree over `n` variables `Fin n → Bool`. -/
inductive DecTree (n : ℕ) : Type
  -- A constant output leaf.
  | leaf (b : Bool) : DecTree n
  -- An internal query node branching on coordinate `i` (`false ↦ t0`, `true ↦ t1`).
  | branch (i : Fin n) (t0 t1 : DecTree n) : DecTree n
  deriving DecidableEq, Repr

/-- Evaluate a decision tree `T` on Boolean input `x`. -/
def DecTree.eval {n : ℕ} : DecTree n → BoolInput n → Bool
  | .leaf b, _ => b
  | .branch i t0 t1, x => if x i then t1.eval x else t0.eval x

/-- Number of leaves of a decision tree `T`. -/
def DecTree.leafSize {n : ℕ} : DecTree n → ℕ
  | .leaf _ => 1
  | .branch _ t0 t1 => t0.leafSize + t1.leafSize

/-- Worst-case query depth of a decision tree `T`. -/
def DecTree.depth {n : ℕ} : DecTree n → ℕ
  | .leaf _ => 0
  | .branch _ t0 t1 => max t0.depth t1.depth + 1

/-- Length of the root-to-leaf path followed by `T` on input `x`. -/
def DecTree.pathLen {n : ℕ} : DecTree n → BoolInput n → ℕ
  | .leaf _, _ => 0
  | .branch i t0 t1, x => 1 + if x i then t1.pathLen x else t0.pathLen x

/-- Uniform average depth `𝔼_x[pathLen T x]` of a decision tree `T`. -/
noncomputable def DecTree.avgDepth {n : ℕ} (T : DecTree n) : ℝ :=
  unifExpect (fun x => (T.pathLen x : ℝ))

/-- Whether decision tree `T` queries coordinate `j` along its root-to-leaf path on input `x`. -/
def DecTree.queriesOn {n : ℕ} : DecTree n → BoolInput n → Fin n → Bool
  | .leaf _, _, _ => false
  | .branch i t0 t1, x, j => (i == j) || if x i then t1.queriesOn x j else t0.queriesOn x j

/-- Reveal probability `δ_j(T) = Pr_x[T queries j on x]` of coordinate `j` in tree `T`. -/
noncomputable def DecTree.revealProb {n : ℕ} (T : DecTree n) (j : Fin n) : ℝ :=
  unifExpect (fun x => if T.queriesOn x j then (1 : ℝ) else 0)

/-- Predicate stating that coordinate `i` does not appear anywhere in decision tree `T`. -/
def DecTree.NotQueries {n : ℕ} (i : Fin n) : DecTree n → Prop
  | .leaf _ => True
  | .branch j t0 t1 => j ≠ i ∧ t0.NotQueries i ∧ t1.NotQueries i

/-- Predicate stating that no coordinate is queried more than once along any root-to-leaf path. -/
def DecTree.NoRepeat {n : ℕ} : DecTree n → Prop
  | .leaf _ => True
  | .branch i t0 t1 => t0.NotQueries i ∧ t1.NotQueries i ∧ t0.NoRepeat ∧ t1.NoRepeat

/-- Restrict a decision tree `T` by fixing coordinate `i` to `b`, pruning all branches on `i`. -/
def DecTree.restrictTree {n : ℕ} (i : Fin n) (b : Bool) : DecTree n → DecTree n
  | .leaf v => .leaf v
  | .branch j t0 t1 =>
    if j = i then
      if b then t1.restrictTree i b else t0.restrictTree i b
    else
      .branch j (t0.restrictTree i b) (t1.restrictTree i b)

/-- Simplify a decision tree by pruning redundant repeated queries along every path. -/
def DecTree.simplify {n : ℕ} : DecTree n → DecTree n
  | .leaf v => .leaf v
  | .branch i t0 t1 => .branch i (t0.restrictTree i false).simplify (t1.restrictTree i true).simplify
termination_by T => T.leafSize
decreasing_by
  · have h : (t0.restrictTree i false).leafSize ≤ t0.leafSize := by
      clear * - ; induction t0 with
      | leaf _ => simp [DecTree.restrictTree, DecTree.leafSize]
      | branch j a b iha ihb =>
        simp only [DecTree.restrictTree]
        split_ifs <;> simp only [DecTree.leafSize] <;> omega
    have hpos : 1 ≤ t1.leafSize := by
      clear * - ; induction t1 with
      | leaf _ => simp [DecTree.leafSize]
      | branch _ _ _ ih0 _ => simp [DecTree.leafSize]; omega
    simp only [DecTree.leafSize]; omega
  · have h : (t1.restrictTree i true).leafSize ≤ t1.leafSize := by
      clear * - ; induction t1 with
      | leaf _ => simp [DecTree.restrictTree, DecTree.leafSize]
      | branch j a b iha ihb =>
        simp only [DecTree.restrictTree]
        split_ifs <;> simp only [DecTree.leafSize] <;> omega
    have hpos : 1 ≤ t0.leafSize := by
      clear * - ; induction t0 with
      | leaf _ => simp [DecTree.leafSize]
      | branch _ _ _ ih0 _ => simp [DecTree.leafSize]; omega
    simp only [DecTree.leafSize]; omega

/-- Every decision tree has at least one leaf (`1 ≤ T.leafSize`). -/
theorem DecTree.leafSize_pos {n : ℕ} : ∀ T : DecTree n, 1 ≤ T.leafSize
  | .leaf _ => Nat.le_refl 1
  | .branch _ t0 _ => by
      have h := t0.leafSize_pos
      simp only [DecTree.leafSize]; omega

/-- Real-cast leaf count is strictly positive (`0 < (T.leafSize : ℝ)`). -/
theorem DecTree.leafSize_cast_pos {n : ℕ} (T : DecTree n) : (0 : ℝ) < (T.leafSize : ℝ) := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one T.leafSize_pos

/-- Evaluation of `restrictTree i b T` equals `T.eval (setBit x i b)`. -/
theorem DecTree.restrictTree_eval {n : ℕ} (i : Fin n) (b : Bool) :
    ∀ (T : DecTree n) (x : BoolInput n), (T.restrictTree i b).eval x = T.eval (setBit x i b)
  | .leaf _, _ => rfl
  | .branch j t0 t1, x => by
      simp only [DecTree.restrictTree, DecTree.eval]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, setBit_self]
        cases b <;> simp [DecTree.restrictTree_eval]
      · simp only [hji, ↓reduceIte, DecTree.eval, setBit_ne x b hji]
        cases x j <;> simp [DecTree.restrictTree_eval]

/-- Restriction never increases leaf count. -/
theorem DecTree.restrictTree_leafSize_le {n : ℕ} (i : Fin n) (b : Bool) :
    ∀ T : DecTree n, (T.restrictTree i b).leafSize ≤ T.leafSize
  | .leaf _ => Nat.le_refl 1
  | .branch j t0 t1 => by
      have h0 := t0.restrictTree_leafSize_le i b
      have h1 := t1.restrictTree_leafSize_le i b
      simp only [DecTree.restrictTree]
      split_ifs <;> simp only [DecTree.leafSize] <;> omega

/-- Restriction never increases worst-case depth. -/
theorem DecTree.restrictTree_depth_le {n : ℕ} (i : Fin n) (b : Bool) :
    ∀ T : DecTree n, (T.restrictTree i b).depth ≤ T.depth
  | .leaf _ => Nat.le_refl 0
  | .branch j t0 t1 => by
      have h0 := t0.restrictTree_depth_le i b
      have h1 := t1.restrictTree_depth_le i b
      simp only [DecTree.restrictTree]
      split_ifs <;> simp only [DecTree.depth] <;> omega

/-- Restriction removes all queries to coordinate `i`. -/
theorem DecTree.restrictTree_notQueries {n : ℕ} (i : Fin n) (b : Bool) :
    ∀ T : DecTree n, (T.restrictTree i b).NotQueries i
  | .leaf _ => trivial
  | .branch j t0 t1 => by
      simp only [DecTree.restrictTree]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        cases b
        · exact t0.restrictTree_notQueries j false
        · exact t1.restrictTree_notQueries j true
      · simp only [hji, ↓reduceIte, DecTree.NotQueries]
        exact ⟨hji, t0.restrictTree_notQueries i b, t1.restrictTree_notQueries i b⟩

/-- Restriction preserves `NotQueries k` for every coordinate `k`. -/
theorem DecTree.restrictTree_notQueries_of_notQueries {n : ℕ} {i k : Fin n} (b : Bool) :
    ∀ {T : DecTree n}, T.NotQueries k → (T.restrictTree i b).NotQueries k
  | .leaf _, _ => trivial
  | .branch j t0 t1, ⟨hjk, h0, h1⟩ => by
      simp only [DecTree.restrictTree]
      split_ifs
      · exact t1.restrictTree_notQueries_of_notQueries b h1
      · exact t0.restrictTree_notQueries_of_notQueries b h0
      · exact ⟨hjk, t0.restrictTree_notQueries_of_notQueries b h0,
          t1.restrictTree_notQueries_of_notQueries b h1⟩

/-- If `T.NotQueries i`, then `T.eval` is independent of bit `i`. -/
theorem DecTree.eval_setBit_of_notQueries {n : ℕ} {i : Fin n} :
    ∀ {T : DecTree n}, T.NotQueries i → ∀ x b, T.eval (setBit x i b) = T.eval x
  | .leaf _, _, _, _ => rfl
  | .branch j t0 t1, ⟨hji, h0, h1⟩, x, b => by
      simp only [DecTree.eval, setBit_ne x b hji]
      cases x j
      · exact t0.eval_setBit_of_notQueries h0 x b
      · exact t1.eval_setBit_of_notQueries h1 x b

/-- If `T.NotQueries i`, then `T.pathLen` is independent of bit `i`. -/
theorem DecTree.pathLen_setBit_of_notQueries {n : ℕ} {i : Fin n} :
    ∀ {T : DecTree n}, T.NotQueries i → ∀ x b, T.pathLen (setBit x i b) = T.pathLen x
  | .leaf _, _, _, _ => rfl
  | .branch j t0 t1, ⟨hji, h0, h1⟩, x, b => by
      simp only [DecTree.pathLen, setBit_ne x b hji]
      cases x j <;> simp [t0.pathLen_setBit_of_notQueries h0, t1.pathLen_setBit_of_notQueries h1]

/-- If `T.NotQueries i`, then `T.queriesOn x j` is independent of bit `i`. -/
theorem DecTree.queriesOn_setBit_of_notQueries {n : ℕ} {i : Fin n} :
    ∀ {T : DecTree n}, T.NotQueries i → ∀ x b j, T.queriesOn (setBit x i b) j = T.queriesOn x j
  | .leaf _, _, _, _, _ => rfl
  | .branch k t0 t1, ⟨hki, h0, h1⟩, x, b, j => by
      simp only [DecTree.queriesOn, setBit_ne x b hki]
      cases x k <;> simp [t0.queriesOn_setBit_of_notQueries h0, t1.queriesOn_setBit_of_notQueries h1]

/-- If `T.NotQueries i`, then `T.queriesOn x i = false`. -/
theorem DecTree.queriesOn_eq_false_of_notQueries {n : ℕ} {i : Fin n} :
    ∀ {T : DecTree n}, T.NotQueries i → ∀ x, T.queriesOn x i = false
  | .leaf _, _, _ => rfl
  | .branch j t0 t1, ⟨hji, h0, h1⟩, x => by
      simp only [DecTree.queriesOn, beq_eq_false_iff_ne.mpr hji, Bool.false_or]
      cases x j
      · exact t0.queriesOn_eq_false_of_notQueries h0 x
      · exact t1.queriesOn_eq_false_of_notQueries h1 x

/-- Restriction never increases `pathLen` on `setBit x i b`. -/
theorem DecTree.restrictTree_pathLen_le {n : ℕ} (i : Fin n) (b : Bool) :
    ∀ (T : DecTree n) (x : BoolInput n),
      (T.restrictTree i b).pathLen x ≤ T.pathLen (setBit x i b)
  | .leaf _, _ => Nat.le_refl 0
  | .branch j t0 t1, x => by
      simp only [DecTree.restrictTree, DecTree.pathLen]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, setBit_self]
        cases b
        · exact Nat.le_trans (t0.restrictTree_pathLen_le j false x) (Nat.le_add_left _ 1)
        · exact Nat.le_trans (t1.restrictTree_pathLen_le j true x) (Nat.le_add_left _ 1)
      · simp only [hji, ↓reduceIte, DecTree.pathLen, setBit_ne x b hji]
        cases x j
        · exact Nat.add_le_add_left (t0.restrictTree_pathLen_le i b x) 1
        · exact Nat.add_le_add_left (t1.restrictTree_pathLen_le i b x) 1

/-- Every query made by `restrictTree i b T` on `x` is also made by `T` on `setBit x i b`. -/
theorem DecTree.restrictTree_queriesOn_imp {n : ℕ} (i : Fin n) (b : Bool) :
    ∀ (T : DecTree n) (x : BoolInput n) (k : Fin n),
      (T.restrictTree i b).queriesOn x k = true → T.queriesOn (setBit x i b) k = true
  | .leaf _, _, _, h => by simp [DecTree.restrictTree, DecTree.queriesOn] at h
  | .branch j t0 t1, x, k, h => by
      simp only [DecTree.restrictTree] at h
      simp only [DecTree.queriesOn]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte] at h
        simp only [setBit_self, Bool.or_eq_true]
        right
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact t0.restrictTree_queriesOn_imp j false x k h
        · simp only [↓reduceIte] at h ⊢
          exact t1.restrictTree_queriesOn_imp j true x k h
      · simp only [hji, ↓reduceIte, DecTree.queriesOn, Bool.or_eq_true] at h
        simp only [setBit_ne x b hji, Bool.or_eq_true]
        rcases h with hjk | hsub
        · exact Or.inl hjk
        · right
          cases hxj : x j
          · simp only [hxj, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
            exact t0.restrictTree_queriesOn_imp i b x k hsub
          · simp only [hxj, ↓reduceIte] at hsub ⊢
            exact t1.restrictTree_queriesOn_imp i b x k hsub

/-- `simplify` preserves `NotQueries k`. -/
theorem DecTree.simplify_notQueries {n : ℕ} {k : Fin n} (T : DecTree n) :
    T.NotQueries k → T.simplify.NotQueries k := by
  induction hsz : T.leafSize using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    cases T with
    | leaf _ => intro _; simp [DecTree.simplify, DecTree.NotQueries]
    | branch i t0 t1 =>
      intro ⟨hik, h0, h1⟩
      rw [DecTree.simplify]
      have h0le := t0.restrictTree_leafSize_le i false
      have h1le := t1.restrictTree_leafSize_le i true
      have hp0 := t0.leafSize_pos
      have hp1 := t1.leafSize_pos
      simp only [DecTree.leafSize] at hsz
      refine ⟨hik, ?_, ?_⟩
      · exact ih _ (by omega) _ rfl (t0.restrictTree_notQueries_of_notQueries false h0)
      · exact ih _ (by omega) _ rfl (t1.restrictTree_notQueries_of_notQueries true h1)

/-- `simplify T` satisfies `NoRepeat` (no variable queried twice on any path). -/
theorem DecTree.simplify_noRepeat {n : ℕ} (T : DecTree n) : T.simplify.NoRepeat := by
  induction hsz : T.leafSize using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    cases T with
    | leaf _ => simp [DecTree.simplify, DecTree.NoRepeat]
    | branch i t0 t1 =>
      rw [DecTree.simplify]
      have h0le := t0.restrictTree_leafSize_le i false
      have h1le := t1.restrictTree_leafSize_le i true
      have hp0 := t0.leafSize_pos
      have hp1 := t1.leafSize_pos
      simp only [DecTree.leafSize] at hsz
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (t0.restrictTree i false).simplify_notQueries (t0.restrictTree_notQueries i false)
      · exact (t1.restrictTree i true).simplify_notQueries (t1.restrictTree_notQueries i true)
      · exact ih _ (by omega) _ rfl
      · exact ih _ (by omega) _ rfl

/-- `simplify T` computes the exact same Boolean function as `T`. -/
theorem DecTree.simplify_eval {n : ℕ} (T : DecTree n) (x : BoolInput n) :
    T.simplify.eval x = T.eval x := by
  induction hsz : T.leafSize using Nat.strong_induction_on generalizing T x with
  | _ m ih =>
    cases T with
    | leaf _ => simp [DecTree.simplify, DecTree.eval]
    | branch i t0 t1 =>
      rw [DecTree.simplify]
      have h0le := t0.restrictTree_leafSize_le i false
      have h1le := t1.restrictTree_leafSize_le i true
      have hp0 := t0.leafSize_pos
      have hp1 := t1.leafSize_pos
      simp only [DecTree.leafSize] at hsz
      simp only [DecTree.eval]
      cases hxi : x i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih _ (by omega) (t0.restrictTree i false) x rfl, t0.restrictTree_eval i false x]
        have hset : setBit x i false = x := by rw [← hxi, setBit_same]
        rw [hset]
      · simp only [↓reduceIte]
        rw [ih _ (by omega) (t1.restrictTree i true) x rfl, t1.restrictTree_eval i true x]
        have hset : setBit x i true = x := by rw [← hxi, setBit_same]
        rw [hset]

/-- `simplify T` never increases `leafSize`. -/
theorem DecTree.simplify_leafSize_le {n : ℕ} (T : DecTree n) :
    T.simplify.leafSize ≤ T.leafSize := by
  induction hsz : T.leafSize using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    cases T with
    | leaf _ => simp [DecTree.simplify, hsz]
    | branch i t0 t1 =>
      rw [DecTree.simplify]
      have h0le := t0.restrictTree_leafSize_le i false
      have h1le := t1.restrictTree_leafSize_le i true
      have hp0 := t0.leafSize_pos
      have hp1 := t1.leafSize_pos
      simp only [DecTree.leafSize] at hsz ⊢
      have ih0 := ih (t0.restrictTree i false).leafSize (by omega) (t0.restrictTree i false) rfl
      have ih1 := ih (t1.restrictTree i true).leafSize (by omega) (t1.restrictTree i true) rfl
      omega

/-- `simplify T` never increases `pathLen` on any input `x`. -/
theorem DecTree.simplify_pathLen_le {n : ℕ} (T : DecTree n) (x : BoolInput n) :
    T.simplify.pathLen x ≤ T.pathLen x := by
  induction hsz : T.leafSize using Nat.strong_induction_on generalizing T x with
  | _ m ih =>
    cases T with
    | leaf _ => simp [DecTree.simplify]
    | branch i t0 t1 =>
      rw [DecTree.simplify]
      have h0le := t0.restrictTree_leafSize_le i false
      have h1le := t1.restrictTree_leafSize_le i true
      have hp0 := t0.leafSize_pos
      have hp1 := t1.leafSize_pos
      simp only [DecTree.leafSize] at hsz
      simp only [DecTree.pathLen]
      cases hxi : x i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := ih (t0.restrictTree i false).leafSize (by omega) (t0.restrictTree i false) x rfl
        have h2 := t0.restrictTree_pathLen_le i false x
        have hset : setBit x i false = x := by rw [← hxi, setBit_same]
        rw [hset] at h2
        omega
      · simp only [↓reduceIte]
        have h1 := ih (t1.restrictTree i true).leafSize (by omega) (t1.restrictTree i true) x rfl
        have h2 := t1.restrictTree_pathLen_le i true x
        have hset : setBit x i true = x := by rw [← hxi, setBit_same]
        rw [hset] at h2
        omega

/-- `simplify T` never increases `avgDepth`. -/
theorem DecTree.simplify_avgDepth_le {n : ℕ} (T : DecTree n) :
    T.simplify.avgDepth ≤ T.avgDepth :=
  unifExpect_mono fun x => by exact_mod_cast T.simplify_pathLen_le x

/-- Every query made by `simplify T` on `x` is also made by `T` on `x`. -/
theorem DecTree.simplify_queriesOn_imp {n : ℕ} (T : DecTree n) (x : BoolInput n) (k : Fin n) :
    T.simplify.queriesOn x k = true → T.queriesOn x k = true := by
  induction hsz : T.leafSize using Nat.strong_induction_on generalizing T x with
  | _ m ih =>
    cases T with
    | leaf _ => intro h; simp [DecTree.simplify, DecTree.queriesOn] at h
    | branch i t0 t1 =>
      rw [DecTree.simplify]
      intro h
      have h0le := t0.restrictTree_leafSize_le i false
      have h1le := t1.restrictTree_leafSize_le i true
      have hp0 := t0.leafSize_pos
      have hp1 := t1.leafSize_pos
      simp only [DecTree.leafSize] at hsz
      simp only [DecTree.queriesOn, Bool.or_eq_true] at h ⊢
      rcases h with hik | hsub
      · exact Or.inl hik
      · right
        cases hxi : x i
        · simp only [hxi, Bool.false_eq_true, ↓reduceIte] at hsub
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 := ih (t0.restrictTree i false).leafSize (by omega) (t0.restrictTree i false) x rfl hsub
          have h2 := t0.restrictTree_queriesOn_imp i false x k h1
          have hset : setBit x i false = x := by rw [← hxi, setBit_same]
          rwa [hset] at h2
        · simp only [hxi, ↓reduceIte] at hsub
          simp only [↓reduceIte]
          have h1 := ih (t1.restrictTree i true).leafSize (by omega) (t1.restrictTree i true) x rfl hsub
          have h2 := t1.restrictTree_queriesOn_imp i true x k h1
          have hset : setBit x i true = x := by rw [← hxi, setBit_same]
          rwa [hset] at h2

/-- `simplify T` never increases any reveal probability `revealProb T k`. -/
theorem DecTree.simplify_revealProb_le {n : ℕ} (T : DecTree n) (k : Fin n) :
    T.simplify.revealProb k ≤ T.revealProb k := by
  apply unifExpect_mono
  intro x
  split_ifs with h1 h2
  · exact le_refl 1
  · exfalso; exact h2 (T.simplify_queriesOn_imp x k h1)
  · norm_num
  · exact le_refl 0

/-- Path length never exceeds worst-case depth. -/
theorem DecTree.pathLen_le_depth {n : ℕ} :
    ∀ (T : DecTree n) (x : BoolInput n), T.pathLen x ≤ T.depth
  | .leaf _, _ => Nat.le_refl 0
  | .branch i t0 t1, x => by
      simp only [DecTree.pathLen, DecTree.depth]
      cases x i
      · simp only [Bool.false_eq_true, ↓reduceIte]; have h := t0.pathLen_le_depth x; omega
      · simp only [↓reduceIte]; have h := t1.pathLen_le_depth x; omega

/-- Average depth never exceeds worst-case depth. -/
theorem avgDepth_le_depth {n : ℕ} (T : DecTree n) : T.avgDepth ≤ (T.depth : ℝ) := by
  calc T.avgDepth ≤ unifExpect (fun _ : BoolInput n => (T.depth : ℝ)) :=
        unifExpect_mono fun x => by exact_mod_cast T.pathLen_le_depth x
    _ = (T.depth : ℝ) := unifExpect_const _

/-- If `T` does not query `j` along its path on `x`, then flipping bit `j` does not change `T.eval`. -/
theorem DecTree.eval_flipBit_eq_of_not_queriesOn {n : ℕ} :
    ∀ (T : DecTree n) (x : BoolInput n) (j : Fin n),
      T.queriesOn x j = false → T.eval (flipBit x j) = T.eval x
  | .leaf _, _, _, _ => rfl
  | .branch i t0 t1, x, j, h => by
      simp only [DecTree.queriesOn, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      rcases h with ⟨hij, hsub⟩
      simp only [DecTree.eval, flipBit_ne x hij]
      cases hxi : x i
      · simp only [hxi, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
        exact t0.eval_flipBit_eq_of_not_queriesOn x j hsub
      · simp only [hxi, ↓reduceIte] at hsub ⊢
        exact t1.eval_flipBit_eq_of_not_queriesOn x j hsub

/-- Coordinate influence is bounded above by reveal probability: `Inf_j(T) ≤ δ_j(T)`. -/
theorem coordInf_le_revealProb {n : ℕ} (T : DecTree n) (j : Fin n) :
    coordInf T.eval j ≤ T.revealProb j := by
  apply unifExpect_mono
  intro x
  split_ifs with h1 h2
  · exact le_refl 1
  · exfalso
    have hq : T.queriesOn x j = false := Bool.eq_false_iff.mpr h2
    exact h1 (T.eval_flipBit_eq_of_not_queriesOn x j hq).symm
  · norm_num
  · exact le_refl 0

/-- Along any input path `x`, the number of queried coordinates is at most `T.pathLen x`. -/
theorem DecTree.card_queriesOn_le_pathLen {n : ℕ} :
    ∀ (T : DecTree n) (x : BoolInput n),
      ((Finset.univ : Finset (Fin n)).filter (fun j => T.queriesOn x j = true)).card ≤ T.pathLen x
  | .leaf _, _ => by simp [DecTree.queriesOn, DecTree.pathLen]
  | .branch i t0 t1, x => by
      simp only [DecTree.pathLen]
      let S := (Finset.univ : Finset (Fin n)).filter
        (fun j => (if x i then t1.queriesOn x j else t0.queriesOn x j) = true)
      have hsub :
          (Finset.univ.filter (fun j : Fin n => (DecTree.branch i t0 t1).queriesOn x j = true)) ⊆
            insert i S := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, DecTree.queriesOn,
          Bool.or_eq_true, beq_iff_eq] at hj
        simp only [Finset.mem_insert, S, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr hrest
      have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le i S)
      cases hxi : x i
      · have ih := t0.card_queriesOn_le_pathLen x
        have hS : S = Finset.univ.filter (fun j : Fin n => t0.queriesOn x j = true) := by
          ext j; simp [S, hxi]
        rw [hS] at hcard; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have ih := t1.card_queriesOn_le_pathLen x
        have hS : S = Finset.univ.filter (fun j : Fin n => t1.queriesOn x j = true) := by
          ext j; simp [S, hxi]
        rw [hS] at hcard; simp only [↓reduceIte]; omega

/-- The sum of reveal probabilities is at most average depth: `∑_j δ_j(T) ≤ avgDepth T`. -/
theorem sum_revealProb_le_avgDepth {n : ℕ} (T : DecTree n) :
    ∑ j : Fin n, T.revealProb j ≤ T.avgDepth := by
  unfold DecTree.revealProb DecTree.avgDepth
  rw [← unifExpect_finset_sum]
  apply unifExpect_mono
  intro x
  have hsum :
      ∑ j : Fin n, (if T.queriesOn x j = true then (1 : ℝ) else 0) =
        (((Finset.univ : Finset (Fin n)).filter (fun j => T.queriesOn x j = true)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  exact_mod_cast T.card_queriesOn_le_pathLen x

/-- General decision-tree influence bound: `I(T) ≤ avgDepth T`. -/
theorem dt_influence_le_avgDepth {n : ℕ} (T : DecTree n) :
    totalInf T.eval ≤ T.avgDepth :=
  le_trans (Finset.sum_le_sum fun j _ => coordInf_le_revealProb T j) (sum_revealProb_le_avgDepth T)

/-- For a `NoRepeat` branch `branch i t0 t1`, average depth satisfies
`avgDepth = 1 + (avgDepth t0 + avgDepth t1) / 2`. -/
theorem DecTree.avgDepth_branch_of_noRepeat {n : ℕ} {i : Fin n} {t0 t1 : DecTree n}
    (h0 : t0.NotQueries i) (h1 : t1.NotQueries i) :
    (DecTree.branch i t0 t1).avgDepth = 1 + (t0.avgDepth + t1.avgDepth) / 2 := by
  unfold DecTree.avgDepth
  rw [unifExpect_cond _ i]
  have hf0 : (fun x => ((DecTree.branch i t0 t1).pathLen (setBit x i false) : ℝ)) =
      fun x => 1 + (t0.pathLen x : ℝ) := by
    funext x
    simp only [DecTree.pathLen, setBit_self, Bool.false_eq_true, ↓reduceIte, Nat.cast_add,
      Nat.cast_one]
    rw [t0.pathLen_setBit_of_notQueries h0 x false]
  have hf1 : (fun x => ((DecTree.branch i t0 t1).pathLen (setBit x i true) : ℝ)) =
      fun x => 1 + (t1.pathLen x : ℝ) := by
    funext x
    simp only [DecTree.pathLen, setBit_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    rw [t1.pathLen_setBit_of_notQueries h1 x true]
  rw [hf0, hf1, unifExpect_add, unifExpect_add, unifExpect_const]
  ring

/-- Entropy / AM-GM depth bound for `NoRepeat` trees: `2 ^ (avgDepth T) ≤ leafSize T`. -/
theorem dt_two_pow_avgDepth_le_leafSize_of_noRepeat {n : ℕ} :
    ∀ {T : DecTree n}, T.NoRepeat → (2 : ℝ) ^ T.avgDepth ≤ (T.leafSize : ℝ)
  | .leaf _, _ => by
      simp [DecTree.avgDepth, DecTree.pathLen, DecTree.leafSize]
  | .branch i t0 t1, ⟨h0, h1, hr0, hr1⟩ => by
      rw [DecTree.avgDepth_branch_of_noRepeat h0 h1]
      have ih0 := dt_two_pow_avgDepth_le_leafSize_of_noRepeat hr0
      have ih1 := dt_two_pow_avgDepth_le_leafSize_of_noRepeat hr1
      have ha : 0 ≤ (2 : ℝ) ^ (t0.avgDepth / 2) := by positivity
      have hb : 0 ≤ (2 : ℝ) ^ (t1.avgDepth / 2) := by positivity
      have hpow :
          (2 : ℝ) ^ (1 + (t0.avgDepth + t1.avgDepth) / 2) =
            2 * (2 : ℝ) ^ (t0.avgDepth / 2) * (2 : ℝ) ^ (t1.avgDepth / 2) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, add_div,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring
      have hsq0 : ((2 : ℝ) ^ (t0.avgDepth / 2)) ^ 2 = (2 : ℝ) ^ t0.avgDepth := by
        rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_halves]
      have hsq1 : ((2 : ℝ) ^ (t1.avgDepth / 2)) ^ 2 = (2 : ℝ) ^ t1.avgDepth := by
        rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_halves]
      have hamgm :
          2 * (2 : ℝ) ^ (t0.avgDepth / 2) * (2 : ℝ) ^ (t1.avgDepth / 2) ≤
            ((2 : ℝ) ^ (t0.avgDepth / 2)) ^ 2 + ((2 : ℝ) ^ (t1.avgDepth / 2)) ^ 2 := by
        nlinarith [sq_nonneg ((2 : ℝ) ^ (t0.avgDepth / 2) - (2 : ℝ) ^ (t1.avgDepth / 2))]
      rw [hpow]
      simp only [DecTree.leafSize, Nat.cast_add]
      linarith

/-- Entropy / AM-GM depth bound for every decision tree `T` (simplified tree):
`2 ^ (avgDepth T.simplify) ≤ leafSize T` and `avgDepth T.simplify ≤ log₂ (leafSize T)`. -/
theorem dt_avgDepth_simplify_le_log2_leafSize {n : ℕ} (T : DecTree n) :
    T.simplify.avgDepth ≤ Real.logb 2 (T.leafSize : ℝ) := by
  have hpow : (2 : ℝ) ^ T.simplify.avgDepth ≤ (T.leafSize : ℝ) :=
    le_trans (dt_two_pow_avgDepth_le_leafSize_of_noRepeat T.simplify_noRepeat)
      (by exact_mod_cast T.simplify_leafSize_le)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog

/-- For every `NoRepeat` decision tree `T`, `avgDepth T ≤ log₂ (leafSize T)`. -/
theorem dt_avgDepth_le_log2_leafSize {n : ℕ} {T : DecTree n} (hT : T.NoRepeat) :
    T.avgDepth ≤ Real.logb 2 (T.leafSize : ℝ) := by
  have hpow := dt_two_pow_avgDepth_le_leafSize_of_noRepeat hT
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog

/-! ## Section 5: O'Donnell–Servedio (2007) Monotone Decision-Tree Influence Bounds -/

/-- Three-term Cauchy–Schwarz inequality on `ℝ`:
`(u₁ v₁ + u₂ v₂ + u₃ v₃)² ≤ (u₁² + u₂² + u₃²)(v₁² + v₂² + v₃²)`. -/
theorem cauchy_schwarz_three (u₁ u₂ u₃ v₁ v₂ v₃ : ℝ) :
    (u₁ * v₁ + u₂ * v₂ + u₃ * v₃) ^ 2 ≤
      (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := by
  nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁), sq_nonneg (u₁ * v₃ - u₃ * v₁),
    sq_nonneg (u₂ * v₃ - u₃ * v₂)]

/-- **O'Donnell–Servedio Variance-Weighted Leaf-Size Influence Bound (Direct Induction):**
For every decision tree `T` computing a monotone Boolean function,
`I(T) ≤ 2 √(p (1 - p) · leafSize T)` where `p = acceptProb T.eval`.
Proved by strong induction on `T.leafSize` via `4 p (1 - p) = 2 p₀(1 - p₀) + 2 p₁(1 - p₁) + (p₁ - p₀)²`
and three-term Cauchy–Schwarz. -/
theorem os07_monotone_dt_influence_le_two_sqrt_var_size {n : ℕ} (T : DecTree n)
    (hmono : IsMonotone T.eval) :
    totalInf T.eval ≤ 2 * Real.sqrt (acceptProb T.eval * (1 - acceptProb T.eval) * (T.leafSize : ℝ)) := by
  induction hsz : T.leafSize using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    cases T with
    | leaf b =>
      have hinf : totalInf (DecTree.leaf b : DecTree n).eval = 0 := by
        unfold totalInf
        refine Finset.sum_eq_zero fun i _ => coordInf_eq_zero_of_indep fun _ => rfl
      rw [hinf]
      positivity
    | branch i t0 t1 =>
      let t0' := t0.restrictTree i false
      let t1' := t1.restrictTree i true
      have he0 : t0'.eval = restrictFn (DecTree.branch i t0 t1).eval i false := by
        funext x
        simp only [t0', restrictFn, DecTree.eval, setBit_self, Bool.false_eq_true, ↓reduceIte]
        exact t0.restrictTree_eval i false x
      have he1 : t1'.eval = restrictFn (DecTree.branch i t0 t1).eval i true := by
        funext x
        simp only [t1', restrictFn, DecTree.eval, setBit_self, ↓reduceIte]
        exact t1.restrictTree_eval i true x
      have hm0 : IsMonotone t0'.eval := by rw [he0]; exact isMonotone_restrictFn hmono i false
      have hm1 : IsMonotone t1'.eval := by rw [he1]; exact isMonotone_restrictFn hmono i true
      have hs0le : t0'.leafSize ≤ t0.leafSize := t0.restrictTree_leafSize_le i false
      have hs1le : t1'.leafSize ≤ t1.leafSize := t1.restrictTree_leafSize_le i true
      have hp0pos : 1 ≤ t0.leafSize := t0.leafSize_pos
      have hp1pos : 1 ≤ t1.leafSize := t1.leafSize_pos
      have hp0'pos : 1 ≤ t0'.leafSize := t0'.leafSize_pos
      have hp1'pos : 1 ≤ t1'.leafSize := t1'.leafSize_pos
      simp only [DecTree.leafSize] at hsz
      have ih0 := ih t0'.leafSize (by omega) t0' hm0 rfl
      have ih1 := ih t1'.leafSize (by omega) t1' hm1 rfl
      set p := acceptProb (DecTree.branch i t0 t1).eval
      set p0 := acceptProb t0'.eval
      set p1 := acceptProb t1'.eval
      set s0 : ℝ := (t0'.leafSize : ℝ)
      set s1 : ℝ := (t1'.leafSize : ℝ)
      set s : ℝ := ((DecTree.branch i t0 t1).leafSize : ℝ)
      have hp0_ge : 0 ≤ p0 := acceptProb_nonneg _
      have hp0_le : p0 ≤ 1 := acceptProb_le_one _
      have hp1_ge : 0 ≤ p1 := acceptProb_nonneg _
      have hp1_le : p1 ≤ 1 := acceptProb_le_one _
      have hp01 : p0 ≤ p1 := by
        dsimp only [p0, p1]; rw [he0, he1]; exact acceptProb_restrict_le_of_monotone hmono i
      have hp_avg : p = (p0 + p1) / 2 := by
        dsimp only [p, p0, p1]; rw [he0, he1]; exact acceptProb_cond _ i
      have hrec : totalInf (DecTree.branch i t0 t1).eval =
          (p1 - p0) + (totalInf t0'.eval + totalInf t1'.eval) / 2 := by
        dsimp only [p0, p1]; rw [he0, he1]; exact totalInf_cond_of_monotone hmono i
      have hstep : totalInf (DecTree.branch i t0 t1).eval ≤
          (p1 - p0) + Real.sqrt (p0 * (1 - p0) * s0) + Real.sqrt (p1 * (1 - p1) * s1) := by
        linarith
      have hprod0 :
          Real.sqrt (2 * p0 * (1 - p0)) * Real.sqrt (s0 / 2) = Real.sqrt (p0 * (1 - p0) * s0) := by
        rw [← Real.sqrt_mul (by nlinarith : 0 ≤ 2 * p0 * (1 - p0))]
        congr 1; ring
      have hprod1 :
          Real.sqrt (2 * p1 * (1 - p1)) * Real.sqrt (s1 / 2) = Real.sqrt (p1 * (1 - p1) * s1) := by
        rw [← Real.sqrt_mul (by nlinarith : 0 ≤ 2 * p1 * (1 - p1))]
        congr 1; ring
      have hcs := cauchy_schwarz_three (p1 - p0) (Real.sqrt (2 * p0 * (1 - p0)))
        (Real.sqrt (2 * p1 * (1 - p1))) 1 (Real.sqrt (s0 / 2)) (Real.sqrt (s1 / 2))
      rw [mul_one, hprod0, hprod1] at hcs
      have hsq_u :
          (p1 - p0) ^ 2 + (Real.sqrt (2 * p0 * (1 - p0))) ^ 2 +
            (Real.sqrt (2 * p1 * (1 - p1))) ^ 2 = 4 * p * (1 - p) := by
        rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith), hp_avg]
        ring
      have hs0_ge1 : (1 : ℝ) ≤ s0 := by dsimp only [s0]; exact_mod_cast hp0'pos
      have hs1_ge1 : (1 : ℝ) ≤ s1 := by dsimp only [s1]; exact_mod_cast hp1'pos
      have hs_sum : s0 + s1 ≤ s := by
        dsimp only [s0, s1, s, DecTree.leafSize]
        exact_mod_cast (by omega : t0'.leafSize + t1'.leafSize ≤ t0.leafSize + t1.leafSize)
      have hsq_v :
          (1 : ℝ) ^ 2 + (Real.sqrt (s0 / 2)) ^ 2 + (Real.sqrt (s1 / 2)) ^ 2 ≤ s := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        linarith
      rw [hsq_u] at hcs
      have hp_var_nn : 0 ≤ 4 * p * (1 - p) := by
        have hp_ge : 0 ≤ p := acceptProb_nonneg _
        have hp_le : p ≤ 1 := acceptProb_le_one _
        nlinarith
      have hsq_le :
          ((p1 - p0) + Real.sqrt (p0 * (1 - p0) * s0) + Real.sqrt (p1 * (1 - p1) * s1)) ^ 2 ≤
            4 * (p * (1 - p) * s) := by
        calc _ ≤ 4 * p * (1 - p) * ((1 : ℝ) ^ 2 + (Real.sqrt (s0 / 2)) ^ 2 + (Real.sqrt (s1 / 2)) ^ 2) := hcs
          _ ≤ 4 * p * (1 - p) * s := mul_le_mul_of_nonneg_left hsq_v hp_var_nn
          _ = 4 * (p * (1 - p) * s) := by ring
      have hrhs_eq : (2 * Real.sqrt (p * (1 - p) * s)) ^ 2 = 4 * (p * (1 - p) * s) := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
      have hbound :
          (p1 - p0) + Real.sqrt (p0 * (1 - p0) * s0) + Real.sqrt (p1 * (1 - p1) * s1) ≤
            2 * Real.sqrt (p * (1 - p) * s) := by
        have hnn : 0 ≤ 2 * Real.sqrt (p * (1 - p) * s) := by positivity
        nlinarith [sq_nonneg ((p1 - p0) + Real.sqrt (p0 * (1 - p0) * s0) +
          Real.sqrt (p1 * (1 - p1) * s1) - 2 * Real.sqrt (p * (1 - p) * s))]
      have hgoal : totalInf (DecTree.branch i t0 t1).eval ≤ 2 * Real.sqrt (p * (1 - p) * s) :=
        le_trans hstep hbound
      simpa only [s, DecTree.leafSize, hsz] using hgoal

/-- **O'Donnell–Servedio Square-Root Leaf-Size Bound:**
For every decision tree `T` computing a monotone Boolean function, `I(T) ≤ √(leafSize T)`. -/
theorem os07_monotone_dt_influence_le_sqrt_size {n : ℕ} (T : DecTree n)
    (hmono : IsMonotone T.eval) :
    totalInf T.eval ≤ Real.sqrt (T.leafSize : ℝ) := by
  have h1 := os07_monotone_dt_influence_le_two_sqrt_var_size T hmono
  set p := acceptProb T.eval
  have h4p : 4 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  have h2 : 2 * Real.sqrt (p * (1 - p) * (T.leafSize : ℝ)) =
      Real.sqrt (4 * p * (1 - p) * (T.leafSize : ℝ)) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1; ring
  rw [h2] at h1
  exact le_trans h1 (Real.sqrt_le_sqrt (by nlinarith [T.leafSize_cast_pos]))

/-- Signed sum of queried bits along the root-to-leaf path of `T` on input `x`:
`pathBias T x = ∑_{i queried on x} boolToPM (x i)`. -/
def DecTree.pathBias {n : ℕ} : DecTree n → BoolInput n → ℝ
  | .leaf _, _ => 0
  | .branch i t0 t1, x => boolToPM (x i) + if x i then t1.pathBias x else t0.pathBias x

/-- If `T.NotQueries i`, then `T.pathBias` does not depend on coordinate `i`. -/
theorem DecTree.pathBias_setBit_of_notQueries {n : ℕ} {i : Fin n} :
    ∀ {T : DecTree n}, T.NotQueries i → ∀ x b, T.pathBias (setBit x i b) = T.pathBias x
  | .leaf _, _, _, _ => rfl
  | .branch j t0 t1, ⟨hji, h0, h1⟩, x, b => by
      simp only [DecTree.pathBias, setBit_ne x b hji]
      cases x j <;> simp [t0.pathBias_setBit_of_notQueries h0, t1.pathBias_setBit_of_notQueries h1]

/-- For every `NoRepeat` decision tree `T`, the path bias has mean zero: `𝔼[pathBias T] = 0`. -/
theorem unifExpect_pathBias_eq_zero {n : ℕ} :
    ∀ {T : DecTree n}, T.NoRepeat → unifExpect T.pathBias = 0
  | .leaf _, _ => by simp [DecTree.pathBias]
  | .branch i t0 t1, ⟨h0, h1, hr0, hr1⟩ => by
      rw [unifExpect_cond _ i]
      have hf0 : (fun x => (DecTree.branch i t0 t1).pathBias (setBit x i false)) =
          fun x => -1 + t0.pathBias x := by
        funext x
        simp only [DecTree.pathBias, setBit_self, boolToPM, Bool.false_eq_true, ↓reduceIte]
        rw [t0.pathBias_setBit_of_notQueries h0 x false]
      have hf1 : (fun x => (DecTree.branch i t0 t1).pathBias (setBit x i true)) =
          fun x => 1 + t1.pathBias x := by
        funext x
        simp only [DecTree.pathBias, setBit_self, boolToPM, ↓reduceIte]
        rw [t1.pathBias_setBit_of_notQueries h1 x true]
      rw [hf0, hf1, unifExpect_add, unifExpect_add, unifExpect_const, unifExpect_const,
        unifExpect_pathBias_eq_zero hr0, unifExpect_pathBias_eq_zero hr1]
      ring

/-- **Wald's Martingale Identity for Decision Trees:**
For every `NoRepeat` decision tree `T`, `𝔼[(pathBias T x)²] = avgDepth T`. -/
theorem unifExpect_pathBias_sq_eq_avgDepth {n : ℕ} :
    ∀ {T : DecTree n}, T.NoRepeat →
      unifExpect (fun x => (T.pathBias x) ^ 2) = T.avgDepth
  | .leaf _, _ => by simp [DecTree.pathBias, DecTree.avgDepth, DecTree.pathLen]
  | .branch i t0 t1, ⟨h0, h1, hr0, hr1⟩ => by
      rw [unifExpect_cond _ i, DecTree.avgDepth_branch_of_noRepeat h0 h1]
      have hf0 : (fun x => ((DecTree.branch i t0 t1).pathBias (setBit x i false)) ^ 2) =
          fun x => 1 - 2 * t0.pathBias x + (t0.pathBias x) ^ 2 := by
        funext x
        simp only [DecTree.pathBias, setBit_self, boolToPM, Bool.false_eq_true, ↓reduceIte]
        rw [t0.pathBias_setBit_of_notQueries h0 x false]; ring
      have hf1 : (fun x => ((DecTree.branch i t0 t1).pathBias (setBit x i true)) ^ 2) =
          fun x => 1 + 2 * t1.pathBias x + (t1.pathBias x) ^ 2 := by
        funext x
        simp only [DecTree.pathBias, setBit_self, boolToPM, ↓reduceIte]
        rw [t1.pathBias_setBit_of_notQueries h1 x true]; ring
      rw [hf0, hf1, unifExpect_add, unifExpect_sub, unifExpect_const, unifExpect_const_mul,
        unifExpect_add, unifExpect_add, unifExpect_const, unifExpect_const_mul,
        unifExpect_pathBias_eq_zero hr0, unifExpect_pathBias_eq_zero hr1,
        unifExpect_pathBias_sq_eq_avgDepth hr0, unifExpect_pathBias_sq_eq_avgDepth hr1]
      ring

/-- For every `NoRepeat` decision tree `T`, the degree-1 Fourier sum equals `𝔼[sgnFn T.eval · pathBias T]`. -/
theorem sum_deg1_fourier_eq_unifExpect_pathBias {n : ℕ} :
    ∀ {T : DecTree n}, T.NoRepeat →
      ∑ j : Fin n, fourierCoeff (sgnFn T.eval) {j} =
        unifExpect (fun x => sgnFn T.eval x * T.pathBias x)
  | .leaf b, _ => by
      have hzero : ∀ j : Fin n, fourierCoeff (sgnFn (DecTree.leaf b : DecTree n).eval) {j} = 0 := by
        intro j
        unfold fourierCoeff
        have h : (fun x : BoolInput n => sgnFn (DecTree.leaf b).eval x * chi {j} x) =
            fun x => boolToPM b * chi {j} x := by funext x; rfl
        rw [h, unifExpect_const_mul, unifExpect_chi_eq_zero (Finset.singleton_ne_empty j), mul_zero]
      simp [DecTree.pathBias, hzero]
  | .branch i t0 t1, ⟨h0, h1, hr0, hr1⟩ => by
      have ih0 := sum_deg1_fourier_eq_unifExpect_pathBias hr0
      have ih1 := sum_deg1_fourier_eq_unifExpect_pathBias hr1
      have hdeg0_i : fourierCoeff (sgnFn t0.eval) {i} = 0 := by
        unfold fourierCoeff
        rw [unifExpect_cond _ i]
        have ha : (fun x => sgnFn t0.eval (setBit x i false) * chi {i} (setBit x i false)) =
            fun x => (-1 : ℝ) * sgnFn t0.eval x := by
          funext x
          simp only [chi_singleton, setBit_self, boolToPM, Bool.false_eq_true, ↓reduceIte]
          rw [show sgnFn t0.eval (setBit x i false) = sgnFn t0.eval x by
            simp [sgnFn, t0.eval_setBit_of_notQueries h0]]
          ring
        have hb : (fun x => sgnFn t0.eval (setBit x i true) * chi {i} (setBit x i true)) =
            fun x => sgnFn t0.eval x := by
          funext x
          simp only [chi_singleton, setBit_self, boolToPM, ↓reduceIte, mul_one]
          simp [sgnFn, t0.eval_setBit_of_notQueries h0]
        rw [ha, hb, unifExpect_const_mul]; ring
      have hdeg1_i : fourierCoeff (sgnFn t1.eval) {i} = 0 := by
        unfold fourierCoeff
        rw [unifExpect_cond _ i]
        have ha : (fun x => sgnFn t1.eval (setBit x i false) * chi {i} (setBit x i false)) =
            fun x => (-1 : ℝ) * sgnFn t1.eval x := by
          funext x
          simp only [chi_singleton, setBit_self, boolToPM, Bool.false_eq_true, ↓reduceIte]
          rw [show sgnFn t1.eval (setBit x i false) = sgnFn t1.eval x by
            simp [sgnFn, t1.eval_setBit_of_notQueries h1]]
          ring
        have hb : (fun x => sgnFn t1.eval (setBit x i true) * chi {i} (setBit x i true)) =
            fun x => sgnFn t1.eval x := by
          funext x
          simp only [chi_singleton, setBit_self, boolToPM, ↓reduceIte, mul_one]
          simp [sgnFn, t1.eval_setBit_of_notQueries h1]
        rw [ha, hb, unifExpect_const_mul]; ring
      have hself : fourierCoeff (sgnFn (DecTree.branch i t0 t1).eval) {i} =
          (unifExpect (sgnFn t1.eval) - unifExpect (sgnFn t0.eval)) / 2 := by
        unfold fourierCoeff
        rw [unifExpect_cond _ i]
        have ha : (fun x => sgnFn (DecTree.branch i t0 t1).eval (setBit x i false) *
            chi {i} (setBit x i false)) = fun x => (-1 : ℝ) * sgnFn t0.eval x := by
          funext x
          simp only [sgnFn, DecTree.eval, setBit_self, Bool.false_eq_true, ↓reduceIte, chi_singleton,
            boolToPM]
          rw [t0.eval_setBit_of_notQueries h0]; ring
        have hb : (fun x => sgnFn (DecTree.branch i t0 t1).eval (setBit x i true) *
            chi {i} (setBit x i true)) = fun x => sgnFn t1.eval x := by
          funext x
          simp only [sgnFn, DecTree.eval, setBit_self, ↓reduceIte, chi_singleton, boolToPM]
          rw [t1.eval_setBit_of_notQueries h1]; ring
        rw [ha, hb, unifExpect_const_mul]; ring
      have hother : ∀ j : Fin n, j ≠ i →
          fourierCoeff (sgnFn (DecTree.branch i t0 t1).eval) {j} =
            (fourierCoeff (sgnFn t0.eval) {j} + fourierCoeff (sgnFn t1.eval) {j}) / 2 := by
        intro j hji
        unfold fourierCoeff
        rw [unifExpect_cond _ i]
        have ha : (fun x => sgnFn (DecTree.branch i t0 t1).eval (setBit x i false) *
            chi {j} (setBit x i false)) = fun x => sgnFn t0.eval x * chi {j} x := by
          funext x
          simp only [sgnFn, DecTree.eval, setBit_self, Bool.false_eq_true, ↓reduceIte, chi_singleton,
            setBit_ne x false hji]
          rw [t0.eval_setBit_of_notQueries h0]
        have hb : (fun x => sgnFn (DecTree.branch i t0 t1).eval (setBit x i true) *
            chi {j} (setBit x i true)) = fun x => sgnFn t1.eval x * chi {j} x := by
          funext x
          simp only [sgnFn, DecTree.eval, setBit_self, ↓reduceIte, chi_singleton,
            setBit_ne x true hji]
          rw [t1.eval_setBit_of_notQueries h1]
        rw [ha, hb]
      have hlhs :
          ∑ j : Fin n, fourierCoeff (sgnFn (DecTree.branch i t0 t1).eval) {j} =
            (unifExpect (sgnFn t1.eval) - unifExpect (sgnFn t0.eval)) / 2 +
              (unifExpect (fun x => sgnFn t0.eval x * t0.pathBias x) +
               unifExpect (fun x => sgnFn t1.eval x * t1.pathBias x)) / 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hself]
        congr 1
        rw [← ih0, ← ih1]
        rw [← Finset.add_sum_erase Finset.univ (fun j => fourierCoeff (sgnFn t0.eval) {j})
          (Finset.mem_univ i), hdeg0_i, zero_add]
        rw [← Finset.add_sum_erase Finset.univ (fun j => fourierCoeff (sgnFn t1.eval) {j})
          (Finset.mem_univ i), hdeg1_i, zero_add]
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => hother j (Finset.ne_of_mem_erase hj)
      rw [hlhs]
      symm
      rw [unifExpect_cond _ i]
      have ha : (fun x => sgnFn (DecTree.branch i t0 t1).eval (setBit x i false) *
          (DecTree.branch i t0 t1).pathBias (setBit x i false)) =
          fun x => (-1 : ℝ) * sgnFn t0.eval x + sgnFn t0.eval x * t0.pathBias x := by
        funext x
        simp only [sgnFn, DecTree.eval, DecTree.pathBias, setBit_self, Bool.false_eq_true,
          ↓reduceIte, boolToPM]
        rw [t0.eval_setBit_of_notQueries h0, t0.pathBias_setBit_of_notQueries h0]; ring
      have hb : (fun x => sgnFn (DecTree.branch i t0 t1).eval (setBit x i true) *
          (DecTree.branch i t0 t1).pathBias (setBit x i true)) =
          fun x => sgnFn t1.eval x + sgnFn t1.eval x * t1.pathBias x := by
        funext x
        simp only [sgnFn, DecTree.eval, DecTree.pathBias, setBit_self, ↓reduceIte, boolToPM]
        rw [t1.eval_setBit_of_notQueries h1, t1.pathBias_setBit_of_notQueries h1]; ring
      rw [ha, hb, unifExpect_add, unifExpect_const_mul, unifExpect_add]
      ring

/-- **O'Donnell–Servedio (2007) Theorem 2 (Variance-Weighted Average-Depth Form):**
For every decision tree `T` computing a monotone Boolean function,
`I(T) ≤ 2 √(p (1 - p) · avgDepth T)`. -/
theorem os07_monotone_dt_influence_le_two_sqrt_var_avgDepth {n : ℕ} (T : DecTree n)
    (hmono : IsMonotone T.eval) :
    totalInf T.eval ≤ 2 * Real.sqrt (acceptProb T.eval * (1 - acceptProb T.eval) * T.avgDepth) := by
  let S := T.simplify
  have heq : S.eval = T.eval := funext T.simplify_eval
  have hSmono : IsMonotone S.eval := by rwa [heq]
  have hSrep : S.NoRepeat := T.simplify_noRepeat
  have hinf : totalInf S.eval =
      unifExpect (fun x => (sgnFn S.eval x - unifExpect (sgnFn S.eval)) * S.pathBias x) := by
    rw [totalInf_eq_sum_deg1_of_monotone hSmono, sum_deg1_fourier_eq_unifExpect_pathBias hSrep]
    have hsplit :
        (fun x => (sgnFn S.eval x - unifExpect (sgnFn S.eval)) * S.pathBias x) =
          fun x => sgnFn S.eval x * S.pathBias x - unifExpect (sgnFn S.eval) * S.pathBias x := by
      funext x; ring
    rw [hsplit, unifExpect_sub, unifExpect_const_mul, unifExpect_pathBias_eq_zero hSrep]
    ring
  have hcs := unifExpect_mul_sq_le (fun x => sgnFn S.eval x - unifExpect (sgnFn S.eval)) S.pathBias
  rw [← hinf, unifExpect_pathBias_sq_eq_avgDepth hSrep] at hcs
  change (totalInf S.eval) ^ 2 ≤ variance (sgnFn S.eval) * S.avgDepth at hcs
  rw [variance_sgnFn_eq, heq] at hcs
  have havg_le : S.avgDepth ≤ T.avgDepth := T.simplify_avgDepth_le
  have hvar_nn : 0 ≤ 4 * acceptProb T.eval * (1 - acceptProb T.eval) := by
    have hp0 := acceptProb_nonneg T.eval
    have hp1 := acceptProb_le_one T.eval
    nlinarith
  have hsq : (totalInf T.eval) ^ 2 ≤ 4 * (acceptProb T.eval * (1 - acceptProb T.eval) * T.avgDepth) := by
    calc (totalInf T.eval) ^ 2
      _ ≤ 4 * acceptProb T.eval * (1 - acceptProb T.eval) * S.avgDepth := hcs
      _ ≤ 4 * acceptProb T.eval * (1 - acceptProb T.eval) * T.avgDepth :=
          mul_le_mul_of_nonneg_left havg_le hvar_nn
      _ = 4 * (acceptProb T.eval * (1 - acceptProb T.eval) * T.avgDepth) := by ring
  have havg_nn : 0 ≤ T.avgDepth := unifExpect_nonneg fun x => by positivity
  have hrad_nn : 0 ≤ acceptProb T.eval * (1 - acceptProb T.eval) * T.avgDepth := by
    have hp0 := acceptProb_nonneg T.eval
    have hp1 := acceptProb_le_one T.eval
    nlinarith
  have hrhs_sq : (2 * Real.sqrt (acceptProb T.eval * (1 - acceptProb T.eval) * T.avgDepth)) ^ 2 =
      4 * (acceptProb T.eval * (1 - acceptProb T.eval) * T.avgDepth) := by
    rw [mul_pow, Real.sq_sqrt hrad_nn]; ring
  have hnn_rhs : 0 ≤ 2 * Real.sqrt (acceptProb T.eval * (1 - acceptProb T.eval) * T.avgDepth) := by
    positivity
  nlinarith [sq_nonneg (totalInf T.eval -
    2 * Real.sqrt (acceptProb T.eval * (1 - acceptProb T.eval) * T.avgDepth))]

/-- **O'Donnell–Servedio (2007) Theorem 2 (Average-Depth Form):**
For every decision tree `T` computing a monotone Boolean function, `I(T) ≤ √(avgDepth T)`. -/
theorem os07_monotone_dt_influence_le_sqrt_avgDepth {n : ℕ} (T : DecTree n)
    (hmono : IsMonotone T.eval) :
    totalInf T.eval ≤ Real.sqrt T.avgDepth := by
  have h1 := os07_monotone_dt_influence_le_two_sqrt_var_avgDepth T hmono
  set p := acceptProb T.eval
  have havg_nn : 0 ≤ T.avgDepth := unifExpect_nonneg fun x => by positivity
  have hp0 : 0 ≤ p := acceptProb_nonneg T.eval
  have hp1 : p ≤ 1 := acceptProb_le_one T.eval
  have h2 : 2 * Real.sqrt (p * (1 - p) * T.avgDepth) =
      Real.sqrt (4 * p * (1 - p) * T.avgDepth) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1; ring
  rw [h2] at h1
  have h4p : 4 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  exact le_trans h1 (Real.sqrt_le_sqrt (by nlinarith))

/-- **O'Donnell–Servedio (2007) Theorem 2 (Variance-Weighted `log₂ s` Form):**
For every decision tree `T` computing a monotone Boolean function,
`I(T) ≤ 2 √(p (1 - p) · log₂ (leafSize T))`. -/
theorem os07_monotone_dt_influence_le_two_sqrt_var_log2_size {n : ℕ} (T : DecTree n)
    (hmono : IsMonotone T.eval) :
    totalInf T.eval ≤
      2 * Real.sqrt (acceptProb T.eval * (1 - acceptProb T.eval) *
        Real.logb 2 (T.leafSize : ℝ)) := by
  let S := T.simplify
  have heq : S.eval = T.eval := funext T.simplify_eval
  have hSmono : IsMonotone S.eval := by rwa [heq]
  have h1 := os07_monotone_dt_influence_le_two_sqrt_var_avgDepth S hSmono
  rw [heq] at h1
  have hlog := dt_avgDepth_simplify_le_log2_leafSize T
  have hp0 := acceptProb_nonneg T.eval
  have hp1 := acceptProb_le_one T.eval
  have hvar : 0 ≤ acceptProb T.eval * (1 - acceptProb T.eval) := by nlinarith
  exact le_trans h1 (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog hvar)) (by norm_num))

/-- **O'Donnell–Servedio (2007) Theorem 2 (`√(log₂ s)` Form):**
For every decision tree `T` computing a monotone Boolean function,
`I(T) ≤ √(log₂ (leafSize T))`. -/
theorem os07_monotone_dt_influence_le_sqrt_log2_size {n : ℕ} (T : DecTree n)
    (hmono : IsMonotone T.eval) :
    totalInf T.eval ≤ Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) := by
  let S := T.simplify
  have heq : S.eval = T.eval := funext T.simplify_eval
  have hSmono : IsMonotone S.eval := by rwa [heq]
  have h1 := os07_monotone_dt_influence_le_sqrt_avgDepth S hSmono
  rw [heq] at h1
  exact le_trans h1 (Real.sqrt_le_sqrt (dt_avgDepth_simplify_le_log2_leafSize T))

end PNP.OS07MonotoneDT
