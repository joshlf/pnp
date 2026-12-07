/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RS81OracleNondetTimeCore

/-!
# Rackoff–Seiferas (1981): Relativized `NTIME` Collapse, Dichotomy, and Space-vs-Time Asymmetry

This module proves the three flagship theorems of our formalization of:

> Charles W. Rackoff and Joel I. Seiferas,
> *"Limitations on Separating Nondeterministic Complexity Classes"*,
> *SIAM Journal on Computing* **10**(4):742–745 (November 1981), `doi:10.1137/0210057`.

## Main Results

1. **Flagship Theorem 1 — Relativized Collapse Within Tight Nondeterministic Bounds
   (`rs81_oracle_collapses_tight_ntime`):**
   - **Sub-translational Full Class Collapse (`rs81_subtranslational_class_collapse`):**
     Whenever `t₁` is monotone, time-constructible, and `RS81Addressable`, and `t₂` satisfies
     `SubTranslationalLittleO t₂ t₁` (`t₂(n) = o(t₁(n + 1))`), the Rackoff–Seiferas collapsing
     oracle `A` forces **`InNTIMERel A t₂ ⊆ InNTIMERel A t₁`** (and full class equality
     `InNTIMERel A t₂ = InNTIMERel A t₁` whenever `t₁` is dominated by `t₂`).
   - **Super-Exponential Gap Collapse (`rs81_double_exp_supergap_collapse`):**
     Instantiates `t₁(n) = 2^(4 · 2^n)` and `t₂(n) = 2^(6 · 2^n)`: despite the super-exponential
     separation `t₁(n) = o(t₂(n))`, there exists an explicit oracle `A` such that
     `∀ L, InNTIMERel A t₂ L ↔ InNTIMERel A t₁ L`.
   - **Exact `+ 1` Translational Shift & Fixed-Factor Collapse (`rs81_plus_one_shift_collapse`,
     `rs81_fixed_factor_collapse`):**
     For every monotone time-constructible `t` satisfying `RS81ShiftAddressable c t` (verified
     concretely for `(n + 2)^2`, `2^n`, and `2^(4 · 2^n)`), there exists `A` such that
     `InNTIMERelExact A (fun n => c * t (n + 1)) ⊆ InNTIMERel A (fun n => n + t n)` (and
     `InNTIMERelExact A (fun n => c * t n) ⊆ InNTIMERel A t`), matching the exact `+ 1`
     translational shift barrier of Seiferas–Fischer–Meyer (1978).
2. **Flagship Theorem 2 — Razor-Sharp Relativization Dichotomy
   (`rs81_translational_vs_collapse_dichotomy`):**
   - Proves inside the exact same `NOracleProg` model that whenever `TranslationalLittleO t₁ t₂`
     (`t₁(n + 1) = o(t₂(n))`) holds for time-constructible monotone `t₂ ≥ n`, translational
     diagonalization (`sfm78RelDiagLang`) **relativizes to every oracle `A`**:
     `∀ A, InNTIMERel A t₁ ⊊ InNTIMERel A t₂`.
   - Instantiates the full relativized polynomial hierarchy
     `∀ A, ∀ k ≥ 1, InNTIMERel A ((n + 2)^k) ⊊ InNTIMERel A ((n + 2)^(k + 1))` and exponential
     separation `∀ A, InNTIMERel A (2^n) ⊊ InNTIMERel A (2^(2 * n))`.
   - Contrasts this directly against `rs81_double_exp_supergap_collapse` to establish
     `rs81_no_relativizing_tighter_hierarchy`: no relativizing technique can tighten
     `t₁(n + 1) = o(t₂(n))` to `t₁(n) = o(t₂(n))`.
3. **Flagship Theorem 3 — Space-vs-Time Oracle-Tape Asymmetry & `L = NL` Remark
   (`rs81_space_vs_time_relativization_remark`):**
   - Formalizes Rackoff–Seiferas's concluding remark: in `NTIME^A(t(n))` the oracle tape writes
     length-`t(n)` strings giving exponential witness-block capacity `2^(t(n) - |tag|)`, whereas
     under space-bounded oracle tapes (`query.length ≤ c * log₂(n + 2)`) the entire query space
     has cardinality `< 2^n` for all `n ≥ 2^(c + 4)` (`rs81_logspace_oracle_tag_collision`),
     forcing unavoidable collisions on `{0, 1}^n` and blocking input-tagged witness encoding; by
     contrast, granting deterministic machines write-only length-`|x| + O(1)` oracle access
     collapses `s(n)`-space nondeterministic configuration reachability to a single deterministic
     oracle query.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.RS81

/-! ## Section 1: Growth Predicates and Elementary Exponential Bounds -/

/-- Ordinary little-o growth condition `t₁(n) = o(t₂(n))`. -/
def OrdinaryLittleO (t₁ t₂ : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, C * t₁ n ≤ t₂ n

/-- Seiferas–Fischer–Meyer translational little-o condition `t₁(n + 1) = o(t₂(n))`. -/
def TranslationalLittleO (t₁ t₂ : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, C * t₁ (n + 1) ≤ t₂ n

/-- Rackoff–Seiferas sub-translational little-o condition `t₂(n) = o(t₁(n + 1))`
(strict inequality with additive constant for `O(t₂)` class collapse). -/
def SubTranslationalLittleO (t₂ t₁ : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, C * t₂ n + C < t₁ (n + 1)

/-- Addressability room condition for full `O(t₁)` Rackoff–Seiferas witness blocks at length
`Llen n = t₁ n + n + 1` with `maxCode n = n + 1`. -/
def RS81Addressable (t₁ : ℕ → ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀,
    n ≤ t₁ n ∧ ((n + 1) * 2 ^ n) * (t₁ (n + 1) + n + 2) < 2 ^ (t₁ n - n)

/-- Addressability room condition for exact-budget `+ 1` shift and `c`-factor collapse at
query length `Llen n = c * t n + n + 1`. -/
def RS81ShiftAddressable (c : ℕ) (t : ℕ → ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀,
    n ≤ c * t n ∧ ((n + 1) * 2 ^ n) * (c * t (n + 1) + n + 2) < 2 ^ (c * t n - n)

/-- Elementary square-vs-exponential bound: `k * k ≤ 2 ^ k` for all `k ≥ 4`. -/
theorem sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h4 : 4 ≤ k
    · have hih := ih h4
      rw [Nat.pow_succ]
      nlinarith
    · have hk3 : k = 3 := by omega
      subst hk3; decide

/-- Elementary linear-vs-exponential bound: `5 * n + 4 ≤ 2 ^ n` for all `n ≥ 6`. -/
theorem five_mul_add_four_le_two_pow {n : ℕ} (hn : 6 ≤ n) : 5 * n + 4 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h6 : 6 ≤ n
    · have hih := ih h6
      rw [Nat.pow_succ]
      omega
    · have hn5 : n = 5 := by omega
      subst hn5; decide

/-- Elementary strict growth of `2 ^ (2 * m)` over any constant `C`: `C + 1 < 2 ^ (2 * 2 ^ n)`
for `n ≥ C`. -/
theorem succ_lt_two_pow_double_exp (C n : ℕ) (hn : C ≤ n) : C + 1 < 2 ^ (2 * 2 ^ n) := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 * 2 ^ n < 2 ^ (2 * 2 ^ n) := Nat.lt_two_pow_self
  omega

/-- Concrete super-exponential ordinary little-o: `2^(4 · 2^n) = o(2^(6 · 2^n))`. -/
theorem doubleExp_ordinaryLittleO :
    OrdinaryLittleO (fun n => 2 ^ (4 * 2 ^ n)) (fun n => 2 ^ (6 * 2 ^ n)) := by
  intro C
  refine ⟨C, fun n hn => ?_⟩
  have hlt : C ≤ 2 ^ (2 * 2 ^ n) := le_of_lt (lt_trans (Nat.lt_succ_self C)
    (succ_lt_two_pow_double_exp C n hn))
  have hexp : 2 ^ (6 * 2 ^ n) = 2 ^ (2 * 2 ^ n) * 2 ^ (4 * 2 ^ n) := by
    rw [← Nat.pow_add]
    congr 1; ring
  dsimp only
  rw [hexp]
  exact Nat.mul_le_mul_right _ hlt

/-- Concrete sub-translational little-o: `2^(6 · 2^n) = o(2^(4 · 2^(n + 1)))`. -/
theorem doubleExp_subTranslationalLittleO :
    SubTranslationalLittleO (fun n => 2 ^ (6 * 2 ^ n)) (fun n => 2 ^ (4 * 2 ^ n)) := by
  intro C
  refine ⟨C, fun n hn => ?_⟩
  have hlt : C + 1 < 2 ^ (2 * 2 ^ n) := succ_lt_two_pow_double_exp C n hn
  have hexp : 2 ^ (4 * 2 ^ (n + 1)) = 2 ^ (2 * 2 ^ n) * 2 ^ (6 * 2 ^ n) := by
    rw [← Nat.pow_add, Nat.pow_succ]
    congr 1; ring
  have hpos : 1 ≤ 2 ^ (6 * 2 ^ n) := Nat.one_le_two_pow
  dsimp only
  rw [hexp]
  have h1 : C * 2 ^ (6 * 2 ^ n) + C < (C + 1) * 2 ^ (6 * 2 ^ n) := by
    rw [Nat.add_mul, one_mul]
    have hgt : C < 2 ^ (6 * 2 ^ n) := by
      have h6 : 2 * 2 ^ n ≤ 6 * 2 ^ n := by omega
      have hpow : 2 ^ (2 * 2 ^ n) ≤ 2 ^ (6 * 2 ^ n) := Nat.pow_le_pow_right (by omega) h6
      omega
    omega
  have h2 : (C + 1) * 2 ^ (6 * 2 ^ n) < 2 ^ (2 * 2 ^ n) * 2 ^ (6 * 2 ^ n) :=
    Nat.mul_lt_mul_of_pos_right hlt (by omega)
  exact lt_trans h1 h2

/-- Concrete addressability of `t₁(n) = 2^(4 · 2^n)`. -/
theorem doubleExp_addressable : RS81Addressable (fun n => 2 ^ (4 * 2 ^ n)) := by
  refine ⟨1, fun n hn => ?_⟩
  have hm : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    simpa using this
  have hnm : n < 2 ^ n := Nat.lt_two_pow_self
  have hnt : n ≤ 2 ^ (4 * 2 ^ n) := by
    have h4 : n ≤ 4 * 2 ^ n := by omega
    exact le_trans h4 (le_of_lt Nat.lt_two_pow_self)
  refine ⟨hnt, ?_⟩
  have h1 : n + 1 ≤ 2 ^ n := by omega
  have h2 : n + 2 ≤ 2 ^ (4 * 2 ^ (n + 1)) := by
    have : n + 2 ≤ 4 * 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    exact le_trans this (le_of_lt Nat.lt_two_pow_self)
  have hsum : 2 ^ (4 * 2 ^ (n + 1)) + n + 2 ≤ 2 ^ (8 * 2 ^ n + 1) := by
    have heq : 4 * 2 ^ (n + 1) = 8 * 2 ^ n := by rw [Nat.pow_succ]; ring
    rw [heq] at h2 ⊢
    rw [Nat.pow_succ]
    omega
  have hprod : ((n + 1) * 2 ^ n) * (2 ^ (4 * 2 ^ (n + 1)) + n + 2) ≤
      2 ^ (2 * n + 8 * 2 ^ n + 1) := by
    have ha : (n + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h1
    have hmul := Nat.mul_le_mul ha hsum
    have hpow : 2 ^ n * 2 ^ n * 2 ^ (8 * 2 ^ n + 1) = 2 ^ (2 * n + 8 * 2 ^ n + 1) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; ring
    simpa only [hpow] using hmul
  have hexp_lt : 2 * n + 8 * 2 ^ n + 1 < 2 ^ (4 * 2 ^ n) - n := by
    set m := 2 ^ n
    have hpow_m : 2 ^ (m + 4) ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    have h16m : 16 * m ≤ 2 ^ (m + 4) := by
      rw [Nat.pow_add]
      have h2m : m < 2 ^ m := Nat.lt_two_pow_self
      have h24 : (2 : ℕ) ^ 4 = 16 := by decide
      rw [h24]
      nlinarith
    omega
  exact lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) hexp_lt)

/-- Concrete shift-addressability of `t(n) = 2 ^ n` for every `c ≥ 1`. -/
theorem exp2_shiftAddressable {c : ℕ} (hc : 1 ≤ c) :
    RS81ShiftAddressable c (fun n => 2 ^ n) := by
  refine ⟨6, fun n hn => ?_⟩
  have h5 := five_mul_add_four_le_two_pow hn
  have hnt : n ≤ c * 2 ^ n := by
    have : 2 ^ n ≤ c * 2 ^ n := Nat.le_mul_of_pos_left _ hc
    omega
  refine ⟨hnt, ?_⟩
  have h1 : n + 1 ≤ 2 ^ n := by omega
  have hc_pow : c ≤ 2 ^ c := le_of_lt Nat.lt_two_pow_self
  have h2 : n + 2 ≤ 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
  have hsum : c * 2 ^ (n + 1) + n + 2 ≤ 2 ^ (c + n + 2) := by
    have hcm : c * 2 ^ (n + 1) ≤ 2 ^ c * 2 ^ (n + 1) := Nat.mul_le_mul_right _ hc_pow
    have h1m : 2 ^ (n + 1) ≤ 2 ^ c * 2 ^ (n + 1) :=
      Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    have hpow : 2 ^ c * 2 ^ (n + 1) + 2 ^ c * 2 ^ (n + 1) = 2 ^ (c + n + 2) := by
      rw [← Nat.pow_add, ← two_mul, ← Nat.pow_succ']; rfl
    omega
  have hprod : ((n + 1) * 2 ^ n) * (c * 2 ^ (n + 1) + n + 2) ≤ 2 ^ (c + 3 * n + 2) := by
    have ha : (n + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h1
    have hmul := Nat.mul_le_mul ha hsum
    have hpow : 2 ^ n * 2 ^ n * 2 ^ (c + n + 2) = 2 ^ (c + 3 * n + 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; ring
    simpa only [hpow] using hmul
  have hexp_lt : c + 3 * n + 2 < c * 2 ^ n - n := by
    have hcm : (c - 1) * 1 + 2 ^ n ≤ c * 2 ^ n := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h1' : (c - 1) * 1 ≤ (c - 1) * 2 ^ n := Nat.mul_le_mul_left _ hpos
      have heq : (c - 1) * 2 ^ n + 2 ^ n = c * 2 ^ n := by
        cases c with
        | zero => omega
        | succ c' => simp [Nat.succ_mul]
      omega
    omega
  exact lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) hexp_lt)

/-- Concrete shift-addressability of `t(n) = (n + 2) ^ 2` for every `c ≥ 1`. -/
theorem quad_shiftAddressable {c : ℕ} (hc : 1 ≤ c) :
    RS81ShiftAddressable c (fun n => (n + 2) ^ 2) := by
  refine ⟨10, fun n hn => ?_⟩
  have hsq : 10 * n + 4 ≤ (n + 2) ^ 2 := by nlinarith
  have hnt : n ≤ c * (n + 2) ^ 2 := by
    have : (n + 2) ^ 2 ≤ c * (n + 2) ^ 2 := Nat.le_mul_of_pos_left _ hc
    omega
  refine ⟨hnt, ?_⟩
  have h1 : n + 1 ≤ 2 ^ n := le_of_lt (lt_of_le_of_lt (by omega) (five_mul_add_four_le_two_pow (by omega)))
  have hc_pow : c ≤ 2 ^ c := le_of_lt Nat.lt_two_pow_self
  have hn3 : (n + 3) ^ 2 ≤ 2 ^ (2 * n) := by
    have h5 := five_mul_add_four_le_two_pow (n := n) (by omega)
    have hle : n + 3 ≤ 2 ^ n := by omega
    have hmul := Nat.mul_le_mul hle hle
    have hpow : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← Nat.pow_add]; congr 1; ring
    have hsq3 : (n + 3) ^ 2 = (n + 3) * (n + 3) := sq (n + 3)
    rw [hsq3, ← hpow]; exact hmul
  have hsum : c * (n + 3) ^ 2 + n + 2 ≤ 2 ^ (c + 2 * n + 1) := by
    have hcm : c * (n + 3) ^ 2 ≤ 2 ^ c * 2 ^ (2 * n) := Nat.mul_le_mul hc_pow hn3
    have hnm : n + 2 ≤ 2 ^ c * 2 ^ (2 * n) := by
      have : n + 2 ≤ (n + 3) ^ 2 := by nlinarith
      exact le_trans this (le_trans hn3 (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow))
    have hpow : 2 ^ c * 2 ^ (2 * n) + 2 ^ c * 2 ^ (2 * n) = 2 ^ (c + 2 * n + 1) := by
      rw [← Nat.pow_add, ← two_mul, ← Nat.pow_succ']
    omega
  have hprod : ((n + 1) * 2 ^ n) * (c * (n + 3) ^ 2 + n + 2) ≤ 2 ^ (c + 4 * n + 1) := by
    have ha : (n + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h1
    have hmul := Nat.mul_le_mul ha hsum
    have hpow : 2 ^ n * 2 ^ n * 2 ^ (c + 2 * n + 1) = 2 ^ (c + 4 * n + 1) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; ring
    simpa only [hpow] using hmul
  have hexp_lt : c + 4 * n + 1 < c * (n + 2) ^ 2 - n := by
    have hcm : (c - 1) * 1 + (n + 2) ^ 2 ≤ c * (n + 2) ^ 2 := by
      have hpos : 1 ≤ (n + 2) ^ 2 := by nlinarith
      have h1' : (c - 1) * 1 ≤ (c - 1) * (n + 2) ^ 2 := Nat.mul_le_mul_left _ hpos
      have heq : (c - 1) * (n + 2) ^ 2 + (n + 2) ^ 2 = c * (n + 2) ^ 2 := by
        cases c with
        | zero => omega
        | succ c' => simp [Nat.succ_mul]
      omega
    omega
  exact lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) hexp_lt)

/-- Concrete shift-addressability of `t(n) = 2^(4 · 2^n)` for every `c ≥ 1`. -/
theorem doubleExp_shiftAddressable {c : ℕ} (hc : 1 ≤ c) :
    RS81ShiftAddressable c (fun n => 2 ^ (4 * 2 ^ n)) := by
  refine ⟨1, fun n hn => ?_⟩
  have hm : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    simpa using this
  have hnm : n < 2 ^ n := Nat.lt_two_pow_self
  have hnt : n ≤ c * 2 ^ (4 * 2 ^ n) := by
    have h4 : n ≤ 2 ^ (4 * 2 ^ n) := le_trans (by omega) (le_of_lt Nat.lt_two_pow_self)
    exact le_trans h4 (Nat.le_mul_of_pos_left _ hc)
  refine ⟨hnt, ?_⟩
  have h1 : n + 1 ≤ 2 ^ n := by omega
  have hc_pow : c ≤ 2 ^ c := le_of_lt Nat.lt_two_pow_self
  have h2 : n + 2 ≤ 2 ^ (4 * 2 ^ (n + 1)) := by
    have : n + 2 ≤ 4 * 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    exact le_trans this (le_of_lt Nat.lt_two_pow_self)
  have hsum : c * 2 ^ (4 * 2 ^ (n + 1)) + n + 2 ≤ 2 ^ (c + 8 * 2 ^ n + 1) := by
    have heq : 4 * 2 ^ (n + 1) = 8 * 2 ^ n := by rw [Nat.pow_succ]; ring
    rw [heq] at h2 ⊢
    have hcm : c * 2 ^ (8 * 2 ^ n) ≤ 2 ^ c * 2 ^ (8 * 2 ^ n) := Nat.mul_le_mul_right _ hc_pow
    have h1m : n + 2 ≤ 2 ^ c * 2 ^ (8 * 2 ^ n) :=
      le_trans h2 (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
    have hpow : 2 ^ c * 2 ^ (8 * 2 ^ n) + 2 ^ c * 2 ^ (8 * 2 ^ n) = 2 ^ (c + 8 * 2 ^ n + 1) := by
      rw [← Nat.pow_add, ← two_mul, ← Nat.pow_succ']
    omega
  have hprod : ((n + 1) * 2 ^ n) * (c * 2 ^ (4 * 2 ^ (n + 1)) + n + 2) ≤
      2 ^ (c + 2 * n + 8 * 2 ^ n + 1) := by
    have ha : (n + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h1
    have hmul := Nat.mul_le_mul ha hsum
    have hpow : 2 ^ n * 2 ^ n * 2 ^ (c + 8 * 2 ^ n + 1) = 2 ^ (c + 2 * n + 8 * 2 ^ n + 1) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; ring
    simpa only [hpow] using hmul
  have hexp_lt : c + 2 * n + 8 * 2 ^ n + 1 < c * 2 ^ (4 * 2 ^ n) - n := by
    set m := 2 ^ n
    have hpow_m : 2 ^ (m + 4) ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    have h16m : 16 * m ≤ 2 ^ (m + 4) := by
      rw [Nat.pow_add]
      have h2m : m < 2 ^ m := Nat.lt_two_pow_self
      have h24 : (2 : ℕ) ^ 4 = 16 := by decide
      rw [h24]; nlinarith
    have hcm : (c - 1) * 1 + 2 ^ (4 * m) ≤ c * 2 ^ (4 * m) := by
      have hpos : 1 ≤ 2 ^ (4 * m) := Nat.one_le_two_pow
      have h1' : (c - 1) * 1 ≤ (c - 1) * 2 ^ (4 * m) := Nat.mul_le_mul_left _ hpos
      have heq : (c - 1) * 2 ^ (4 * m) + 2 ^ (4 * m) = c * 2 ^ (4 * m) := by
        cases c with
        | zero => omega
        | succ c' => simp [Nat.succ_mul]
      omega
    omega
  exact lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) hexp_lt)

/-! ## Section 2: Flagship Theorem 1 — Relativized Collapse Within Tight Nondeterministic Bounds -/

/-- **Theorem 1A (Rackoff–Seiferas Sub-Translational Full `NTIME^A` Class Collapse):**
Whenever `t₁` is monotone, time-constructible, and `RS81Addressable`, and `t₂(n) = o(t₁(n + 1))`
(`SubTranslationalLittleO t₂ t₁`), there exists an explicit oracle `A` collapsing the entire
class `InNTIMERel A t₂` into `InNTIMERel A (fun n => n + t₁ n)` (and into `InNTIMERel A t₁`
whenever `∀ n, n ≤ t₁ n`). -/
theorem rs81_subtranslational_class_collapse {t₁ t₂ : ℕ → ℕ}
    (hmono : IsMonotoneBound t₁) (htc : TimeConstructible t₁)
    (haddr : RS81Addressable t₁) (hsub : SubTranslationalLittleO t₂ t₁) :
    ∃ A : Oracle, ∀ L : Language,
      InNTIMERel A t₂ L → InNTIMERel A (fun n => n + t₁ n) L := by
  obtain ⟨n₀, hn₀⟩ := haddr
  have htcL : TimeConstructible (fun n => t₁ n + n + 1) :=
    timeConstructible_add (timeConstructible_add htc timeConstructible_id) (timeConstructible_const 1)
  obtain ⟨cpL, cL, hclkL⟩ := htcL
  let Llen : ℕ → ℕ := fun n => t₁ n + n + 1
  let maxCode : ℕ → ℕ := fun n => n + 1
  let progOf : ℕ → NOracleProg := fun e => decodeProg (unmixFst e)
  let budget : ℕ → ℕ → ℕ := fun n e => min (unmixSnd e * t₂ n + unmixSnd e) (Llen (n + 1) - 1)
  have hsched : RS81Schedule Llen budget maxCode n₀ :=
    { L_strict_mono := fun n => by
        dsimp only [Llen]
        have hm := hmono n (n + 1) (Nat.le_succ n)
        omega
      budget_lt_next_L := fun n e _ => by
        dsimp only [budget, Llen]
        have hmin : min (unmixSnd e * t₂ n + unmixSnd e) (t₁ (n + 1) + (n + 1) + 1 - 1) ≤
            t₁ (n + 1) + (n + 1) + 1 - 1 := Nat.min_le_right _ _
        omega
      tag_le_L := fun n hn e he => by
        dsimp only [Llen, maxCode] at *
        have := (hn₀ n hn).1
        omega
      block_gt_frozen := fun n hn e he => by
        dsimp only [Llen, maxCode] at *
        have hcap := (hn₀ n hn).2
        have hexp : t₁ n - n ≤ t₁ n + n + 1 - (e + 1 + n) := by omega
        have hpow : 2 ^ (t₁ n - n) ≤ 2 ^ (t₁ n + n + 1 - (e + 1 + n)) :=
          Nat.pow_le_pow_right (by omega) hexp
        have hLnext : t₁ (n + 1) + (n + 1) + 1 = t₁ (n + 1) + n + 2 := by omega
        rw [hLnext]
        exact lt_of_lt_of_le hcap hpow }
  refine ⟨rs81CollapseOracle hsched progOf, fun L hL => ?_⟩
  rcases hL with ⟨p, d, hd, hdec⟩
  obtain ⟨Nd, hNd⟩ := hsub d
  let e := mixNat (encodeProg p) d
  let cutoff := max n₀ (max e Nd)
  have hsim := rs81_simulator_decides hsched progOf hclkL (e := e) (cutoff := cutoff) (Lang := L)
    (le_max_left _ _)
    (fun n hn => by
      dsimp only [maxCode, cutoff] at *
      have : e ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      omega)
    (fun x hx => by
      have hge_Nd : Nd ≤ x.length :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
      have hlt : d * t₂ x.length + d < t₁ (x.length + 1) := hNd x.length hge_Nd
      have hbud : budget x.length e = d * t₂ x.length + d := by
        dsimp only [budget, Llen, e]
        rw [unmixSnd_mixNat]
        exact Nat.min_eq_left (by omega)
      have hprog : progOf e = p := by
        dsimp only [progOf, e]
        rw [unmixFst_mixNat, decodeProg_encodeProg]
      rw [hbud, hprog]
      exact decidesNIn_iff hdec x)
  refine ⟨.patchFinite cutoff (buildFiniteTable L cutoff) (.queryTaggedGuess e cpL),
    2 * cL + 6, by omega, hsim.1, fun x hLx => ?_⟩
  refine acceptsIn_mono (hsim.2 x hLx) ?_
  dsimp only [Llen]
  nlinarith

/-- **Double-Exponential Super-Gap Equality (`rs81_double_exp_supergap_collapse`):**
Despite the super-exponential separation `2^(4 · 2^n) = o(2^(6 · 2^n))`, there exists an explicit
oracle `A` relative to which `InNTIMERel A (2^(6 · 2^n)) = InNTIMERel A (2^(4 · 2^n))`. -/
theorem rs81_double_exp_supergap_collapse :
    OrdinaryLittleO (fun n => 2 ^ (4 * 2 ^ n)) (fun n => 2 ^ (6 * 2 ^ n)) ∧
    SubTranslationalLittleO (fun n => 2 ^ (6 * 2 ^ n)) (fun n => 2 ^ (4 * 2 ^ n)) ∧
    ∃ A : Oracle, ∀ L : Language,
      InNTIMERel A (fun n => 2 ^ (6 * 2 ^ n)) L ↔
      InNTIMERel A (fun n => 2 ^ (4 * 2 ^ n)) L := by
  refine ⟨doubleExp_ordinaryLittleO, doubleExp_subTranslationalLittleO, ?_⟩
  have hmono : IsMonotoneBound (fun n => 2 ^ (4 * 2 ^ n)) := fun a b hab =>
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) hab))
  obtain ⟨A, hcol⟩ := rs81_subtranslational_class_collapse hmono
    (timeConstructible_doubleExp (c := 4) (by omega))
    doubleExp_addressable
    doubleExp_subTranslationalLittleO
  refine ⟨A, fun L => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := hcol L h
    refine inNTIMERel_mono (M := 2) (fun n => ?_) h1
    have hn : n ≤ 2 ^ (4 * 2 ^ n) :=
      le_trans (le_trans (le_of_lt Nat.lt_two_pow_self) (by omega : 2 ^ n ≤ 4 * 2 ^ n))
        (le_of_lt Nat.lt_two_pow_self)
    omega
  · refine inNTIMERel_mono (M := 1) (fun n => ?_) h
    have hle : 2 ^ (4 * 2 ^ n) ≤ 2 ^ (6 * 2 ^ n) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **Theorem 1B (Exact `+ 1` Translational Shift & Fixed-Factor Oracle Collapse):**
For every monotone time-constructible bound `t` and constant `c ≥ 1` satisfying
`RS81ShiftAddressable c t`, there exists an explicit oracle `A` collapsing every exact
`c * t (n + 1)`-time nondeterministic language (and hence every exact `c * t n`-time language)
into `InNTIMERel A (fun n => n + t n)`. -/
theorem rs81_plus_one_shift_collapse {t : ℕ → ℕ} {c : ℕ} (hc : 1 ≤ c)
    (hmono : IsMonotoneBound t) (htc : TimeConstructible t)
    (haddr : RS81ShiftAddressable c t) :
    ∃ A : Oracle,
      (∀ L : Language,
        InNTIMERelExact A (fun n => c * t (n + 1)) L →
        InNTIMERel A (fun n => n + t n) L) ∧
      (∀ L : Language,
        InNTIMERelExact A (fun n => c * t n) L →
        InNTIMERel A (fun n => n + t n) L) := by
  obtain ⟨n₀, hn₀⟩ := haddr
  have htcL : TimeConstructible (fun n => c * t n + n + 1) :=
    timeConstructible_add
      (timeConstructible_add (timeConstructible_const_mul htc hc) timeConstructible_id)
      (timeConstructible_const 1)
  obtain ⟨cpL, cL, hclkL⟩ := htcL
  let Llen : ℕ → ℕ := fun n => c * t n + n + 1
  let maxCode : ℕ → ℕ := fun n => n + 1
  let budget : ℕ → ℕ → ℕ := fun n _ => c * t (n + 1)
  have hsched : RS81Schedule Llen budget maxCode n₀ :=
    { L_strict_mono := fun n => by
        dsimp only [Llen]
        have hm := Nat.mul_le_mul_left c (hmono n (n + 1) (Nat.le_succ n))
        omega
      budget_lt_next_L := fun n _ _ => by
        dsimp only [budget, Llen]; omega
      tag_le_L := fun n hn e he => by
        dsimp only [Llen, maxCode] at *
        have := (hn₀ n hn).1
        omega
      block_gt_frozen := fun n hn e he => by
        dsimp only [Llen, maxCode] at *
        have hcap := (hn₀ n hn).2
        have hexp : c * t n - n ≤ c * t n + n + 1 - (e + 1 + n) := by omega
        have hpow : 2 ^ (c * t n - n) ≤ 2 ^ (c * t n + n + 1 - (e + 1 + n)) :=
          Nat.pow_le_pow_right (by omega) hexp
        have hLnext : c * t (n + 1) + (n + 1) + 1 = c * t (n + 1) + n + 2 := by omega
        rw [hLnext]
        exact lt_of_lt_of_le hcap hpow }
  refine ⟨rs81CollapseOracle hsched decodeProg, ?_, ?_⟩
  · intro L hL
    rcases hL with ⟨p, hdec⟩
    let e := encodeProg p
    let cutoff := max n₀ e
    have hsim := rs81_simulator_decides hsched decodeProg hclkL (e := e) (cutoff := cutoff) (Lang := L)
      (le_max_left _ _)
      (fun n hn => by
        dsimp only [maxCode, cutoff] at *
        have : e ≤ n := le_trans (le_max_right _ _) hn
        omega)
      (fun x _ => by
        dsimp only [budget, e]
        rw [decodeProg_encodeProg]
        exact decidesNIn_iff hdec x)
    refine ⟨.patchFinite cutoff (buildFiniteTable L cutoff) (.queryTaggedGuess e cpL),
      (cL + 2) * c + cL + 6, by omega, hsim.1, fun x hLx => ?_⟩
    refine acceptsIn_mono (hsim.2 x hLx) ?_
    dsimp only [Llen]
    have hcx : x.length ≤ c * x.length := Nat.le_mul_of_pos_left _ hc
    nlinarith
  · intro L hL
    rcases hL with ⟨p, hdec⟩
    have hshift : InNTIMERelExact (rs81CollapseOracle hsched decodeProg) (fun n => c * t (n + 1)) L := by
      refine ⟨p, hdec.1, fun x hLx => ?_⟩
      exact acceptsIn_mono (hdec.2 x hLx) (Nat.mul_le_mul_left c (hmono _ _ (Nat.le_succ _)))
    rcases hshift with ⟨p', hdec'⟩
    let e := encodeProg p'
    let cutoff := max n₀ e
    have hsim := rs81_simulator_decides hsched decodeProg hclkL (e := e) (cutoff := cutoff) (Lang := L)
      (le_max_left _ _)
      (fun n hn => by
        dsimp only [maxCode, cutoff] at *
        have : e ≤ n := le_trans (le_max_right _ _) hn
        omega)
      (fun x _ => by
        dsimp only [budget, e]
        rw [decodeProg_encodeProg]
        exact decidesNIn_iff hdec' x)
    refine ⟨.patchFinite cutoff (buildFiniteTable L cutoff) (.queryTaggedGuess e cpL),
      (cL + 2) * c + cL + 6, by omega, hsim.1, fun x hLx => ?_⟩
    refine acceptsIn_mono (hsim.2 x hLx) ?_
    dsimp only [Llen]
    have hcx : x.length ≤ c * x.length := Nat.le_mul_of_pos_left _ hc
    nlinarith

/-- **Flagship Theorem 1 (`rs81_oracle_collapses_tight_ntime`):**
Unifies the Rackoff–Seiferas (1981) relativized collapse results:
1. General sub-translational collapse (`t₂ = o(t₁(n + 1))` ⇒ `∃ A, NTIME^A(t₂) ⊆ NTIME^A(n + t₁)`),
2. Super-exponential gap class equality `∃ A, NTIME^A(2^(6 · 2^n)) = NTIME^A(2^(4 · 2^n))`,
3. Exact `+ 1` shift and fixed-factor collapse for `t(n) = (n + 2)^2` and `t(n) = 2^n`,
4. Exact constant-factor invariance `∀ c ≥ 1, ∀ A, NTIME^A(c · t) = NTIME^A(t)`. -/
theorem rs81_oracle_collapses_tight_ntime :
    (∀ {t₁ t₂ : ℕ → ℕ}, IsMonotoneBound t₁ → TimeConstructible t₁ →
      RS81Addressable t₁ → SubTranslationalLittleO t₂ t₁ →
      ∃ A : Oracle, ∀ L : Language,
        InNTIMERel A t₂ L → InNTIMERel A (fun n => n + t₁ n) L) ∧
    (∃ A : Oracle, ∀ L : Language,
      InNTIMERel A (fun n => 2 ^ (6 * 2 ^ n)) L ↔
      InNTIMERel A (fun n => 2 ^ (4 * 2 ^ n)) L) ∧
    (∀ c : ℕ, 1 ≤ c →
      ∃ A : Oracle,
        (∀ L : Language,
          InNTIMERelExact A (fun n => c * 2 ^ (n + 1)) L →
          InNTIMERel A (fun n => 2 ^ n) L) ∧
        (∀ L : Language,
          InNTIMERelExact A (fun n => c * 2 ^ n) L →
          InNTIMERel A (fun n => 2 ^ n) L)) ∧
    (∀ c : ℕ, 1 ≤ c →
      ∃ A : Oracle,
        ∀ L : Language,
          InNTIMERelExact A (fun n => c * (n + 3) ^ 2) L →
          InNTIMERel A (fun n => (n + 2) ^ 2) L) ∧
    (∀ (A : Oracle) (t : ℕ → ℕ) (c : ℕ), 1 ≤ c → ∀ L : Language,
      InNTIMERel A (fun n => c * t n) L ↔ InNTIMERel A t L) := by
  refine ⟨fun hm htc ha hs => rs81_subtranslational_class_collapse hm htc ha hs,
    rs81_double_exp_supergap_collapse.2.2, ?_, ?_, fun A t c hc L => inNTIMERel_const_mul_iff A t hc L⟩
  · intro c hc
    have hmono : IsMonotoneBound (fun n => 2 ^ n) := fun a b hab => Nat.pow_le_pow_right (by omega) hab
    have htc : TimeConstructible (fun n => 2 ^ n) := by
      simpa using timeConstructible_linExp 1 0
    obtain ⟨A, h1, h2⟩ := rs81_plus_one_shift_collapse hc hmono htc (exp2_shiftAddressable hc)
    refine ⟨A, fun L hL => ?_, fun L hL => ?_⟩
    · exact inNTIMERel_mono (M := 2) (fun n => by
        have := Nat.lt_two_pow_self (n := n); omega) (h1 L hL)
    · exact inNTIMERel_mono (M := 2) (fun n => by
        have := Nat.lt_two_pow_self (n := n); omega) (h2 L hL)
  · intro c hc
    have hmono : IsMonotoneBound (fun n => (n + 2) ^ 2) := fun a b hab =>
      Nat.pow_le_pow_left (by omega) 2
    obtain ⟨A, h1, _⟩ := rs81_plus_one_shift_collapse hc hmono (timeConstructible_poly 2)
      (quad_shiftAddressable hc)
    refine ⟨A, fun L hL => ?_⟩
    have h1' := h1 L (by simpa [Nat.add_assoc] using hL)
    exact inNTIMERel_mono (M := 2) (fun n => by nlinarith) h1'

/-! ## Section 3: Flagship Theorem 2 — Relativized SFM78 Separation & Razor-Sharp Dichotomy -/

/-- Relativized Seiferas–Fischer–Meyer translational diagonal language for oracle `A` and
time-constructible clock `cp`. -/
def sfm78RelDiagLang (A : Oracle) (cp : ClockProg) (x : Word) : Bool :=
  let n := x.length
  if !isUnaryWord x || n == 0 then false
  else
    let res := locateBand cp n
    let e := unmixFst res.bandIdx
    if res.isEnd then
      let S := clockVal cp res.a
      !(scanWitnesses (fun w' => evalNO A (decodeProg e) (unary res.a) w' S) (wordsUpTo S)).1
    else
      let S := clockVal cp n / (e + 1)
      (scanWitnesses (fun w' => evalNO A (decodeProg e) (unary (n + 1)) w' S) (wordsUpTo S)).1

/-- **Upper Bound (`sfm78RelDiagLang_inNTIMERel`):**
For EVERY oracle `A`, whenever `ValidClock cp c_clk t₂`, `t₂` is monotone, and `∀ n, n ≤ t₂ n`,
the program `NOracleProg.sfmDiag cp c_clk` decides `sfm78RelDiagLang A cp` in `InNTIMERel A t₂`. -/
theorem sfm78RelDiagLang_inNTIMERel (A : Oracle) {cp : ClockProg} {c_clk : ℕ} {t₂ : ℕ → ℕ}
    (hclk : ValidClock cp c_clk t₂) (hmono : IsMonotoneBound t₂) (hlen : ∀ m, m ≤ t₂ m) :
    InNTIMERel A t₂ (sfm78RelDiagLang A cp) := by
  let C : ℕ := 6 * c_clk + 16
  refine ⟨.sfmDiag cp c_clk, C, by omega, ?_, ?_⟩
  · intro x ⟨F, w, _, hacc⟩
    by_cases hF : F = 0
    · subst hF; unfold evalNO at hacc; simp at hacc
    · unfold evalNO at hacc
      simp only [hF, ↓reduceDIte] at hacc
      unfold sfm78RelDiagLang
      split at hacc
      · rename_i hnu
        simp only [hnu, ↓reduceIte]
        split at hacc <;> simp at hacc
      · rename_i hu
        simp only [hu, ↓reduceIte]
        split at hacc
        · rename_i hend
          simp only [hend, ↓reduceIte]
          split at hacc
          · simp only [Option.some.injEq] at hacc
            exact hacc
          · simp at hacc
        · rename_i hnend
          simp only [hnend, ↓reduceIte]
          split at hacc
          · split at hacc
            · rename_i hwle
              simp only [Option.some.injEq, beq_iff_eq] at hacc
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [scanWitnesses_fst_eq_true_iff]
              exact ⟨w, (mem_wordsUpTo_iff _ _).mpr hwle, hacc⟩
            · simp at hacc
          · simp at hacc
  · intro x hLx
    let n := x.length
    let fuel := C * t₂ n + C
    have hfuel_ne : fuel ≠ 0 := by dsimp only [fuel, C]; omega
    unfold sfm78RelDiagLang at hLx
    by_cases hnu : (!isUnaryWord x || n == 0) = true
    · simp [n, hnu] at hLx
    · have hn_pos : 1 ≤ n := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hnu
        omega
      have hspec := locateBand_spec cp hn_pos
      have hsteps := locateBand_steps_le hclk hmono hlen hn_pos
      have hnt : n ≤ t₂ n := hlen n
      simp only [n, hnu, Bool.false_eq_true, ↓reduceIte] at hLx
      let res := locateBand cp n
      let e := unmixFst res.bandIdx
      by_cases hend : res.isEnd = true
      · have hend' : (locateBand cp x.length).isEnd = true := hend
        simp only [hend', ↓reduceIte] at hLx
        let S := clockVal cp res.a
        let B := 2 ^ (S + 1) * ((e + 1) * (S + 1) + res.a + 2)
        have hB_le : B ≤ n := by
          have hb_eq : n = bandEnd cp res.bandIdx := hspec.2.2.2.2.mp hend
          have ha_eq : res.a = bandStart cp res.bandIdx := hspec.1
          have hneed : bandEnd cp res.bandIdx =
              bandNeed res.bandIdx (bandStart cp res.bandIdx)
                (clockVal cp (bandStart cp res.bandIdx)) := rfl
          unfold bandNeed at hneed
          rw [← ha_eq] at hneed
          dsimp only [B, S, e]
          omega
        have hcost : n + 1 + res.stepsUsed + B + 1 ≤ fuel := by
          dsimp only [fuel, C, res] at *
          nlinarith
        refine ⟨[], Nat.zero_le _, ?_⟩
        change (evalNO A (.sfmDiag cp c_clk) x [] fuel).1 = some true
        unfold evalNO
        have hnu' : (!isUnaryWord x || x.length == 0) = false := Bool.eq_false_iff.mpr hnu
        simp only [hfuel_ne, ↓reduceDIte, hnu', Bool.false_eq_true, ↓reduceIte]
        have hcost' : x.length + 1 + (locateBand cp x.length).stepsUsed +
            2 ^ (clockVal cp (locateBand cp x.length).a + 1) *
              ((unmixFst (locateBand cp x.length).bandIdx + 1) *
                (clockVal cp (locateBand cp x.length).a + 1) + (locateBand cp x.length).a + 2) + 1 ≤
            fuel := hcost
        simp only [hend', ↓reduceIte, hcost', ↓reduceDIte]
        exact congrArg some hLx
      · have hend' : (locateBand cp x.length).isEnd = false := Bool.eq_false_iff.mpr hend
        simp only [hend', Bool.false_eq_true, ↓reduceIte] at hLx
        let S := clockVal cp n / (e + 1)
        obtain ⟨w, hwmem, hacc⟩ := (scanWitnesses_fst_eq_true_iff _ _).mp hLx
        have hwle : w.length ≤ S := (mem_wordsUpTo_iff S w).mp hwmem
        have hmul_le : (e + 1) * S ≤ t₂ n := by
          dsimp only [S]
          have := Nat.mul_div_le (clockVal cp n) (e + 1)
          rw [hclk.2.1 n] at this
          exact (hclk.2.1 n).symm ▸ Nat.mul_div_le (clockVal cp n) (e + 1)
        have hcc := hclk.2.2 n
        have hcost : n + 1 + res.stepsUsed + clockCost cp n + (e + 1) * S + n + 3 ≤ fuel := by
          dsimp only [fuel, C, res] at *
          nlinarith
        have hw_le_fuel : w.length ≤ fuel := by
          have hSle : S ≤ (e + 1) * S := Nat.le_mul_of_pos_left S (by omega)
          omega
        refine ⟨w, hw_le_fuel, ?_⟩
        change (evalNO A (.sfmDiag cp c_clk) x w fuel).1 = some true
        unfold evalNO
        have hnu' : (!isUnaryWord x || x.length == 0) = false := Bool.eq_false_iff.mpr hnu
        simp only [hfuel_ne, ↓reduceDIte, hnu', Bool.false_eq_true, ↓reduceIte]
        have hcost' : x.length + 1 + (locateBand cp x.length).stepsUsed + clockCost cp x.length +
            (unmixFst (locateBand cp x.length).bandIdx + 1) *
              (clockVal cp x.length / (unmixFst (locateBand cp x.length).bandIdx + 1)) +
            x.length + 3 ≤ fuel := hcost
        have hwle' : w.length ≤ clockVal cp x.length / (unmixFst (locateBand cp x.length).bandIdx + 1) := hwle
        simp only [hend', Bool.false_eq_true, ↓reduceIte, hcost', ↓reduceDIte, hwle']
        simp [hacc]

/-- Translational chain induction: if `P m = P (m + 1)` across every interior point
`a ≤ m < b`, then `P a = P b`. -/
theorem chain_eq_of_step_eq (P : ℕ → Bool) {a b : ℕ} (hle : a ≤ b)
    (hstep : ∀ m, a ≤ m → m < b → P m = P (m + 1)) :
    P a = P b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega) (fun m hm1 hm2 => hstep m hm1 (by omega))
    have hlast := hstep (a + k) (by omega) (by omega)
    simpa [Nat.add_assoc] using hprev.trans hlast

/-- **Lower Bound (`sfm78RelDiagLang_not_inNTIMERel`):**
For EVERY oracle `A`, if `TranslationalLittleO t₁ t₂`, `t₁` is monotone and positive, and
`ValidClock cp c_clk t₂`, then `sfm78RelDiagLang A cp ∉ InNTIMERel A t₁`. -/
theorem sfm78RelDiagLang_not_inNTIMERel (A : Oracle) {cp : ClockProg} {c_clk : ℕ} {t₁ t₂ : ℕ → ℕ}
    (hclk : ValidClock cp c_clk t₂) (hmono₁ : IsMonotoneBound t₁) (hpos₁ : ∀ n, 1 ≤ t₁ n)
    (ho : TranslationalLittleO t₁ t₂) :
    ¬ InNTIMERel A t₁ (sfm78RelDiagLang A cp) := by
  rintro ⟨p, c, hc, hdec⟩
  set e := encodeProg p
  obtain ⟨N₀, hN₀⟩ := ho ((e + 1) * (2 * c))
  let k := mixNat e N₀
  have hek : unmixFst k = e := unmixFst_mixNat e N₀
  have hN₀_le_a : N₀ ≤ bandStart cp k := by
    have h1 : N₀ ≤ k := le_mixNat_right e N₀
    have h2 : k + 1 ≤ bandStart cp k := succ_le_bandStart cp k
    omega
  have hab : bandStart cp k < bandEnd cp k := by
    have := bandStart_lt_bandEnd cp k; omega
  have hstep : ∀ m, bandStart cp k ≤ m → m < bandEnd cp k →
      sfm78RelDiagLang A cp (unary m) = sfm78RelDiagLang A cp (unary (m + 1)) := by
    intro m hlo hlt
    have hm_pos : 1 ≤ m := le_trans (bandStart_pos cp k) hlo
    have hidx : (locateBand cp m).bandIdx = k := locateBand_bandIdx_eq cp hlo (le_of_lt hlt)
    have hspec := locateBand_spec cp hm_pos
    have hnotend : (locateBand cp m).isEnd = false := by
      cases he : (locateBand cp m).isEnd
      · rfl
      · have heq := hspec.2.2.2.2.mp he
        rw [hidx] at heq
        omega
    have hval : sfm78RelDiagLang A cp (unary m) =
        (scanWitnesses (fun w' => evalNO A p (unary (m + 1)) w' (t₂ m / (e + 1)))
          (wordsUpTo (t₂ m / (e + 1)))).1 := by
      unfold sfm78RelDiagLang
      have hm0 : (m == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [unary_length, isUnaryWord_unary, Bool.not_true, hm0, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, hnotend, hidx, hek, hclk.2.1, e, decodeProg_encodeProg]
    have hbud : c * t₁ (m + 1) + c ≤ t₂ m / (e + 1) := by
      have hmN : N₀ ≤ m := le_trans hN₀_le_a hlo
      have h1 := hN₀ m hmN
      have h2 : c * t₁ (m + 1) + c ≤ 2 * c * t₁ (m + 1) := by
        have := hpos₁ (m + 1); nlinarith
      have h3 : (e + 1) * (c * t₁ (m + 1) + c) ≤ t₂ m := by
        calc (e + 1) * (c * t₁ (m + 1) + c)
            ≤ (e + 1) * (2 * c * t₁ (m + 1)) := Nat.mul_le_mul_left _ h2
          _ = ((e + 1) * (2 * c)) * t₁ (m + 1) := by ring
          _ ≤ t₂ m := h1
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using h3)
    apply Bool.eq_iff_iff.mpr
    rw [hval, scanWitnesses_fst_eq_true_iff]
    constructor
    · rintro ⟨w', hw', hacc⟩
      have haccIn : AcceptsIn A p (unary (m + 1)) (t₂ m / (e + 1)) :=
        ⟨w', (mem_wordsUpTo_iff _ _).mp hw', hacc⟩
      exact hdec.1 (unary (m + 1)) ⟨t₂ m / (e + 1), haccIn⟩
    · intro hL
      have haccIn := hdec.2 (unary (m + 1)) hL
      rw [unary_length] at haccIn
      obtain ⟨w', hw', hacc⟩ := acceptsIn_mono haccIn hbud
      exact ⟨w', (mem_wordsUpTo_iff _ _).mpr hw', hacc⟩
  have hchain : sfm78RelDiagLang A cp (unary (bandStart cp k)) =
      sfm78RelDiagLang A cp (unary (bandEnd cp k)) :=
    chain_eq_of_step_eq (fun m => sfm78RelDiagLang A cp (unary m)) (le_of_lt hab) hstep
  have hb_pos : 1 ≤ bandEnd cp k := le_trans (bandStart_pos cp k) (le_of_lt hab)
  have hspec_b := locateBand_spec cp hb_pos
  have hidx_b : (locateBand cp (bandEnd cp k)).bandIdx = k :=
    locateBand_bandIdx_eq cp (le_of_lt hab) (le_refl _)
  have hend_b : (locateBand cp (bandEnd cp k)).isEnd = true :=
    hspec_b.2.2.2.2.mpr (by rw [hidx_b])
  have ha_b : (locateBand cp (bandEnd cp k)).a = bandStart cp k := by
    rw [hspec_b.1, hidx_b]
  have hval_b : sfm78RelDiagLang A cp (unary (bandEnd cp k)) =
      !(scanWitnesses (fun w' => evalNO A p (unary (bandStart cp k)) w' (t₂ (bandStart cp k)))
        (wordsUpTo (t₂ (bandStart cp k)))).1 := by
    unfold sfm78RelDiagLang
    have hb0 : (bandEnd cp k == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [unary_length, isUnaryWord_unary, Bool.not_true, hb0, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, hend_b, ha_b, hidx_b, hek, hclk.2.1, e, decodeProg_encodeProg]
  have hbud_a : c * t₁ (bandStart cp k) + c ≤ t₂ (bandStart cp k) := by
    have h1 := hN₀ (bandStart cp k) hN₀_le_a
    have hm1 := hmono₁ (bandStart cp k) (bandStart cp k + 1) (Nat.le_succ _)
    have hp1 := hpos₁ (bandStart cp k + 1)
    have h2 : c * t₁ (bandStart cp k) + c ≤ 2 * c * t₁ (bandStart cp k + 1) := by nlinarith
    have h3 : 2 * c * t₁ (bandStart cp k + 1) ≤ ((e + 1) * (2 * c)) * t₁ (bandStart cp k + 1) := by
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
    exact le_trans h2 (le_trans h3 h1)
  have hscan_iff :
      (scanWitnesses (fun w' => evalNO A p (unary (bandStart cp k)) w' (t₂ (bandStart cp k)))
        (wordsUpTo (t₂ (bandStart cp k)))).1 = true ↔
      sfm78RelDiagLang A cp (unary (bandStart cp k)) = true := by
    rw [scanWitnesses_fst_eq_true_iff]
    constructor
    · rintro ⟨w', hw', hacc⟩
      exact hdec.1 (unary (bandStart cp k))
        ⟨t₂ (bandStart cp k), w', (mem_wordsUpTo_iff _ _).mp hw', hacc⟩
    · intro hL
      have haccIn := hdec.2 (unary (bandStart cp k)) hL
      rw [unary_length] at haccIn
      obtain ⟨w', hw', hacc⟩ := acceptsIn_mono haccIn hbud_a
      exact ⟨w', (mem_wordsUpTo_iff _ _).mpr hw', hacc⟩
  have hflip : sfm78RelDiagLang A cp (unary (bandEnd cp k)) =
      !sfm78RelDiagLang A cp (unary (bandStart cp k)) := by
    rw [hval_b]
    congr 1
    exact Bool.eq_iff_iff.mpr hscan_iff
  rw [hflip] at hchain
  cases h : sfm78RelDiagLang A cp (unary (bandStart cp k)) <;> simp [h] at hchain

/-- **Relativized SFM78 Nondeterministic Time Hierarchy (`rs81_relativized_sfm78_hierarchy`):**
For EVERY oracle `A`, whenever `t₁` is monotone and positive, `t₂` is monotone, time-constructible,
with `∀ n, n ≤ t₂ n`, and `TranslationalLittleO t₁ t₂`, we have strict inclusion
`InNTIMERel A t₁ ⊊ InNTIMERel A t₂`. -/
theorem rs81_relativized_sfm78_hierarchy (A : Oracle) {t₁ t₂ : ℕ → ℕ}
    (hmono₁ : IsMonotoneBound t₁) (hpos₁ : ∀ n, 1 ≤ t₁ n)
    (hmono₂ : IsMonotoneBound t₂) (htc₂ : TimeConstructible t₂) (hlen₂ : ∀ n, n ≤ t₂ n)
    (ho : TranslationalLittleO t₁ t₂) :
    (∀ L : Language, InNTIMERel A t₁ L → InNTIMERel A t₂ L) ∧
    ∃ L : Language, InNTIMERel A t₂ L ∧ ¬ InNTIMERel A t₁ L := by
  obtain ⟨cp, c_clk, hclk⟩ := htc₂
  refine ⟨?_, sfm78RelDiagLang A cp, sfm78RelDiagLang_inNTIMERel A hclk hmono₂ hlen₂,
    sfm78RelDiagLang_not_inNTIMERel A hclk hmono₁ hpos₁ ho⟩
  obtain ⟨N₀, hN₀⟩ := ho 1
  let M := t₁ N₀ + 1
  intro L hL
  refine inNTIMERel_mono (M := M) (fun n => ?_) hL
  by_cases hlt : n < N₀
  · have h1 := hmono₁ n N₀ (le_of_lt hlt)
    dsimp only [M]; omega
  · have hge : N₀ ≤ n := Nat.le_of_not_lt hlt
    have h1 := hmono₁ n (n + 1) (Nat.le_succ n)
    have h2 : t₁ (n + 1) ≤ t₂ n := by simpa using hN₀ n hge
    have h3 : t₂ n ≤ M * t₂ n := Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega)
    omega

/-- Concrete translational little-o for polynomials: `(n + 2)^k` vs `(n + 2)^(k + 1)`. -/
theorem poly_translationalLittleO (k : ℕ) :
    TranslationalLittleO (fun n => (n + 2) ^ k) (fun n => (n + 2) ^ (k + 1)) := by
  intro C
  refine ⟨C * 2 ^ k, fun n hn => ?_⟩
  have h1 : (n + 1 + 2) ^ k ≤ (2 * (n + 2)) ^ k :=
    Nat.pow_le_pow_left (by omega) k
  rw [Nat.mul_pow] at h1
  have h2 : C * (n + 1 + 2) ^ k ≤ (C * 2 ^ k) * (n + 2) ^ k := by
    calc C * (n + 1 + 2) ^ k
        ≤ C * (2 ^ k * (n + 2) ^ k) := Nat.mul_le_mul_left C h1
      _ = (C * 2 ^ k) * (n + 2) ^ k := by ring
  have h3 : (C * 2 ^ k) * (n + 2) ^ k ≤ (n + 2) * (n + 2) ^ k :=
    Nat.mul_le_mul_right _ (by omega)
  simpa [Nat.pow_succ, Nat.mul_comm] using le_trans h2 h3

/-- Concrete translational little-o for exponentials: `2^n` vs `2^(2 * n)`. -/
theorem exp_translationalLittleO :
    TranslationalLittleO (fun n => 2 ^ n) (fun n => 2 ^ (2 * n)) := by
  intro C
  refine ⟨2 * C, fun n hn => ?_⟩
  have h1 : 2 * C ≤ 2 ^ n := le_trans hn (le_of_lt Nat.lt_two_pow_self)
  have h2 : C * 2 ^ (n + 1) = (2 * C) * 2 ^ n := by rw [Nat.pow_succ]; ring
  have h3 : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  dsimp only
  rw [h2, h3]
  exact Nat.mul_le_mul_right _ h1

/-- **Relativized Polynomial `NTIME` Hierarchy (`rs81_relativized_poly_ntime_hierarchy`):**
For EVERY oracle `A` and every `k ≥ 1`, `InNTIMERel A ((n + 2)^k) ⊊ InNTIMERel A ((n + 2)^(k + 1))`. -/
theorem rs81_relativized_poly_ntime_hierarchy (A : Oracle) (k : ℕ) (hk : 1 ≤ k) :
    (∀ L : Language,
      InNTIMERel A (fun n => (n + 2) ^ k) L →
      InNTIMERel A (fun n => (n + 2) ^ (k + 1)) L) ∧
    ∃ L : Language,
      InNTIMERel A (fun n => (n + 2) ^ (k + 1)) L ∧
      ¬ InNTIMERel A (fun n => (n + 2) ^ k) L := by
  apply rs81_relativized_sfm78_hierarchy A
  · intro a b hab; exact Nat.pow_le_pow_left (by omega) k
  · intro n; exact Nat.one_le_pow k (n + 2) (by omega)
  · intro a b hab; exact Nat.pow_le_pow_left (by omega) (k + 1)
  · exact timeConstructible_poly (k + 1)
  · intro n
    have h1 : n + 2 ≤ (n + 2) ^ (k + 1) := Nat.le_self_pow (by omega) (n + 2)
    omega
  · exact poly_translationalLittleO k

/-- **Relativized Exponential `NTIME` Separation (`rs81_relativized_exp_ntime_separation`):**
For EVERY oracle `A`, `InNTIMERel A (2^n) ⊊ InNTIMERel A (2^(2 * n))`. -/
theorem rs81_relativized_exp_ntime_separation (A : Oracle) :
    (∀ L : Language,
      InNTIMERel A (fun n => 2 ^ n) L →
      InNTIMERel A (fun n => 2 ^ (2 * n)) L) ∧
    ∃ L : Language,
      InNTIMERel A (fun n => 2 ^ (2 * n)) L ∧
      ¬ InNTIMERel A (fun n => 2 ^ n) L := by
  apply rs81_relativized_sfm78_hierarchy A
  · intro a b hab; exact Nat.pow_le_pow_right (by omega) hab
  · intro _; exact Nat.one_le_two_pow
  · intro a b hab; exact Nat.pow_le_pow_right (by omega) (by omega)
  · simpa using timeConstructible_linExp 2 0
  · intro n
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · exact exp_translationalLittleO

/-- **No Relativizing Tighter Hierarchy (`rs81_no_relativizing_tighter_hierarchy`):**
No relativizing proof technique can separate `NTIME^A(t₁)` from `NTIME^A(t₂)` solely from
ordinary little-o `t₁(n) = o(t₂(n))`: explicitly, `2^(4 · 2^n) = o(2^(6 · 2^n))`, yet it is
FALSE that `∀ A, ∃ L, InNTIMERel A (2^(6 · 2^n)) L ∧ ¬ InNTIMERel A (2^(4 · 2^n)) L`. -/
theorem rs81_no_relativizing_tighter_hierarchy :
    OrdinaryLittleO (fun n => 2 ^ (4 * 2 ^ n)) (fun n => 2 ^ (6 * 2 ^ n)) ∧
    ¬ (∀ A : Oracle, ∃ L : Language,
        InNTIMERel A (fun n => 2 ^ (6 * 2 ^ n)) L ∧
        ¬ InNTIMERel A (fun n => 2 ^ (4 * 2 ^ n)) L) := by
  refine ⟨doubleExp_ordinaryLittleO, fun hall => ?_⟩
  obtain ⟨A, hcol⟩ := rs81_double_exp_supergap_collapse.2.2
  obtain ⟨L, hL2, hnotL1⟩ := hall A
  exact hnotL1 ((hcol L).mp hL2)

/-- **Flagship Theorem 2 (`rs81_translational_vs_collapse_dichotomy`):**
Draws the razor-sharp relativization boundary inside the exact same `NOracleProg` model:
1. Above the `t₁(n + 1)` threshold (`t₁(n + 1) = o(t₂(n))`), separation relativizes to ALL
   oracles `A` (instantiated on all polynomials `(n + 2)^k ⊊ (n + 2)^(k + 1)` and `2^n ⊊ 2^(2*n)`),
2. Below the `t₁(n + 1)` threshold (`t₂(n) = o(t₁(n + 1))`), oracle collapse holds (`∃ A`) even
   across super-exponential gaps (`2^(4 · 2^n)` vs `2^(6 · 2^n)`), refuting any relativizing
   tightening of SFM78's `t₁(n + 1)` criterion. -/
theorem rs81_translational_vs_collapse_dichotomy :
    (∀ (A : Oracle) (k : ℕ), 1 ≤ k →
      (∀ L : Language,
        InNTIMERel A (fun n => (n + 2) ^ k) L →
        InNTIMERel A (fun n => (n + 2) ^ (k + 1)) L) ∧
      ∃ L : Language,
        InNTIMERel A (fun n => (n + 2) ^ (k + 1)) L ∧
        ¬ InNTIMERel A (fun n => (n + 2) ^ k) L) ∧
    (∀ A : Oracle,
      ∃ L : Language,
        InNTIMERel A (fun n => 2 ^ (2 * n)) L ∧
        ¬ InNTIMERel A (fun n => 2 ^ n) L) ∧
    (∃ A : Oracle, ∀ L : Language,
      InNTIMERel A (fun n => 2 ^ (6 * 2 ^ n)) L ↔
      InNTIMERel A (fun n => 2 ^ (4 * 2 ^ n)) L) ∧
    ¬ (∀ A : Oracle, ∃ L : Language,
        InNTIMERel A (fun n => 2 ^ (6 * 2 ^ n)) L ∧
        ¬ InNTIMERel A (fun n => 2 ^ (4 * 2 ^ n)) L) :=
  ⟨fun A k hk => rs81_relativized_poly_ntime_hierarchy A k hk,
   fun A => (rs81_relativized_exp_ntime_separation A).2,
   rs81_double_exp_supergap_collapse.2.2,
   rs81_no_relativizing_tighter_hierarchy.2⟩

/-! ## Section 4: Flagship Theorem 3 — Space-vs-Time Oracle-Tape Asymmetry & `L = NL` Remark -/

/-- Logarithmic-space query-length bound `c * log₂(n + 2)` strictly falls below `n` for all
`n ≥ 2 ^ (c + 4)`. -/
theorem logspace_query_bound_lt_n (c : ℕ) {n : ℕ} (hn : 2 ^ (c + 4) ≤ n) :
    c * Nat.log 2 (n + 2) + 1 ≤ n := by
  set L := Nat.log 2 (n + 2)
  have hL_ge : c + 4 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega)
  have h2L : 2 ^ L ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hsq : L * L ≤ 2 ^ L := sq_le_two_pow (by omega)
  have hlin : c * L + 3 ≤ L * L := by nlinarith
  omega

/-- **Space-Bounded Oracle-Tape Capacity Obstruction (`rs81_logspace_oracle_tag_collision`):**
Under a space-bounded oracle tape of width `s(n) = c * log₂(n + 2)`, for every `n ≥ 2 ^ (c + 4)`
the total number of distinct query strings of length `≤ s(n)` is strictly less than `2 ^ n`.
Consequently, NO tagging map `tag : Word → Word` constrained to `|(tag x)| ≤ c * log₂(n + 2)` can
injectively address `{0, 1}^n` — forcing collisions and blocking Rackoff–Seiferas input-tagged
witness encoding in log-space. -/
theorem rs81_logspace_oracle_tag_collision (c : ℕ) {n : ℕ} (hn : 2 ^ (c + 4) ≤ n) :
    (wordsUpTo (c * Nat.log 2 (n + 2))).length < 2 ^ n ∧
    ∀ tag : Word → Word,
      (∀ x : Word, x.length = n → (tag x).length ≤ c * Nat.log 2 (n + 2)) →
      ∃ x₁ x₂ : Word, x₁.length = n ∧ x₂.length = n ∧ x₁ ≠ x₂ ∧ tag x₁ = tag x₂ := by
  have hlt_exp : c * Nat.log 2 (n + 2) + 1 ≤ n := logspace_query_bound_lt_n c hn
  have hcard_lt : (wordsUpTo (c * Nat.log 2 (n + 2))).length < 2 ^ n := by
    have h1 := wordsUpTo_length_add_one (c * Nat.log 2 (n + 2))
    have h2 : 2 ^ (c * Nat.log 2 (n + 2) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hlt_exp
    omega
  refine ⟨hcard_lt, fun tag htag => ?_⟩
  by_contra hno
  push Not at hno
  have hinj : Function.Injective (fun x : {w : Word // w ∈ wordsOfLen n} => tag x.1) := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    exact hno a.1 b.1 ((mem_wordsOfLen_iff n a.1).mp a.2) ((mem_wordsOfLen_iff n b.1).mp b.2) hne hab
  let img := (wordsOfLen n).map tag
  have hnd : img.Nodup := by
    refine (wordsOfLen_nodup n).map_on ?_
    intro x hx y hy hxy
    by_contra hne
    exact hno x y ((mem_wordsOfLen_iff n x).mp hx) ((mem_wordsOfLen_iff n y).mp hy) hne hxy
  have hsub : img.toFinset ⊆ (wordsUpTo (c * Nat.log 2 (n + 2))).toFinset := by
    intro q hq
    rw [List.mem_toFinset] at hq ⊢
    rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
    exact (mem_wordsUpTo_iff _ _).mpr (htag x ((mem_wordsOfLen_iff n x).mp hx))
  have hc1 : img.toFinset.card = 2 ^ n := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, wordsOfLen_length]
  have hc2 : (wordsUpTo (c * Nat.log 2 (n + 2))).toFinset.card ≤
      (wordsUpTo (c * Nat.log 2 (n + 2))).length := List.toFinset_card_le _
  have hle := Finset.card_le_card hsub
  omega

/-- Finite directed reachability graph modeling an `s`-space nondeterministic configuration
space on `2 ^ s` states (starting at state `0`, accepting at state `target`). -/
structure SpaceReachProblem where
  -- Workspace width in bits (giving `2 ^ spaceBits` configurations).
  spaceBits : ℕ
  -- Directed transition relation on configurations.
  edge : Fin (2 ^ spaceBits) → Fin (2 ^ spaceBits) → Bool
  -- Target accepting configuration.
  target : Fin (2 ^ spaceBits)

/-- Bounded-step reachability in a `SpaceReachProblem`: `reachIn G steps u v`. -/
def reachIn (G : SpaceReachProblem) : ℕ → Fin (2 ^ G.spaceBits) → Fin (2 ^ G.spaceBits) → Prop
  | 0, u, v => u = v
  | k + 1, u, v => reachIn G k u v ∨ ∃ w, G.edge u w = true ∧ reachIn G k w v

/-- Language of a family of `s(|x|)`-space nondeterministic configuration reachability problems. -/
noncomputable def spaceFamilyLang (fam : Word → SpaceReachProblem) : Language :=
  fun x =>
    let G := fam x
    let start : Fin (2 ^ G.spaceBits) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
    @decide (reachIn G (2 ^ G.spaceBits) start G.target) (Classical.propDecidable _)

/-- **Unbounded Write-Only Oracle-Tape Contrast (`rs81_unbounded_oracle_tape_det_collapse`):**
If an oracle `A` stores the reachability bit `spaceFamilyLang fam x` at query `x` (length `|x|`,
strictly exceeding `O(log |x|)` workspace on an unbounded write-only oracle tape), then the
single-query deterministic program `NOracleProg.queryInput` decides `spaceFamilyLang fam` in
`InDTIMERel A (fun n => n + 1)`. By contrast, `2 ^ s > s` for every `s` (a space-bounded
machine of `s` bits cannot even write a length-`2 ^ s` configuration table in workspace). -/
theorem rs81_unbounded_oracle_tape_det_collapse (fam : Word → SpaceReachProblem) :
    (∃ A : Oracle, InDTIMERel A (fun n => n + 1) (spaceFamilyLang fam)) ∧
    (∀ s : ℕ, s < 2 ^ s) := by
  refine ⟨⟨spaceFamilyLang fam, .queryInput, 1, le_refl 1, trivial, fun x => ?_⟩,
    fun _ => Nat.lt_two_pow_self⟩
  unfold evalNO
  have hne : 1 * (x.length + 1) + 1 ≠ 0 := by omega
  have hle : x.length + 1 ≤ 1 * (x.length + 1) + 1 := by omega
  simp [hne, hle]

/-- **Flagship Theorem 3 (`rs81_space_vs_time_relativization_remark`):**
Formalizes Rackoff & Seiferas's (1981) concluding time-vs-space asymmetry remark:
1. **Time-Model Oracle-Tape Capacity:** `NTIME^A(t(n))` writes length-`t(n)` queries with
   witness-block capacity strictly exceeding the frozen-query budget (`doubleExp_addressable`,
   `exp2_shiftAddressable`), powering `rs81CollapseOracle`,
2. **Space-Bounded Oracle-Tape Obstruction (`L`/`NL`):** under `O(log n)` query-length bounds,
   total query cardinality is `< 2 ^ n` for all `n ≥ 2 ^ (c + 4)` and every tagging map collides
   on `{0, 1}^n`,
3. **Write-Only Length-`|x|` Oracle-Tape Contrast:** once queries of length `|x|` (exceeding
   `O(log |x|)` workspace) are permitted, every nondeterministic space-reachability family
   collapses to a single deterministic oracle query (`InDTIMERel A (n + 1)`), explaining why
   oracle-tape conventions split `NTIME` limitations sharply from `L` vs `NL`. -/
theorem rs81_space_vs_time_relativization_remark :
    RS81Addressable (fun n => 2 ^ (4 * 2 ^ n)) ∧
    (∀ c : ℕ, ∀ n : ℕ, 2 ^ (c + 4) ≤ n →
      (wordsUpTo (c * Nat.log 2 (n + 2))).length < 2 ^ n ∧
      ∀ tag : Word → Word,
        (∀ x : Word, x.length = n → (tag x).length ≤ c * Nat.log 2 (n + 2)) →
        ∃ x₁ x₂ : Word, x₁.length = n ∧ x₂.length = n ∧ x₁ ≠ x₂ ∧ tag x₁ = tag x₂) ∧
    (∀ fam : Word → SpaceReachProblem,
      ∃ A : Oracle, InDTIMERel A (fun n => n + 1) (spaceFamilyLang fam)) ∧
    (∀ s : ℕ, s < 2 ^ s) :=
  ⟨doubleExp_addressable,
   fun c _ hn => rs81_logspace_oracle_tag_collision c hn,
   fun fam => (rs81_unbounded_oracle_tape_det_collapse fam).1,
   fun _ => Nat.lt_two_pow_self⟩

end PNP.RS81
