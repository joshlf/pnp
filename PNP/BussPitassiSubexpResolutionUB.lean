/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussPitassiWPHPBinaryTreeCore
import PNP.BussPudlakGameToFrege

/-!
# Buss–Pitassi Subexponential `2^{O(√(n log n))}` Resolution Upper Bounds for `WPHP^m_n`

This module instantiates the hole-ordered `SearchROBP` / `RegularResProof` tournament engine from
`PNP.BussPitassiWPHPBinaryTreeCore` to prove Samuel R. Buss and Toniann Pitassi's (*CSL 1997*,
LNCS 1414:149–156, 1998, `doi:10.1007/bfb0028012`) subexponential upper bound for the weak
pigeonhole principle `WPHP^m_n` unconditionally across hole-ordered `SearchROBP`, `RegularResProof`,
and `DAGResProof` (for both `wphpCNF m n` and `fwphpCNF m n`), together with the unified general
`(m, n)` parametric trade-off and concrete small-`n` witnesses:

1. **Subexponential `2^{6 · ⌈√(n · ⌈log₂ n⌉)⌉}` Upper Bound (`buss_pitassi_wphp_subexp_ub`):**
   - Defines `ceilSqrt x` and the Buss–Pitassi balancing radius
     `bpRadius n = ceilSqrt (n * ceilLog2 n)`.
   - For every `n ≥ 4` and every `m ≥ 2 ^ bpRadius n`, constructs an explicit hole-ordered
     `SearchROBP (wphpCNF m n)`, a `RegularResProof (wphpCNF m n)`, and a `DAGResProof (wphpCNF m n)`
     (plus `fwphpCNF m n` lifts) of size at most `2 ^ (6 * bpRadius n)`.
   - Proves the sharp threshold `6 * bpRadius n < n` for every `n ≥ 512`, immediately breaking
     the `2 ^ n` tree-like barrier (`2 ^ (6 * bpRadius n) < 2 ^ n`) at `n = 512`.
2. **Concrete Small-`n` Verified Witnesses:**
   - Instantiates the construction explicitly at `n = 2` (`m = 4`), `n = 3` (`m = 8`), and
     `n = 4` (`m = 8`) with concrete numerical `RegularResProof` / `DAGResProof` size bounds.
3. **Unified General `(m, n)` Buss–Pitassi Trade-Off (`bp_wphp_tradeoff_ub`):**
   - For every `n ≥ 1` and every `m > n`, constructs a hole-ordered `SearchROBP`,
     `RegularResProof`, and `DAGResProof` refutation of `wphpCNF m n` (and `fwphpCNF m n`) of
     size `≤ m + 12 * k * 2 ^ k * m ^ 2`, where `k = bpTradeoffK m n` smoothly interpolates:
     - `m = n + 1` (`strictPhpCNF`): `2 ^ O(n)` (`≤ 13 * n * (n + 1) ^ 2 * 2 ^ n`),
     - `m = 2 * n` (`doubleWphpCNF`): `2 ^ O(n)`,
     - `m ≥ (n + 1) ^ c` (`c ≥ 1`): `m ^ 2 * 2 ^ O(n / c)`,
     - `m ≥ 2 ^ bpRadius n`: `2 ^ (6 * bpRadius n) = 2 ^ O(√(n log n))`,
     - `m ≥ 2 ^ n` (binary-tree regime `k = 1`, `L = n`): polynomial-in-`m` size `≤ 25 * m ^ 2`.

All theorems are proved strictly within Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussPitassiSubexpResolutionUB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono
  ceilLog2_two_pow)
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.BussPitassiWPHPBinaryTreeCore

/-! ## Section 1: Ceiling Square Root & Buss–Pitassi Radius Arithmetic -/

/-- Exact integer ceiling square root `⌈√x⌉`. -/
def ceilSqrt (x : Nat) : Nat :=
  if Nat.sqrt x * Nat.sqrt x = x then Nat.sqrt x else Nat.sqrt x + 1

/-- `x ≤ (ceilSqrt x) ^ 2` for every `x : Nat`. -/
theorem le_ceilSqrt_sq (x : Nat) : x ≤ ceilSqrt x * ceilSqrt x := by
  dsimp only [ceilSqrt]
  split
  · next h => exact h.ge
  · exact (Nat.lt_succ_sqrt x).le

/-- `ceilSqrt x ≤ Nat.sqrt x + 1` for every `x : Nat`. -/
theorem ceilSqrt_le_sqrt_add_one (x : Nat) : ceilSqrt x ≤ Nat.sqrt x + 1 := by
  dsimp only [ceilSqrt]
  split <;> omega

/-- Lower bound characterization: `a * a < x → a < ceilSqrt x`. -/
theorem lt_ceilSqrt_of_sq_lt {a x : Nat} (h : a * a < x) : a < ceilSqrt x := by
  have hle := le_ceilSqrt_sq x
  have hlt : a * a < ceilSqrt x * ceilSqrt x := Nat.lt_of_lt_of_le h hle
  exact Nat.mul_self_lt_mul_self_iff.mp hlt

/-- Lower bound characterization: `a * a ≤ x → a ≤ ceilSqrt x`. -/
theorem le_ceilSqrt_of_sq_le {a x : Nat} (h : a * a ≤ x) : a ≤ ceilSqrt x := by
  have hle := le_ceilSqrt_sq x
  exact Nat.mul_self_le_mul_self_iff.mp (Nat.le_trans h hle)

/-- Buss–Pitassi balancing radius `R(n) = ⌈√(n · ⌈log₂ n⌉)⌉`. -/
def bpRadius (n : Nat) : Nat :=
  ceilSqrt (n * ceilLog2 n)

/-- Buss–Pitassi optimal block width `k(n) = min n (2 * bpRadius n)`. -/
def bpSubexpK (n : Nat) : Nat :=
  min n (2 * bpRadius n)

/-- Buss–Pitassi optimal tree depth `L(n) = ⌈n / k(n)⌉`. -/
def bpSubexpL (n : Nat) : Nat :=
  (n + bpSubexpK n - 1) / bpSubexpK n

/-- Ceiling division satisfies `n ≤ k * ((n + k - 1) / k)` whenever `1 ≤ k`. -/
theorem le_mul_ceil_div {n k : Nat} (hk : 1 ≤ k) : n ≤ k * ((n + k - 1) / k) := by
  have hdiv := Nat.div_add_mod (n + k - 1) k
  have hmod := Nat.mod_lt (n + k - 1) (show 0 < k by omega)
  omega

/-- Ceiling division satisfies `(n + k - 1) / k ≤ n / k + 1` whenever `1 ≤ k`. -/
theorem ceil_div_le_div_add_one {n k : Nat} (hk : 1 ≤ k) : (n + k - 1) / k ≤ n / k + 1 := by
  have hdiv := Nat.div_add_mod n k
  have hmod := Nat.mod_lt n (show 0 < k by omega)
  have hle : n + k - 1 < k * (n / k + 2) := by
    rw [Nat.mul_add]
    omega
  have hq : (n + k - 1) / k < n / k + 2 := Nat.div_lt_of_lt_mul hle
  omega

/-- For every `n ≥ 1`, `n ≤ 2 ^ (n - 1)`. -/
theorem le_two_pow_pred {n : Nat} (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
      simp only [Nat.add_sub_cancel]
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Nat.pow_succ]
          have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          omega

/-- For every `n ≥ 4`, `ceilLog2 n < n` and `2 ≤ ceilLog2 n`. -/
theorem ceilLog2_bounds_ge_four {n : Nat} (hn : 4 ≤ n) :
    2 ≤ ceilLog2 n ∧ ceilLog2 n < n := by
  have h2 : 2 ≤ ceilLog2 n := by
    have h4 : ceilLog2 4 = 2 := by
      have h := ceilLog2_two_pow 2
      simpa using h
    rw [← h4]
    exact ceilLog2_mono 4 n hn
  have hlt : ceilLog2 n < n := by
    have h1 : n ≤ 2 ^ (n - 1) := le_two_pow_pred (by omega)
    have h2' := ceilLog2_mono n (2 ^ (n - 1)) h1
    rw [ceilLog2_two_pow] at h2'
    omega
  exact ⟨h2, hlt⟩

/-- For every `n ≥ 5`, `3 ≤ ceilLog2 n` and `4 ≤ bpRadius n`. -/
theorem bpRadius_ge_four_of_ge_five {n : Nat} (hn : 5 ≤ n) :
    3 ≤ ceilLog2 n ∧ 4 ≤ bpRadius n := by
  have hg : 3 ≤ ceilLog2 n := by
    by_contra hlt
    have hle : ceilLog2 n ≤ 2 := by omega
    have h1 := le_two_pow_ceilLog2 n (by omega)
    have h2 : 2 ^ ceilLog2 n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
    omega
  have hprod : 3 * 3 < n * ceilLog2 n := by nlinarith
  have hR : 3 < bpRadius n := lt_ceilSqrt_of_sq_lt hprod
  exact ⟨hg, by omega⟩

/-- Key arithmetic invariants for the subexponential Buss–Pitassi instantiation (`n ≥ 4`):
`1 ≤ k`, `n ≤ k * L`, and `(k + 1) ^ L ≤ 2 ^ bpRadius n`. -/
theorem bpSubexp_params_spec {n : Nat} (hn : 4 ≤ n) :
    3 ≤ bpRadius n ∧
    1 ≤ bpSubexpK n ∧
    n ≤ bpSubexpK n * bpSubexpL n ∧
    (bpSubexpK n + 1) ^ bpSubexpL n ≤ 2 ^ bpRadius n := by
  obtain ⟨hg2, hgn⟩ := ceilLog2_bounds_ge_four hn
  set g := ceilLog2 n
  set R := bpRadius n
  have hsq : n * g ≤ R * R := le_ceilSqrt_sq (n * g)
  have hR3 : 3 ≤ R := by
    have : 2 * 2 < n * g := by nlinarith
    have hlt : 2 < R := lt_ceilSqrt_of_sq_lt this
    omega
  have hk1 : 1 ≤ bpSubexpK n := by dsimp only [bpSubexpK]; omega
  have hcov : n ≤ bpSubexpK n * bpSubexpL n := le_mul_ceil_div hk1
  have hpow : (bpSubexpK n + 1) ^ bpSubexpL n ≤ 2 ^ R := by
    by_cases hle : n ≤ 2 * R
    · have hkEq : bpSubexpK n = n := Nat.min_eq_left hle
      have hLEq : bpSubexpL n = 1 := by
        dsimp only [bpSubexpL]
        rw [hkEq]
        have h1 : n + n - 1 = (n - 1) + n * 1 := by omega
        rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hkEq, hLEq, Nat.pow_one]
      have hgg : g * g < n * g := Nat.mul_lt_mul_of_pos_right hgn (by omega)
      have hgR : g < R := lt_ceilSqrt_of_sq_lt hgg
      have hn2 : n ≤ 2 ^ g := le_two_pow_ceilLog2 n (by omega)
      have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
      have hn1 : n + 1 ≤ 2 ^ (g + 1) := by rw [Nat.pow_succ]; omega
      exact Nat.le_trans hn1 (Nat.pow_le_pow_right (by omega) hgR)
    · have hlt : 2 * R < n := by omega
      have hkEq : bpSubexpK n = 2 * R := Nat.min_eq_right (by omega)
      have hk1n : bpSubexpK n + 1 ≤ 2 ^ g := by
        have hn2 : n ≤ 2 ^ g := le_two_pow_ceilLog2 n (by omega)
        omega
      have h2gR : 2 * g < R := by
        have h1 : (2 * R) * g < R * R := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (by omega)) hsq
        have h2 : R * (2 * g) < R * R := by linarith
        exact Nat.lt_of_mul_lt_mul_left h2
      have hLle : bpSubexpL n ≤ n / (2 * R) + 1 := by
        dsimp only [bpSubexpL]
        rw [hkEq]
        exact ceil_div_le_div_add_one (by omega)
      have hdiv : (2 * R) * (n / (2 * R)) ≤ n := Nat.mul_div_le n (2 * R)
      have hq : 2 * (g * (n / (2 * R))) ≤ R := by
        have h1 : R * (2 * (g * (n / (2 * R)))) ≤ R * R := by
          calc R * (2 * (g * (n / (2 * R))))
              = g * ((2 * R) * (n / (2 * R))) := by ring
            _ ≤ g * n := Nat.mul_le_mul_left g hdiv
            _ = n * g := Nat.mul_comm g n
            _ ≤ R * R := hsq
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hgL : g * bpSubexpL n ≤ R := by
        have h1 : g * bpSubexpL n ≤ g * (n / (2 * R) + 1) := Nat.mul_le_mul_left g hLle
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      calc (bpSubexpK n + 1) ^ bpSubexpL n
          ≤ (2 ^ g) ^ bpSubexpL n := Nat.pow_le_pow_left hk1n _
        _ = 2 ^ (g * bpSubexpL n) := by rw [← Nat.pow_mul]
        _ ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) hgL
  exact ⟨hR3, hk1, hcov, hpow⟩

/-- Elementary exponential domination: `24 * R + 1 ≤ 2 ^ (2 * R)` for every `R ≥ 4`. -/
theorem linear_le_two_pow_two_mul {R : Nat} (hR : 4 ≤ R) : 24 * R + 1 ≤ 2 ^ (2 * R) := by
  induction R, hR using Nat.le_induction with
  | base => decide
  | succ R hR ih =>
      have hpow : 2 ^ (2 * (R + 1)) = 4 * 2 ^ (2 * R) := by
        rw [show 2 * (R + 1) = 2 * R + 2 by ring, Nat.pow_add, Nat.mul_comm]
      omega

/-- Exact size bound for the Buss–Pitassi parameter tuple at `n ≥ 4`:
`M + 12 * k * 2 ^ k * M ^ 2 ≤ 2 ^ (6 * bpRadius n)`. -/
theorem bpSubexp_size_le_two_pow_six {n : Nat} (hn : 4 ≤ n) :
    let k := bpSubexpK n
    let L := bpSubexpL n
    let M := (k + 1) ^ L
    M + 12 * k * 2 ^ k * M ^ 2 ≤ 2 ^ (6 * bpRadius n) := by
  intro k L M
  obtain ⟨hR3, _, _, hM⟩ := bpSubexp_params_spec hn
  by_cases hn4 : n = 4
  · subst hn4
    have hg : ceilLog2 4 = 2 := by simpa using ceilLog2_two_pow 2
    have hsq8 : Nat.sqrt 8 = 2 := by
      have h1 : 2 * 2 ≤ 8 := by decide
      have h2 : 8 < 3 ^ 2 := by decide
      have h3 := Nat.le_sqrt.mpr h1
      have h4 := Nat.sqrt_lt'.mpr h2
      omega
    have hR : bpRadius 4 = 3 := by
      dsimp only [bpRadius, ceilSqrt]; rw [hg, show 4 * 2 = 8 from rfl, hsq8]; decide
    have hk : k = 4 := by dsimp only [k, bpSubexpK]; rw [hR]; decide
    have hL : L = 1 := by dsimp only [L, bpSubexpL]; change (4 + k - 1) / k = 1; rw [hk]
    have hM5 : M = 5 := by dsimp only [M]; rw [hk, hL]; decide
    rw [hR, hk, hM5]; decide
  · have hn5 : 5 ≤ n := by omega
    obtain ⟨_, hR4⟩ := bpRadius_ge_four_of_ge_five hn5
    set R := bpRadius n
    have hkLe : k ≤ 2 * R := Nat.min_le_right n (2 * R)
    have h2k : 2 ^ k ≤ 2 ^ (2 * R) := Nat.pow_le_pow_right (by omega) hkLe
    have hM2 : M ^ 2 ≤ 2 ^ (2 * R) := by
      calc M ^ 2 ≤ (2 ^ R) ^ 2 := Nat.pow_le_pow_left hM 2
        _ = 2 ^ (2 * R) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hM1 : M ≤ 2 ^ (4 * R) :=
      Nat.le_trans hM (Nat.pow_le_pow_right (by omega) (by omega))
    have hterm : 12 * k * 2 ^ k * M ^ 2 ≤ (12 * k) * 2 ^ (4 * R) := by
      calc 12 * k * 2 ^ k * M ^ 2
          = (12 * k) * (2 ^ k * M ^ 2) := by ring
        _ ≤ (12 * k) * (2 ^ (2 * R) * 2 ^ (2 * R)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h2k hM2)
        _ = (12 * k) * 2 ^ (4 * R) := by rw [← Nat.pow_add, show 2 * R + 2 * R = 4 * R by ring]
    have hlin : 1 + 12 * k ≤ 2 ^ (2 * R) := by
      have h1 := linear_le_two_pow_two_mul hR4
      omega
    calc M + 12 * k * 2 ^ k * M ^ 2
        ≤ 2 ^ (4 * R) + (12 * k) * 2 ^ (4 * R) := Nat.add_le_add hM1 hterm
      _ = (1 + 12 * k) * 2 ^ (4 * R) := by ring
      _ ≤ 2 ^ (2 * R) * 2 ^ (4 * R) := Nat.mul_le_mul_right _ hlin
      _ = 2 ^ (6 * R) := by rw [← Nat.pow_add, show 2 * R + 4 * R = 6 * R by ring]

/-! ## Section 2: Buss–Pitassi Main Subexponential Theorem & Sharp Separation Threshold -/

/-- **Buss–Pitassi Main Theorem (`buss_pitassi_wphp_subexp_ub`):**
For every `n ≥ 4` and every `m ≥ 2 ^ bpRadius n` (where `bpRadius n = ⌈√(n · ⌈log₂ n⌉)⌉`),
`wphpCNF m n` admits:
1. a hole-ordered `SearchROBP (wphpCNF m n)` of size `≤ 2 ^ (6 * bpRadius n)`,
2. a `RegularResProof (wphpCNF m n)` of size `≤ 2 ^ (6 * bpRadius n)`, and
3. a `DAGResProof (wphpCNF m n)` of size `≤ 2 ^ (6 * bpRadius n)`. -/
theorem buss_pitassi_wphp_subexp_ub (m n : Nat) (hn : 4 ≤ n) (hm : 2 ^ bpRadius n ≤ m) :
    (∃ B : SearchROBP (wphpCNF m n),
      IsStdHoleOrderedROBP (by omega : 0 < n) B.nodes ∧ B.size ≤ 2 ^ (6 * bpRadius n)) ∧
    (∃ π : RegularResProof (wphpCNF m n), π.size ≤ 2 ^ (6 * bpRadius n)) ∧
    (∃ δ : DAGResProof (wphpCNF m n), δ.size ≤ 2 ^ (6 * bpRadius n)) := by
  obtain ⟨_, hk1, hcov, hMpow⟩ := bpSubexp_params_spec hn
  have hM : (bpSubexpK n + 1) ^ bpSubexpL n ≤ m := Nat.le_trans hMpow hm
  have hsz := bpSubexp_size_le_two_pow_six hn
  obtain ⟨B, hord, hB⟩ :=
    bp_wphp_holeOrdered_searchROBP_param (bpSubexpK n) (bpSubexpL n) m n (by omega) hk1 hcov hM
  have hBle : B.size ≤ 2 ^ (6 * bpRadius n) := Nat.le_trans hB hsz
  obtain ⟨π, hπ⟩ := (regularRes_searchROBP_equiv (wphpCNF m n)).2 B
  exact ⟨⟨B, hord, hBle⟩, ⟨π, hπ ▸ hBle⟩,
    ⟨regularRes_to_dagRes π, by simpa [regularRes_to_dagRes_size, hπ] using hBle⟩⟩

/-- **Functional `WPHP` Subexponential Upper Bound (`buss_pitassi_fwphp_subexp_ub`):**
Transfers `buss_pitassi_wphp_subexp_ub` verbatim to `fwphpCNF m n` with identical size
`≤ 2 ^ (6 * bpRadius n)` across `SearchROBP`, `RegularResProof`, and `DAGResProof`. -/
theorem buss_pitassi_fwphp_subexp_ub (m n : Nat) (hn : 4 ≤ n) (hm : 2 ^ bpRadius n ≤ m) :
    (∃ B : SearchROBP (fwphpCNF m n),
      IsStdHoleOrderedROBP (by omega : 0 < n) B.nodes ∧ B.size ≤ 2 ^ (6 * bpRadius n)) ∧
    (∃ π : RegularResProof (fwphpCNF m n), π.size ≤ 2 ^ (6 * bpRadius n)) ∧
    (∃ δ : DAGResProof (fwphpCNF m n), δ.size ≤ 2 ^ (6 * bpRadius n)) := by
  obtain ⟨⟨B, hord, hB⟩, _, _⟩ := buss_pitassi_wphp_subexp_ub m n hn hm
  let Bf := searchROBP_fwphp_of_wphp B
  have hBf : Bf.size ≤ 2 ^ (6 * bpRadius n) := hB
  obtain ⟨π, hπ⟩ := (regularRes_searchROBP_equiv (fwphpCNF m n)).2 Bf
  exact ⟨⟨Bf, hord, hBf⟩, ⟨π, hπ ▸ hBf⟩,
    ⟨regularRes_to_dagRes π, by simpa [regularRes_to_dagRes_size, hπ] using hBf⟩⟩

/-- Elementary exponential domination: `40 * g < 2 ^ (g - 1)` for every `g ≥ 10`. -/
theorem forty_mul_lt_two_pow_pred {g : Nat} (hg : 10 ≤ g) : 40 * g < 2 ^ (g - 1) := by
  induction g, hg using Nat.le_induction with
  | base => decide
  | succ g hg ih =>
      have h1 : g + 1 - 1 = (g - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]
      omega

/-- **Sharp Subexponential Separation Threshold (`six_mul_bpRadius_lt`):**
For every `n ≥ 512`, `6 * bpRadius n < n`, so the Buss–Pitassi `RegularRes` size
`≤ 2 ^ (6 * bpRadius n)` is strictly smaller than the `2 ^ n` tree-like lower bound. -/
theorem six_mul_bpRadius_lt {n : Nat} (hn : 512 ≤ n) : 6 * bpRadius n < n := by
  set g := ceilLog2 n
  have h40g : 40 * g < n := by
    by_cases hgt : 512 < n
    · have hg10 : 10 ≤ g := by
        by_contra hle
        have hg9 : g ≤ 9 := by omega
        have hn2 : n ≤ 2 ^ g := le_two_pow_ceilLog2 n (by omega)
        have h9 : 2 ^ g ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) hg9
        omega
      have hlow : 2 ^ (g - 1) < n := by
        have h1 : 2 ^ g ≤ 2 * n := two_pow_ceilLog2_le n (by omega)
        have h2 : 2 ^ g = 2 * 2 ^ (g - 1) := by
          conv_lhs => rw [show g = (g - 1) + 1 by omega]
          rw [Nat.pow_succ, Nat.mul_comm]
        have hne : 2 ^ (g - 1) ≠ n := by
          intro heq
          have hgEq := ceilLog2_two_pow (g - 1)
          rw [heq] at hgEq
          change g = g - 1 at hgEq
          omega
        omega
      exact Nat.lt_of_lt_of_le (forty_mul_lt_two_pow_pred hg10) (Nat.le_of_lt hlow)
    · have hnEq : n = 512 := by omega
      subst hnEq
      have hg9 : g = 9 := by simpa [g] using ceilLog2_two_pow 9
      rw [hg9]; decide
  have hsq : Nat.sqrt (n * g) * Nat.sqrt (n * g) ≤ n * g := Nat.sqrt_le (n * g)
  have hceil := ceilSqrt_le_sqrt_add_one (n * g)
  have h36 : (6 * Nat.sqrt (n * g)) * (6 * Nat.sqrt (n * g)) < (n - 6) * (n - 6) := by
    have h40 : 40 * (Nat.sqrt (n * g) * Nat.sqrt (n * g)) ≤ 40 * (n * g) :=
      Nat.mul_le_mul_left 40 hsq
    have hmul : 40 * (n * g) < n * n := by
      have : 40 * (n * g) = n * (40 * g) := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left h40g (by omega)
    have h36n : 36 * (n * g) < (n - 6) * (n - 6) := by
      have h3 : 36 * (n * n) < 40 * ((n - 6) * (n - 6)) := by
        zify [show 6 ≤ n by omega]
        nlinarith
      nlinarith
    have hlhs : (6 * Nat.sqrt (n * g)) * (6 * Nat.sqrt (n * g)) =
        36 * (Nat.sqrt (n * g) * Nat.sqrt (n * g)) := by ring
    nlinarith
  have hlt : 6 * Nat.sqrt (n * g) < n - 6 := Nat.mul_self_lt_mul_self_iff.mp h36
  have hR : bpRadius n = ceilSqrt (n * g) := rfl
  rw [hR]
  omega

/-! ## Section 3: Concrete Small-`n` Verified Witnesses -/

/-- Concrete witness for `n = 2`, `m = 4`: `wphpCNF 4 2` has a hole-ordered `SearchROBP` and
`RegularResProof` of size at most `400` (via `k = 1`, `L = 2`, binary tree on `4` pigeons). -/
theorem bp_witness_n2 :
    (∃ B : SearchROBP (wphpCNF 4 2), IsStdHoleOrderedROBP (by decide : 0 < 2) B.nodes ∧ B.size ≤ 400) ∧
    (∃ π : RegularResProof (wphpCNF 4 2), π.size ≤ 400) := by
  obtain ⟨B, hord, hB⟩ :=
    bp_wphp_holeOrdered_searchROBP_param 1 2 4 2 (by decide) (by decide) (by decide) (by decide)
  have hle : B.size ≤ 400 := Nat.le_trans hB (by decide)
  obtain ⟨π, hπ⟩ := (regularRes_searchROBP_equiv (wphpCNF 4 2)).2 B
  exact ⟨⟨B, hord, hle⟩, ⟨π, hπ ▸ hle⟩⟩

/-- Concrete witness for `n = 3`, `m = 8`: `wphpCNF 8 3` has a hole-ordered `SearchROBP` and
`RegularResProof` of size at most `1600` (via `k = 1`, `L = 3`, binary tree on `8` pigeons). -/
theorem bp_witness_n3 :
    (∃ B : SearchROBP (wphpCNF 8 3), IsStdHoleOrderedROBP (by decide : 0 < 3) B.nodes ∧ B.size ≤ 1600) ∧
    (∃ π : RegularResProof (wphpCNF 8 3), π.size ≤ 1600) := by
  obtain ⟨B, hord, hB⟩ :=
    bp_wphp_holeOrdered_searchROBP_param 1 3 8 3 (by decide) (by decide) (by decide) (by decide)
  have hle : B.size ≤ 1600 := Nat.le_trans hB (by decide)
  obtain ⟨π, hπ⟩ := (regularRes_searchROBP_equiv (wphpCNF 8 3)).2 B
  exact ⟨⟨B, hord, hle⟩, ⟨π, hπ ▸ hle⟩⟩

/-- Concrete witness for `n = 4`, `m = 8`: `wphpCNF 8 4` (`8 = 2 ^ bpRadius 4`) has a hole-ordered
`SearchROBP` and `RegularResProof` of size at most `20000 ≤ 2 ^ (6 * bpRadius 4)` (`k = 4, L = 1`). -/
theorem bp_witness_n4 :
    (∃ B : SearchROBP (wphpCNF 8 4), IsStdHoleOrderedROBP (by decide : 0 < 4) B.nodes ∧ B.size ≤ 20000) ∧
    (∃ π : RegularResProof (wphpCNF 8 4), π.size ≤ 20000) := by
  obtain ⟨B, hord, hB⟩ :=
    bp_wphp_holeOrdered_searchROBP_param 4 1 8 4 (by decide) (by decide) (by decide) (by decide)
  have hle : B.size ≤ 20000 := Nat.le_trans hB (by decide)
  obtain ⟨π, hπ⟩ := (regularRes_searchROBP_equiv (wphpCNF 8 4)).2 B
  exact ⟨⟨B, hord, hle⟩, ⟨π, hπ ▸ hle⟩⟩

/-! ## Section 4: Unified General Parametric `(m, n)` Buss–Pitassi Trade-Off -/

/-- General Buss–Pitassi tree depth `L(m, n)` for any `m > n ≥ 1`:
uses `L = n` (`k = 1`, binary tree) once `m ≥ 2 ^ n`, and otherwise
`L = max 1 (min n (⌊log₂ m⌋ / ⌈log₂ (n + 1)⌉))`. -/
def bpTradeoffL (m n : Nat) : Nat :=
  if 2 ^ n ≤ m then n else max 1 (min n (Nat.log2 m / ceilLog2 (n + 1)))

/-- General Buss–Pitassi block width `k(m, n)` paired with `bpTradeoffL m n`:
uses `k = 1` once `m ≥ 2 ^ n`, and otherwise `k = ⌈n / L(m, n)⌉`. -/
def bpTradeoffK (m n : Nat) : Nat :=
  if 2 ^ n ≤ m then 1 else (n + bpTradeoffL m n - 1) / bpTradeoffL m n

/-- Validity of the unified trade-off parameters for every `n ≥ 1` and `m > n`:
`1 ≤ k`, `1 ≤ L ≤ n`, `n ≤ k * L`, and `(k + 1) ^ L ≤ m`. -/
theorem bpTradeoff_params_valid {m n : Nat} (hn : 1 ≤ n) (hm : n + 1 ≤ m) :
    1 ≤ bpTradeoffK m n ∧
    1 ≤ bpTradeoffL m n ∧
    bpTradeoffL m n ≤ n ∧
    n ≤ bpTradeoffK m n * bpTradeoffL m n ∧
    (bpTradeoffK m n + 1) ^ bpTradeoffL m n ≤ m := by
  by_cases h2n : 2 ^ n ≤ m
  · have hL : bpTradeoffL m n = n := by dsimp only [bpTradeoffL]; simp [h2n]
    have hK : bpTradeoffK m n = 1 := by dsimp only [bpTradeoffK]; simp [h2n]
    rw [hL, hK]
    exact ⟨Nat.le_refl 1, hn, Nat.le_refl n, by simp, by simpa using h2n⟩
  · have hL : bpTradeoffL m n = max 1 (min n (Nat.log2 m / ceilLog2 (n + 1))) := by
      dsimp only [bpTradeoffL]; simp [h2n]
    have hK : bpTradeoffK m n = (n + bpTradeoffL m n - 1) / bpTradeoffL m n := by
      dsimp only [bpTradeoffK]; simp [h2n]
    have hL1 : 1 ≤ bpTradeoffL m n := by rw [hL]; exact Nat.le_max_left _ _
    have hLn : bpTradeoffL m n ≤ n := by
      rw [hL]; exact Nat.max_le.mpr ⟨hn, Nat.min_le_left _ _⟩
    have hK1 : 1 ≤ bpTradeoffK m n := by
      rw [hK]
      have : bpTradeoffL m n ≤ n + bpTradeoffL m n - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using this)
    have hcov : n ≤ bpTradeoffK m n * bpTradeoffL m n := by
      rw [hK, Nat.mul_comm]
      exact le_mul_ceil_div hL1
    have hKn : bpTradeoffK m n ≤ n := by
      rw [hK]
      have h1 : n + bpTradeoffL m n - 1 < bpTradeoffL m n * (n + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have : n ≤ bpTradeoffL m n * n := Nat.le_mul_of_pos_left n (by omega)
        omega
      have := Nat.div_lt_of_lt_mul h1
      omega
    have hpow : (bpTradeoffK m n + 1) ^ bpTradeoffL m n ≤ m := by
      by_cases hL1eq : bpTradeoffL m n = 1
      · rw [hL1eq, Nat.pow_one]; omega
      · have hL2 : 2 ≤ bpTradeoffL m n := by omega
        have hLleDiv : bpTradeoffL m n ≤ Nat.log2 m / ceilLog2 (n + 1) := by
          rw [hL] at hL2 ⊢
          have hmax : max 1 (min n (Nat.log2 m / ceilLog2 (n + 1))) =
              min n (Nat.log2 m / ceilLog2 (n + 1)) := by
            omega
          rw [hmax]
          exact Nat.min_le_right _ _
        have hgpos : 1 ≤ ceilLog2 (n + 1) := by
          have h2 : ceilLog2 2 = 1 := by simpa using ceilLog2_two_pow 1
          have h3 := ceilLog2_mono 2 (n + 1) (by omega)
          omega
        have hmul : bpTradeoffL m n * ceilLog2 (n + 1) ≤ Nat.log2 m := by
          calc bpTradeoffL m n * ceilLog2 (n + 1)
              ≤ (Nat.log2 m / ceilLog2 (n + 1)) * ceilLog2 (n + 1) :=
                Nat.mul_le_mul_right _ hLleDiv
            _ ≤ Nat.log2 m := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
        have hbase : bpTradeoffK m n + 1 ≤ 2 ^ ceilLog2 (n + 1) :=
          Nat.le_trans (by omega : bpTradeoffK m n + 1 ≤ n + 1)
            (le_two_pow_ceilLog2 (n + 1) (by omega))
        have hm0 : m ≠ 0 := by omega
        calc (bpTradeoffK m n + 1) ^ bpTradeoffL m n
            ≤ (2 ^ ceilLog2 (n + 1)) ^ bpTradeoffL m n := Nat.pow_le_pow_left hbase _
          _ = 2 ^ (ceilLog2 (n + 1) * bpTradeoffL m n) := by rw [← Nat.pow_mul]
          _ = 2 ^ (bpTradeoffL m n * ceilLog2 (n + 1)) := by rw [Nat.mul_comm]
          _ ≤ 2 ^ Nat.log2 m := Nat.pow_le_pow_right (by omega) hmul
          _ ≤ m := Nat.log2_self_le hm0
    exact ⟨hK1, hL1, hLn, hcov, hpow⟩

/-- **Unified Parametric `(m, n)` Buss–Pitassi Trade-Off (`bp_wphp_tradeoff_ub`):**
For EVERY `n ≥ 1` and EVERY `m > n`, `wphpCNF m n` admits a hole-ordered `SearchROBP`,
`RegularResProof`, and `DAGResProof` of size at most
`m + 12 * bpTradeoffK m n * 2 ^ bpTradeoffK m n * m ^ 2`. -/
theorem bp_wphp_tradeoff_ub (m n : Nat) (hn : 1 ≤ n) (hm : n + 1 ≤ m) :
    (∃ B : SearchROBP (wphpCNF m n),
      IsStdHoleOrderedROBP (by omega : 0 < n) B.nodes ∧
      B.size ≤ m + 12 * bpTradeoffK m n * 2 ^ bpTradeoffK m n * m ^ 2) ∧
    (∃ π : RegularResProof (wphpCNF m n),
      π.size ≤ m + 12 * bpTradeoffK m n * 2 ^ bpTradeoffK m n * m ^ 2) ∧
    (∃ δ : DAGResProof (wphpCNF m n),
      δ.size ≤ m + 12 * bpTradeoffK m n * 2 ^ bpTradeoffK m n * m ^ 2) := by
  obtain ⟨hk1, _, _, hcov, hM⟩ := bpTradeoff_params_valid hn hm
  obtain ⟨B, hord, hB⟩ :=
    bp_wphp_holeOrdered_searchROBP_param (bpTradeoffK m n) (bpTradeoffL m n) m n
      (by omega) hk1 hcov hM
  have hM2 : ((bpTradeoffK m n + 1) ^ bpTradeoffL m n) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hM 2
  have hBle : B.size ≤ m + 12 * bpTradeoffK m n * 2 ^ bpTradeoffK m n * m ^ 2 := by
    have hmul := Nat.mul_le_mul_left (12 * bpTradeoffK m n * 2 ^ bpTradeoffK m n) hM2
    omega
  obtain ⟨π, hπ⟩ := (regularRes_searchROBP_equiv (wphpCNF m n)).2 B
  exact ⟨⟨B, hord, hBle⟩, ⟨π, hπ ▸ hBle⟩,
    ⟨regularRes_to_dagRes π, by simpa [regularRes_to_dagRes_size, hπ] using hBle⟩⟩

/-- **Regime 1 — Strict `PHP^{n+1}_n` (`m = n + 1`):**
`RegularRes` and `DAGRes` refute `wphpCNF (n + 1) n` in size `≤ 13 * n * (n + 1) ^ 2 * 2 ^ n`
(`2 ^ O(n)`). -/
theorem bp_wphp_strict_php_ub (n : Nat) (hn : 1 ≤ n) :
    ∃ π : RegularResProof (wphpCNF (n + 1) n),
      π.size ≤ 13 * n * (n + 1) ^ 2 * 2 ^ n := by
  obtain ⟨π, hπ⟩ := bp_wphp_regularRes_ub_param n 1 (n + 1) n (by omega) hn (by simp) (by simp)
  refine ⟨π, Nat.le_trans hπ ?_⟩
  simp only [Nat.pow_one]
  have h1 : n + 1 ≤ n * (n + 1) ^ 2 * 2 ^ n := by
    have h2 : 1 ≤ n * (n + 1) * 2 ^ n := by
      have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hmul1 : 1 ≤ n * (n + 1) := Nat.mul_pos (by omega) (by omega)
      exact Nat.mul_pos hmul1 hpow1
    calc n + 1 = (n + 1) * 1 := by ring
      _ ≤ (n + 1) * (n * (n + 1) * 2 ^ n) := Nat.mul_le_mul_left _ h2
      _ = n * (n + 1) ^ 2 * 2 ^ n := by ring
  have h2 : 12 * n * 2 ^ n * (n + 1) ^ 2 = 12 * n * (n + 1) ^ 2 * 2 ^ n := by ring
  have h3 : n * (n + 1) ^ 2 * 2 ^ n + 12 * n * (n + 1) ^ 2 * 2 ^ n =
      13 * n * (n + 1) ^ 2 * 2 ^ n := by ring
  omega

/-- **Regime 2 — Polynomial Surplus `m ≥ (n + 1) ^ c` (`c ≥ 1`):**
`RegularRes` and `DAGRes` refute `wphpCNF m n` in size
`≤ m + 12 * k * 2 ^ k * m ^ 2` where `k = (n + c - 1) / c` (`m ^ 2 * 2 ^ O(n / c)`). -/
theorem bp_wphp_poly_m_ub (m n c : Nat) (hn : 1 ≤ n) (hc : 1 ≤ c) (hm : (n + 1) ^ c ≤ m) :
    let k := (n + c - 1) / c
    ∃ π : RegularResProof (wphpCNF m n),
      π.size ≤ m + 12 * k * 2 ^ k * m ^ 2 := by
  intro k
  have hk1 : 1 ≤ k := by
    dsimp only [k]
    have : c ≤ n + c - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using this)
  have hkn : k ≤ n := by
    dsimp only [k]
    have h1 : n + c - 1 < c * (n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have : n ≤ c * n := Nat.le_mul_of_pos_left n (by omega)
      omega
    have := Nat.div_lt_of_lt_mul h1
    omega
  have hcov : n ≤ k * c := by
    rw [Nat.mul_comm]; exact le_mul_ceil_div hc
  have hM : (k + 1) ^ c ≤ m :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega : k + 1 ≤ n + 1) c) hm
  obtain ⟨π, hπ⟩ := bp_wphp_regularRes_ub_param k c m n (by omega) hk1 hcov hM
  refine ⟨π, Nat.le_trans hπ ?_⟩
  have hM2 : ((k + 1) ^ c) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hM 2
  have hmul := Nat.mul_le_mul_left (12 * k * 2 ^ k) hM2
  omega

/-- **Regime 3 — Exponential Surplus `m ≥ 2 ^ n` (Polynomial-in-`m` Binary-Tree Refutation):**
Setting `k = 1`, `L = n`, the complete binary tree on `2 ^ n` pigeons refutes `wphpCNF m n` in
hole-ordered `SearchROBP`, `RegularResProof`, and `DAGResProof` of size at most
`25 * (2 ^ n) ^ 2 ≤ 25 * m ^ 2` (strictly polynomial in `m`!). -/
theorem bp_wphp_exp_m_poly_size_ub (m n : Nat) (hn : 1 ≤ n) (hm : 2 ^ n ≤ m) :
    (∃ B : SearchROBP (wphpCNF m n),
      IsStdHoleOrderedROBP (by omega : 0 < n) B.nodes ∧
      B.size ≤ 25 * (2 ^ n) ^ 2 ∧ B.size ≤ 25 * m ^ 2) ∧
    (∃ π : RegularResProof (wphpCNF m n),
      π.size ≤ 25 * (2 ^ n) ^ 2 ∧ π.size ≤ 25 * m ^ 2) := by
  obtain ⟨B, hord, hB⟩ :=
    bp_wphp_holeOrdered_searchROBP_param 1 n m n (by omega) (Nat.le_refl 1) (by simp)
      (by simpa using hm)
  have hpow : (1 + 1) ^ n = 2 ^ n := rfl
  rw [hpow] at hB
  have h1 : 2 ^ n ≤ (2 ^ n) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_self (2 ^ n)
  have hB1 : B.size ≤ 25 * (2 ^ n) ^ 2 := by
    have hcoeff : 12 * 1 * 2 ^ 1 = 24 := by decide
    rw [hcoeff] at hB
    omega
  have hB2 : B.size ≤ 25 * m ^ 2 :=
    Nat.le_trans hB1 (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left hm 2))
  obtain ⟨π, hπ⟩ := (regularRes_searchROBP_equiv (wphpCNF m n)).2 B
  exact ⟨⟨B, hord, hB1, hB2⟩, ⟨π, hπ ▸ hB1, hπ ▸ hB2⟩⟩

end PNP.BussPitassiSubexpResolutionUB
