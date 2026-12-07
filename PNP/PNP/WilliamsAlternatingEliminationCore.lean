/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import PNP.WilliamsInductiveSpeedupCore

/-!
# The Inductive Alternation-Elimination Engine and the `2cos(π/7)` Threshold

This module builds, inside the alternation-trading calculus of
`PNP.WilliamsInductiveSpeedupCore`, an inductive family of proofs in the style of R. Ryan
Williams (*Computational Complexity* 15(4), 2006), and determines its exact reach.

## The engine

1. **Repelling fixed point** (`l1_reduce`). Inside a quantifier block of size `n^y` whose
   deterministic computation reads an input of length `n^y`, repeated elimination steps with
   step `y` map the time exponent `t` to `c · (t - y)`. The fixed point `t* = cy/(c - 1)`
   repels, so every `t < t*` is driven down to `c · y` in finitely many steps.
2. **Nested blocks** (`block_reduce`). A fresh block with input `n^β` and target `M` can
   absorb any deterministic time exponent below `κ_d · M`. One speedup with step
   `y = θM/c` opens a child block. The child absorbs the remainder at depth `d - 1`. A
   slowdown removes it, and the repelling fixed point finishes. The capacities satisfy
   `κ₀ = 1` and `κ_{d+1} = θ/c + θ κ_d / (c(c - 1))` (`kap`).
3. **Contradiction** (`contradiction_of_kap`). One opening speedup, a depth-`d` child,
   repelling-fixed-point steps in the outer `∃`-block, and a final slowdown give
   `DTS[n^A] ⊆ DTS[n^{c²x₀}]` with `c²x₀ < A` whenever `(c² - 1)(c - 1) < κ_d`.

## Exact reach

* Depth `0` gives `κ₀ = 1`, and `(c² - 1)(c - 1) < 1` is exactly `c² - c - 1 < 0`, the
  golden-ratio threshold `φ = 2cos(π/5)` (`kappa_zero_iff_golden`).
* As `d → ∞` and `θ → 1`, `κ_d` tends to `(c - 1)/(c² - c - 1)`, and the condition becomes
  exactly `c³ - c² - 2c + 1 < 0`. Concretely, the smallest usable `θ` is
  `θ_min = (c² - 1)(c - 1)/c`, and `θ_min < 1 ↔ c³ - c² - 2c + 1 < 0` (`thetaMin_lt_one_iff`).
  `not_satInTISP_of_cubic` turns this into a refutation of `SAT ∈ TISP(n^c, n^{o(1)})` for
  every `c > 1` with `c³ - c² - 2c + 1 < 0`.
* Conversely, when `c³ - c² - 2c + 1 ≥ 0` no depth and no `θ ≤ 1` certify a contradiction
  (`family_barrier`). The family stops exactly at the largest root of the cubic.

## The cubic and the Chebyshev ladder

`cubicP c = c³ - c² - 2c + 1` equals `S₃(c) - S₂(c)` for the rescaled Chebyshev polynomials
of the second kind (`S_three_sub_S_two`). Its largest root is `2cos(π/7)`
(`cubicP_two_cos_pi_div_seven`, `le_two_cos_pi_div_seven_of_root`), with
`1.8019 < 2cos(π/7) < 1.8020` (`two_cos_pi_div_seven_bounds`). More generally,
`S_k - S_{k-1}` vanishes at `2cos(π/(2k + 1))` (`S_sub_S_two_cos`). The rungs `k = 1, 2, 3`
are `1`, `φ`, and `2cos(π/7)`, and the ladder `2cos(π/(2k + 3))` increases strictly to `2`
(`ladder_strictMono`, `ladder_lt_two`, `ladder_tendsto_two`).

## Scope

All statements are about the abstract `AltSystem` interface. `family_barrier` concerns only
the inductive family built here. The theorem that no alternation-trading proof whatsoever
passes `2cos(π/7)` (Buss and Williams, *Computational Complexity* 2015) is not formalized.
-/

namespace PNP.WilliamsAlternatingEliminationCore

open PNP.WilliamsInductiveSpeedupCore
open Real Polynomial.Chebyshev

/-! ## Section 1: The repelling fixed point inside a block -/

/-- One elimination step with explicitly supplied results: a speedup with step `x` on a line
ending in block `⟨q, a, β⟩`, followed by a slowdown, lands in any time exponent `T` that
dominates `c · max(0, t - x, max(x, b))`. -/
theorem sd_step {Lang : Type} (sys : AltSystem Lang) {c : ℚ} (hc : 1 ≤ c)
    (hsat : SATInTISP sys c) {pre : List QBlock} {q : Bool} {a β t b x a' b' T : ℚ}
    (hx : 0 ≤ x) (hxt : x ≤ t) (ha' : max a x = a') (hb' : max x b = b')
    (hT : c * max 0 (max (t - x) b') ≤ T) :
    sys.cls ⟨pre ++ [⟨q, a, β⟩], t, b⟩ ⊆ sys.cls ⟨pre ++ [⟨q, a', β⟩], T, b'⟩ := by
  subst ha' hb'
  exact (sd_move sys hc hsat (blk := ⟨q, a, β⟩) hx hxt).trans (sys.mono hT)

/-- The last elimination step: inside a block of size `n^y` reading input `n^y`, every time
exponent `t ≤ 2y` is reduced to `c · y`. -/
theorem l1_finish {Lang : Type} (sys : AltSystem Lang) {c : ℚ} (hc : 1 ≤ c)
    (hsat : SATInTISP sys c) {pre : List QBlock} {q : Bool} {y β t : ℚ} (hy : 0 ≤ y)
    (ht : t ≤ 2 * y) :
    sys.cls ⟨pre ++ [⟨q, y, β⟩], t, y⟩ ⊆ sys.cls ⟨pre ++ [⟨q, y, β⟩], c * y, y⟩ := by
  by_cases hty : t ≤ y
  · exact sys.mono (by nlinarith)
  · push Not at hty
    refine sd_step sys hc hsat hy hty.le (max_self y) (max_self y) ?_
    rw [max_eq_right (by linarith : t - y ≤ y), max_eq_right hy]

/-- Iterated elimination steps with step `y`. If the distance of `t` below the repelling fixed
point `t* = cy/(c - 1)`, multiplied by `c^N`, already exceeds `t* - 2y`, then `N + 1` steps
reduce `t` to `c · y`. Each step multiplies the distance to `t*` by `c`. -/
theorem l1_iter {Lang : Type} (sys : AltSystem Lang) {c : ℚ} (hc : 1 < c)
    (hsat : SATInTISP sys c) {pre : List QBlock} {q : Bool} {y β : ℚ} (hy : 0 < y) :
    ∀ (N : ℕ) (t : ℚ), 0 ≤ t →
      c * y / (c - 1) - 2 * y ≤ (c * y / (c - 1) - t) * c ^ N →
      sys.cls ⟨pre ++ [⟨q, y, β⟩], t, y⟩ ⊆ sys.cls ⟨pre ++ [⟨q, y, β⟩], c * y, y⟩
  | 0, t, _, hN => l1_finish sys hc.le hsat hy.le (by rw [pow_zero, mul_one] at hN; linarith)
  | N + 1, t, ht0, hN => by
      by_cases h2 : t ≤ 2 * y
      · exact l1_finish sys hc.le hsat hy.le h2
      push Not at h2
      have hstep : sys.cls ⟨pre ++ [⟨q, y, β⟩], t, y⟩ ⊆
          sys.cls ⟨pre ++ [⟨q, y, β⟩], c * (t - y), y⟩ :=
        sd_step sys hc.le hsat hy.le (by linarith) (max_self y) (max_self y) (by
          rw [max_eq_left (by linarith : y ≤ t - y), max_eq_right (by linarith : (0 : ℚ) ≤ t - y)])
      refine hstep.trans (l1_iter sys hc hsat hy N (c * (t - y)) (by nlinarith) ?_)
      have hc1 : (c - 1) ≠ 0 := by linarith
      have hfix : c * y / (c - 1) - c * (t - y) = c * (c * y / (c - 1) - t) := by
        field_simp; ring
      rw [hfix]
      calc c * y / (c - 1) - 2 * y ≤ (c * y / (c - 1) - t) * c ^ (N + 1) := hN
        _ = c * (c * y / (c - 1) - t) * c ^ N := by ring

/-- **Repelling fixed point.** Inside a block of size `n^y` reading input `n^y`, every time
exponent `0 ≤ t < cy/(c - 1)` is reduced to `c · y` by finitely many elimination steps. -/
theorem l1_reduce {Lang : Type} (sys : AltSystem Lang) {c : ℚ} (hc : 1 < c)
    (hsat : SATInTISP sys c) {pre : List QBlock} {q : Bool} {y β : ℚ} (hy : 0 < y)
    (t : ℚ) (ht0 : 0 ≤ t) (ht : t < c * y / (c - 1)) :
    sys.cls ⟨pre ++ [⟨q, y, β⟩], t, y⟩ ⊆ sys.cls ⟨pre ++ [⟨q, y, β⟩], c * y, y⟩ := by
  have hgap : 0 < c * y / (c - 1) - t := by linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((c * y / (c - 1) - 2 * y) / (c * y / (c - 1) - t)) hc
  refine l1_iter sys hc hsat hy N t ht0 ?_
  rw [div_lt_iff₀ hgap] at hN
  linarith

/-! ## Section 2: Nested blocks and their capacities -/

/-- Capacities of the nested-block procedure: `κ₀ = 1` and
`κ_{d+1} = θ/c + θ κ_d / (c(c - 1))`. A fresh block with target `M` absorbs every
deterministic time exponent below `κ_d · M`. -/
def kap (c θ : ℚ) : ℕ → ℚ
  | 0 => 1
  | d + 1 => θ / c + θ * kap c θ d / (c * (c - 1))

/-- Minimal target scale for the depth-`d` procedure. It keeps every chosen step at least
`1`, so the original input of length `n` never dominates a block input. -/
def req (c θ : ℚ) : ℕ → ℚ
  | 0 => 0
  | d + 1 => max (c / θ) (req c θ d * (c * (c - 1)) / θ)

/-- **Nested-block reduction.** Let `1 < c < 2`, `0 < θ < 1`, and assume
`SAT ∈ TISP(n^c, n^{o(1)})`. A fresh block `(Q n^0)^β` whose deterministic computation
reads the original input and runs in time `n^t`, with `0 ≤ t < κ_d · M` and `M ≥ req_d`,
can be transformed into a block of size `n^e` and a deterministic time `n^s` with
`max(e, s) < M`. -/
theorem block_reduce {Lang : Type} (sys : AltSystem Lang) {c θ : ℚ} (hc : 1 < c) (hc2 : c < 2)
    (hsat : SATInTISP sys c) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ (d : ℕ) (pre : List QBlock) (q : Bool) (β M t : ℚ), req c θ d ≤ M → 0 ≤ t →
      t < kap c θ d * M →
      ∃ e s b : ℚ, max e s < M ∧ 0 ≤ s ∧
        sys.cls ⟨pre ++ [⟨q, 0, β⟩], t, 1⟩ ⊆ sys.cls ⟨pre ++ [⟨q, e, β⟩], s, b⟩
  | 0, pre, q, β, M, t, _, ht0, ht => by
      rw [kap, one_mul] at ht
      exact ⟨0, t, 1, max_lt (by linarith) ht, ht0, subset_rfl⟩
  | d + 1, pre, q, β, M, t, hM, ht0, ht => by
      by_cases htM : t < M
      · exact ⟨0, t, 1, max_lt (by linarith) htM, ht0, subset_rfl⟩
      push Not at htM
      rw [req] at hM
      have hM1 : c / θ ≤ M := (max_le_iff.mp hM).1
      have hM2 : req c θ d * (c * (c - 1)) / θ ≤ M := (max_le_iff.mp hM).2
      have hc0 : 0 < c := by linarith
      have hc1 : 0 < c - 1 := by linarith
      have hMpos : 0 < M := lt_of_lt_of_le (div_pos hc0 hθ0) hM1
      set y := θ * M / c with hy_def
      have hy1 : 1 ≤ y := by
        rw [hy_def, le_div_iff₀ hc0, one_mul]
        rw [div_le_iff₀ hθ0] at hM1
        linarith
      have hyM : y < M := by
        rw [hy_def, div_lt_iff₀ hc0]
        nlinarith
      have hyt : y ≤ t := by linarith
      have h1 : sys.cls ⟨pre ++ [⟨q, 0, β⟩], t, 1⟩ ⊆
          sys.cls ⟨pre ++ [⟨q, y, β⟩] ++ [⟨!q, 0, y⟩], t - y, 1⟩ :=
        speedup_merge_eq sys (by linarith) hyt (max_eq_right (by linarith)) (max_eq_left hy1)
      have hreq : req c θ d ≤ y / (c - 1) := by
        rw [div_le_iff₀ hθ0] at hM2
        rw [le_div_iff₀ hc1, hy_def, le_div_iff₀ hc0]
        nlinarith
      have hcap : t - y < kap c θ d * (y / (c - 1)) := by
        have hk : kap c θ (d + 1) * M = y + kap c θ d * (y / (c - 1)) := by
          rw [kap, hy_def]; field_simp
        linarith
      obtain ⟨e', s', b', hes, hs0, h2⟩ :=
        block_reduce sys hc hc2 hsat hθ0 hθ1 d (pre ++ [⟨q, y, β⟩]) (!q) y (y / (c - 1))
          (t - y) hreq (by linarith) hcap
      have h3 : sys.cls ⟨pre ++ [⟨q, y, β⟩] ++ [⟨!q, e', y⟩], s', b'⟩ ⊆
          sys.cls ⟨pre ++ [⟨q, y, β⟩], c * max e' (max s' y), y⟩ :=
        slowdown sys hc.le hsat hs0
      have hyy : y < y / (c - 1) := by
        rw [lt_div_iff₀ hc1]; nlinarith
      have hmax : max e' (max s' y) < y / (c - 1) :=
        max_lt (lt_of_le_of_lt (le_max_left _ _) hes)
          (max_lt (lt_of_le_of_lt (le_max_right _ _) hes) hyy)
      have hT1 : c * max e' (max s' y) < c * y / (c - 1) := by
        rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left hmax hc0
      have hT0 : 0 ≤ c * max e' (max s' y) :=
        mul_nonneg hc0.le (le_trans (by linarith) (le_trans (le_max_right s' y) (le_max_right _ _)))
      have h4 := l1_reduce sys hc hsat (pre := pre) (q := q) (β := β) (by linarith) _ hT0 hT1
      refine ⟨y, c * y, y, ?_, by positivity, h1.trans (h2.trans (h3.trans h4))⟩
      have hcy : c * y < M := by
        have hcy' : c * y = θ * M := by rw [hy_def]; field_simp
        rw [hcy']; nlinarith
      exact max_lt hyM hcy

/-- **Contradiction from a capacity certificate.** If `1 < c < 2`, `0 < θ < 1`,
`SAT ∈ TISP(n^c, n^{o(1)})`, and `(c² - 1)(c - 1) < κ_d` for some depth `d`, the system is
contradictory. The proof is the chain
`DTS[n^A] ⊆ (∃ n^{x₀})(∀ n^0) DTS[n^{A - x₀}] ⊆ ⋯ ⊆ (∃ n^{x₀}) DTS[n^{cx₀}] ⊆ DTS[n^{c²x₀}]`
with `c²x₀ < A`. -/
theorem contradiction_of_kap {Lang : Type} (sys : AltSystem Lang) {c θ : ℚ} (hc : 1 < c)
    (hc2 : c < 2) (hsat : SATInTISP sys c) (hθ0 : 0 < θ) (hθ1 : θ < 1) (d : ℕ)
    (hkey : (c ^ 2 - 1) * (c - 1) < kap c θ d) : False := by
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < c - 1 := by linarith
  set x0 := max 1 ((c - 1) * req c θ d) with hx0_def
  have hx1 : 1 ≤ x0 := le_max_left _ _
  set M0 := x0 / (c - 1) with hM0_def
  have hM0 : req c θ d ≤ M0 := by
    rw [hM0_def, le_div_iff₀ hc1, mul_comm]; exact le_max_right _ _
  set K := kap c θ d with hK
  have hkey' : c ^ 2 < 1 + K / (c - 1) := by
    have : c ^ 2 - 1 < K / (c - 1) := by rw [lt_div_iff₀ hc1]; linarith
    linarith
  set A := x0 * (c ^ 2 + (1 + K / (c - 1))) / 2 with hA_def
  have hlt : c ^ 2 * x0 < A := by rw [hA_def]; nlinarith
  have hcap : A - x0 < K * M0 := by
    have : K * M0 = x0 * (K / (c - 1)) := by rw [hM0_def]; ring
    rw [this, hA_def]; nlinarith
  have hc2x : x0 ≤ c ^ 2 * x0 := le_mul_of_one_le_left (by linarith) (by nlinarith)
  have h1 : sys.cls ⟨[], A, 1⟩ ⊆ sys.cls ⟨[⟨true, x0, 1⟩] ++ [⟨false, 0, x0⟩], A - x0, 1⟩ :=
    speedup_open_eq sys (by linarith) (by linarith) (max_eq_left hx1)
  obtain ⟨e, s, b, hes, hs0, h2⟩ :=
    block_reduce sys hc hc2 hsat hθ0 hθ1 d [⟨true, x0, 1⟩] false x0 M0 (A - x0) hM0
      (by linarith) hcap
  have h3 : sys.cls ⟨[⟨true, x0, 1⟩] ++ [⟨false, e, x0⟩], s, b⟩ ⊆
      sys.cls ⟨[⟨true, x0, 1⟩], c * max e (max s x0), x0⟩ :=
    slowdown sys hc.le hsat hs0
  have hxM : x0 < M0 := by rw [hM0_def, lt_div_iff₀ hc1]; nlinarith
  have hmax : max e (max s x0) < M0 :=
    max_lt (lt_of_le_of_lt (le_max_left _ _) hes)
      (max_lt (lt_of_le_of_lt (le_max_right _ _) hes) hxM)
  have hT1 : c * max e (max s x0) < c * x0 / (c - 1) := by
    rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left hmax hc0
  have hT0 : 0 ≤ c * max e (max s x0) :=
    mul_nonneg hc0.le (le_trans (by linarith) (le_trans (le_max_right s x0) (le_max_right _ _)))
  have h4 : sys.cls ⟨[] ++ [⟨true, x0, 1⟩], c * max e (max s x0), x0⟩ ⊆
      sys.cls ⟨[] ++ [⟨true, x0, 1⟩], c * x0, x0⟩ :=
    l1_reduce sys hc hsat (by linarith) _ hT0 hT1
  have h5 : sys.cls ⟨[] ++ [⟨true, x0, 1⟩], c * x0, x0⟩ ⊆ sys.cls ⟨[], c ^ 2 * x0, 1⟩ :=
    slowdown_le sys hc.le hsat (by positivity) (by
      show c * max x0 (max (c * x0) 1) ≤ c ^ 2 * x0
      rw [max_eq_left (by nlinarith : (1 : ℚ) ≤ c * x0), max_eq_right (by nlinarith)]
      nlinarith)
  exact no_collapse_le sys (by positivity) hlt le_rfl (h1.trans (h2.trans (h3.trans (h4.trans h5))))

/-! ## Section 3: Exact reach of the inductive family -/

/-- The depth-`0` certificate is the golden-ratio threshold: for `c > 1`,
`(c² - 1)(c - 1) < 1 ↔ c² - c - 1 < 0`. -/
theorem kappa_zero_iff_golden {c θ : ℚ} (hc : 1 < c) :
    (c ^ 2 - 1) * (c - 1) < kap c θ 0 ↔ c ^ 2 - c - 1 < 0 := by
  rw [kap]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- The smallest usable shrink factor `θ_min = (c² - 1)(c - 1)/c` is below `1` exactly when the
cubic `c³ - c² - 2c + 1` is negative. -/
theorem thetaMin_lt_one_iff {c : ℚ} (hc : 0 < c) :
    (c ^ 2 - 1) * (c - 1) / c < 1 ↔ c ^ 3 - c ^ 2 - 2 * c + 1 < 0 := by
  rw [div_lt_iff₀ hc, one_mul]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Error recursion for the capacities: `κ_d - K = r^d (1 - K)` whenever `K` is a fixed point
of the capacity map `κ ↦ θ/c + rκ` with `r = θ/(c(c - 1))`. -/
theorem kap_sub_fix (c θ K : ℚ) (hfix : K = θ / c + θ * K / (c * (c - 1))) (d : ℕ) :
    kap c θ d - K = (θ / (c * (c - 1))) ^ d * (1 - K) := by
  induction d with
  | zero => simp [kap]
  | succ d ih =>
      rw [kap, pow_succ]
      calc θ / c + θ * kap c θ d / (c * (c - 1)) - K
          = θ / c + θ * kap c θ d / (c * (c - 1)) - (θ / c + θ * K / (c * (c - 1))) := by
            rw [← hfix]
        _ = θ / (c * (c - 1)) * (kap c θ d - K) := by ring
        _ = _ := by rw [ih]; ring

/-- **The cubic threshold.** In every `AltSystem`, `SAT ∈ TISP(n^c, n^{o(1)})` is refuted for
every `c > 1` with `c³ - c² - 2c + 1 < 0`. Below the golden ratio the depth-`0` family
suffices. Above it the shrink factor `θ = (θ_min + 1)/2` and a sufficiently deep family
certify the contradiction. -/
theorem not_satInTISP_of_cubic {Lang : Type} (sys : AltSystem Lang) {c : ℚ} (hc : 1 < c)
    (hP : c ^ 3 - c ^ 2 - 2 * c + 1 < 0) : ¬ SATInTISP sys c := by
  intro hsat
  have hc2 : c < 2 := by nlinarith
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < c - 1 := by linarith
  by_cases hg : c ^ 2 - c - 1 < 0
  · exact contradiction_of_kap sys hc hc2 hsat (θ := 1 / 2) (by norm_num) (by norm_num) 0
      ((kappa_zero_iff_golden hc).mpr hg)
  push Not at hg
  set θm := (c ^ 2 - 1) * (c - 1) / c with hθm
  have hθm1 : θm < 1 := (thetaMin_lt_one_iff hc0).mpr hP
  have hθm0 : 0 < θm := by
    rw [hθm]; apply div_pos _ hc0; nlinarith
  set θ := (θm + 1) / 2 with hθ
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hD : 1 ≤ c * (c - 1) := by nlinarith
  have hDθ : 0 < c * (c - 1) - θ := by linarith
  set K := θ * (c - 1) / (c * (c - 1) - θ) with hK
  have hfix : K = θ / c + θ * K / (c * (c - 1)) := by
    rw [hK]; field_simp; ring
  have hθc : θm * c = (c ^ 2 - 1) * (c - 1) := by rw [hθm]; field_simp
  have hgap : (c ^ 2 - 1) * (c - 1) < K := by
    rw [hK, lt_div_iff₀ hDθ]
    have : θm < θ := by linarith
    nlinarith
  set r := θ / (c * (c - 1)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  set g := K - (c ^ 2 - 1) * (c - 1) with hg_def
  have hgpos : 0 < g := by linarith
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (div_pos hgpos (by positivity : (0 : ℚ) < |1 - K| + 1)) hr1
  refine contradiction_of_kap sys hc hc2 hsat hθ0 hθ1 d ?_
  have hdiff := kap_sub_fix c θ K hfix d
  rw [← hr] at hdiff
  have hrd : 0 ≤ r ^ d := pow_nonneg hr0 d
  rw [lt_div_iff₀ (by positivity)] at hd
  have habs : -(r ^ d * |1 - K|) ≤ r ^ d * (1 - K) := by
    rw [neg_le, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) hrd
  nlinarith [abs_nonneg (1 - K)]

/-- **Barrier for the inductive family.** If `c > 1` and `c³ - c² - 2c + 1 ≥ 0`, then for every
shrink factor `0 < θ ≤ 1` and every depth `d`, the certificate `(c² - 1)(c - 1) < κ_d` of
`contradiction_of_kap` fails. The family therefore stops exactly at the largest root of
the cubic. -/
theorem family_barrier {c θ : ℚ} (hc : 1 < c) (hP : 0 ≤ c ^ 3 - c ^ 2 - 2 * c + 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (d : ℕ) : kap c θ d ≤ (c ^ 2 - 1) * (c - 1) := by
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < c - 1 := by linarith
  have hg : 0 < c ^ 2 - c - 1 := by nlinarith
  have hE1 : 1 ≤ (c ^ 2 - 1) * (c - 1) := by nlinarith
  have hnn : ∀ d, 0 ≤ kap c θ d := by
    intro d
    induction d with
    | zero => simp [kap]
    | succ d ih => rw [kap]; positivity
  induction d with
  | zero => simpa [kap] using hE1
  | succ d ih =>
      rw [kap]
      set E := (c ^ 2 - 1) * (c - 1) with hE
      have hcc : 0 < c * (c - 1) := by positivity
      have h1 : θ / c ≤ 1 / c := div_le_div_of_nonneg_right hθ1 hc0.le
      have h2 : θ * kap c θ d / (c * (c - 1)) ≤ E / (c * (c - 1)) := by
        apply div_le_div_of_nonneg_right _ hcc.le
        calc θ * kap c θ d ≤ 1 * kap c θ d := mul_le_mul_of_nonneg_right hθ1 (hnn d)
          _ ≤ E := by rw [one_mul]; exact ih
      have h3 : 1 / c + E / (c * (c - 1)) ≤ E := by
        rw [div_add_div _ _ hc0.ne' hcc.ne', div_le_iff₀ (by positivity)]
        rw [hE]; nlinarith [mul_nonneg hc0.le hP]
      linarith

/-! ## Section 4: The cubic, its root `2cos(π/7)`, and the Chebyshev ladder -/

/-- The level-3 threshold polynomial `c³ - c² - 2c + 1` over any commutative ring. -/
def cubicP {K : Type*} [CommRing K] (c : K) : K := c ^ 3 - c ^ 2 - 2 * c + 1

/-- The cubic commutes with the cast `ℚ → ℝ`. -/
theorem cubicP_cast (c : ℚ) : cubicP (c : ℝ) = ((cubicP c : ℚ) : ℝ) := by
  unfold cubicP; push_cast; ring

/-- `2cos(π/7)` is a root of `c³ - c² - 2c + 1`. With `C = cos(π/7)`, the identity
`cos(4π/7) = -cos(3π/7)` reads `8C⁴ - 8C² + 1 = -(4C³ - 3C)`. That factors as
`(C + 1)(8C³ - 4C² - 4C + 1) = 0`, and `C + 1 ≠ 0`. -/
theorem cubicP_two_cos_pi_div_seven : cubicP (2 * cos (π / 7)) = 0 := by
  set C := cos (π / 7) with hC
  have h4 : cos (4 * (π / 7)) = - cos (3 * (π / 7)) := by
    rw [show 4 * (π / 7) = π - 3 * (π / 7) by ring, cos_pi_sub]
  have hc4 : cos (4 * (π / 7)) = 8 * C ^ 4 - 8 * C ^ 2 + 1 := by
    rw [show 4 * (π / 7) = 2 * (2 * (π / 7)) by ring, cos_two_mul, cos_two_mul]; ring
  have hc3 : cos (3 * (π / 7)) = 4 * C ^ 3 - 3 * C := cos_three_mul _
  have hpos : 0 < C := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have key : (C + 1) * (8 * C ^ 3 - 4 * C ^ 2 - 4 * C + 1) = 0 := by
    rw [hc4, hc3] at h4; linear_combination h4
  have h := (mul_eq_zero.mp key).resolve_left (by linarith)
  unfold cubicP; linear_combination h

/-- The cubic is strictly increasing on `[13/10, ∞)`. -/
theorem cubicP_strictMonoOn {u v : ℝ} (hu : 13 / 10 ≤ u) (huv : u < v) :
    cubicP u < cubicP v := by
  unfold cubicP
  have hv : 13 / 10 < v := by linarith
  nlinarith [mul_pos (sub_pos.mpr huv) (by nlinarith : (0 : ℝ) < v ^ 2 + u * v + u ^ 2 - u - v - 2)]

/-- Crude lower bound `2cos(π/7) > 17/10`, from `cos x ≥ 1 - x²/2` and `π < 3.15`. -/
theorem two_cos_pi_div_seven_gt : (17 / 10 : ℝ) < 2 * cos (π / 7) := by
  have h := one_sub_sq_div_two_le_cos (x := π / 7)
  have hpi := pi_lt_d2
  have hpi0 := pi_pos
  have hsq : π ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
  have hx : (π / 7) ^ 2 = π ^ 2 / 49 := by ring
  rw [hx] at h
  norm_num at hsq
  linarith

/-- **Rational bounds.** `1.8019 < 2cos(π/7) < 1.8020`, from the sign change
`cubicP 1.8019 < 0 < cubicP 1.8020` and monotonicity. -/
theorem two_cos_pi_div_seven_bounds :
    (18019 / 10000 : ℝ) < 2 * cos (π / 7) ∧ 2 * cos (π / 7) < 18020 / 10000 := by
  have hroot := cubicP_two_cos_pi_div_seven
  have hgt := two_cos_pi_div_seven_gt
  constructor
  · by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := cubicP_strictMonoOn (by linarith) h
      rw [hroot] at this; unfold cubicP at this; norm_num at this
    · rw [h] at hroot; unfold cubicP at hroot; norm_num at hroot
  · by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := cubicP_strictMonoOn (by norm_num) h
      rw [hroot] at this; unfold cubicP at this; norm_num at this
    · rw [← h] at hroot; unfold cubicP at hroot; norm_num at hroot

/-- **Largest root.** Every real root of `c³ - c² - 2c + 1` is at most `2cos(π/7)`. -/
theorem le_two_cos_pi_div_seven_of_root {r : ℝ} (hr : cubicP r = 0) : r ≤ 2 * cos (π / 7) := by
  by_contra h
  push Not at h
  have := cubicP_strictMonoOn (by linarith [two_cos_pi_div_seven_gt]) h
  rw [cubicP_two_cos_pi_div_seven, hr] at this
  exact lt_irrefl _ this

/-- The cubic is negative on the whole interval `(1, 2cos(π/7))`. -/
theorem cubicP_neg_of_lt {c : ℝ} (hc : 1 < c) (hlt : c < 2 * cos (π / 7)) : cubicP c < 0 := by
  by_cases h13 : c < 13 / 10
  · unfold cubicP; nlinarith
  · push Not at h13
    have := cubicP_strictMonoOn h13 hlt
    rwa [cubicP_two_cos_pi_div_seven] at this

/-- `9/5 < 2cos(π/7)`, from the rational bounds. -/
theorem nine_fifths_lt_two_cos_pi_div_seven : (9 / 5 : ℝ) < 2 * cos (π / 7) := by
  linarith [two_cos_pi_div_seven_bounds.1]

/-- The exact rational witness `c = 9/5`: `cubicP (9/5) = -1/125`. -/
theorem cubicP_nine_fifths : cubicP (9 / 5 : ℚ) = -1 / 125 := by
  unfold cubicP; norm_num

/-- `S₂(c) - S₁(c) = c² - c - 1`, the golden-ratio polynomial (rescaled Chebyshev
polynomials of the second kind). -/
theorem S_two_sub_S_one (c : ℝ) : (S ℝ 2).eval c - (S ℝ 1).eval c = c ^ 2 - c - 1 := by
  simp [S_two, S_one]
  ring

/-- `S₃(c) - S₂(c) = c³ - c² - 2c + 1`, the level-3 cubic (rescaled Chebyshev polynomials of
the second kind). -/
theorem S_three_sub_S_two (c : ℝ) : (S ℝ 3).eval c - (S ℝ 2).eval c = cubicP c := by
  have h3 : S ℝ 3 = Polynomial.X * S ℝ 2 - Polynomial.X := by
    have := S_add_two ℝ 1
    norm_num at this
    exact this
  rw [h3]
  simp [S_two, cubicP]
  ring

/-- **Chebyshev root.** For every `k ≥ 1`, `S_k - S_{k-1}` vanishes at `2cos(π/(2k + 1))`.
Multiplying by `sin θ`, with `θ = π/(2k + 1)`, turns the difference into
`sin((k + 1)θ) - sin(kθ) = 2 sin(θ/2) cos((2k + 1)θ/2) = 2 sin(θ/2) cos(π/2) = 0`. -/
theorem S_sub_S_two_cos (k : ℕ) (hk1 : 1 ≤ k) :
    (S ℝ (k : ℤ)).eval (2 * cos (π / (2 * k + 1))) -
      (S ℝ ((k : ℤ) - 1)).eval (2 * cos (π / (2 * k + 1))) = 0 := by
  set θ := π / (2 * k + 1) with hθ
  have hk : (0 : ℝ) < 2 * k + 1 := by positivity
  have hθ0 : 0 < θ := div_pos pi_pos hk
  have hθπ : θ < π := by
    rw [hθ, div_lt_iff₀ hk]
    have : (3 : ℝ) ≤ 2 * k + 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    nlinarith [pi_pos]
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  have h1 := S_two_mul_real_cos θ (k : ℤ)
  have h2 := S_two_mul_real_cos θ ((k : ℤ) - 1)
  push_cast at h1 h2
  have hcos : cos ((((k : ℝ) + 1) * θ + ((k : ℝ) - 1 + 1) * θ) / 2) = 0 := by
    rw [show (((k : ℝ) + 1) * θ + ((k : ℝ) - 1 + 1) * θ) / 2 = π / 2 by
      rw [hθ]; field_simp; ring]
    exact cos_pi_div_two
  have hdiff : ((S ℝ (k : ℤ)).eval (2 * cos θ) - (S ℝ ((k : ℤ) - 1)).eval (2 * cos θ)) * sin θ
      = 0 := by
    rw [sub_mul, h1, h2, sin_sub_sin, hcos, mul_zero]
  exact (mul_eq_zero.mp hdiff).resolve_right hs

/-- Rung `k = 1` of the Chebyshev ladder: `2cos(π/3) = 1`. -/
theorem two_cos_pi_div_three : 2 * cos (π / 3) = 1 := by
  rw [cos_pi_div_three]; norm_num

/-- Rung `k = 2` of the Chebyshev ladder: `2cos(π/5)` is the golden ratio `(1 + √5)/2`. -/
theorem two_cos_pi_div_five : 2 * cos (π / 5) = goldenRatio := by
  rw [cos_pi_div_five, goldenRatio]; ring

/-- The Chebyshev ladder `k ↦ 2cos(π/(2k + 3))`. Its terms are `φ, 2cos(π/7), 2cos(π/9), …`. -/
noncomputable def ladder (k : ℕ) : ℝ := 2 * cos (π / (2 * k + 3))

/-- The ladder at `k = 2` is `2cos(π/7)`. -/
theorem ladder_two : ladder 2 = 2 * cos (π / 7) := by
  unfold ladder; norm_num

/-- The Chebyshev ladder is strictly increasing. -/
theorem ladder_strictMono : StrictMono ladder := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  unfold ladder
  have hk : (0 : ℝ) < 2 * k + 3 := by positivity
  have hk' : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 3 := by positivity
  have hlt : π / (2 * ((k + 1 : ℕ) : ℝ) + 3) < π / (2 * k + 3) := by
    apply div_lt_div_of_pos_left pi_pos hk
    push_cast; linarith
  have hle : π / (2 * k + 3) ≤ π := by
    rw [div_le_iff₀ hk]; nlinarith [pi_pos]
  have := cos_lt_cos_of_nonneg_of_le_pi (div_pos pi_pos hk').le hle hlt
  linarith

/-- Every rung of the Chebyshev ladder lies strictly below `2`. -/
theorem ladder_lt_two (k : ℕ) : ladder k < 2 := by
  unfold ladder
  have hk : (0 : ℝ) < 2 * k + 3 := by positivity
  have hle : π / (2 * k + 3) ≤ π := by
    rw [div_le_iff₀ hk]; nlinarith [pi_pos]
  have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hle (div_pos pi_pos hk)
  rw [cos_zero] at this
  linarith

/-- The Chebyshev ladder converges to `2`. -/
theorem ladder_tendsto_two : Filter.Tendsto ladder Filter.atTop (nhds 2) := by
  have hden : Filter.Tendsto (fun k : ℕ => (2 * (k : ℝ) + 3)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _
      (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
  have harg : Filter.Tendsto (fun k : ℕ => π / (2 * (k : ℝ) + 3)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds hden
  have hcos := (continuous_cos.tendsto 0).comp harg
  rw [cos_zero] at hcos
  have := hcos.const_mul 2
  rw [mul_one] at this
  exact this

end PNP.WilliamsAlternatingEliminationCore
