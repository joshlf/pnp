/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WilliamsAlternatingEliminationCore

/-!
# `SAT ∉ TISP(n^c, n^{o(1)})` for Every `c < 2cos(π/7)`, Space Trade-Offs, and `Σ₂`

This module states the end-to-end consequences of the inductive alternation-elimination
engine of `PNP.WilliamsAlternatingEliminationCore`, following R. Ryan Williams
(*Computational Complexity* 15(4), 2006).

1. **Theorem 1: the `2cos(π/7)` bound** (`sat_not_in_tisp_of_lt_two_cos`). In every
   `AltSystem`, `SAT ∈ TISP(n^c, n^{o(1)})` is refuted for every rational
   `c < 2cos(π/7) ≈ 1.8019377`. The explicit witnesses are `c = 9/5`, where
   `(9/5)³ - (9/5)² - 2·(9/5) + 1 = -1/125` (`sat_not_in_tisp_nine_fifths`), and
   `c = 1.8019` (`sat_not_in_tisp_18019`). The `n^{2cos(π/7) - o(1)}` form says that every
   rational strictly below `2cos(π/7)` is refuted (`sat_not_in_tisp_two_cos_sub`). The
   inductive family cannot certify any `c` with `2cos(π/7) ≤ c` (`family_stops_at_two_cos`).
2. **Consistency and the quadratic barrier** (`barrierSystem`, `barrierSystem_sat`). An
   explicit model satisfies every `AltSystem` law together with `SAT ∈ TISP(n², n^{o(1)})`,
   so the interface is not contradictory, and no argument inside it reaches `c = 2`.
3. **Theorem 2: space-dependent trade-offs** (`SpaceAltSystem`). With the hypothesis
   `SAT ∈ TISP(n^c, n^d)`, configurations cost `n^σ` bits and slowdowns produce space
   `d · m`. One round refutes the region `c² + cd < 2` (`space_fortnow_contradiction`), the
   space form of Fortnow's argument. The depth-`0` engine with repelling-fixed-point steps
   refutes the larger region `(c² - 1 + cd)(c + d - 1) < 1` (`space_golden_contradiction`).
   This region contains the one-round region (`space_golden_region_contains_fortnow`), is
   strictly larger at `c = 3/2` for every `d ∈ [0, 1/8]` (`space_golden_strict`), and at
   `d = 0` is the golden-ratio region `c² - c - 1 < 0`.
4. **Theorem 3: `Σ₂`-complete problems** (`Sigma2AltSystem`). If `Σ₂SAT ∈ TISP(n^c, n^{o(1)})`
   then two quantifier blocks are removed at once, and one speedup refutes every `c < 2`
   (`sigma2_sat_contradiction`). This exceeds `2cos(π/7)` and every rung of the Chebyshev
   ladder `2cos(π/(2k + 3))`, which increase to `2`.
5. **Bridges to `PNP.SATTimeSpaceTradeoff`.** The published one-round (`c² < 2`), two-round
   (`c³ < 2`), and Lipton–Viglas (`c² < c + 1`) regions all lie inside the cubic region
   (`published_regions_inside_cubic`), while `c = 9/5` lies outside all three
   (`nine_fifths_beyond_published`). The published barrier model and `barrierSystem` both
   stop at `c = 2` (`both_frameworks_stop_at_two`).

## Scope

Every lower bound here is a theorem about the abstract interfaces: it holds in every system
satisfying the stated speedup, slowdown, and hierarchy laws, with space idealized as
`n^{o(1)}` (or `n^d` in `SpaceAltSystem`). The interfaces are not instantiated on concrete
multi-tape or random-access machines. In `SpaceAltSystem` only the one-round and depth-`0`
families are developed, not the full nested engine. In the `Σ₂` system only the elementary
one-round argument is formalized. The published literature proves larger constants for
`Σ_k`-complete problems.
-/

namespace PNP.WilliamsCosPi7SATTimeSpaceLB

open PNP.WilliamsInductiveSpeedupCore PNP.WilliamsAlternatingEliminationCore
open PNP.SATTimeSpaceTradeoff
open Real

/-! ## Section 1: Theorem 1, the `2cos(π/7)` bound -/

/-- **`SAT ∉ TISP(n^{9/5}, n^{o(1)})`.** The exact rational witness: `cubicP (9/5) = -1/125`. -/
theorem sat_not_in_tisp_nine_fifths {Lang : Type} (sys : AltSystem Lang) :
    ¬ SATInTISP sys (9 / 5) :=
  not_satInTISP_of_cubic sys (by norm_num) (by norm_num)

/-- **`SAT ∉ TISP(n^{1.8019}, n^{o(1)})`.** The cubic is still negative at `1.8019`. -/
theorem sat_not_in_tisp_18019 {Lang : Type} (sys : AltSystem Lang) :
    ¬ SATInTISP sys (18019 / 10000) :=
  not_satInTISP_of_cubic sys (by norm_num) (by norm_num)

/-- **Theorem 1.** In every `AltSystem`, `SAT ∈ TISP(n^c, n^{o(1)})` is refuted for every rational
`c < 2cos(π/7)`. Exponents at most `3/2` are first raised to `3/2` by padding. Then the
cubic is negative on `(1, 2cos(π/7))`, and `not_satInTISP_of_cubic` applies. -/
theorem sat_not_in_tisp_of_lt_two_cos {Lang : Type} (sys : AltSystem Lang) {c : ℚ}
    (hc : (c : ℝ) < 2 * cos (π / 7)) : ¬ SATInTISP sys c := by
  intro hsat
  have hsat' : SATInTISP sys (max c (3 / 2)) := satInTISP_mono sys hsat (le_max_left c (3 / 2))
  have h1 : (1 : ℚ) < max c (3 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlt : ((max c (3 / 2) : ℚ) : ℝ) < 2 * cos (π / 7) := by
    rcases le_total c (3 / 2) with h | h
    · rw [max_eq_right h]; push_cast; linarith [two_cos_pi_div_seven_gt]
    · rw [max_eq_left h]; exact hc
  have hneg : cubicP ((max c (3 / 2) : ℚ) : ℝ) < 0 :=
    cubicP_neg_of_lt (by exact_mod_cast h1) hlt
  rw [cubicP_cast] at hneg
  have hq : cubicP (max c (3 / 2)) < 0 := by exact_mod_cast hneg
  exact not_satInTISP_of_cubic sys h1 hq hsat'

/-- **The `n^{2cos(π/7) - o(1)}` form of Theorem 1.** For every `ε > 0` some rational exponent
`c > 2cos(π/7) - ε` is refuted. Together with padding, every exponent strictly below
`2cos(π/7)` is excluded. -/
theorem sat_not_in_tisp_two_cos_sub {Lang : Type} (sys : AltSystem Lang) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℚ, 2 * cos (π / 7) - ε < c ∧ ¬ SATInTISP sys c := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : 2 * cos (π / 7) - ε < 2 * cos (π / 7))
  exact ⟨q, hq1, sat_not_in_tisp_of_lt_two_cos sys hq2⟩

/-- **The inductive family stops at `2cos(π/7)`.** For every rational `c` with
`2cos(π/7) ≤ c`, every shrink factor `0 < θ ≤ 1`, and every depth `d`, the certificate
`(c² - 1)(c - 1) < κ_d` used by `contradiction_of_kap` fails. -/
theorem family_stops_at_two_cos {c θ : ℚ} (hc : 2 * cos (π / 7) ≤ (c : ℝ)) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (d : ℕ) : ¬ (c ^ 2 - 1) * (c - 1) < kap c θ d := by
  have hgt := two_cos_pi_div_seven_gt
  have hc1 : (1 : ℚ) < c := by
    have : (1 : ℝ) < c := by linarith
    exact_mod_cast this
  have hP : 0 ≤ cubicP (c : ℝ) := by
    rcases hc.lt_or_eq with h | h
    · have := cubicP_strictMonoOn (by linarith) h
      rw [cubicP_two_cos_pi_div_seven] at this; exact this.le
    · rw [← h, cubicP_two_cos_pi_div_seven]
  rw [cubicP_cast] at hP
  have hPq : 0 ≤ cubicP c := by exact_mod_cast hP
  exact not_lt.mpr (family_barrier hc1 hPq hθ0 hθ1 d)

/-! ## Section 2: Consistency of the interface and the quadratic barrier -/

/-- Valuation of a line in the barrier model: remove every block with the slowdown rule at
exponent `2`, innermost first. -/
def wv (l : List QBlock) (t : ℚ) : ℚ :=
  l.reverse.foldl (fun acc blk => 2 * max blk.a (max acc blk.b)) t

/-- `wv` peels the innermost block with the exponent-`2` slowdown rule. -/
theorem wv_snoc (pre : List QBlock) (blk : QBlock) (t : ℚ) :
    wv (pre ++ [blk]) t = wv pre (2 * max blk.a (max t blk.b)) := by
  simp [wv]

/-- `wv` on a single block. -/
theorem wv_single (blk : QBlock) (t : ℚ) : wv [blk] t = 2 * max blk.a (max t blk.b) := by
  simp [wv]

/-- Folding the exponent-`2` slowdown over a list is monotone in the initial value. -/
theorem foldl_slow_mono :
    ∀ (l : List QBlock) {t t' : ℚ}, t ≤ t' →
      l.foldl (fun acc blk => 2 * max blk.a (max acc blk.b)) t ≤
        l.foldl (fun acc blk => 2 * max blk.a (max acc blk.b)) t'
  | [], _, _, h => h
  | blk :: l, t, t', h => by
      simp only [List.foldl_cons]
      apply foldl_slow_mono l
      have : max blk.a (max t blk.b) ≤ max blk.a (max t' blk.b) :=
        max_le_max le_rfl (max_le_max h le_rfl)
      linarith

/-- `wv` is monotone in the time exponent. -/
theorem wv_mono (l : List QBlock) {t t' : ℚ} (h : t ≤ t') : wv l t ≤ wv l t' :=
  foldl_slow_mono l.reverse h

/-- A speedup at exponent `2` never decreases the time: `t ≤ 2 · max(0, t - x, max(x, b))`. -/
theorem le_two_max_split {t x b : ℚ} : t ≤ 2 * max 0 (max (t - x) (max x b)) := by
  have h1 : t - x ≤ max 0 (max (t - x) (max x b)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : x ≤ max 0 (max (t - x) (max x b)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  linarith

/-- Speedup of a quantifier-free line never decreases the barrier valuation. -/
theorem barrier_open {t b x : ℚ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    t ≤ wv ([⟨true, x, b⟩] ++ [⟨false, 0, max x b⟩]) (t - x) := by
  rw [wv_snoc, wv_single]
  dsimp only
  have h1 := le_two_max_split (t := t) (x := x) (b := b)
  have h0 : 0 ≤ 2 * max 0 (max (t - x) (max x b)) := by
    have := le_max_left (0 : ℚ) (max (t - x) (max x b)); linarith
  have h2 : 2 * max 0 (max (t - x) (max x b)) ≤
      max x (max (2 * max 0 (max (t - x) (max x b))) b) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  linarith

/-- Speedup of a line ending in a block never decreases the barrier valuation. -/
theorem barrier_merge (pre : List QBlock) (blk : QBlock) (t b x : ℚ) :
    wv (pre ++ [blk]) t ≤
      wv (pre ++ [⟨blk.q, max blk.a x, blk.b⟩] ++ [⟨!blk.q, 0, max x b⟩]) (t - x) := by
  rw [wv_snoc, wv_snoc, wv_snoc]
  dsimp only
  refine wv_mono _ ?_
  have h1 := le_two_max_split (t := t) (x := x) (b := b)
  have : max blk.a (max t blk.b) ≤
      max (max blk.a x) (max (2 * max 0 (max (t - x) (max x b))) blk.b) :=
    max_le_max (le_max_left _ _) (max_le_max h1 le_rfl)
  linarith

/-- For `c ≥ 2` the exponent-`c` slowdown dominates the barrier valuation. -/
theorem barrier_slow {c : ℚ} (h2c : 2 ≤ c) (pre : List QBlock) (blk : QBlock) {t : ℚ}
    (ht : 0 ≤ t) : wv (pre ++ [blk]) t ≤ wv pre (c * max blk.a (max t blk.b)) := by
  rw [wv_snoc]
  refine wv_mono _ ?_
  have hm : 0 ≤ max blk.a (max t blk.b) :=
    le_trans ht (le_trans (le_max_left _ _) (le_max_right _ _))
  nlinarith

/-- **Barrier model.** Languages are rationals, the class of a line is `{x | x ≤ wv pre t}`, and
`SAT a = {x | x ≤ 2a}`. Every `AltSystem` law holds. -/
def barrierSystem : AltSystem ℚ where
  cls L := {x | x ≤ wv L.pre L.t}
  SAT a := {x | x ≤ 2 * a}
  mono := fun h _ hx => le_trans hx (wv_mono _ h)
  speedup_open := fun hx hxt _ hy => le_trans hy (barrier_open hx hxt)
  speedup_merge := fun {pre blk t b x} _ _ _ hy => le_trans hy (barrier_merge pre blk t b x)
  slowdown_of_sat := fun {c} _ hsat {pre blk t _} ht _ hy => by
    have h2c : (2 : ℚ) ≤ c := by
      have h := hsat (a := 1) zero_le_one (show (2 * 1 : ℚ) ≤ 2 * 1 from le_rfl)
      have h' : (2 * 1 : ℚ) ≤ c * 1 := h
      linarith
    exact le_trans hy (barrier_slow h2c pre blk ht)
  hierarchy := fun {a a'} _ hlt hsub => by
    have h : a ≤ a' := hsub (show a ≤ a from le_rfl)
    linarith

/-- The barrier model satisfies `SAT ∈ TISP(n², n^{o(1)})`. -/
theorem barrierSystem_sat : SATInTISP barrierSystem 2 := fun {_} _ _ hx => hx

/-- **Consistency and the quadratic barrier.** The `AltSystem` laws are jointly satisfiable
together with `SAT ∈ TISP(n², n^{o(1)})`. No refutation of `c = 2` follows from the
interface, so every bound derived in it, including `2cos(π/7)`, is below `2`. -/
theorem quadratic_barrier : ∃ sys : AltSystem ℚ, SATInTISP sys 2 :=
  ⟨barrierSystem, barrierSystem_sat⟩

/-! ## Section 3: Theorem 2, space-dependent trade-offs -/

/-- A line of the space-aware calculus: blocks, deterministic time exponent `t`, space
exponent `σ`, and input exponent `b`. -/
structure SLine where
  -- Quantifier blocks, outermost first.
  pre : List QBlock
  -- Time exponent of the final deterministic computation.
  t : ℚ
  -- Space exponent of the final deterministic computation.
  σ : ℚ
  -- Input-length exponent of the final deterministic computation.
  b : ℚ

/-- A space-aware alternation-trading system. A speedup with step `x` guesses `n^x`
configurations of `n^σ` bits each, so the guessed block has exponent `x + σ`. The inner
computation reads two configurations, so its input exponent becomes `max(b, σ)`. Under
`SAT ∈ TISP(n^c, n^d)` a slowdown produces time `c · m` and space `d · m`, where
`m = max(a, t, b)`. The hierarchy is the time hierarchy within a fixed space bound. -/
structure SpaceAltSystem (Lang : Type) where
  -- The class of languages denoted by a line.
  cls : SLine → Set Lang
  -- Languages reducible to `SAT` instances of length `n^a`.
  SAT : ℚ → Set Lang
  -- Monotonicity in time and space.
  mono : ∀ {pre : List QBlock} {t t' σ σ' b : ℚ}, t ≤ t' → σ ≤ σ' →
    cls ⟨pre, t, σ, b⟩ ⊆ cls ⟨pre, t', σ', b⟩
  -- Speedup of a quantifier-free line with configurations of `n^σ` bits.
  speedup_open : ∀ {t σ b x : ℚ}, 0 ≤ x → x ≤ t →
    cls ⟨[], t, σ, b⟩ ⊆
      cls ⟨[⟨true, x + σ, b⟩] ++ [⟨false, 0, max (x + σ) b⟩], t - x, σ, max b σ⟩
  -- Speedup of a line ending in block `blk`, merging the guessed configurations.
  speedup_merge : ∀ {pre : List QBlock} {blk : QBlock} {t σ b x : ℚ}, 0 ≤ x → x ≤ t →
    cls ⟨pre ++ [blk], t, σ, b⟩ ⊆
      cls ⟨pre ++ [⟨blk.q, max blk.a (x + σ), blk.b⟩] ++ [⟨!blk.q, 0, max (x + σ) b⟩],
        t - x, σ, max b σ⟩
  -- Alternation elimination from `SAT ∈ TISP(n^c, n^d)`.
  slowdown_of_sat : ∀ {c d : ℚ}, 1 ≤ c → 0 ≤ d →
    (∀ {a : ℚ}, 0 ≤ a → SAT a ⊆ cls ⟨[], c * a, d * a, 1⟩) →
    ∀ {pre : List QBlock} {blk : QBlock} {t σ b : ℚ}, 0 ≤ t →
      cls ⟨pre ++ [blk], t, σ, b⟩ ⊆
        cls ⟨pre, c * max blk.a (max t blk.b), d * max blk.a (max t blk.b), blk.b⟩
  -- Time hierarchy within a space bound, on inputs of length `n`.
  hierarchy : ∀ {a a' σ σ' : ℚ}, 0 ≤ a' → a' < a → σ' ≤ σ →
    ¬ cls ⟨[], a, σ, 1⟩ ⊆ cls ⟨[], a', σ', 1⟩

/-- The hypothesis `SAT ∈ TISP(n^c, n^d)` inside a `SpaceAltSystem`. -/
def SATInTISPSpace {Lang : Type} (sys : SpaceAltSystem Lang) (c d : ℚ) : Prop :=
  ∀ {a : ℚ}, 0 ≤ a → sys.SAT a ⊆ sys.cls ⟨[], c * a, d * a, 1⟩

/-- **Theorem 2, one-round form.** Under `SAT ∈ TISP(n^c, n^d)` with `1 ≤ c`, `0 ≤ d`, and
`c² + cd < 2`, every `SpaceAltSystem` is contradictory. The proof starts from
`DTISP(n^{2 - cd}, n^{cd})`, speeds up with step `1 - cd`, and slows down twice. -/
theorem space_fortnow_contradiction {Lang : Type} (sys : SpaceAltSystem Lang) {c d : ℚ}
    (hc : 1 ≤ c) (hd : 0 ≤ d) (hsat : SATInTISPSpace sys c d) (hreg : c ^ 2 + c * d < 2) :
    False := by
  have hcd : c * d ≤ 1 := by nlinarith
  have hsl := fun {pre : List QBlock} {blk : QBlock} {t σ b : ℚ} (ht : 0 ≤ t) =>
    sys.slowdown_of_sat hc hd (fun ha => hsat ha) (pre := pre) (blk := blk) (t := t) (σ := σ)
      (b := b) ht
  have h1 := sys.speedup_open (t := 2 - c * d) (σ := c * d) (b := 1) (x := 1 - c * d)
    (by linarith) (by linarith)
  have e1 : (1 - c * d) + c * d = 1 := by ring
  have e2 : (2 - c * d) - (1 - c * d) = 1 := by ring
  rw [e1, e2, max_self] at h1
  have h2 := hsl (pre := [⟨true, 1, 1⟩]) (blk := ⟨false, 0, 1⟩) (t := 1) (σ := c * d)
    (b := max 1 (c * d)) zero_le_one
  have e3 : max (0 : ℚ) (max 1 1) = 1 := by norm_num
  dsimp only at h2
  rw [e3, mul_one, mul_one] at h2
  have h3 := hsl (pre := []) (blk := ⟨true, 1, 1⟩) (t := c) (σ := d) (b := 1) (by linarith)
  dsimp only at h3
  rw [max_eq_right (le_trans hc (le_max_left c 1)), max_eq_left hc] at h3
  exact sys.hierarchy (by positivity) (by nlinarith) (by nlinarith) (h1.trans (h2.trans h3))

/-- One space-aware elimination step with explicitly supplied results. -/
theorem space_sd_step {Lang : Type} (sys : SpaceAltSystem Lang) {c d : ℚ} (hc : 1 ≤ c)
    (hd : 0 ≤ d) (hsat : SATInTISPSpace sys c d) {pre : List QBlock} {q : Bool}
    {a β t σ b y a' b' m : ℚ} (hy : 0 ≤ y) (hyt : y ≤ t) (ha' : max a (y + σ) = a')
    (hb' : max (y + σ) b = b') (hm : max 0 (max (t - y) b') = m) :
    sys.cls ⟨pre ++ [⟨q, a, β⟩], t, σ, b⟩ ⊆ sys.cls ⟨pre ++ [⟨q, a', β⟩], c * m, d * m, b'⟩ := by
  subst ha' hb' hm
  exact (sys.speedup_merge (blk := ⟨q, a, β⟩) hy hyt).trans
    (sys.slowdown_of_sat hc hd (fun ha => hsat ha) (sub_nonneg.mpr hyt))

/-- Iterated space-aware elimination steps inside a block of size `n^X` reading input `n^X`.
The state after each slowdown is `(t, σ) = (c · m, d · m)`, and a step with
`y = X - d · m` maps `m` to `(c + d) m - X`. The fixed point `X/(c + d - 1)` repels, and
the distance to it is multiplied by `c + d`. -/
theorem space_l1_iter {Lang : Type} (sys : SpaceAltSystem Lang) {c d : ℚ} (hc : 1 < c)
    (hd : 0 ≤ d) (hcd : c + d < 2) (hsat : SATInTISPSpace sys c d) {pre : List QBlock}
    {q : Bool} {X β : ℚ} (hX : 0 < X) :
    ∀ (N : ℕ) (m : ℚ), 0 ≤ m → m < X / (c + d - 1) →
      X / (c + d - 1) - 2 * X / (c + d) ≤ (X / (c + d - 1) - m) * (c + d) ^ N →
      sys.cls ⟨pre ++ [⟨q, X, β⟩], c * m, d * m, X⟩ ⊆
        sys.cls ⟨pre ++ [⟨q, X, β⟩], c * X, d * X, X⟩ := by
  have hk : 0 < c + d - 1 := by linarith
  have hs : 0 < c + d := by linarith
  have hdm : ∀ m, m < X / (c + d - 1) → d * m ≤ X := by
    intro m hm
    have h1 : d * m ≤ d * (X / (c + d - 1)) := by
      rcases hd.lt_or_eq with hd' | hd'
      · exact (mul_lt_mul_of_pos_left hm hd').le
      · rw [← hd']; simp
    have h2 : d * (X / (c + d - 1)) ≤ X := by
      rw [mul_div_assoc', div_le_iff₀ hk]; nlinarith
    linarith
  have finish : ∀ m, 0 ≤ m → m < X / (c + d - 1) → (c + d) * m ≤ 2 * X →
      sys.cls ⟨pre ++ [⟨q, X, β⟩], c * m, d * m, X⟩ ⊆
        sys.cls ⟨pre ++ [⟨q, X, β⟩], c * X, d * X, X⟩ := by
    intro m hm0 hm h2
    by_cases hsmall : (c + d) * m ≤ X
    · apply sys.mono
      · have : m ≤ X := by nlinarith
        nlinarith
      · have : m ≤ X := by nlinarith
        exact mul_le_mul_of_nonneg_left this hd
    · push Not at hsmall
      have hy0 : 0 ≤ X - d * m := by linarith [hdm m hm]
      refine space_sd_step sys hc.le hd hsat (y := X - d * m) hy0 (by nlinarith) ?_ ?_ ?_
      · rw [sub_add_cancel, max_self]
      · rw [sub_add_cancel, max_self]
      · rw [max_eq_right (by linarith : c * m - (X - d * m) ≤ X), max_eq_right hX.le]
  intro N
  induction N with
  | zero =>
      intro m hm0 hm hN
      rw [pow_zero, mul_one] at hN
      apply finish m hm0 hm
      have : 2 * X / (c + d) ≥ m := by linarith
      rw [ge_iff_le, le_div_iff₀ hs] at this
      linarith
  | succ N ih =>
      intro m hm0 hm hN
      by_cases h2 : (c + d) * m ≤ 2 * X
      · exact finish m hm0 hm h2
      push Not at h2
      have hy0 : 0 ≤ X - d * m := by linarith [hdm m hm]
      have hstep : sys.cls ⟨pre ++ [⟨q, X, β⟩], c * m, d * m, X⟩ ⊆
          sys.cls ⟨pre ++ [⟨q, X, β⟩], c * ((c + d) * m - X), d * ((c + d) * m - X), X⟩ :=
        space_sd_step sys hc.le hd hsat (y := X - d * m) hy0 (by nlinarith)
          (by rw [sub_add_cancel, max_self]) (by rw [sub_add_cancel, max_self])
          (by rw [max_eq_left (by linarith : X ≤ c * m - (X - d * m)),
                max_eq_right (by linarith : (0 : ℚ) ≤ c * m - (X - d * m))]; ring)
      have hfix : X / (c + d - 1) - ((c + d) * m - X) = (c + d) * (X / (c + d - 1) - m) := by
        field_simp; ring
      have hm' : (c + d) * m - X < X / (c + d - 1) := by
        have : 0 < X / (c + d - 1) - m := by linarith
        nlinarith
      refine hstep.trans (ih ((c + d) * m - X) (by linarith) hm' ?_)
      rw [hfix]
      calc X / (c + d - 1) - 2 * X / (c + d) ≤ (X / (c + d - 1) - m) * (c + d) ^ (N + 1) := hN
        _ = (c + d) * (X / (c + d - 1) - m) * (c + d) ^ N := by ring

/-- Space-aware repelling fixed point: every `0 ≤ m < X/(c + d - 1)` is reduced to `m = X`. -/
theorem space_l1_reduce {Lang : Type} (sys : SpaceAltSystem Lang) {c d : ℚ} (hc : 1 < c)
    (hd : 0 ≤ d) (hcd : c + d < 2) (hsat : SATInTISPSpace sys c d) {pre : List QBlock}
    {q : Bool} {X β : ℚ} (hX : 0 < X) (m : ℚ) (hm0 : 0 ≤ m) (hm : m < X / (c + d - 1)) :
    sys.cls ⟨pre ++ [⟨q, X, β⟩], c * m, d * m, X⟩ ⊆
      sys.cls ⟨pre ++ [⟨q, X, β⟩], c * X, d * X, X⟩ := by
  have hgap : 0 < X / (c + d - 1) - m := by linarith
  have hs : 1 < c + d := by linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt
    ((X / (c + d - 1) - 2 * X / (c + d)) / (X / (c + d - 1) - m)) hs
  refine space_l1_iter sys hc hd hcd hsat hX N m hm0 hm ?_
  rw [div_lt_iff₀ hgap] at hN
  linarith

/-- **Theorem 2, depth-`0` engine.** Under `SAT ∈ TISP(n^c, n^d)` with `1 < c`, `0 ≤ d`, and
`(c² - 1 + cd)(c + d - 1) < 1`, every `SpaceAltSystem` is contradictory. One opening
speedup, a slowdown, repelling-fixed-point steps in the `∃`-block, and a final slowdown
give `DTISP(n^A, n^{dcX}) ⊆ DTISP(n^{c²X}, n^{dcX})` with `c²X < A`. -/
theorem space_golden_contradiction {Lang : Type} (sys : SpaceAltSystem Lang) {c d : ℚ}
    (hc : 1 < c) (hd : 0 ≤ d) (hsat : SATInTISPSpace sys c d)
    (hreg : (c ^ 2 - 1 + c * d) * (c + d - 1) < 1) : False := by
  have hcd : c + d < 2 := by
    by_contra h
    push Not at h
    have h1 : 1 ≤ c + d - 1 := by linarith
    have h2 : 1 < c ^ 2 - 1 + c * d := by nlinarith
    nlinarith
  have hk : 0 < c + d - 1 := by linarith
  have hdc : d * c ≤ 1 := by
    by_contra h
    push Not at h
    have h1 : 1 < c ^ 2 - 1 + c * d := by nlinarith
    have h2 : 1 ≤ c + d - 1 := by
      have : 1 / c < d := by rw [div_lt_iff₀ (by linarith)]; linarith
      have : c + 1 / c ≥ 2 := by
        rw [ge_iff_le, ← sub_nonneg]
        have : c + 1 / c - 2 = (c - 1) ^ 2 / c := by field_simp; ring
        rw [this]; positivity
      linarith
    nlinarith
  have hkey : c ^ 2 - 1 + d * c < 1 / (c + d - 1) := by
    rw [lt_div_iff₀ hk]; nlinarith
  set K := 1 / (c + d - 1) with hK
  set A := (c ^ 2 + (1 - d * c + K)) / 2 with hA
  have hlt : c * c < A := by rw [hA]; nlinarith
  have hcapA : A - (1 - d * c) < K := by rw [hA]; linarith
  have hK1 : 1 < K := by rw [hK, lt_div_iff₀ hk]; linarith
  have hx00 : 0 ≤ 1 - d * c := by linarith
  have hx0A : 1 - d * c ≤ A := by rw [hA]; nlinarith
  have hsl := fun {pre : List QBlock} {blk : QBlock} {t σ b : ℚ} (ht : 0 ≤ t) =>
    sys.slowdown_of_sat hc.le hd (fun ha => hsat ha) (pre := pre) (blk := blk) (t := t)
      (σ := σ) (b := b) ht
  have h1 := sys.speedup_open (t := A) (σ := d * c) (b := 1) (x := 1 - d * c) hx00 hx0A
  have e1 : 1 - d * c + d * c = 1 := by ring
  rw [e1, max_self] at h1
  have h2 := hsl (pre := [⟨true, 1, 1⟩]) (blk := ⟨false, 0, 1⟩) (t := A - (1 - d * c))
    (σ := d * c) (b := max 1 (d * c)) (by linarith)
  dsimp only at h2
  have e2 : max (0 : ℚ) (max (A - (1 - d * c)) 1) = max (A - (1 - d * c)) 1 :=
    max_eq_right (le_trans zero_le_one (le_max_right _ _))
  rw [e2] at h2
  have hm1lt : max (A - (1 - d * c)) 1 < 1 / (c + d - 1) := by
    rw [← hK]; exact max_lt hcapA hK1
  have h3 := space_l1_reduce sys hc hd hcd hsat (pre := []) (q := true) (β := 1) (X := 1)
    one_pos _ (le_trans zero_le_one (le_max_right _ _)) hm1lt
  simp only [mul_one] at h3
  have h4 := hsl (pre := []) (blk := ⟨true, 1, 1⟩) (t := c) (σ := d) (b := 1) (by linarith)
  dsimp only at h4
  rw [max_eq_left (by linarith : (1 : ℚ) ≤ c), max_eq_right (by linarith : (1 : ℚ) ≤ c)] at h4
  exact sys.hierarchy (by positivity) hlt le_rfl (h1.trans (h2.trans (h3.trans h4)))

/-- The depth-`0` space region contains the one-round space region. -/
theorem space_golden_region_contains_fortnow {c d : ℚ} (hc : 1 ≤ c) (hd : 0 ≤ d)
    (h : c ^ 2 + c * d < 2) : (c ^ 2 - 1 + c * d) * (c + d - 1) < 1 := by
  have h1 : 0 ≤ c ^ 2 - 1 + c * d := by nlinarith
  have h2 : c ^ 2 - 1 + c * d < 1 := by linarith
  have h3 : 0 ≤ c + d - 1 := by linarith
  have h4 : c + d - 1 < 1 := by nlinarith
  nlinarith

/-- The depth-`0` space region is strictly larger: for every `d ∈ [0, 1/8]`, `c = 3/2` lies in
it but not in the one-round region. -/
theorem space_golden_strict {d : ℚ} (hd : 0 ≤ d) (hd8 : d ≤ 1 / 8) :
    ((3 / 2 : ℚ) ^ 2 - 1 + 3 / 2 * d) * (3 / 2 + d - 1) < 1 ∧
      ¬ ((3 / 2 : ℚ) ^ 2 + 3 / 2 * d < 2) := by
  constructor
  · nlinarith
  · intro h; nlinarith

/-- At `d = 0` the depth-`0` space region is the golden-ratio region. -/
theorem space_golden_region_at_zero {c : ℚ} (hc : 1 < c) :
    (c ^ 2 - 1 + c * 0) * (c + 0 - 1) < 1 ↔ c ^ 2 - c - 1 < 0 := by
  simp only [mul_zero, add_zero]
  constructor <;> intro h <;> nlinarith

/-! ## Section 4: Theorem 3, `Σ₂`-complete problems -/

/-- An alternation-trading system with a `Σ₂`-complete problem `SAT2`. Under
`Σ₂SAT ∈ TISP(n^c, n^{o(1)})`, the two innermost blocks of a line, a `Σ₂` or `Π₂`
computation, are removed at once at time cost `c` times the largest relevant exponent. -/
structure Sigma2AltSystem (Lang : Type) extends AltSystem Lang where
  -- Languages reducible to `Σ₂SAT` instances of length `n^a`.
  SAT2 : ℚ → Set Lang
  -- Two-block alternation elimination from `Σ₂SAT ∈ TISP(n^c, n^{o(1)})`.
  slowdown2_of_sat2 : ∀ {c : ℚ}, 1 ≤ c →
    (∀ {a : ℚ}, 0 ≤ a → SAT2 a ⊆ cls ⟨[], c * a, 1⟩) →
    ∀ {pre : List QBlock} {blk₁ blk₂ : QBlock} {t b : ℚ}, 0 ≤ t →
      cls ⟨pre ++ [blk₁] ++ [blk₂], t, b⟩ ⊆
        cls ⟨pre, c * max blk₁.a (max blk₂.a (max blk₂.b (max t blk₁.b))), blk₁.b⟩

/-- The hypothesis `Σ₂SAT ∈ TISP(n^c, n^{o(1)})`. -/
def Sigma2SATInTISP {Lang : Type} (sys : Sigma2AltSystem Lang) (c : ℚ) : Prop :=
  ∀ {a : ℚ}, 0 ≤ a → sys.SAT2 a ⊆ sys.cls ⟨[], c * a, 1⟩

/-- **Theorem 3.** `Σ₂SAT ∉ TISP(n^c, n^{o(1)})` for every `1 ≤ c < 2`:
`DTS[n^4] ⊆ (∃ n^2)(∀ n^0) DTS[n^2] ⊆ DTS[n^{2c}]` and `2c < 4`. -/
theorem sigma2_sat_contradiction {Lang : Type} (sys : Sigma2AltSystem Lang) {c : ℚ}
    (hc : 1 ≤ c) (hc2 : c < 2) (hsat : Sigma2SATInTISP sys c) : False := by
  have h1 : sys.cls ⟨[], 4, 1⟩ ⊆ sys.cls ⟨[⟨true, 2, 1⟩] ++ [⟨false, 0, 2⟩], 4 - 2, 1⟩ :=
    speedup_open_eq sys.toAltSystem (by norm_num) (by norm_num) (by norm_num)
  have h2 := sys.slowdown2_of_sat2 hc (fun ha => hsat ha) (pre := []) (blk₁ := ⟨true, 2, 1⟩)
    (blk₂ := ⟨false, 0, 2⟩) (t := 4 - 2) (b := 1) (by norm_num)
  have e : c * max (2 : ℚ) (max 0 (max 2 (max (4 - 2) 1))) = 2 * c := by norm_num; ring
  dsimp only at h2
  rw [e] at h2
  exact no_collapse_le sys.toAltSystem (by linarith) (by linarith : 2 * c < 4) le_rfl
    (h1.trans h2)

/-- The `Σ₂` threshold `2` exceeds `2cos(π/7)` and every rung of the Chebyshev ladder. -/
theorem sigma2_threshold_beyond_ladder :
    2 * cos (π / 7) < 2 ∧ ∀ k : ℕ, ladder k < 2 :=
  ⟨by rw [← ladder_two]; exact ladder_lt_two 2, ladder_lt_two⟩

/-! ## Section 5: Bridges to `PNP.SATTimeSpaceTradeoff` -/

/-- The published one-round (`c² < 2`), two-round (`c³ < 2`), and Lipton–Viglas (`c² < c + 1`)
regions all lie inside the cubic region `c³ - c² - 2c + 1 < 0` for `c > 1`. -/
theorem published_regions_inside_cubic {c : ℚ} (hc : 1 < c) :
    (c ^ 2 < 2 → cubicP c < 0) ∧ (c ^ 3 < 2 → cubicP c < 0) ∧
      (c ^ 2 < c + 1 → cubicP c < 0) := by
  unfold cubicP
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> nlinarith

/-- `c = 9/5` lies outside all three published regions but inside the cubic region. -/
theorem nine_fifths_beyond_published :
    ¬ ((9 / 5 : ℚ) ^ 2 < 2) ∧ ¬ ((9 / 5 : ℚ) ^ 3 < 2) ∧ ¬ ((9 / 5 : ℚ) ^ 2 < 9 / 5 + 1) ∧
      cubicP (9 / 5 : ℚ) < 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [cubicP_nine_fifths]; norm_num

/-- **Live bridge.** The published two-round theorem refutes `c³ < 2` in every published
`TimeSpaceSystem` with `D = 1`, and `sat_not_in_tisp_nine_fifths` refutes `c = 9/5` in
every `AltSystem`. -/
theorem published_and_inductive_refutations :
    (∀ {L : Type} (sys : TimeSpaceSystem L), sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
        SATInDTIMESpace sys c 0 → c ^ 3 < 2 → False) ∧
      (∀ {L : Type} (sys : AltSystem L), ¬ SATInTISP sys (9 / 5)) :=
  ⟨fun sys hD _ hc hsat h3 => two_round_c_cubed_lt_two sys hD hc hsat h3,
    fun sys => sat_not_in_tisp_nine_fifths sys⟩

/-- **Both frameworks stop at `c = 2`.** The published `barrierModel` satisfies
`SAT ∈ DTIME_SPACE(n², O(1))` with all `TimeSpaceSystem` laws, and `barrierSystem`
satisfies `SAT ∈ TISP(n², n^{o(1)})` with all `AltSystem` laws. -/
theorem both_frameworks_stop_at_two :
    SATInDTIMESpace barrierModel 2 0 ∧ SATInTISP barrierSystem 2 :=
  ⟨indirect_diag_barrier_model, barrierSystem_sat⟩

end PNP.WilliamsCosPi7SATTimeSpaceLB
