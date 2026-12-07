/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WilliamsCosPi7SATTimeSpaceLB
import PNP.TreeEvalCatalyticSpace

/-!
# Atlas: Inductive Time–Space Lower Bounds for `SAT`

This module collects the four-module development of the inductive alternation-trading
method of R. Ryan Williams (*Inductive Time-Space Lower Bounds for SAT and Related Problems*,
*Computational Complexity* 15(4):433–470, 2006; preliminary version CCC 2005). It gives one
statement per pillar and one combined theorem.

1. **Alternation-trading calculus** (`PNP.WilliamsInductiveSpeedupCore`). Lines
   `(Q₁ n^{a₁})^{b₁} ⋯ DTS[n^t]^b`, the speedup, slowdown, and hierarchy primitives as
   `AltSystem` fields, the elimination step `sd_move`, and the machine-level waypoint
   decomposition on `BinaryMachine`. The one-round argument refutes `c² < 2`, matching the
   published `PNP.SATTimeSpaceTradeoff` threshold (`pillar_calculus`).
2. **The cubic and its root** (`PNP.WilliamsAlternatingEliminationCore`).
   `cubicP c = c³ - c² - 2c + 1 = S₃(c) - S₂(c)` has largest root `2cos(π/7)`, with
   `1.8019 < 2cos(π/7) < 1.8020` and `cubicP (9/5) = -1/125` (`pillar_cubic_root`).
3. **`SAT ∉ TISP(n^c, n^{o(1)})` for every `c < 2cos(π/7)`**
   (`PNP.WilliamsCosPi7SATTimeSpaceLB`). This is proved by nested blocks, the repelling
   fixed point `cy/(c - 1)`, and capacities `κ_d` whose limit condition is exactly the cubic
   (`pillar_sat_lower_bound`).
4. **Trade-off regions.** The published one-round, two-round, and Lipton–Viglas regions lie
   inside the cubic region, while `9/5` lies outside all of them. With space `n^d`, the
   depth-`0` region `(c² - 1 + cd)(c + d - 1) < 1` contains and strictly extends the
   one-round region `c² + cd < 2` (`pillar_tradeoffs`).
5. **The Chebyshev ladder and `Σ₂`.** The rungs `2cos(π/(2k + 3))` start at the golden ratio
   `2cos(π/5)`, increase strictly, and converge to `2`. Under `Σ₂SAT ∈ TISP(n^c, n^{o(1)})`,
   every `c < 2` is refuted (`pillar_ladder_and_sigma2`).
6. **Barriers.** The inductive family certifies nothing at or beyond `2cos(π/7)`. An explicit
   model satisfies every `AltSystem` law with `SAT ∈ TISP(n², n^{o(1)})`, and the published
   `TimeSpaceSystem` stops at `2` as well (`pillar_barriers`).
7. **Contrast with catalytic space** (`PNP.TreeEvalCatalyticSpace`). The waypoint
   decomposition behind the speedup primitive also feeds the Cook–Mertz catalytic `TreeEval`
   simulation. That simulation is an *upper bound*: it compresses the space of
   deterministic computation (`k + 1` catalytic registers against `d(k - 1) + 1` clean
   pebbling registers). The results here are *lower bounds* against deterministic
   simulations of nondeterminism (`pillar_catalytic_contrast`).

## Scope

* **Abstract primitives.** Speedup, slowdown, and the hierarchy are interface fields of
  `AltSystem`, in the same style as the published `TimeSpaceSystem`. Multi-tape or
  random-access machines implementing Nepomnjaščiĭ's simulation and Žák's hierarchy are not
  constructed. The machine-level content is the published waypoint decomposition.
* **Idealized space.** Space `n^{o(1)}` is idealized as an exponent of `0`. Exponents are
  rational, so "every `c < 2cos(π/7)`" means every rational `c`, which by padding excludes
  every exponent below the real threshold.
* **Explicit witness against the limit.** `c = 9/5` is refuted with the exact certificate
  `-1/125`. The general bound needs capacities of unbounded depth as `c → 2cos(π/7)`.
* **Space trade-offs.** Only the one-round and depth-`0` families are developed in the
  space-aware calculus.
* **Barrier scope.** `family_stops_at_two_cos` concerns only the inductive family built
  here. The optimality of `2cos(π/7)` over all alternation-trading proofs (Buss and Williams,
  2015) is not formalized.
* **Attribution.** The inductive method is that of the 2006 article. The constant
  `2cos(π/7)` was reached by the same method in subsequent work of the same author.
* **Why `n²` remains open.** `quadratic_barrier` exhibits a model of the full interface in
  which `SAT ∈ TISP(n², n^{o(1)})` holds, so no argument within the interface reaches `c = 2`.
-/

namespace PNP.InductiveTimeSpaceRW06Atlas

open PNP.WilliamsInductiveSpeedupCore PNP.WilliamsAlternatingEliminationCore
open PNP.WilliamsCosPi7SATTimeSpaceLB PNP.SATTimeSpaceTradeoff
open Real

/-- **Pillar 1: the alternation-trading calculus.** The machine-level waypoint decomposition
holds for every `BinaryMachine` program. The one-round argument refutes `c² < 2` in every
`AltSystem`, exactly as the published theorem does in every `TimeSpaceSystem` with `D = 1`. -/
theorem pillar_calculus :
    (∀ (p : BinaryMachine.Program) (S b L : Nat) (c₀ c_b : BinaryMachine.Config),
        stepPadSpace p S (b * L) c₀ = some c_b ↔
          ∃ cs : Fin (b + 1) → BinaryMachine.Config,
            cs 0 = c₀ ∧ cs ⟨b, Nat.lt_succ_self b⟩ = c_b ∧
              (∀ j : Fin (b + 1), SpaceBounded S (cs j)) ∧
              (∀ j : Fin b, stepPadSpace p S L (cs j.castSucc) = some (cs j.succ))) ∧
      (∀ {L : Type} (sys : TimeSpaceSystem L), sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
        SATInDTIMESpace sys c 0 → c ^ 2 < 2 → False) ∧
      (∀ {L : Type} (sys : AltSystem L) {c : ℚ}, 1 ≤ c →
        SATInTISP sys c → c ^ 2 < 2 → False) :=
  ⟨machine_divide_and_conquer, fortnow_threshold_matches_published.1,
    fortnow_threshold_matches_published.2⟩

/-- **Pillar 2: the cubic and its root.** `cubicP = S₃ - S₂`, `2cos(π/7)` is its largest root,
`1.8019 < 2cos(π/7) < 1.8020`, and `cubicP (9/5) = -1/125`. -/
theorem pillar_cubic_root :
    (∀ c : ℝ, (Polynomial.Chebyshev.S ℝ 3).eval c - (Polynomial.Chebyshev.S ℝ 2).eval c =
      cubicP c) ∧
      cubicP (2 * cos (π / 7)) = 0 ∧
      (∀ r : ℝ, cubicP r = 0 → r ≤ 2 * cos (π / 7)) ∧
      ((18019 / 10000 : ℝ) < 2 * cos (π / 7) ∧ 2 * cos (π / 7) < 18020 / 10000) ∧
      cubicP (9 / 5 : ℚ) = -1 / 125 :=
  ⟨S_three_sub_S_two, cubicP_two_cos_pi_div_seven, fun _ hr => le_two_cos_pi_div_seven_of_root hr,
    two_cos_pi_div_seven_bounds, cubicP_nine_fifths⟩

/-- **Pillar 3: `SAT ∉ TISP(n^c, n^{o(1)})` for every `c < 2cos(π/7)`.** This holds in every
`AltSystem`, with the explicit witnesses `c = 9/5` and `c = 1.8019`, and with every exponent
within any `ε > 0` of `2cos(π/7)` from below. -/
theorem pillar_sat_lower_bound :
    (∀ {L : Type} (sys : AltSystem L) {c : ℚ}, (c : ℝ) < 2 * cos (π / 7) → ¬ SATInTISP sys c) ∧
      (∀ {L : Type} (sys : AltSystem L), ¬ SATInTISP sys (9 / 5)) ∧
      (∀ {L : Type} (sys : AltSystem L), ¬ SATInTISP sys (18019 / 10000)) ∧
      (∀ {L : Type} (sys : AltSystem L) {ε : ℝ}, 0 < ε →
        ∃ c : ℚ, 2 * cos (π / 7) - ε < c ∧ ¬ SATInTISP sys c) :=
  ⟨fun sys _ hc => sat_not_in_tisp_of_lt_two_cos sys hc, fun sys => sat_not_in_tisp_nine_fifths sys,
    fun sys => sat_not_in_tisp_18019 sys, fun sys _ hε => sat_not_in_tisp_two_cos_sub sys hε⟩

/-- **Pillar 4: trade-off regions.** The published regions lie inside the cubic region, and
`9/5` lies beyond all of them. In the space-aware calculus the depth-`0` region refutes
`SAT ∈ TISP(n^c, n^d)`, contains the one-round region, and is strictly larger at `c = 3/2`
for every `d ∈ [0, 1/8]`. -/
theorem pillar_tradeoffs :
    (∀ {c : ℚ}, 1 < c → (c ^ 2 < 2 → cubicP c < 0) ∧ (c ^ 3 < 2 → cubicP c < 0) ∧
        (c ^ 2 < c + 1 → cubicP c < 0)) ∧
      (¬ ((9 / 5 : ℚ) ^ 2 < 2) ∧ ¬ ((9 / 5 : ℚ) ^ 3 < 2) ∧ ¬ ((9 / 5 : ℚ) ^ 2 < 9 / 5 + 1) ∧
        cubicP (9 / 5 : ℚ) < 0) ∧
      (∀ {L : Type} (sys : SpaceAltSystem L) {c d : ℚ}, 1 < c → 0 ≤ d →
        SATInTISPSpace sys c d → (c ^ 2 - 1 + c * d) * (c + d - 1) < 1 → False) ∧
      (∀ {c d : ℚ}, 1 ≤ c → 0 ≤ d → c ^ 2 + c * d < 2 →
        (c ^ 2 - 1 + c * d) * (c + d - 1) < 1) ∧
      (∀ {d : ℚ}, 0 ≤ d → d ≤ 1 / 8 →
        ((3 / 2 : ℚ) ^ 2 - 1 + 3 / 2 * d) * (3 / 2 + d - 1) < 1 ∧
          ¬ ((3 / 2 : ℚ) ^ 2 + 3 / 2 * d < 2)) :=
  ⟨fun hc => published_regions_inside_cubic hc, nine_fifths_beyond_published,
    fun sys _ _ hc hd hsat hreg => space_golden_contradiction sys hc hd hsat hreg,
    fun hc hd h => space_golden_region_contains_fortnow hc hd h,
    fun hd hd8 => space_golden_strict hd hd8⟩

/-- **Pillar 5: the Chebyshev ladder and `Σ₂`.** The ladder starts at the golden ratio
`2cos(π/5)`, passes through `2cos(π/7)`, increases strictly, stays below `2`, and converges
to `2`. Every `c < 2` is refuted for a `Σ₂`-complete problem. -/
theorem pillar_ladder_and_sigma2 :
    2 * cos (π / 5) = goldenRatio ∧ ladder 2 = 2 * cos (π / 7) ∧ StrictMono ladder ∧
      (∀ k : ℕ, ladder k < 2) ∧ Filter.Tendsto ladder Filter.atTop (nhds 2) ∧
      (∀ {L : Type} (sys : Sigma2AltSystem L) {c : ℚ}, 1 ≤ c → c < 2 →
        Sigma2SATInTISP sys c → False) :=
  ⟨two_cos_pi_div_five, ladder_two, ladder_strictMono, ladder_lt_two, ladder_tendsto_two,
    fun sys _ hc hc2 hsat => sigma2_sat_contradiction sys hc hc2 hsat⟩

/-- **Pillar 6: barriers.** The inductive family certifies nothing at or beyond `2cos(π/7)`.
The `AltSystem` interface has a model with `SAT ∈ TISP(n², n^{o(1)})`, and both frameworks
stop at `c = 2`. -/
theorem pillar_barriers :
    (∀ {c θ : ℚ}, 2 * cos (π / 7) ≤ (c : ℝ) → 0 < θ → θ ≤ 1 → ∀ d : ℕ,
        ¬ (c ^ 2 - 1) * (c - 1) < kap c θ d) ∧
      (∃ sys : AltSystem ℚ, SATInTISP sys 2) ∧
      (SATInDTIMESpace barrierModel 2 0 ∧ SATInTISP barrierSystem 2) :=
  ⟨fun hc hθ0 hθ1 d => family_stops_at_two_cos hc hθ0 hθ1 d, quadratic_barrier,
    both_frameworks_stop_at_two⟩

/-- **Pillar 7: contrast with catalytic space.** The waypoint decomposition behind the speedup
primitive is the same one that feeds the Cook–Mertz catalytic `TreeEval` simulation, which
evaluates height-`3` binary trees with `3` catalytic registers instead of `4` clean pebbling
registers. That compression of deterministic space is an upper bound. The theorems of this
development are lower bounds against deterministic time–space simulation of
nondeterminism. -/
theorem pillar_catalytic_contrast :
    (∀ (p : BinaryMachine.Program) (S b₁ b₂ L : Nat) (c₀ c_end : BinaryMachine.Config),
        stepPadSpace p S (b₁ * (b₂ * L)) c₀ = some c_end ↔
          ∃ cs : Fin (b₁ + 1) → BinaryMachine.Config,
            cs 0 = c₀ ∧ cs ⟨b₁, Nat.lt_succ_self b₁⟩ = c_end ∧
              (∀ j : Fin (b₁ + 1), SpaceBounded S (cs j)) ∧
              (∀ j : Fin b₁, ∃ ds : Fin (b₂ + 1) → BinaryMachine.Config,
                ds 0 = cs j.castSucc ∧ ds ⟨b₂, Nat.lt_succ_self b₂⟩ = cs j.succ ∧
                  (∀ i : Fin (b₂ + 1), SpaceBounded S (ds i)) ∧
                  (∀ i : Fin b₂, stepPadSpace p S L (ds i.castSucc) = some (ds i.succ)))) ∧
      PNP.TreeEvalCatalyticSpace.catPolyRegCount 2 < PNP.TreeEvalCatalyticSpace.pebbleRegs 2 3 :=
  ⟨machine_two_level_split,
    PNP.TreeEvalCatalyticSpace.catalytic_beats_pebble_regs 2 3 (Or.inl ⟨le_rfl, le_rfl⟩)⟩

/-- **Combined atlas.** The headline consequences of all seven pillars in one statement:
`SAT ∉ TISP(n^c, n^{o(1)})` for every rational `c < 2cos(π/7)`, the root and rational
bounds of `2cos(π/7)`, the exact witness `cubicP (9/5) = -1/125`, the `Σ₂` threshold `2`,
the barrier of the inductive family, and the quadratic barrier of the interface. -/
theorem williams_inductive_time_space_atlas :
    (∀ {L : Type} (sys : AltSystem L) {c : ℚ}, (c : ℝ) < 2 * cos (π / 7) → ¬ SATInTISP sys c) ∧
      cubicP (2 * cos (π / 7)) = 0 ∧
      ((18019 / 10000 : ℝ) < 2 * cos (π / 7) ∧ 2 * cos (π / 7) < 18020 / 10000) ∧
      cubicP (9 / 5 : ℚ) = -1 / 125 ∧
      (∀ {L : Type} (sys : Sigma2AltSystem L) {c : ℚ}, 1 ≤ c → c < 2 →
        Sigma2SATInTISP sys c → False) ∧
      (∀ {c θ : ℚ}, 2 * cos (π / 7) ≤ (c : ℝ) → 0 < θ → θ ≤ 1 → ∀ d : ℕ,
        ¬ (c ^ 2 - 1) * (c - 1) < kap c θ d) ∧
      (∃ sys : AltSystem ℚ, SATInTISP sys 2) :=
  ⟨pillar_sat_lower_bound.1, pillar_cubic_root.2.1, pillar_cubic_root.2.2.2.1,
    pillar_cubic_root.2.2.2.2, pillar_ladder_and_sigma2.2.2.2.2.2, pillar_barriers.1,
    pillar_barriers.2.1⟩

end PNP.InductiveTimeSpaceRW06Atlas
