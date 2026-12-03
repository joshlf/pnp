/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PNP.SATTimeSpaceTradeoff

/-!
# Alternation-Trading Calculus for Time–Space Lower Bounds on `SAT`

This module sets up the exponent calculus behind the inductive time–space lower bounds for
`SAT` of R. Ryan Williams (*Inductive Time-Space Lower Bounds for SAT and Related Problems*,
*Computational Complexity* 15(4), 2006; preliminary version CCC 2005). The later modules
of the development build an inductive family of proofs inside this calculus and show that
it refutes `SAT ∈ TISP(n^c, n^{o(1)})` for every `c < 2cos(π/7)`.

## The calculus

A *line* is a class of the form

`(Q₁ n^{a₁})^{b₁} (Q₂ n^{a₂})^{b₂} ⋯ (Q_k n^{a_k})^{b_k} DTS[n^t]^b`,

read as follows: alternately guess (`∃`) or universally choose (`∀`) strings of length
`n^{aᵢ}`, where the `i`-th quantifier block reads an input of length `n^{bᵢ}`, and finish with
a deterministic computation running in time `n^t` and space `n^{o(1)}` on an input of length
`n^b`. All exponents are rational. Lines are represented by `ATLine`, and quantifier blocks by
`QBlock`.

An `AltSystem` assigns a class of languages to every line and packages four primitives as
theorem-carrying interface fields:

1. **Speedup** (Nepomnjaščiĭ / Kannan divide and conquer): a `DTS[n^t]` computation is
   equivalent to guessing `n^x` intermediate configurations (each of size `n^{o(1)}`) and
   universally checking one of the `n^x` segments of length `n^{t - x}`
   (`AltSystem.speedup_open`, `AltSystem.speedup_merge`). The machine-level content of
   this step for `BinaryMachine` is the exact waypoint decomposition published in
   `PNP.SATTimeSpaceTradeoff`, re-exported here as `machine_divide_and_conquer` and
   iterated as `machine_two_level_split`.
2. **Slowdown** (alternation elimination from the hypothesis): if `SAT ∈ TISP(n^c, n^{o(1)})`
   then, through a quasi-linear Cook–Levin reduction, padding, and closure of deterministic
   classes under complement, the innermost quantifier block can be removed at the price of
   raising the running time to `n^{c · max(a, t, b)}` (`AltSystem.slowdown_of_sat`,
   `slowdown`).
3. **Elimination step**: a speedup followed by a slowdown (`sd_move`), the basic move of
   every alternation-trading proof.
4. **Time hierarchy**: `DTS[n^a] ⊄ DTS[n^{a'}]` for `a' < a` (`AltSystem.hierarchy`,
   `no_collapse`).

The classical one-round argument of Fortnow already fits in this calculus: one speedup and
two slowdowns refute every `c` with `c² < 2` (`fortnow_contradiction`). The published
`PNP.SATTimeSpaceTradeoff` derives the same `c² < 2` threshold in its own `TimeSpaceSystem`
interface, and `fortnow_threshold_matches_published` records the agreement.

## Scope

The four primitives are interface fields, in the same style as `TimeSpaceSystem`: this module
does not construct multi-tape or random-access machines that implement them. The only
machine-level statements are the waypoint decompositions inherited from the published
module. Space is idealized as `n^{o(1)}` throughout, so the space exponent does not appear in
lines.
-/

namespace PNP.WilliamsInductiveSpeedupCore

open PNP.SATTimeSpaceTradeoff

/-! ## Section 1: Lines of the alternation-trading calculus -/

/-- A quantifier block `(Q n^a)^b`: `q = true` is an existential block and `q = false` a
universal block; `a` is the exponent of the length of the quantified string and `b` the
exponent of the length of the input read by the block. -/
structure QBlock where
  -- The quantifier: `true` for `∃`, `false` for `∀`.
  q : Bool
  -- Exponent of the number of quantified bits.
  a : ℚ
  -- Exponent of the input length read by the block.
  b : ℚ

/-- A line `pre DTS[n^t]^b`: a list of quantifier blocks (outermost first) followed by a
deterministic computation with time exponent `t`, idealized space `n^{o(1)}`, and input
length exponent `b`. -/
structure ATLine where
  -- Quantifier blocks, outermost first.
  pre : List QBlock
  -- Time exponent of the final deterministic computation.
  t : ℚ
  -- Input-length exponent of the final deterministic computation.
  b : ℚ

/-- The quantifier-free line `DTS[n^t]^b`. -/
def dtsLine (t b : ℚ) : ATLine := ⟨[], t, b⟩

/-! ## Section 2: The abstract alternation-trading system -/

/-- An abstract alternation-trading system over a type of languages `Lang`.

* `cls` gives the class of languages denoted by each line.
* `SAT a` is the class of languages that reduce to `SAT` instances of length `n^a`.
* `mono`: classes grow with the time exponent.
* `speedup_open` and `speedup_merge`: the divide-and-conquer speedup, applied to a
  quantifier-free line (opening an `∃`-block and a `∀`-block of `n^0` bits) or to a line
  ending in a block `blk` (merging the guessed configurations into `blk`).
* `slowdown_of_sat`: under `SAT ∈ TISP(n^c, n^{o(1)})` the innermost block is removed at
  time cost `c · max(a, t, b)`; the remaining computation reads the block's input.
* `hierarchy`: the deterministic time hierarchy at space `n^{o(1)}`. -/
structure AltSystem (Lang : Type) where
  -- The class of languages denoted by a line.
  cls : ATLine → Set Lang
  -- Languages reducible to `SAT` instances of length `n^a`.
  SAT : ℚ → Set Lang
  -- Monotonicity in the deterministic time exponent.
  mono : ∀ {pre : List QBlock} {t t' b : ℚ}, t ≤ t' → cls ⟨pre, t, b⟩ ⊆ cls ⟨pre, t', b⟩
  -- Speedup of a quantifier-free line: guess `n^x` configurations, check one segment.
  speedup_open : ∀ {t b x : ℚ}, 0 ≤ x → x ≤ t →
    cls ⟨[], t, b⟩ ⊆ cls ⟨[⟨true, x, b⟩] ++ [⟨false, 0, max x b⟩], t - x, b⟩
  -- Speedup of a line ending in block `blk`: the guesses merge into `blk`.
  speedup_merge : ∀ {pre : List QBlock} {blk : QBlock} {t b x : ℚ}, 0 ≤ x → x ≤ t →
    cls ⟨pre ++ [blk], t, b⟩ ⊆
      cls ⟨pre ++ [⟨blk.q, max blk.a x, blk.b⟩] ++ [⟨!blk.q, 0, max x b⟩], t - x, b⟩
  -- Alternation elimination from the hypothesis `SAT ∈ TISP(n^c, n^{o(1)})`.
  slowdown_of_sat : ∀ {c : ℚ}, 1 ≤ c →
    (∀ {a : ℚ}, 0 ≤ a → SAT a ⊆ cls ⟨[], c * a, 1⟩) →
    ∀ {pre : List QBlock} {blk : QBlock} {t b : ℚ}, 0 ≤ t →
      cls ⟨pre ++ [blk], t, b⟩ ⊆ cls ⟨pre, c * max blk.a (max t blk.b), blk.b⟩
  -- Deterministic time hierarchy at space `n^{o(1)}` on inputs of length `n`.
  hierarchy : ∀ {a a' : ℚ}, 0 ≤ a' → a' < a → ¬ cls ⟨[], a, 1⟩ ⊆ cls ⟨[], a', 1⟩

/-- The hypothesis `SAT ∈ TISP(n^c, n^{o(1)})` inside an `AltSystem`: every language reducible
to `SAT` instances of length `n^a` is decided in time `n^{c · a}`. -/
def SATInTISP {Lang : Type} (sys : AltSystem Lang) (c : ℚ) : Prop :=
  ∀ {a : ℚ}, 0 ≤ a → sys.SAT a ⊆ sys.cls ⟨[], c * a, 1⟩

/-- Padding: the hypothesis `SAT ∈ TISP(n^c, n^{o(1)})` weakens to every larger exponent. -/
theorem satInTISP_mono {Lang : Type} (sys : AltSystem Lang) {c c' : ℚ}
    (h : SATInTISP sys c) (hcc : c ≤ c') : SATInTISP sys c' := fun {_} ha =>
  (h ha).trans (sys.mono (mul_le_mul_of_nonneg_right hcc ha))

/-! ## Section 3: The four primitives -/

/-- **Primitive 2 (alternation elimination).** Under `SAT ∈ TISP(n^c, n^{o(1)})` with
`c ≥ 1`, the innermost block of a line can be removed at time cost `c · max(a, t, b)`. -/
theorem slowdown {Lang : Type} (sys : AltSystem Lang) {c : ℚ} (hc : 1 ≤ c)
    (hsat : SATInTISP sys c) {pre : List QBlock} {blk : QBlock} {t b : ℚ} (ht : 0 ≤ t) :
    sys.cls ⟨pre ++ [blk], t, b⟩ ⊆ sys.cls ⟨pre, c * max blk.a (max t blk.b), blk.b⟩ :=
  sys.slowdown_of_sat hc (fun ha => hsat ha) ht

/-- Slowdown followed by monotonicity: the innermost block can be removed whenever the
target time exponent `T` dominates `c · max(a, t, b)`. -/
theorem slowdown_le {Lang : Type} (sys : AltSystem Lang) {c : ℚ} (hc : 1 ≤ c)
    (hsat : SATInTISP sys c) {pre : List QBlock} {blk : QBlock} {t b T : ℚ} (ht : 0 ≤ t)
    (hT : c * max blk.a (max t blk.b) ≤ T) :
    sys.cls ⟨pre ++ [blk], t, b⟩ ⊆ sys.cls ⟨pre, T, blk.b⟩ :=
  (slowdown sys hc hsat ht).trans (sys.mono hT)

/-- **Primitive 1 (abstract speedup, merged form).** Restatement of `speedup_merge` with the
merged block exponent and the new block input supplied as named values. -/
theorem speedup_merge_eq {Lang : Type} (sys : AltSystem Lang) {pre : List QBlock}
    {q : Bool} {a β t b x a' β' : ℚ} (hx : 0 ≤ x) (hxt : x ≤ t)
    (ha' : max a x = a') (hβ' : max x b = β') :
    sys.cls ⟨pre ++ [⟨q, a, β⟩], t, b⟩ ⊆
      sys.cls ⟨pre ++ [⟨q, a', β⟩] ++ [⟨!q, 0, β'⟩], t - x, b⟩ := by
  subst ha' hβ'
  exact sys.speedup_merge (blk := ⟨q, a, β⟩) hx hxt

/-- **Primitive 1 (abstract speedup, opening form).** Restatement of `speedup_open` with the
new universal block input supplied as a named value. -/
theorem speedup_open_eq {Lang : Type} (sys : AltSystem Lang) {t b x β' : ℚ}
    (hx : 0 ≤ x) (hxt : x ≤ t) (hβ' : max x b = β') :
    sys.cls ⟨[], t, b⟩ ⊆ sys.cls ⟨[⟨true, x, b⟩] ++ [⟨false, 0, β'⟩], t - x, b⟩ := by
  subst hβ'
  exact sys.speedup_open hx hxt

/-- **Primitive 3 (elimination step).** One speedup followed by one slowdown on a line that
ends in a block: the deterministic time becomes `c · max(0, t - x, max(x, b))` and the
deterministic computation now reads the configurations, so its input exponent becomes
`max(x, b)`. -/
theorem sd_move {Lang : Type} (sys : AltSystem Lang) {c : ℚ} (hc : 1 ≤ c)
    (hsat : SATInTISP sys c) {pre : List QBlock} {blk : QBlock} {t b x : ℚ}
    (hx : 0 ≤ x) (hxt : x ≤ t) :
    sys.cls ⟨pre ++ [blk], t, b⟩ ⊆
      sys.cls ⟨pre ++ [⟨blk.q, max blk.a x, blk.b⟩],
        c * max 0 (max (t - x) (max x b)), max x b⟩ :=
  (sys.speedup_merge hx hxt).trans (slowdown sys hc hsat (sub_nonneg.mpr hxt))

/-- **Primitive 4 (time hierarchy).** No chain of inclusions derived in an `AltSystem` can
place `DTS[n^a]` inside `DTS[n^{a'}]` with `0 ≤ a' < a`. -/
theorem no_collapse {Lang : Type} (sys : AltSystem Lang) {a a' : ℚ} (ha' : 0 ≤ a')
    (hlt : a' < a) (h : sys.cls ⟨[], a, 1⟩ ⊆ sys.cls ⟨[], a', 1⟩) : False :=
  sys.hierarchy ha' hlt h

/-- **Primitive 4, monotone form.** If `DTS[n^a]` is contained in `DTS[n^T]` and `T` is
bounded by some `a' < a`, the system is contradictory. -/
theorem no_collapse_le {Lang : Type} (sys : AltSystem Lang) {a a' T : ℚ} (ha' : 0 ≤ a')
    (hlt : a' < a) (hT : T ≤ a') (h : sys.cls ⟨[], a, 1⟩ ⊆ sys.cls ⟨[], T, 1⟩) : False :=
  sys.hierarchy ha' hlt (h.trans (sys.mono hT))

/-! ## Section 4: Machine-level divide and conquer on `BinaryMachine` -/

/-- **Primitive 1 at machine level.** For a concrete `BinaryMachine` program, a halting-padded
space-`S` run of `b · L` steps from `c₀` to `c_b` exists if and only if there are `b + 1`
space-`S` waypoints connecting `c₀` to `c_b` such that every one of the `b` segments is an
`L`-step space-`S` run. This is the `∃ waypoints ∀ segment` structure behind
`AltSystem.speedup_open`; it is the published `steps_pad_split_waypoints`. -/
theorem machine_divide_and_conquer (p : BinaryMachine.Program) (S b L : Nat)
    (c₀ c_b : BinaryMachine.Config) :
    stepPadSpace p S (b * L) c₀ = some c_b ↔
      ∃ cs : Fin (b + 1) → BinaryMachine.Config,
        cs 0 = c₀ ∧ cs ⟨b, Nat.lt_succ_self b⟩ = c_b ∧
          (∀ j : Fin (b + 1), SpaceBounded S (cs j)) ∧
          (∀ j : Fin b, stepPadSpace p S L (cs j.castSucc) = some (cs j.succ)) :=
  steps_pad_split_waypoints p S b L c₀ c_b

/-- **Iterated divide and conquer at machine level.** Applying the waypoint decomposition
twice splits a run of `b₁ · (b₂ · L)` steps into `b₁` outer segments, each of which is in turn
witnessed by `b₂ + 1` inner waypoints. This is the machine-level shape of a speedup applied
inside a quantifier block (`sd_move` and `speedup_merge`). -/
theorem machine_two_level_split (p : BinaryMachine.Program) (S b₁ b₂ L : Nat)
    (c₀ c_end : BinaryMachine.Config) :
    stepPadSpace p S (b₁ * (b₂ * L)) c₀ = some c_end ↔
      ∃ cs : Fin (b₁ + 1) → BinaryMachine.Config,
        cs 0 = c₀ ∧ cs ⟨b₁, Nat.lt_succ_self b₁⟩ = c_end ∧
          (∀ j : Fin (b₁ + 1), SpaceBounded S (cs j)) ∧
          (∀ j : Fin b₁, ∃ ds : Fin (b₂ + 1) → BinaryMachine.Config,
            ds 0 = cs j.castSucc ∧ ds ⟨b₂, Nat.lt_succ_self b₂⟩ = cs j.succ ∧
              (∀ i : Fin (b₂ + 1), SpaceBounded S (ds i)) ∧
              (∀ i : Fin b₂, stepPadSpace p S L (ds i.castSucc) = some (ds i.succ))) := by
  rw [steps_pad_split_waypoints p S b₁ (b₂ * L)]
  simp only [steps_pad_split_waypoints p S b₂ L]

/-! ## Section 5: Fortnow's one-round argument inside the calculus -/

/-- **Fortnow's one-round refutation.** In every `AltSystem`, `SAT ∈ TISP(n^c, n^{o(1)})` with
`1 ≤ c` and `c² < 2` is contradictory. The proof is the three-line alternation-trading proof
`DTS[n^4] ⊆ (∃ n^2)(∀ n^0) DTS[n^2] ⊆ (∃ n^2) DTS[n^{2c}] ⊆ DTS[n^{2c²}]`, and `2c² < 4`
contradicts the time hierarchy. -/
theorem fortnow_contradiction {Lang : Type} (sys : AltSystem Lang) {c : ℚ} (hc : 1 ≤ c)
    (hsat : SATInTISP sys c) (h2 : c ^ 2 < 2) : False := by
  have h1 : sys.cls ⟨[], 4, 1⟩ ⊆ sys.cls ⟨[⟨true, 2, 1⟩] ++ [⟨false, 0, 2⟩], 4 - 2, 1⟩ :=
    speedup_open_eq sys (by norm_num) (by norm_num) (by norm_num)
  have h2' : sys.cls ⟨[⟨true, 2, 1⟩] ++ [⟨false, 0, 2⟩], 4 - 2, 1⟩ ⊆
      sys.cls ⟨[⟨true, 2, 1⟩], 2 * c, 2⟩ :=
    slowdown_le sys hc hsat (by norm_num) (by
      show c * max 0 (max (4 - 2) 2) ≤ 2 * c
      norm_num [mul_comm])
  have h3 : sys.cls ⟨[] ++ [⟨true, 2, 1⟩], 2 * c, 2⟩ ⊆ sys.cls ⟨[], 2 * c ^ 2, 1⟩ :=
    slowdown_le sys hc hsat (by linarith) (by
      show c * max 2 (max (2 * c) 1) ≤ 2 * c ^ 2
      have hm : max (2 : ℚ) (max (2 * c) 1) = 2 * c := by
        rw [max_eq_left (by linarith : (1 : ℚ) ≤ 2 * c)]
        exact max_eq_right (by linarith)
      rw [hm]; nlinarith)
  exact no_collapse_le sys (by positivity) (by nlinarith) le_rfl (h1.trans (h2'.trans h3))

/-- The `c² < 2` threshold of `fortnow_contradiction` is the idealized (`D = 1`, `ε = 0`)
threshold of the published one-round theorem `one_round_c_squared_lt_two`: both refute the
same exponents, the published one inside `TimeSpaceSystem` and this one inside `AltSystem`. -/
theorem fortnow_threshold_matches_published :
    (∀ {L : Type} (sys : TimeSpaceSystem L), sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
        SATInDTIMESpace sys c 0 → c ^ 2 < 2 → False) ∧
      (∀ {L : Type} (sys : AltSystem L) {c : ℚ}, 1 ≤ c →
        SATInTISP sys c → c ^ 2 < 2 → False) :=
  ⟨fun sys hD _ hc hsat h2 => one_round_c_squared_lt_two sys hD hc hsat h2,
    fun sys _ hc hsat h2 => fortnow_contradiction sys hc hsat h2⟩

end PNP.WilliamsInductiveSpeedupCore
