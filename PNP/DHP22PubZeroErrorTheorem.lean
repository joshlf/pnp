/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DHP22DetCommAndAUY83Core
import PNP.DHP22RationalRankAndNW95Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Public-Coin Zero-Error Communication Lower Bound (`DHP22` Quartic Theorem)

This module formalizes the Davis–Hatami–Pires–Tao–Usmani (*ECCC TR21-123* / *IPL* 2022)
quartic communication complexity lower bound `R_0^{pub}(f) = Ω(D(f)^{1/4})` in exact
natural-number and rational arithmetic (with zero `Real` or `MeasureTheory` imports):

1. **Public-Coin Zero-Error Protocols (`PubZeroErrorProto`):**
   - Models an `R`-coin zero-error randomized protocol (`0 < R`) with expected communication cost
     at most `p / q` (`HasExpectedCostLe`), depth-`k` truncation (`truncProto`), and input
     restriction (`mapInputs`).
2. **Markov Coin Averaging & Corollary 2.2 (`cor_2_2_nw95_bound`):**
   - For any subset `S ⊆ X × Y`, Markov's inequality yields a coin `r` whose `k = (2 * p) / q`
     prefix covers at least half of `S`. Combined with leaf rectangle extraction and the
     Nisan–Wigderson protocol (`DHP22RationalRankAndNW95Core`), this gives deterministic cost
     `d * q ≤ 4 * p * L + 10 * L ^ 2 * q`, where `L = Nat.clog 2 (matRankQ f)`.
3. **Lemma 2.3 (`lem_2_3_newman_zero_error`):**
   - `Nat.clog 2 (|X| * |Y| + 1)` rounds of greedy Markov coin selection produce a monochromatic
     rectangle cover of size at most `ell * 2 ^ k`, which `aho_ullman_yannakakis_collapse`
     compiles into a deterministic protocol of cost at most `(k + Nat.clog 2 ell + 1) * (k + Nat.clog 2 ell + 2)`.
4. **Main Theorem (`dhp22_quartic_lower_bound`):**
   - Handles empty/constant/rank-`1` boundary cases, Case I (`20 * L ^ 2 ≤ P.ccCost`), and Case II
     (`P.ccCost < 20 * L ^ 2`, splitting `L < 676` vs `L ≥ 676` via the `r × r` full-rank square
     submatrix), establishing `d * q ^ 4 ≤ 16777216 * p ^ 4`.

## References

- Davis–Hatami–Pires–Tao–Usmani (*ECCC TR21-123*, *Information Processing Letters* **177** (2022), 106293).
-/

set_option autoImplicit false

namespace PNP.DHP22PubZeroErrorTheorem

open PNP.DHP22DetCommAndAUY83Core
open PNP.DHP22RationalRankAndNW95Core

/-! ## Section 1: Public-Coin Zero-Error Protocols and Boundary Guards -/

/-- A public-coin zero-error randomized communication protocol over a uniform positive finite
sample space `Fin coins`, where each random seed selects a deterministic protocol returning
`Option α` (allowing `none` after depth truncation). -/
structure PubZeroErrorProto (X Y α : Type) where
  -- Number of uniform public-coin seeds.
  coins : Nat
  -- Non-degeneracy guard ensuring `Fin coins` is nonempty.
  hCoins : 0 < coins
  -- Seed-indexed deterministic protocol family.
  proto : Fin coins → DetCommProtocol X Y (Option α)

/-- Zero-error soundness: whenever a seed terminates with `some v`, it outputs `f x y`. -/
def PubZeroErrorProto.SoundFn {X Y α : Type} (R : PubZeroErrorProto X Y α) (f : X → Y → α) :
    Prop :=
  ∀ (r : Fin R.coins) (x : X) (y : Y) (v : α), (R.proto r).eval x y = some v → v = f x y

/-- Total zero-error correctness: every seed terminates with `some (f x y)` on every input. -/
def PubZeroErrorProto.ComputesFn {X Y α : Type} (R : PubZeroErrorProto X Y α)
    (f : X → Y → α) : Prop :=
  ∀ (r : Fin R.coins) (x : X) (y : Y), (R.proto r).eval x y = some (f x y)

/-- Worst-case expected communication cost bound `p / q` (`0 < q`): for every input pair `(x, y)`,
`(∑ r, (R.proto r).pathCost x y) * q ≤ p * R.coins`. -/
def PubZeroErrorProto.HasExpectedCostLe {X Y α : Type} (R : PubZeroErrorProto X Y α)
    (p q : Nat) : Prop :=
  0 < q ∧ ∀ (x : X) (y : Y), (∑ r : Fin R.coins, (R.proto r).pathCost x y) * q ≤ p * R.coins

/-- Truncate seed `r` of `R` at depth `k`, collapsing nested `Option (Option α)` via `Option.join`
so paths exceeding `k` bits abort with `none`. -/
def PubZeroErrorProto.truncProto {X Y α : Type} (R : PubZeroErrorProto X Y α)
    (k : Nat) (r : Fin R.coins) : DetCommProtocol X Y (Option α) :=
  ((R.proto r).truncate k).mapOut Option.join

/-- The truncated seed protocol `R.truncProto k r` has worst-case depth at most `k`. -/
theorem PubZeroErrorProto.truncProto_ccCost_le {X Y α : Type} (R : PubZeroErrorProto X Y α)
    (k : Nat) (r : Fin R.coins) : (R.truncProto k r).ccCost ≤ k := by
  dsimp only [truncProto]
  rw [DetCommProtocol.mapOut_ccCost]
  exact DetCommProtocol.truncate_ccCost_le k (R.proto r)

/-- Any seed whose path cost on `(x, y)` is at most `k` returns `some (f x y)` after truncation. -/
theorem PubZeroErrorProto.truncProto_eval_of_le {X Y α : Type} {f : X → Y → α}
    (R : PubZeroErrorProto X Y α) (hcomp : R.ComputesFn f)
    (k : Nat) (r : Fin R.coins) (x : X) (y : Y) (hle : (R.proto r).pathCost x y ≤ k) :
    (R.truncProto k r).eval x y = some (f x y) := by
  dsimp only [truncProto]
  rw [DetCommProtocol.mapOut_eval, DetCommProtocol.truncate_eval_eq_some_of_le k _ x y hle,
    hcomp r x y]
  rfl

/-- Truncation preserves zero-error soundness on every seed and input pair. -/
theorem PubZeroErrorProto.truncProto_sound {X Y α : Type} {f : X → Y → α}
    (R : PubZeroErrorProto X Y α) (hcomp : R.ComputesFn f)
    (k : Nat) (r : Fin R.coins) (x : X) (y : Y) (v : α)
    (hev : (R.truncProto k r).eval x y = some v) : v = f x y := by
  dsimp only [truncProto] at hev
  rw [DetCommProtocol.mapOut_eval] at hev
  by_cases hle : (R.proto r).pathCost x y ≤ k
  · rw [DetCommProtocol.truncate_eval_eq_some_of_le k _ x y hle, hcomp r x y] at hev
    simpa using hev.symm
  · have hgt : k < (R.proto r).pathCost x y := Nat.lt_of_not_le hle
    rw [DetCommProtocol.truncate_eval_eq_none_of_gt k _ x y hgt] at hev
    simp at hev

/-- Truncated Boolean protocols satisfy `DetCommProtocol.AgreesOnSome` on every rectangle. -/
theorem PubZeroErrorProto.truncProto_agreesOnSome {X Y : Type} {f : X → Y → Bool}
    (R : PubZeroErrorProto X Y Bool) (hcomp : R.ComputesFn f)
    (k : Nat) (r : Fin R.coins) (A : Finset X) (B : Finset Y) :
    (R.truncProto k r).AgreesOnSome f A B := by
  intro x _ y _ b hev
  exact (R.truncProto_sound hcomp k r x y b hev).symm

/-- Precompose Alice and Bob inputs of a public-coin protocol across all seeds. -/
def PubZeroErrorProto.mapInputs {X X' Y Y' α : Type} (g : X' → X) (h : Y' → Y)
    (R : PubZeroErrorProto X Y α) : PubZeroErrorProto X' Y' α where
  coins := R.coins
  hCoins := R.hCoins
  proto r := (R.proto r).mapInputs g h

private theorem detComm_mapInputs_pathCost {X X' Y Y' α : Type} (g : X' → X) (h : Y' → Y) :
    ∀ (P : DetCommProtocol X Y α) (x' : X') (y' : Y'),
      (P.mapInputs g h).pathCost x' y' = P.pathCost (g x') (h y')
  | .leaf _, _, _ => rfl
  | .alice send next, x', y' => by
      dsimp only [DetCommProtocol.mapInputs, DetCommProtocol.pathCost]
      rw [detComm_mapInputs_pathCost g h (next (send (g x'))) x' y']
  | .bob send next, x', y' => by
      dsimp only [DetCommProtocol.mapInputs, DetCommProtocol.pathCost]
      rw [detComm_mapInputs_pathCost g h (next (send (h y'))) x' y']

/-- Restricting inputs preserves `PubZeroErrorProto.ComputesFn` for `fun x' y' => f (g x') (h y')`. -/
theorem PubZeroErrorProto.mapInputs_computesFn {X X' Y Y' α : Type} {f : X → Y → α}
    (g : X' → X) (h : Y' → Y) (R : PubZeroErrorProto X Y α) (hcomp : R.ComputesFn f) :
    (R.mapInputs g h).ComputesFn (fun x' y' => f (g x') (h y')) := by
  intro r x' y'
  dsimp only [mapInputs]
  rw [DetCommProtocol.mapInputs_eval]
  exact hcomp r (g x') (h y')

/-- Restricting inputs preserves expected communication cost bounds. -/
theorem PubZeroErrorProto.mapInputs_hasExpectedCostLe {X X' Y Y' α : Type}
    (g : X' → X) (h : Y' → Y) (R : PubZeroErrorProto X Y α) {p q : Nat}
    (hcost : R.HasExpectedCostLe p q) :
    (R.mapInputs g h).HasExpectedCostLe p q := by
  refine ⟨hcost.1, fun x' y' => ?_⟩
  change (∑ r : Fin R.coins, ((R.proto r).mapInputs g h).pathCost x' y') * q ≤ p * R.coins
  have hsum : (∑ r : Fin R.coins, ((R.proto r).mapInputs g h).pathCost x' y') =
      ∑ r : Fin R.coins, (R.proto r).pathCost (g x') (h y') :=
    Finset.sum_congr rfl fun r _ => detComm_mapInputs_pathCost g h (R.proto r) x' y'
  rw [hsum]
  exact hcost.2 (g x') (h y')

/-- Empty input domains admit a zero-cost deterministic protocol computing `f`. -/
theorem detProto_of_isEmpty {X Y : Type} (hEmpty : IsEmpty X ∨ IsEmpty Y) (f : X → Y → Bool) :
    ∃ P : DetCommProtocol X Y Bool, P.ComputesFn f ∧ P.ccCost = 0 := by
  refine ⟨.leaf false, fun x y => ?_, rfl⟩
  rcases hEmpty with hx | hy
  · exact hx.elim x
  · exact hy.elim y

/-- Constant functions admit a zero-cost deterministic protocol computing `f`. -/
theorem detProto_of_const {X Y : Type} [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    (hconst : ∀ x₀ y₀ x₁ y₁, f x₀ y₀ = f x₁ y₁) :
    ∃ P : DetCommProtocol X Y Bool, P.ComputesFn f ∧ P.ccCost = 0 := by
  let x₀ : X := Classical.arbitrary X
  let y₀ : Y := Classical.arbitrary Y
  exact ⟨.leaf (f x₀ y₀), fun x y => by simp [DetCommProtocol.eval, (hconst x₀ y₀ x y).symm], rfl⟩

/-- Any non-constant Boolean function requires expected public-coin cost at least `1` (`q ≤ p`). -/
theorem nonconst_pubZeroErr_ge_one {X Y : Type} (f : X → Y → Bool)
    (hnc : ∃ x₀ y₀ x₁ y₁, f x₀ y₀ ≠ f x₁ y₁)
    (R : PubZeroErrorProto X Y Bool) (hcomp : R.ComputesFn f)
    {p q : Nat} (hcost : R.HasExpectedCostLe p q) :
    q ≤ p := by
  rcases hnc with ⟨x₀, y₀, x₁, y₁, hne⟩
  have hge1 : ∀ r : Fin R.coins, 1 ≤ (R.proto r).pathCost x₀ y₀ := by
    intro r
    cases hP : R.proto r with
    | leaf out =>
        have h0 := hcomp r x₀ y₀
        have h1 := hcomp r x₁ y₁
        rw [hP, DetCommProtocol.eval] at h0 h1
        exact absurd (by rw [← h0, h1] : some (f x₀ y₀) = some (f x₁ y₁)) (fun h => hne (Option.some.inj h))
    | alice _ _ => simp [DetCommProtocol.pathCost]
    | bob _ _ => simp [DetCommProtocol.pathCost]
  have hsum_ge : R.coins ≤ ∑ r : Fin R.coins, (R.proto r).pathCost x₀ y₀ := by
    have h1 : (∑ _r : Fin R.coins, (1 : Nat)) ≤ ∑ r : Fin R.coins, (R.proto r).pathCost x₀ y₀ :=
      Finset.sum_le_sum fun r _ => hge1 r
    simpa using h1
  have hmul : R.coins * q ≤ p * R.coins :=
    le_trans (Nat.mul_le_mul_right q hsum_ge) (hcost.2 x₀ y₀)
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using hmul) R.hCoins

/-! ## Section 2: Markov Averaging & Corollary 2.2 (NW95 Bound) -/

private theorem div_add_one_mul_gt (p q : Nat) (hq : 0 < q) :
    2 * p + 1 ≤ (2 * p / q + 1) * q :=
  calc 2 * p + 1 ≤ 2 * p / q * q + q := Nat.lt_div_mul_add hq (a := 2 * p)
    _ = (2 * p / q + 1) * q := (Nat.add_one_mul (2 * p / q) q).symm

private theorem card_filter_add_neg {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card + (S.filter fun a => ¬ p a).card = S.card := by
  classical
  rw [Nat.add_comm]
  simpa [Finset.filter_not] using Finset.card_sdiff_add_card_eq_card (Finset.filter_subset p S)

/-- **Markov Coin Selection:** On any finite set `S ⊆ X × Y`, there exists a random coin `r`
whose path cost is at most `(2 * p) / q` on at least half of `S`. -/
theorem markov_good_pairs {X Y α : Type} (R : PubZeroErrorProto X Y α) {p q : Nat}
    (hcost : R.HasExpectedCostLe p q) (S : Finset (X × Y)) :
    ∃ r : Fin R.coins,
      S.card ≤ 2 * (S.filter fun xy => (R.proto r).pathCost xy.1 xy.2 ≤ (2 * p) / q).card := by
  have hq : 0 < q := hcost.1
  have hkp : 2 * p + 1 ≤ (2 * p / q + 1) * q := div_add_one_mul_gt p q hq
  by_contra hnone
  push Not at hnone
  have hbad_ge : ∀ r : Fin R.coins,
      S.card + 1 ≤
        2 * (S.filter fun xy => 2 * p / q < (R.proto r).pathCost xy.1 xy.2).card := by
    intro r
    have hgood := hnone r
    have hsplit : (S.filter fun xy => (R.proto r).pathCost xy.1 xy.2 ≤ 2 * p / q).card +
        (S.filter fun xy => 2 * p / q < (R.proto r).pathCost xy.1 xy.2).card = S.card := by
      simpa [Nat.not_le] using
        card_filter_add_neg S (fun xy => (R.proto r).pathCost xy.1 xy.2 ≤ 2 * p / q)
    omega
  have hrow_sum : ∀ xy ∈ S,
      (∑ r : Fin R.coins,
          if 2 * p / q < (R.proto r).pathCost xy.1 xy.2 then 2 * p + 1 else 0) ≤
        p * R.coins := by
    intro xy _
    calc (∑ r : Fin R.coins,
            if 2 * p / q < (R.proto r).pathCost xy.1 xy.2 then 2 * p + 1 else 0)
        ≤ ∑ r : Fin R.coins, (R.proto r).pathCost xy.1 xy.2 * q := by
          refine Finset.sum_le_sum fun r _ => ?_
          split_ifs with hgt
          · exact le_trans hkp (Nat.mul_le_mul_right q hgt)
          · exact Nat.zero_le _
      _ = (∑ r : Fin R.coins, (R.proto r).pathCost xy.1 xy.2) * q := by rw [← Finset.sum_mul]
      _ ≤ p * R.coins := hcost.2 xy.1 xy.2
  have hswap : (∑ r : Fin R.coins,
        (S.filter fun xy => 2 * p / q < (R.proto r).pathCost xy.1 xy.2).card * (2 * p + 1)) =
      ∑ xy ∈ S, ∑ r : Fin R.coins,
        if 2 * p / q < (R.proto r).pathCost xy.1 xy.2 then 2 * p + 1 else 0 := by
    calc (∑ r : Fin R.coins,
          (S.filter fun xy => 2 * p / q < (R.proto r).pathCost xy.1 xy.2).card * (2 * p + 1))
        = ∑ r : Fin R.coins, ∑ xy ∈ S,
            if 2 * p / q < (R.proto r).pathCost xy.1 xy.2 then 2 * p + 1 else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      _ = ∑ xy ∈ S, ∑ r : Fin R.coins,
            if 2 * p / q < (R.proto r).pathCost xy.1 xy.2 then 2 * p + 1 else 0 := Finset.sum_comm
  have hupper : (∑ r : Fin R.coins,
        (S.filter fun xy => 2 * p / q < (R.proto r).pathCost xy.1 xy.2).card * (2 * p + 1)) ≤
      S.card * (p * R.coins) := by
    rw [hswap]
    exact le_trans (Finset.sum_le_sum hrow_sum) (by simp [smul_eq_mul])
  have hlower : R.coins * (S.card * (2 * p + 1) + (2 * p + 1)) ≤
      2 * ∑ r : Fin R.coins,
        (S.filter fun xy => 2 * p / q < (R.proto r).pathCost xy.1 xy.2).card * (2 * p + 1) := by
    rw [Finset.mul_sum]
    have hterm : ∀ r : Fin R.coins,
        S.card * (2 * p + 1) + (2 * p + 1) ≤
          2 * ((S.filter fun xy =>
            2 * p / q < (R.proto r).pathCost xy.1 xy.2).card * (2 * p + 1)) := by
      intro r
      have hr := hbad_ge r
      nlinarith
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hterm r
    simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm] using hsum
  have hlt_contra :
      2 * (S.card * (p * R.coins)) < R.coins * (S.card * (2 * p + 1) + (2 * p + 1)) := by
    have hrpos : 0 < R.coins := R.hCoins
    nlinarith
  have hup2 := Nat.mul_le_mul_left 2 hupper
  omega

/-- On every fixed input `(x, y)`, truncating `R` at `k = (2 * p) / q` aborts on at most half
of the random seeds. -/
theorem markov_trunc_abort_le_half {X Y α : Type} {f : X → Y → α}
    (R : PubZeroErrorProto X Y α) (hcomp : R.ComputesFn f)
    {p q : Nat} (hcost : R.HasExpectedCostLe p q) (x : X) (y : Y) :
    2 * (Finset.univ.filter fun r : Fin R.coins =>
      (R.truncProto ((2 * p) / q) r).eval x y = none).card ≤ R.coins := by
  have hq : 0 < q := hcost.1
  have hkp : 2 * p + 1 ≤ (2 * p / q + 1) * q := div_add_one_mul_gt p q hq
  have habort_gt : ∀ r : Fin R.coins,
      (R.truncProto (2 * p / q) r).eval x y = none → 2 * p / q < (R.proto r).pathCost x y := by
    intro r hev
    by_contra hle
    have hle' : (R.proto r).pathCost x y ≤ 2 * p / q := Nat.le_of_not_lt hle
    rw [R.truncProto_eval_of_le hcomp (2 * p / q) r x y hle'] at hev
    simp at hev
  let B := Finset.univ.filter fun r : Fin R.coins => (R.truncProto (2 * p / q) r).eval x y = none
  have hsum : B.card * (2 * p + 1) ≤ p * R.coins := by
    calc B.card * (2 * p + 1)
        = ∑ _r ∈ B, (2 * p + 1) := by simp [smul_eq_mul]
      _ ≤ ∑ r ∈ B, (R.proto r).pathCost x y * q := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hgt := habort_gt r (Finset.mem_filter.mp hr).2
          exact le_trans hkp (Nat.mul_le_mul_right q hgt)
      _ ≤ ∑ r : Fin R.coins, (R.proto r).pathCost x y * q := by
          refine Finset.sum_le_sum_of_subset (Finset.subset_univ B)
      _ = (∑ r : Fin R.coins, (R.proto r).pathCost x y) * q := by rw [← Finset.sum_mul]
      _ ≤ p * R.coins := hcost.2 x y
  by_contra hgt
  have hgt' : ¬ 2 * B.card ≤ R.coins := hgt
  have : R.coins + 1 ≤ 2 * B.card := by omega
  have : 2 * (B.card * (2 * p + 1)) ≤ 2 * (p * R.coins) := Nat.mul_le_mul_left 2 hsum
  nlinarith [R.hCoins]

private theorem finset_card_le_sum_monoRects {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} (S : Finset (X × Y)) :
    ∀ (L : List (MonoRect X Y f)),
      (∀ xy ∈ S, ∃ R ∈ L, xy.1 ∈ R.rows ∧ xy.2 ∈ R.cols) →
      S.card ≤ (L.map fun R => R.rows.card * R.cols.card).sum
  | [], hcov => by
      have hEmpty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro xy hxy
        obtain ⟨R, hR, _⟩ := hcov xy hxy
        simp at hR
      simp [hEmpty]
  | R :: Rs, hcov => by
      let S₁ := S.filter fun xy => xy.1 ∈ R.rows ∧ xy.2 ∈ R.cols
      let S₂ := S.filter fun xy => ¬ (xy.1 ∈ R.rows ∧ xy.2 ∈ R.cols)
      have hsplit : S₁.card + S₂.card = S.card :=
        card_filter_add_neg S (fun xy => xy.1 ∈ R.rows ∧ xy.2 ∈ R.cols)
      have hS₁ : S₁.card ≤ R.rows.card * R.cols.card := by
        rw [← Finset.card_product]
        refine Finset.card_le_card fun xy hxy => ?_
        have hx := (Finset.mem_filter.mp hxy).2
        exact Finset.mem_product.mpr hx
      have hS₂ : S₂.card ≤ (Rs.map fun R' => R'.rows.card * R'.cols.card).sum := by
        refine finset_card_le_sum_monoRects S₂ Rs fun xy hxy => ?_
        have hxy' := Finset.mem_filter.mp hxy
        obtain ⟨R', hR', hx, hy⟩ := hcov xy hxy'.1
        rcases List.mem_cons.mp hR' with rfl | htail
        · exact absurd ⟨hx, hy⟩ hxy'.2
        · exact ⟨R', htail, hx, hy⟩
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem sum_map_mul_lt_of_forall_lt {α : Type} (c M : Nat) (L : List α) (f : α → Nat)
    (hLne : L ≠ []) (hlt : ∀ x ∈ L, c * f x < M) :
    c * (L.map f).sum < L.length * M := by
  induction L with
  | nil => exact absurd rfl hLne
  | cons x xs ih =>
      have hx := hlt x List.mem_cons_self
      cases xs with
      | nil => simpa using hx
      | cons y ys =>
          have hxs := ih (by simp) (fun z hz => hlt z (List.mem_cons_of_mem x hz))
          have hlen_succ : (x :: y :: ys).length * M = M + (y :: ys).length * M := by
            simp only [List.length_cons, Nat.add_one_mul]; ring
          rw [List.map_cons, List.sum_cons, Nat.mul_add, hlen_succ]
          omega

/-- Truncating `R` at `k = (2 * p) / q` yields monochromatic-rectangle density at parameter
`k + 1` (`RectDensity f ((2 * p) / q + 1)`). -/
theorem pubZeroError_rectDensity {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (R : PubZeroErrorProto X Y Bool) (hcomp : R.ComputesFn f)
    {p q : Nat} (hcost : R.HasExpectedCostLe p q) :
    RectDensity f ((2 * p) / q + 1) := by
  intro A B hAne hBne
  let k := (2 * p) / q
  obtain ⟨r, hr⟩ := markov_good_pairs R hcost (A ×ˢ B)
  let S_good := (A ×ˢ B).filter fun xy => (R.proto r).pathCost xy.1 xy.2 ≤ k
  have hSgood : A.card * B.card ≤ 2 * S_good.card := by simpa [Finset.card_product] using hr
  let P := R.truncProto k r
  have hAgree : P.AgreesOnSome f A B := R.truncProto_agreesOnSome hcomp k r A B
  let L := P.monoRectsOn A B hAgree
  have hcov : ∀ xy ∈ S_good, ∃ rect ∈ L, xy.1 ∈ rect.rows ∧ xy.2 ∈ rect.cols := by
    intro xy hxy
    have hmem := Finset.mem_filter.mp hxy
    have hprod := Finset.mem_product.mp hmem.1
    have hev : P.eval xy.1 xy.2 = some (f xy.1 xy.2) :=
      R.truncProto_eval_of_le hcomp k r xy.1 xy.2 hmem.2
    exact DetCommProtocol.monoRectsOn_covers P A B hAgree xy.1 xy.2 (f xy.1 xy.2) hprod.1 hprod.2 hev
  have hsum_ge : S_good.card ≤ (L.map fun rect => rect.rows.card * rect.cols.card).sum :=
    finset_card_le_sum_monoRects S_good L hcov
  have hlen : L.length ≤ 2 ^ k :=
    le_trans (DetCommProtocol.monoRectsOn_length_le P A B hAgree)
      (Nat.pow_le_pow_right (by decide) (R.truncProto_ccCost_le k r))
  have hAB_pos : 0 < A.card * B.card := Nat.mul_pos (Finset.card_pos.mpr hAne) (Finset.card_pos.mpr hBne)
  have hex : ∃ rect ∈ L, A.card * B.card ≤ 2 ^ (k + 1) * (rect.rows.card * rect.cols.card) := by
    by_contra hlt
    push Not at hlt
    have hLne : L ≠ [] := by
      intro hnil
      simp only [L, hnil, List.map_nil, List.sum_nil] at hsum_ge
      omega
    have hsum_lt := sum_map_mul_lt_of_forall_lt (2 ^ (k + 1)) (A.card * B.card) L
      (fun rect => rect.rows.card * rect.cols.card) hLne hlt
    have hleft : 2 ^ k * (A.card * B.card) ≤
        2 ^ (k + 1) * (L.map fun rect => rect.rows.card * rect.cols.card).sum := by
      calc 2 ^ k * (A.card * B.card)
          ≤ 2 ^ k * (2 * S_good.card) := Nat.mul_le_mul_left _ hSgood
        _ = 2 ^ (k + 1) * S_good.card := by rw [Nat.pow_succ]; ring
        _ ≤ 2 ^ (k + 1) * (L.map fun rect => rect.rows.card * rect.cols.card).sum :=
            Nat.mul_le_mul_left _ hsum_ge
    have hright : L.length * (A.card * B.card) ≤ 2 ^ k * (A.card * B.card) :=
      Nat.mul_le_mul_right _ hlen
    omega
  obtain ⟨rect, hrectL, hdens⟩ := hex
  obtain ⟨hsubA, hsubB⟩ := DetCommProtocol.monoRectsOn_sub P A B hAgree rect hrectL
  have hrc_pos : 0 < rect.rows.card * rect.cols.card := by
    by_contra h0
    have heq0 : rect.rows.card * rect.cols.card = 0 := by omega
    rw [heq0, Nat.mul_zero] at hdens
    omega
  have hr_pos : 0 < rect.rows.card := Nat.pos_of_mul_pos_right hrc_pos
  have hc_pos : 0 < rect.cols.card := Nat.pos_of_mul_pos_left hrc_pos
  exact ⟨rect, hsubA, hsubB, Finset.card_pos.mp hr_pos, Finset.card_pos.mp hc_pos, hdens⟩

/-- **Corollary 2.2 (`DHP22`):** For `2 ≤ matRankQ f`, Nisan–Wigderson rank-halving applied to
`pubZeroError_rectDensity` yields a deterministic protocol `P` computing `f` with
`P.ccCost * q ≤ 4 * p * L + 10 * L ^ 2 * q`, where `L = Nat.clog 2 (matRankQ f)`. -/
theorem cor_2_2_nw95_bound {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (hr2 : 2 ≤ matRankQ f)
    (R : PubZeroErrorProto X Y Bool) (hcomp : R.ComputesFn f)
    {p q : Nat} (hcost : R.HasExpectedCostLe p q) :
    ∃ P : DetCommProtocol X Y Bool, P.ComputesFn f ∧
      P.ccCost * q ≤ 4 * p * Nat.clog 2 (matRankQ f) + 10 * (Nat.clog 2 (matRankQ f)) ^ 2 * q := by
  let r := matRankQ f
  let L := Nat.clog 2 r
  let k := (2 * p) / q
  obtain ⟨P, hPf, hPcc⟩ :=
    nisan_wigderson_protocol_of_rect_density (pubZeroError_rectDensity f R hcomp hcost)
  have hL1 : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hLsq : L ≤ L ^ 2 := by simpa [pow_two] using Nat.le_mul_self L
  have hclog : Nat.clog 2 (2 * r + 2) ≤ L + 2 := by
    apply Nat.clog_le_of_le_pow
    have hrL : r ≤ 2 ^ L := Nat.le_pow_clog (by decide) r
    have h2 : 2 ≤ 2 ^ L := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hL1)
    have h4 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [Nat.pow_add]; ring
    omega
  have hcc_quad : P.ccCost ≤ 2 * L * k + 10 * L ^ 2 := by
    change P.ccCost ≤ 2 * L * (k + 1 + Nat.clog 2 (2 * r + 2)) + 2 at hPcc
    have h1 : 2 * L * (k + 1 + Nat.clog 2 (2 * r + 2)) + 2 ≤ 2 * L * (k + 1 + (L + 2)) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hclog _)) 2
    have h2 : 2 * L * (k + 1 + (L + 2)) + 2 = 2 * L * k + (2 * L ^ 2 + 6 * L + 2) := by ring
    have h1sq : 1 ≤ L ^ 2 := le_trans hL1 hLsq
    have h3 : 2 * L ^ 2 + 6 * L + 2 ≤ 10 * L ^ 2 := by nlinarith
    omega
  have hkq : k * q ≤ 2 * p := Nat.div_mul_le_self (2 * p) q
  have hmul_q : P.ccCost * q ≤ 2 * L * (k * q) + 10 * L ^ 2 * q := by
    have := Nat.mul_le_mul_right q hcc_quad
    nlinarith
  have hmain : P.ccCost * q ≤ 4 * p * L + 10 * L ^ 2 * q := by nlinarith
  exact ⟨P, hPf, hmain⟩

/-! ## Section 3: Lemma 2.3 (Greedy Zero-Error Coin Reduction & AUY83) -/

private theorem greedy_cover_coins {X Y : Type} (R : PubZeroErrorProto X Y Bool)
    {p q : Nat} (hcost : R.HasExpectedCostLe p q) :
    ∀ (t : Nat) (U : Finset (X × Y)), U.card < 2 ^ t →
      ∃ rs : List (Fin R.coins), rs.length ≤ t ∧
        ∀ xy ∈ U, ∃ r ∈ rs, (R.proto r).pathCost xy.1 xy.2 ≤ (2 * p) / q
  | 0, U, hcard => by
      have h0 : U.card = 0 := by omega
      rw [Finset.card_eq_zero] at h0
      exact ⟨[], Nat.le_refl 0, fun xy hxy => absurd (h0 ▸ hxy) (Finset.notMem_empty _)⟩
  | t + 1, U, hcard => by
      let k := (2 * p) / q
      obtain ⟨r, hr⟩ := markov_good_pairs R hcost U
      let U_good := U.filter fun xy => (R.proto r).pathCost xy.1 xy.2 ≤ 2 * p / q
      let U_bad := U.filter fun xy => ¬ ((R.proto r).pathCost xy.1 xy.2 ≤ 2 * p / q)
      have hsplit : U_good.card + U_bad.card = U.card :=
        card_filter_add_neg U (fun xy => (R.proto r).pathCost xy.1 xy.2 ≤ 2 * p / q)
      have hbad_lt : U_bad.card < 2 ^ t := by
        change U.card ≤ 2 * U_good.card at hr
        rw [Nat.pow_succ, Nat.mul_comm] at hcard
        omega
      obtain ⟨rs, hrs_len, hrs_cov⟩ := greedy_cover_coins R hcost t U_bad hbad_lt
      refine ⟨r :: rs, Nat.succ_le_succ hrs_len, fun xy hxy => ?_⟩
      by_cases hok : (R.proto r).pathCost xy.1 xy.2 ≤ 2 * p / q
      · exact ⟨r, List.mem_cons_self, hok⟩
      · obtain ⟨r', hr', hok'⟩ := hrs_cov xy (Finset.mem_filter.mpr ⟨hxy, hok⟩)
        exact ⟨r', List.mem_cons_of_mem _ hr', hok'⟩

/-- **Lemma 2.3 (`DHP22`):** Selecting `ell := Nat.clog 2 (Fintype.card X * Fintype.card Y + 1)`
coins greedily via Markov averaging yields a monochromatic cover of size at most
`ell * 2 ^ ((2 * p) / q)` and hence, via `aho_ullman_yannakakis_collapse`, a deterministic
protocol of depth at most `(k + Nat.clog 2 ell + 1) * (k + Nat.clog 2 ell + 2)`. -/
theorem lem_2_3_newman_zero_error {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (R : PubZeroErrorProto X Y Bool) (hcomp : R.ComputesFn f)
    {p q : Nat} (hcost : R.HasExpectedCostLe p q) :
    ∃ P : DetCommProtocol X Y Bool, P.ComputesFn f ∧
      P.ccCost ≤ ((2 * p) / q + Nat.clog 2 (Nat.clog 2 (Fintype.card X * Fintype.card Y + 1)) + 1) *
        ((2 * p) / q + Nat.clog 2 (Nat.clog 2 (Fintype.card X * Fintype.card Y + 1)) + 2) := by
  let k := (2 * p) / q
  let ell := Nat.clog 2 (Fintype.card X * Fintype.card Y + 1)
  have hlt : (Finset.univ : Finset (X × Y)).card < 2 ^ ell := by
    have hle : Fintype.card X * Fintype.card Y + 1 ≤ 2 ^ ell := Nat.le_pow_clog (by decide) _
    rw [Finset.card_univ, Fintype.card_prod]
    omega
  obtain ⟨rs, hrs_len, hrs_cov⟩ := greedy_cover_coins R hcost ell Finset.univ hlt
  let rects := rs.flatMap fun r =>
    (R.truncProto k r).monoRectsOn Finset.univ Finset.univ
      (R.truncProto_agreesOnSome hcomp k r Finset.univ Finset.univ)
  have hcov : ∀ x y, ∃ rect ∈ rects, x ∈ rect.rows ∧ y ∈ rect.cols := by
    intro x y
    obtain ⟨r, hr, hle⟩ := hrs_cov (x, y) (Finset.mem_univ _)
    have hev := R.truncProto_eval_of_le hcomp k r x y hle
    obtain ⟨rect, hrect, hxR, hyR⟩ :=
      DetCommProtocol.monoRectsOn_covers (R.truncProto k r) Finset.univ Finset.univ
        (R.truncProto_agreesOnSome hcomp k r Finset.univ Finset.univ) x y (f x y)
        (Finset.mem_univ x) (Finset.mem_univ y) hev
    exact ⟨rect, List.mem_flatMap.mpr ⟨r, hr, hrect⟩, hxR, hyR⟩
  let C : MonoRectCover X Y f := ⟨rects, hcov⟩
  have hrects_len : C.rects.length ≤ rs.length * 2 ^ k := by
    change rects.length ≤ rs.length * 2 ^ k
    rw [List.length_flatMap]
    have hmap : ∀ r : Fin R.coins,
        ((R.truncProto k r).monoRectsOn Finset.univ Finset.univ
          (R.truncProto_agreesOnSome hcomp k r Finset.univ Finset.univ)).length ≤ 2 ^ k := fun r =>
      le_trans (DetCommProtocol.monoRectsOn_length_le _ _ _ _)
        (Nat.pow_le_pow_right (by decide) (R.truncProto_ccCost_le k r))
    clear hlt hrs_len hrs_cov C rects hcov
    induction rs with
    | nil => simp
    | cons r rs' ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
        rw [Nat.add_comm _ (2 ^ k)]
        exact Nat.add_le_add (hmap r) ih
  have hpow : C.rects.length ≤ 2 ^ (k + Nat.clog 2 ell) := by
    calc C.rects.length ≤ rs.length * 2 ^ k := hrects_len
      _ ≤ ell * 2 ^ k := Nat.mul_le_mul_right _ hrs_len
      _ ≤ 2 ^ Nat.clog 2 ell * 2 ^ k :=
          Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) ell)
      _ = 2 ^ (k + Nat.clog 2 ell) := by rw [Nat.add_comm, Nat.pow_add]
  exact ⟨auyProtocol C, aho_ullman_yannakakis_collapse C hpow⟩

/-! ## Section 4: Case Split and the DHP22 Quartic Lower Bound -/

private theorem four_mul_add4_sq_le_pow : ∀ b : Nat, 10 ≤ b → 4 * (b + 4) ^ 2 ≤ 2 ^ b
  | 0, h => by omega
  | b + 1, h => by
      by_cases hb : 10 ≤ b
      · have ih := four_mul_add4_sq_le_pow b hb
        calc 4 * ((b + 1) + 4) ^ 2 ≤ 2 * (4 * (b + 4) ^ 2) := by nlinarith
          _ ≤ 2 * 2 ^ b := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (b + 1) := by rw [Nat.pow_succ]; ring
      · have hb10 : b = 9 := by omega
        subst hb10
        decide

private theorem case_ii_log_ineq {L : Nat} (hL : 676 ≤ L) :
    4 * (Nat.clog 2 (2 * L + 1) + 2) ^ 2 ≤ L := by
  by_cases hsmall : L < 1024
  · have hclog : Nat.clog 2 (2 * L + 1) ≤ 11 :=
      Nat.clog_le_of_le_pow (by omega)
    have hsq : 4 * (Nat.clog 2 (2 * L + 1) + 2) ^ 2 ≤ 4 * (11 + 2) ^ 2 := by nlinarith
    omega
  · have h1024 : 1024 ≤ L := by omega
    let b := Nat.log 2 L
    have hb10 : 10 ≤ b := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 10 ≤ L)
    have hbl : 2 ^ b ≤ L := Nat.pow_log_le_self 2 (by omega)
    have hlt : L < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) L
    have hclog : Nat.clog 2 (2 * L + 1) ≤ b + 2 := by
      apply Nat.clog_le_of_le_pow
      have hpow2 : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by rw [Nat.pow_succ]; ring
      omega
    have hsq : 4 * (Nat.clog 2 (2 * L + 1) + 2) ^ 2 ≤ 4 * (b + 4) ^ 2 := by nlinarith
    exact le_trans hsq (le_trans (four_mul_add4_sq_le_pow b hb10) hbl)

private theorem sq_sum_le_two_mul_sq_add {a b : Nat} : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases le_total a b with h | h
  · have hb : b = a + (b - a) := (Nat.add_sub_cancel' h).symm
    rw [hb]; nlinarith
  · have ha : a = b + (a - b) := (Nat.add_sub_cancel' h).symm
    rw [ha]; nlinarith

/-- **Case I (`20 * L ^ 2 ≤ cc`):** Cancels `L` in Corollary 2.2 to obtain a quadratic (hence
quartic) bound `cc * q ^ 4 ≤ 16777216 * p ^ 4`. -/
theorem case_i_bound {cc L p q : Nat} (hL : 1 ≤ L) (hqp : q ≤ p) (hq : 0 < q)
    (hcor : cc * q ≤ 4 * p * L + 10 * L ^ 2 * q) (hcase : 20 * L ^ 2 ≤ cc) :
    cc * q ^ 4 ≤ 16777216 * p ^ 4 := by
  have h10 : 10 * L ^ 2 * q ≤ 4 * p * L := by
    have h20 : 20 * L ^ 2 * q ≤ cc * q := Nat.mul_le_mul_right q hcase
    nlinarith
  have hLq : L * (10 * L * q) ≤ L * (4 * p) := by
    calc L * (10 * L * q) = 10 * L ^ 2 * q := by ring
      _ ≤ 4 * p * L := h10
      _ = L * (4 * p) := by ring
  have h10Lq : 10 * L * q ≤ 4 * p := Nat.le_of_mul_le_mul_left hLq hL
  have hcc_q : cc * q ≤ 8 * p * L := by nlinarith
  have hcc_q2 : cc * q ^ 2 ≤ 32 * p ^ 2 := by
    have hLq4 : L * q ≤ 4 * p := by nlinarith
    calc cc * q ^ 2 = (cc * q) * q := by ring
      _ ≤ (8 * p * L) * q := Nat.mul_le_mul_right q hcc_q
      _ = 8 * p * (L * q) := by ring
      _ ≤ 8 * p * (4 * p) := Nat.mul_le_mul_left _ hLq4
      _ = 32 * p ^ 2 := by ring
  have hq2p2 : q ^ 2 ≤ p ^ 2 := by nlinarith
  calc cc * q ^ 4 = (cc * q ^ 2) * q ^ 2 := by ring
    _ ≤ (32 * p ^ 2) * p ^ 2 := Nat.mul_le_mul hcc_q2 hq2p2
    _ = 32 * p ^ 4 := by ring
    _ ≤ 16777216 * p ^ 4 := by omega

/-- **Case II (`cc < 20 * L ^ 2`):** Splits `L < 676` vs `L ≥ 676`; for `L ≥ 676`, restricts to
the `r × r` full-rank submatrix, applies Lemma 2.3 and Mehlhorn–Schmidt to show
`L ≤ 4 * ((2 * p) / q) ^ 2`, and concludes `cc * q ^ 4 ≤ 16777216 * p ^ 4`. -/
theorem case_ii_bound {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (_hr2 : 2 ≤ matRankQ f)
    (R : PubZeroErrorProto X Y Bool) (hcomp : R.ComputesFn f)
    {p q cc : Nat} (hcost : R.HasExpectedCostLe p q) (hqp : q ≤ p)
    (hcase : cc < 20 * (Nat.clog 2 (matRankQ f)) ^ 2) :
    cc * q ^ 4 ≤ 16777216 * p ^ 4 := by
  let r := matRankQ f
  let L := Nat.clog 2 r
  have hq : 0 < q := hcost.1
  by_cases hL : L < 676
  · have hcc_le : cc ≤ 9139520 := by
      have : L ^ 2 ≤ 676 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      change cc < 20 * L ^ 2 at hcase
      omega
    have hq4p4 : q ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hqp 4
    calc cc * q ^ 4 ≤ 9139520 * p ^ 4 := Nat.mul_le_mul hcc_le hq4p4
      _ ≤ 16777216 * p ^ 4 := by omega
  · have hL676 : 676 ≤ L := by omega
    obtain ⟨Rsub, Csub, hRc, hCc, hrank⟩ := exists_fullRank_square_submatrix f
    let f' : Rsub → Csub → Bool := fun x y => f x.1 y.1
    let R' := R.mapInputs (Subtype.val : Rsub → X) (Subtype.val : Csub → Y)
    have hcomp' := R.mapInputs_computesFn (Subtype.val : Rsub → X) (Subtype.val : Csub → Y) hcomp
    have hcost' := R.mapInputs_hasExpectedCostLe (Subtype.val : Rsub → X) (Subtype.val : Csub → Y) hcost
    obtain ⟨P_auy, hPauy_comp, hPauy_cc⟩ := lem_2_3_newman_zero_error f' R' hcomp' hcost'
    have hrank_f' : matRankQ f' = r := by
      change ((boolMatrixQ (fun (x : Rsub) (y : Csub) => f x.1 y.1))).rank = matRankQ f
      rw [← hrank]
      rfl
    have hms : L ≤ P_auy.ccCost := by
      have := mehlhorn_schmidt_clog2_rank_le_ccCost P_auy hPauy_comp
      simpa [hrank_f'] using this
    let k := (2 * p) / q
    let ell := Nat.clog 2 (Fintype.card Rsub * Fintype.card Csub + 1)
    have hell : ell ≤ 2 * L + 1 := by
      apply Nat.clog_le_of_le_pow
      have hcardR : Fintype.card Rsub = r := by simpa using hRc
      have hcardC : Fintype.card Csub = r := by simpa using hCc
      have hrL : r ≤ 2 ^ L := Nat.le_pow_clog (by decide) r
      rw [hcardR, hcardC]
      have hsq : r * r ≤ 2 ^ (2 * L) := by
        rw [Nat.two_mul, Nat.pow_add]
        exact Nat.mul_le_mul hrL hrL
      have hpow_pos : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega
    have hclog_ell : Nat.clog 2 ell ≤ Nat.clog 2 (2 * L + 1) := Nat.clog_mono_right 2 hell
    let cL := Nat.clog 2 (2 * L + 1)
    have hL_le_sq : L ≤ (k + (cL + 2)) ^ 2 := by
      have h1 : k + Nat.clog 2 ell + 2 ≤ k + (cL + 2) := by omega
      have hPauy_sq : P_auy.ccCost ≤ (k + Nat.clog 2 ell + 2) ^ 2 := by
        change P_auy.ccCost ≤ (k + Nat.clog 2 ell + 1) * (k + Nat.clog 2 ell + 2) at hPauy_cc
        calc P_auy.ccCost ≤ (k + Nat.clog 2 ell + 1) * (k + Nat.clog 2 ell + 2) := hPauy_cc
          _ ≤ (k + Nat.clog 2 ell + 2) * (k + Nat.clog 2 ell + 2) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (k + Nat.clog 2 ell + 2) ^ 2 := by ring
      exact le_trans hms (le_trans hPauy_sq (Nat.pow_le_pow_left h1 2))
    have hL_split : L ≤ 2 * k ^ 2 + 2 * (cL + 2) ^ 2 :=
      le_trans hL_le_sq sq_sum_le_two_mul_sq_add
    have h4cL : 4 * (cL + 2) ^ 2 ≤ L := case_ii_log_ineq hL676
    have hL_le_4k2 : L ≤ 4 * k ^ 2 := by omega
    have hkq : k * q ≤ 2 * p := Nat.div_mul_le_self (2 * p) q
    have hLq2 : L * q ^ 2 ≤ 16 * p ^ 2 := by
      calc L * q ^ 2 ≤ (4 * k ^ 2) * q ^ 2 := Nat.mul_le_mul_right _ hL_le_4k2
        _ = 4 * (k * q) ^ 2 := by ring
        _ ≤ 4 * (2 * p) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hkq 2)
        _ = 16 * p ^ 2 := by ring
    have hL2q4 : L ^ 2 * q ^ 4 ≤ 256 * p ^ 4 := by
      have := Nat.pow_le_pow_left hLq2 2
      nlinarith
    have hcc_lt : cc ≤ 20 * L ^ 2 := Nat.le_of_lt hcase
    calc cc * q ^ 4 ≤ (20 * L ^ 2) * q ^ 4 := Nat.mul_le_mul_right _ hcc_lt
      _ = 20 * (L ^ 2 * q ^ 4) := by ring
      _ ≤ 20 * (256 * p ^ 4) := Nat.mul_le_mul_left 20 hL2q4
      _ = 5120 * p ^ 4 := by ring
      _ ≤ 16777216 * p ^ 4 := by omega

/-- **DHP22 Constructive Quartic Theorem:** Every Boolean function `f : X → Y → Bool` computed by
a public-coin zero-error randomized protocol of expected cost at most `p / q` (`0 < q`) admits a
deterministic protocol `P` with `P.ccCost * q ^ 4 ≤ 16777216 * p ^ 4`. -/
theorem dhp22_det_protocol_quartic_bound {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool)
    (R : PubZeroErrorProto X Y Bool) (hcomp : R.ComputesFn f)
    {p q : Nat} (hcost : R.HasExpectedCostLe p q) :
    ∃ P : DetCommProtocol X Y Bool, P.ComputesFn f ∧ P.ccCost * q ^ 4 ≤ 16777216 * p ^ 4 := by
  by_cases hEmpty : IsEmpty X ∨ IsEmpty Y
  · obtain ⟨P, hP, h0⟩ := detProto_of_isEmpty hEmpty f
    exact ⟨P, hP, by rw [h0, Nat.zero_mul]; exact Nat.zero_le _⟩
  · have : Nonempty X := not_isEmpty_iff.mp (fun hx => hEmpty (Or.inl hx))
    have : Nonempty Y := not_isEmpty_iff.mp (fun hy => hEmpty (Or.inr hy))
    by_cases hconst : ∀ x₀ y₀ x₁ y₁, f x₀ y₀ = f x₁ y₁
    · obtain ⟨P, hP, h0⟩ := detProto_of_const f hconst
      exact ⟨P, hP, by rw [h0, Nat.zero_mul]; exact Nat.zero_le _⟩
    · have hnc : ∃ x₀ y₀ x₁ y₁, f x₀ y₀ ≠ f x₁ y₁ := by
        by_contra h
        push Not at h
        exact hconst h
      have hqp : q ≤ p := nonconst_pubZeroErr_ge_one f hnc R hcomp hcost
      by_cases hr2 : 2 ≤ matRankQ f
      · obtain ⟨P, hP, hcor⟩ := cor_2_2_nw95_bound f hr2 R hcomp hcost
        let L := Nat.clog 2 (matRankQ f)
        have hL1 : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
        by_cases hcase : 20 * L ^ 2 ≤ P.ccCost
        · exact ⟨P, hP, case_i_bound hL1 hqp hcost.1 hcor hcase⟩
        · have hlt : P.ccCost < 20 * L ^ 2 := Nat.lt_of_not_le hcase
          exact ⟨P, hP, case_ii_bound f hr2 R hcomp hcost hqp hlt⟩
      · obtain ⟨P, hP, hle2⟩ := rank_le_one_det_protocol f (by omega)
        have hq4p4 : q ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hqp 4
        refine ⟨P, hP, ?_⟩
        calc P.ccCost * q ^ 4 ≤ 2 * p ^ 4 := Nat.mul_le_mul hle2 hq4p4
          _ ≤ 16777216 * p ^ 4 := by omega

/-- **DHP22 Quartic Lower Bound (`D(f) * q ^ 4 ≤ 16777216 * p ^ 4`):** Any deterministic lower
bound `d` on `f` (`∀ P, P.ComputesFn f → d ≤ P.ccCost`) satisfies `d * q ^ 4 ≤ 16777216 * p ^ 4`
whenever `R_0^{pub}(f) ≤ p / q`. -/
theorem dhp22_quartic_lower_bound {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool)
    (d : Nat) (hd : ∀ P : DetCommProtocol X Y Bool, P.ComputesFn f → d ≤ P.ccCost)
    (R : PubZeroErrorProto X Y Bool) (hcomp : R.ComputesFn f)
    {p q : Nat} (hcost : R.HasExpectedCostLe p q) :
    d * q ^ 4 ≤ 16777216 * p ^ 4 := by
  obtain ⟨P, hP, hbound⟩ := dhp22_det_protocol_quartic_bound f R hcomp hcost
  exact le_trans (Nat.mul_le_mul_right _ (hd P hP)) hbound

end PNP.DHP22PubZeroErrorTheorem
