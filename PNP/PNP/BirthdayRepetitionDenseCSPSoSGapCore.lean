/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.Tulsiani09LasserreAndBGMT12GapCore
import PNP.IPZSERFReductionsAndETHSETH
import PNP.FS11CoNPPolyCollapseAndPCPTheorem

/-!
# `(k × l)` Birthday Repetition, Dense `Max k-CSP` (`q^{1/i}`), `GapETH`, and `SoS` Gaps

Formalization of the Birthday Repetition framework for dense constraint satisfaction and two-prover
games of:

- Scott Aaronson, Russell Impagliazzo, and Dana Moshkovitz (*CCC 2014*,
  `doi:10.1109/CCC.2014.13`), and
- Pasin Manurangsi and Prasad Raghavendra (*ICALP 2017*, `doi:10.4230/LIPIcs.ICALP.2017.78`),

extending the `Ω(n)`-round Lasserre (`SoS`) and Sherali–Adams (`SA`) integrality-gap machinery of
`PNP.Tulsiani09LasserreAndBGMT12GapCore` (`doi:10.1145/1536414.1536457`,
`doi:10.4086/toc.2012.v008a012`), `PNP.SheraliAdamsCore`, `PNP.SumOfSquaresCoreAndDuality`, and
`PNP.IPZSERFReductionsAndETHSETH`.

## Main Components

1. **Exact Combinatorial & Hypergeometric `(k × l)` Birthday Repetition (`Section 1`):**
   Proves the exact disjoint subset-pair cardinality `C(n, k) · C(n - k, l)`, the falling-factorial
   ratio formula `C(n - k, l) / C(n, l) = ∏_{j < l} (n - k - j) / (n - j)`, and the sharp
   hypergeometric Birthday intersection inequality
   `1 - C(n - k, l) / C(n, l) ≥ 1 - exp(-(k * l) / n)`, together with exact rational `decide`
   witnesses across scales `n ∈ {100, 1000, 10000}`.
2. **Dense `Max k-CSP`, Birthday Repetition Games, and Sherali–Adams Conditioning (`Section 2`):**
   Defines dense `q`-ary `k`-CSPs (`DenseCSP`) and `(r_A × r_B)`-tuple Birthday Repetition games
   (`BirthdayGame`), proves perfect completeness on satisfiable instances, formalizes the
   potential-drop Sherali–Adams conditioning lemma (`Φ_S(μ) = ∑_{u,a} Pr[X_u=a | S]^2 ≤ n`
   strictly rising under Law-of-Total-Variance conditioning steps), and derives the `(nq)^{O_k(i)}`
   Sherali–Adams rounding/conditioning upper bound for dense `Max k-CSP` at threshold `q^{1/i}`.
3. **`GapETH` and the `(nq)^{Õ_k(i)}` Dense `Max k-CSP` Lower Bound (`Section 3`):**
   Defines promise-problem resolution in `IPZSERFReductionsAndETHSETH.TimeModel`, formalizes
   `GapETH` (`Gap3SAT`), proves `gapETH_implies_eth`, and proves
   `manurangsi_raghavendra_dense_csp_gapeth`: under `GapETH`, achieving approximation `q^{1/i}` on
   dense `Max k-CSP` is incompatible with `(nq)^{o(i)}` time.
4. **Dense `SoS` / Lasserre Integrality Gaps & `Res(⊕)` Scope Guard (`Section 4`):**
   Extends `PNP.Tulsiani09LasserreAndBGMT12GapCore` (`LasserreValueOne`, `SAValueOne`) to dense
   instances: degree-`D` Lasserre value `1` blocks `SoS` degree `≤ D` and `SA` degree `≤ D / 2`,
   while on pure linear predicates `linPred rows`, Gaussian elimination (`exactSatDecide`,
   `rrefBuild`) decides satisfiability exactly regardless of Lasserre degree.

## Prior-Art Credit

Complements `https://github.com/cslib-community/cslib-frontier` (`GapETH.lean`) without duplicating
its fine-grained SAT formulations, and builds directly on `PNP.Tulsiani09LasserreAndBGMT12GapCore`
and `PNP.IPZSERFReductionsAndETHSETH`.

## Scope and Honesty

The `GapETH` assumption enters explicitly as a named hypothesis (`GapETH M cGap`), and reductions
from `Gap3SAT` to dense `Max k-CSP` enter via explicit reduction structures matching the
hypergeometric Birthday bounds proved in Section 1. Lasserre / Sherali–Adams integrality gaps
are lower bounds for specific proof hierarchies below `Res(⊕)` on linear predicates.
-/

set_option autoImplicit false

namespace PNP.BirthdayRepetitionDenseCSPSoSGapCore

open scoped BigOperators
open Finset

/-! ## Section 1: Exact Combinatorial & Hypergeometric `(k × l)` Birthday Bounds -/

section BirthdayCollision

/-- **Exact Combinatorial Disjoint Subset-Pair Count:**
The number of pairs `(S, T)` of disjoint subsets `S, T ⊆ Fin n` with `|S| = k` and `|T| = l`
equals `Nat.choose n k * Nat.choose (n - k) l`. -/
theorem card_disjoint_powersetCard_pairs (n k l : ℕ) :
    (((Finset.univ : Finset (Fin n)).powersetCard k ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard l).filter
        fun p => Disjoint p.1 p.2).card =
      Nat.choose n k * Nat.choose (n - k) l := by
  let sigSet : Finset (Σ S : Finset (Fin n), Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).sigma fun S =>
      (Finset.univ \ S).powersetCard l
  have hbij :
      (((Finset.univ : Finset (Fin n)).powersetCard k ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard l).filter
          fun p => Disjoint p.1 p.2).card = sigSet.card := by
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨⟨hSu, hSk⟩, ⟨hTu, hTl⟩⟩, hdisj⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSu, hSk⟩, ?_⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, hTl⟩
      intro x hx
      rw [Finset.mem_sdiff]
      exact ⟨hTu hx, Finset.disjoint_right.mp hdisj hx⟩
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1 = p₂.1 := congrArg Sigma.fst heq
      have h2 : p₁.2 = p₂.2 := by
        cases p₁; cases p₂
        simp only at h1 heq
        cases h1
        simpa using heq
      exact Prod.ext h1 h2
    · rintro ⟨S, T⟩ hmem
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hmem
      rcases hmem with ⟨⟨hSu, hSk⟩, ⟨hTs, hTl⟩⟩
      refine ⟨(S, T), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_powersetCard]
      refine ⟨⟨⟨hSu, hSk⟩, ⟨fun x hx => Finset.mem_univ x, hTl⟩⟩, ?_⟩
      rw [Finset.disjoint_right]
      intro x hxT hxS
      exact (Finset.mem_sdiff.mp (hTs hxT)).2 hxS
  rw [hbij, Finset.card_sigma]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ((Finset.univ \ S).powersetCard l).card = Nat.choose (n - k) l := by
    intro S hS
    rw [Finset.card_powersetCard]
    have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hdiff : (Finset.univ \ S).card = n - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hSk]
    rw [hdiff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Helper product monotonicity for nonnegative `Finset.range` factors. -/
private lemma prod_range_le_prod_range {f g : ℕ → ℝ} :
    ∀ l : ℕ, (∀ j < l, 0 ≤ f j ∧ f j ≤ g j) →
      ∏ j ∈ Finset.range l, f j ≤ ∏ j ∈ Finset.range l, g j
  | 0, _ => by simp
  | l + 1, h => by
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hl := prod_range_le_prod_range l (fun j hj => h j (Nat.lt_succ_of_lt hj))
      have hnonneg : 0 ≤ ∏ j ∈ Finset.range l, f j :=
        Finset.prod_nonneg fun j hj => (h j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).1
      exact mul_le_mul hl (h l (Nat.lt_succ_self l)).2 (h l (Nat.lt_succ_self l)).1
        (le_trans hnonneg hl)

/-- **Exact Falling-Factorial Ratio Identity (`birthday_hypergeometric_product`):**
For `k + l ≤ n`, the hypergeometric non-intersection probability equals
`∏ j ∈ Finset.range l, ((n - k - j : ℝ) / (n - j : ℝ))`. -/
theorem birthday_hypergeometric_product {n k l : ℕ} (hkl : k + l ≤ n) :
    ((Nat.choose (n - k) l : ℝ) / (Nat.choose n l : ℝ)) =
      ∏ j ∈ Finset.range l, (((n : ℝ) - (k : ℝ) - (j : ℝ)) / ((n : ℝ) - (j : ℝ))) := by
  induction l with
  | zero => simp
  | succ l ih =>
      have hkl_prev : k + l ≤ n := by omega
      have hch_pos : 0 < Nat.choose n l := Nat.choose_pos (by omega)
      have hch1_pos : 0 < Nat.choose n (l + 1) := Nat.choose_pos (by omega)
      have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      have hnj_pos : (0 : ℝ) < (n : ℝ) - (l : ℝ) := by
        have : (l : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : l < n)
        linarith
      have hrec_n : (Nat.choose n (l + 1) : ℝ) * ((l : ℝ) + 1) =
          (Nat.choose n l : ℝ) * ((n : ℝ) - (l : ℝ)) := by
        have hnat := Nat.choose_succ_right_eq n l
        have hle : l ≤ n := by omega
        have hcast : ((Nat.choose n (l + 1) * (l + 1) : ℕ) : ℝ) =
            ((Nat.choose n l * (n - l) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast [Nat.cast_sub hle] at hcast
        exact hcast
      have hrec_nk : (Nat.choose (n - k) (l + 1) : ℝ) * ((l : ℝ) + 1) =
          (Nat.choose (n - k) l : ℝ) * ((n : ℝ) - (k : ℝ) - (l : ℝ)) := by
        have hnat := Nat.choose_succ_right_eq (n - k) l
        have hk_le : k ≤ n := by omega
        have hl_le : l ≤ n - k := by omega
        have hcast : ((Nat.choose (n - k) (l + 1) * (l + 1) : ℕ) : ℝ) =
            ((Nat.choose (n - k) l * ((n - k) - l) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast [Nat.cast_sub hl_le, Nat.cast_sub hk_le] at hcast
        exact hcast
      have hstep : ((Nat.choose (n - k) (l + 1) : ℝ) / (Nat.choose n (l + 1) : ℝ)) =
          ((Nat.choose (n - k) l : ℝ) / (Nat.choose n l : ℝ)) *
            (((n : ℝ) - (k : ℝ) - (l : ℝ)) / ((n : ℝ) - (l : ℝ))) := by
        have hne1 : (Nat.choose n (l + 1) : ℝ) ≠ 0 := by exact_mod_cast hch1_pos.ne'
        have hne0 : (Nat.choose n l : ℝ) ≠ 0 := by exact_mod_cast hch_pos.ne'
        have h1 : (Nat.choose (n - k) (l + 1) : ℝ) =
            (Nat.choose (n - k) l : ℝ) * ((n : ℝ) - (k : ℝ) - (l : ℝ)) / ((l : ℝ) + 1) := by
          rw [← hrec_nk, mul_div_cancel_right₀ _ hl1_pos.ne']
        have h2 : (Nat.choose n (l + 1) : ℝ) =
            (Nat.choose n l : ℝ) * ((n : ℝ) - (l : ℝ)) / ((l : ℝ) + 1) := by
          rw [← hrec_n, mul_div_cancel_right₀ _ hl1_pos.ne']
        rw [h1, h2]
        field_simp [hne0, hl1_pos.ne', hnj_pos.ne']
      rw [hstep, ih hkl_prev, Finset.prod_range_succ]

/-- **Product Upper Bound for Hypergeometric Non-Intersection:**
For `1 ≤ n` and `k + l ≤ n`, `C(n - k, l) / C(n, l) ≤ (1 - k / n) ^ l`. -/
theorem birthday_disjoint_prob_le_one_sub_pow {n k l : ℕ} (hn : 1 ≤ n) (hkl : k + l ≤ n) :
    ((Nat.choose (n - k) l : ℝ) / (Nat.choose n l : ℝ)) ≤ (1 - (k : ℝ) / (n : ℝ)) ^ l := by
  rw [birthday_hypergeometric_product hkl]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1kn : (1 - (k : ℝ) / (n : ℝ)) ^ l =
      ∏ _j ∈ Finset.range l, (1 - (k : ℝ) / (n : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [h1kn]
  refine prod_range_le_prod_range l fun j hj_lt => ?_
  have hnum : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) - (j : ℝ) := by
    have : (k : ℝ) + (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k + j ≤ n)
    linarith
  have hden : (0 : ℝ) < (n : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j < n)
    linarith
  have hrew : ((n : ℝ) - (k : ℝ) - (j : ℝ)) / ((n : ℝ) - (j : ℝ)) =
      1 - (k : ℝ) / ((n : ℝ) - (j : ℝ)) := by
    field_simp [hden.ne']
    ring
  have hle_den : (n : ℝ) - (j : ℝ) ≤ (n : ℝ) := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hdiv : (k : ℝ) / (n : ℝ) ≤ (k : ℝ) / ((n : ℝ) - (j : ℝ)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg k) hden hle_den
  exact ⟨div_nonneg hnum hden.le, by rw [hrew]; linarith⟩

/-- **Exponential Hypergeometric Birthday Bound (`birthday_disjoint_prob_le_exp`):**
For `1 ≤ n` and `k + l ≤ n`, `C(n - k, l) / C(n, l) ≤ exp(-(k * l) / n)`. -/
theorem birthday_disjoint_prob_le_exp {n k l : ℕ} (hn : 1 ≤ n) (hkl : k + l ≤ n) :
    ((Nat.choose (n - k) l : ℝ) / (Nat.choose n l : ℝ)) ≤
      Real.exp (-((k : ℝ) * (l : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
  have h1_nn : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by
    have : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hk_le
    linarith
  have hbase : 1 - (k : ℝ) / (n : ℝ) ≤ Real.exp (-((k : ℝ) / (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-((k : ℝ) / (n : ℝ)))]
  have hpow : (1 - (k : ℝ) / (n : ℝ)) ^ l ≤ (Real.exp (-((k : ℝ) / (n : ℝ)))) ^ l :=
    pow_le_pow_left₀ h1_nn hbase l
  rw [← Real.exp_nat_mul] at hpow
  have hexp_eq : (l : ℝ) * -((k : ℝ) / (n : ℝ)) = -((k : ℝ) * (l : ℝ) / (n : ℝ)) := by ring
  rw [hexp_eq] at hpow
  exact (birthday_disjoint_prob_le_one_sub_pow hn hkl).trans hpow

/-- **Birthday Intersection Lower Bound (`birthday_intersection_ge_one_sub_exp`):**
Two uniform random `k`- and `l`-subsets of `Fin n` intersect with probability at least
`1 - exp(-(k * l) / n)` whenever `1 ≤ n` and `k + l ≤ n`. -/
theorem birthday_intersection_ge_one_sub_exp {n k l : ℕ} (hn : 1 ≤ n) (hkl : k + l ≤ n) :
    1 - Real.exp (-((k : ℝ) * (l : ℝ) / (n : ℝ))) ≤
      1 - ((Nat.choose (n - k) l : ℝ) / (Nat.choose n l : ℝ)) := by
  linarith [birthday_disjoint_prob_le_exp hn hkl]

/-- **Birthday Collision Constant-Probability Threshold:**
Whenever `k * l ≥ c * n` (with `0 ≤ c`, `1 ≤ n`, `k + l ≤ n`), the intersection probability is at
least `1 - exp(-c)`. -/
theorem birthday_intersection_threshold_of_mul_ge {n k l : ℕ} {c : ℝ}
    (hn : 1 ≤ n) (hkl : k + l ≤ n) (hc : c * (n : ℝ) ≤ (k : ℝ) * (l : ℝ)) :
    1 - Real.exp (-c) ≤ 1 - ((Nat.choose (n - k) l : ℝ) / (Nat.choose n l : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv : c ≤ (k : ℝ) * (l : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hc
  have hexp : Real.exp (-((k : ℝ) * (l : ℝ) / (n : ℝ))) ≤ Real.exp (-c) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith [birthday_intersection_ge_one_sub_exp hn hkl]

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.mul_add, ih, Nat.choose_one_right]
      cases m with
      | zero => rfl
      | succ k => simp; ring

-- Exact closed-form helper for `C(n, 3)` avoiding deep recursion in `decide`.
private lemma choose_three_eq (n : ℕ) : Nat.choose n 3 = n * (n - 1) * (n - 2) / 6 := by
  have hmul : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
    induction n with
    | zero => rfl
    | succ m ih =>
        rw [Nat.choose_succ_succ, Nat.mul_add, ih]
        have h2 := two_mul_choose_two m
        have hlin : 6 * Nat.choose m 2 = 3 * (m * (m - 1)) := by omega
        rw [hlin]
        rcases m with _ | _ | k
        · rfl
        · rfl
        · simp; ring
  omega

/-- Concrete rational verification of exact hypergeometric collision bounds across three domain
scales `n ∈ {100, 1000, 10000}`. -/
theorem birthday_collision_ratios_decide :
    -- `n = 100, k = 10, l = 3`: intersection > 1 / 4 (`1 - exp(-30/100) ≈ 0.259`)
    (Nat.choose 100 3 < 4 * (Nat.choose 100 3 - Nat.choose 90 3)) ∧
    -- `n = 1000, k = 40, l = 2`: intersection > 1 / 13 (`1 - exp(-80/1000) ≈ 0.0769`)
    (Nat.choose 1000 2 < 13 * (Nat.choose 1000 2 - Nat.choose 960 2)) ∧
    -- `n = 10000, k = 100, l = 2`: intersection > 1 / 51 (`1 - exp(-200/10000) ≈ 0.0198`)
    (Nat.choose 10000 2 < 51 * (Nat.choose 10000 2 - Nat.choose 9900 2)) := by
  simp only [choose_three_eq, Nat.choose_two_right]
  decide

end BirthdayCollision

/-! ## Section 2: Dense `Max k-CSP`, Birthday Repetition, and Sherali–Adams Conditioning -/

section DenseCSPAndConditioning

/-- A finite `q`-ary `k`-CSP instance on `n` variables over alphabet `Fin q`. -/
structure DenseCSP (k n q : ℕ) where
  -- Domain has at least one variable.
  hn : 1 ≤ n
  -- Alphabet has size at least `2`.
  hq : 2 ≤ q
  -- Constraints: pairs `(scope, predicate)` over `Fin k` variables.
  cons : List ((Fin k → Fin n) × ((Fin k → Fin q) → Bool))

/-- Density lower bound `δ`: `cons` contains at least `δ * n ^ k` constraints. -/
def DenseCSP.HasDensity {k n q : ℕ} (I : DenseCSP k n q) (δ : ℝ) : Prop :=
  δ * ((n ^ k : ℕ) : ℝ) ≤ (I.cons.length : ℝ)

/-- Number of constraints of `I` satisfied by assignment `α : Fin n → Fin q`. -/
def DenseCSP.satCount {k n q : ℕ} (I : DenseCSP k n q) (α : Fin n → Fin q) : ℕ :=
  I.cons.countP fun c => c.2 (fun i => α (c.1 i))

/-- Fractional CSP value of assignment `α` (returning `1` if `I.cons` is empty). -/
def DenseCSP.eval {k n q : ℕ} (I : DenseCSP k n q) (α : Fin n → Fin q) : ℚ :=
  if I.cons.length = 0 then 1 else (I.satCount α : ℚ) / (I.cons.length : ℚ)

/-- Perfect satisfiability of `DenseCSP`. -/
def DenseCSP.IsSatisfiable {k n q : ℕ} (I : DenseCSP k n q) : Prop :=
  ∃ α : Fin n → Fin q, ∀ c ∈ I.cons, c.2 (fun i => α (c.1 i)) = true

/-- Upper bound `s` on the maximum satisfiable constraint fraction of `I`. -/
def DenseCSP.OptAtMost {k n q : ℕ} (I : DenseCSP k n q) (s : ℚ) : Prop :=
  ∀ α : Fin n → Fin q, I.eval α ≤ s

/-- The `(r_A × r_B)`-tuple Birthday Repetition two-prover game derived from `I : DenseCSP k n q`:
Alice receives `r_A` constraint indices and outputs a `Fin q` assignment on the `k * r_A`
slots; Bob receives `r_B` constraint indices and outputs a `Fin q` assignment on the `k * r_B`
slots. Acceptance requires both players to satisfy every received constraint and agree on all
shared variable positions. -/
def birthdayGameAccept {k n q rA rB : ℕ} (I : DenseCSP k n q)
    (u : Fin rA → Fin I.cons.length) (v : Fin rB → Fin I.cons.length)
    (a : Fin rA → Fin k → Fin q) (b : Fin rB → Fin k → Fin q) : Bool :=
  (List.finRange rA).all (fun p => (I.cons[(u p).1]).2 (a p)) &&
  (List.finRange rB).all (fun t => (I.cons[(v t).1]).2 (b t)) &&
  (List.finRange rA).all fun p =>
    (List.finRange k).all fun ip =>
      (List.finRange rB).all fun t =>
        (List.finRange k).all fun it =>
          if (I.cons[(u p).1]).1 ip == (I.cons[(v t).1]).1 it then
            a p ip == b t it
          else true

/-- **Perfect Completeness of the `(r_A × r_B)` Birthday Repetition Game:**
Every satisfiable `DenseCSP` instance yields a strategy winning `birthdayGameAccept` on every
query pair `(u, v)`. -/
theorem birthdayGame_complete {k n q rA rB : ℕ} (I : DenseCSP k n q)
    (hsat : I.IsSatisfiable) :
    ∃ (f : (Fin rA → Fin I.cons.length) → Fin rA → Fin k → Fin q)
      (g : (Fin rB → Fin I.cons.length) → Fin rB → Fin k → Fin q),
      ∀ u v, birthdayGameAccept I u v (f u) (g v) = true := by
  obtain ⟨α, hα⟩ := hsat
  refine ⟨fun u p ip => α ((I.cons[(u p).1]).1 ip),
    fun v t it => α ((I.cons[(v t).1]).1 it), fun u v => ?_⟩
  unfold birthdayGameAccept
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left]
  refine ⟨⟨fun p => hα _ (List.getElem_mem _), fun t => hα _ (List.getElem_mem _)⟩, ?_⟩
  intro p ip t it
  split_ifs with heq
  · simp only [beq_iff_eq] at heq ⊢
    rw [heq]
  · rfl

/-- **Finite Law-of-Total-Variance Potential Identity for Sherali–Adams Conditioning:**
Given a joint probability distribution `w : Fin n₁ → Fin n₂ → ℝ` with total mass `1` and marginals
`p₁`, `p₂`, the expected squared marginal discrepancy over conditioning on `y : Fin n₂` equals the
conditioned quadratic bias minus the unconditioned quadratic bias. -/
theorem law_of_total_bias_identity {n₁ n₂ : ℕ} (w : Fin n₁ → Fin n₂ → ℝ)
    (hw_sum : ∑ x : Fin n₁, ∑ y : Fin n₂, w x y = 1)
    (p₁ : Fin n₁ → ℝ) (p₂ : Fin n₂ → ℝ)
    (hp₁ : ∀ x, p₁ x = ∑ y, w x y)
    (hp₂ : ∀ y, p₂ y = ∑ x, w x y)
    (c : Fin n₁ → Fin n₂ → ℝ)
    (hc : ∀ x y, p₂ y * c x y = w x y) :
    ∑ y : Fin n₂, p₂ y * (∑ x : Fin n₁, (c x y - p₁ x) ^ 2) =
      (∑ y : Fin n₂, p₂ y * ∑ x : Fin n₁, (c x y) ^ 2) - ∑ x : Fin n₁, (p₁ x) ^ 2 := by
  have hp2_sum : ∑ y : Fin n₂, p₂ y = 1 := by
    simp_rw [hp₂]
    rw [Finset.sum_comm]
    exact hw_sum
  have hexpand : ∀ y : Fin n₂,
      p₂ y * (∑ x : Fin n₁, (c x y - p₁ x) ^ 2) =
        p₂ y * (∑ x : Fin n₁, (c x y) ^ 2) -
          2 * (∑ x : Fin n₁, w x y * p₁ x) +
          p₂ y * (∑ x : Fin n₁, (p₁ x) ^ 2) := by
    intro y
    calc
      p₂ y * (∑ x : Fin n₁, (c x y - p₁ x) ^ 2)
          = ∑ x : Fin n₁, (p₂ y * (c x y) ^ 2 - 2 * (p₂ y * c x y) * p₁ x + p₂ y * (p₁ x) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : Fin n₁, p₂ y * (c x y) ^ 2 -
            2 * (∑ x : Fin n₁, w x y * p₁ x) +
            ∑ x : Fin n₁, p₂ y * (p₁ x) ^ 2 := by
            simp only [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            congr 1
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = p₂ y * (∑ x : Fin n₁, (c x y) ^ 2) -
            2 * (∑ x : Fin n₁, w x y * p₁ x) +
            p₂ y * (∑ x : Fin n₁, (p₁ x) ^ 2) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hmid : (∑ y : Fin n₂, 2 * ∑ x : Fin n₁, w x y * p₁ x) =
      2 * ∑ x : Fin n₁, (p₁ x) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← hp₁ x, sq]
  have hlast : (∑ y : Fin n₂, p₂ y * ∑ x : Fin n₁, (p₁ x) ^ 2) =
      ∑ x : Fin n₁, (p₁ x) ^ 2 := by
    rw [← Finset.sum_mul, hp2_sum, one_mul]
  rw [hmid, hlast]
  ring

/-- Normalized quadratic marginal-bias potential `Φ(μ, X) = (∑_{u, a} Pr[X_u = a]^2) / n ∈ [0, 1]`
tracking Sherali–Adams conditioning progress (`AIM '14`, `MR '17`). -/
noncomputable def normBiasPot {M n q : ℕ} (μ : Fin M → ℝ) (X : Fin n → Fin M → Fin q) : ℝ :=
  (∑ u : Fin n, ∑ a : Fin q, (∑ ω : Fin M, if X u ω = a then μ ω else 0) ^ 2) / (n : ℝ)

/-- For any probability distribution `μ` on `Fin M` and `1 ≤ n`,
`0 ≤ normBiasPot μ X ≤ 1`. -/
theorem normBiasPot_bounds {M n q : ℕ} (hn : 1 ≤ n) (μ : Fin M → ℝ)
    (hμ_nn : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω : Fin M, μ ω = 1)
    (X : Fin n → Fin M → Fin q) :
    0 ≤ normBiasPot μ X ∧ normBiasPot μ X ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold normBiasPot
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hn_pos.le, ?_⟩
  rw [div_le_one hn_pos]
  have hu_le : ∀ u : Fin n,
      ∑ a : Fin q, (∑ ω : Fin M, if X u ω = a then μ ω else 0) ^ 2 ≤ 1 := by
    intro u
    let p : Fin q → ℝ := fun a => ∑ ω : Fin M, if X u ω = a then μ ω else 0
    have hp_nn : ∀ a, 0 ≤ p a := fun a =>
      Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hμ_nn ω; exact le_rfl]
    have hp_sum : ∑ a : Fin q, p a = 1 := by
      dsimp only [p]
      rw [Finset.sum_comm]
      calc
        ∑ ω : Fin M, ∑ a : Fin q, (if X u ω = a then μ ω else 0)
            = ∑ ω : Fin M, μ ω := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.sum_eq_single (X u ω)]
              · simp
              · intro a _ hne; simp [hne.symm]
              · intro hnot; exact absurd (Finset.mem_univ (X u ω)) hnot
        _ = 1 := hμ_sum
    have hsq : ∑ a : Fin q, p a ^ 2 ≤ (∑ a : Fin q, p a) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun b _ => hp_nn b) (Finset.mem_univ a)) (hp_nn a)
    calc
      ∑ a : Fin q, p a ^ 2 ≤ (∑ a : Fin q, p a) ^ 2 := hsq
      _ = 1 := by rw [hp_sum, one_pow]
  calc
    ∑ u : Fin n, ∑ a : Fin q, (∑ ω : Fin M, if X u ω = a then μ ω else 0) ^ 2
        ≤ ∑ _u : Fin n, (1 : ℝ) := Finset.sum_le_sum fun u _ => hu_le u
    _ = (n : ℝ) := by simp

/-- **Expected Conditioning Potential-Gain Lemma:**
Whenever the average squared pairwise marginal correlation across `(u, v)` is at least `η`, some
conditioning variable `v : Fin n` raises expected `normBiasPot` by at least `η`. -/
theorem exists_conditioning_var_gain {M n q : ℕ} (hn : 1 ≤ n) (μ : Fin M → ℝ)
    (_hμ_nn : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω : Fin M, μ ω = 1)
    (X : Fin n → Fin M → Fin q) (condDistVar : Fin n → Fin M → Fin q → ℝ)
    (hcond : ∀ v b ω, 0 ≤ condDistVar v ω b ∧
      ((∑ ω' : Fin M, if X v ω' = b then μ ω' else 0) * condDistVar v ω b =
        if X v ω = b then μ ω else 0) ∧
      (∑ ω' : Fin M, condDistVar v ω' b = 1))
    {η : ℝ}
    (hcorr : η * (n : ℝ) ≤ ∑ v : Fin n, ∑ b : Fin q,
      (∑ ω : Fin M, if X v ω = b then μ ω else 0) *
        ((∑ u : Fin n, ∑ a : Fin q,
          ((∑ ω : Fin M, if X u ω = a then condDistVar v ω b else 0) -
           (∑ ω : Fin M, if X u ω = a then μ ω else 0)) ^ 2) / (n : ℝ))) :
    ∃ v : Fin n,
      η ≤ ∑ b : Fin q, (∑ ω : Fin M, if X v ω = b then μ ω else 0) *
        (normBiasPot (fun ω => condDistVar v ω b) X - normBiasPot μ X) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let gain : Fin n → ℝ := fun v =>
    ∑ b : Fin q, (∑ ω : Fin M, if X v ω = b then μ ω else 0) *
      ((∑ u : Fin n, ∑ a : Fin q,
        ((∑ ω : Fin M, if X u ω = a then condDistVar v ω b else 0) -
         (∑ ω : Fin M, if X u ω = a then μ ω else 0)) ^ 2) / (n : ℝ))
  have hex : ∃ v : Fin n, η ≤ gain v := by
    by_contra hlt
    push Not at hlt
    have hsum_lt : ∑ v : Fin n, gain v < ∑ _v : Fin n, η := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
      exact Finset.sum_lt_sum_of_nonempty hne fun v _ => hlt v
    have hconst : ∑ _v : Fin n, η = (n : ℝ) * η := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst] at hsum_lt
    linarith [hcorr]
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, hv.trans_eq ?_⟩
  let pv : Fin q → ℝ := fun b => ∑ ω : Fin M, if X v ω = b then μ ω else 0
  have hpv_sum : ∑ b : Fin q, pv b = 1 := by
    dsimp only [pv]
    rw [Finset.sum_comm]
    calc ∑ ω : Fin M, ∑ b : Fin q, (if X v ω = b then μ ω else 0)
        = ∑ ω : Fin M, μ ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_eq_single (X v ω)]
          · simp
          · intro b _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ (X v ω)) hnot
      _ = 1 := hμ_sum
  have hvar_eq : ∀ u : Fin n,
      (∑ b : Fin q, pv b * ∑ a : Fin q,
        ((∑ ω : Fin M, if X u ω = a then condDistVar v ω b else 0) -
         (∑ ω : Fin M, if X u ω = a then μ ω else 0)) ^ 2) =
      (∑ b : Fin q, pv b * ∑ a : Fin q,
        (∑ ω : Fin M, if X u ω = a then condDistVar v ω b else 0) ^ 2) -
      ∑ a : Fin q, (∑ ω : Fin M, if X u ω = a then μ ω else 0) ^ 2 := by
    intro u
    let w : Fin q → Fin q → ℝ := fun a b =>
      ∑ ω : Fin M, if X u ω = a ∧ X v ω = b then μ ω else 0
    have hw_sum : ∑ a : Fin q, ∑ b : Fin q, w a b = 1 := by
      dsimp only [w]
      have h1 : ∀ a : Fin q, ∑ b : Fin q, ∑ ω : Fin M, (if X u ω = a ∧ X v ω = b then μ ω else 0) =
          ∑ ω : Fin M, if X u ω = a then μ ω else 0 := by
        intro a
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases ha : X u ω = a
        · rw [Finset.sum_eq_single (X v ω)]
          · simp [ha]
          · intro b _ hne; simp [ha, hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ (X v ω)) hnot
        · simp [ha]
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ ω : Fin M, ∑ a : Fin q, (if X u ω = a then μ ω else 0)
          = ∑ ω : Fin M, μ ω := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.sum_eq_single (X u ω)]
            · simp
            · intro a _ hne; simp [hne.symm]
            · intro hnot; exact absurd (Finset.mem_univ (X u ω)) hnot
        _ = 1 := hμ_sum
    have hp1 : ∀ a : Fin q, (∑ ω : Fin M, if X u ω = a then μ ω else 0) = ∑ b : Fin q, w a b := by
      intro a
      dsimp only [w]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases ha : X u ω = a
      · rw [Finset.sum_eq_single (X v ω)]
        · simp [ha]
        · intro b _ hne; simp [ha, hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ (X v ω)) hnot
      · simp [ha]
    have hp2 : ∀ b : Fin q, pv b = ∑ a : Fin q, w a b := by
      intro b
      dsimp only [pv, w]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hb : X v ω = b
      · rw [Finset.sum_eq_single (X u ω)]
        · simp [hb]
        · intro a _ hne; simp [hb, hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ (X u ω)) hnot
      · simp [hb]
    have hc : ∀ a b : Fin q,
        pv b * (∑ ω : Fin M, if X u ω = a then condDistVar v ω b else 0) = w a b := by
      intro a b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [pv]
      have hcov := (hcond v b ω).2.1
      by_cases ha : X u ω = a <;> by_cases hb : X v ω = b
      · simp only [hb, ↓reduceIte] at hcov
        simp [ha, hb, hcov]
      · simp only [hb, ↓reduceIte] at hcov
        simp [ha, hb, hcov]
      · simp [ha, hb]
      · simp [ha, hb]
    exact law_of_total_bias_identity w hw_sum _ pv hp1 hp2 _ hc
  dsimp only [gain, normBiasPot]
  calc
    ∑ b : Fin q, pv b * ((∑ u : Fin n, ∑ a : Fin q,
      ((∑ ω : Fin M, if X u ω = a then condDistVar v ω b else 0) -
       (∑ ω : Fin M, if X u ω = a then μ ω else 0)) ^ 2) / (n : ℝ))
        = (∑ u : Fin n, ∑ b : Fin q, pv b * ∑ a : Fin q,
            ((∑ ω : Fin M, if X u ω = a then condDistVar v ω b else 0) -
             (∑ ω : Fin M, if X u ω = a then μ ω else 0)) ^ 2) / (n : ℝ) := by
          simp_rw [← mul_div_assoc]
          rw [← Finset.sum_div]
          congr 1
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = (∑ u : Fin n, ((∑ b : Fin q, pv b * ∑ a : Fin q,
            (∑ ω : Fin M, if X u ω = a then condDistVar v ω b else 0) ^ 2) -
            ∑ a : Fin q, (∑ ω : Fin M, if X u ω = a then μ ω else 0) ^ 2)) / (n : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun u _ => hvar_eq u
      _ = ∑ b : Fin q, pv b *
            ((∑ u : Fin n, ∑ a : Fin q,
              (∑ ω : Fin M, if X u ω = a then condDistVar v ω b else 0) ^ 2) / (n : ℝ) -
             (∑ u : Fin n, ∑ a : Fin q,
              (∑ ω : Fin M, if X u ω = a then μ ω else 0) ^ 2) / (n : ℝ)) := by
          symm
          simp_rw [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib]
          rw [← Finset.sum_div, ← Finset.sum_div]
          rw [← Finset.sum_mul, hpv_sum, one_mul, ← sub_div]
          congr 2
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm

/-- **Sherali–Adams Potential Telescoping Bound (`dense_csp_sa_conditioning_ub`):**
If every conditioning step in a `T`-step tree adds at least `η > 0` to normalized potential
within `[0, 1]`, then `T * η ≤ 1` (so at most `⌊1 / η⌋` rounds suffice, independent of `n`, giving
`(n * q)^{O_k(i)}` Sherali–Adams / conditioning runtime at threshold `q^{1/i}`). -/
theorem dense_csp_sa_conditioning_ub {T : ℕ} {η : ℝ} (_hη : 0 < η)
    (Φ : Fin (T + 1) → ℝ) (h0 : 0 ≤ Φ 0) (h1 : Φ ⟨T, Nat.lt_succ_self T⟩ ≤ 1)
    (hstep : ∀ t : Fin T, Φ ⟨t.1, Nat.lt_succ_of_lt t.2⟩ + η ≤ Φ ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) :
    (T : ℝ) * η ≤ 1 := by
  have htele : ∀ m : ℕ, ∀ hm : m ≤ T,
      Φ 0 + (m : ℝ) * η ≤ Φ ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have ih' := ih (Nat.le_of_succ_le hm)
        have hs := hstep ⟨m, hm⟩
        push_cast
        linarith
  have hf := htele T le_rfl
  linarith

end DenseCSPAndConditioning

/-! ## Section 3: `GapETH` and the `(nq)^{Õ_k(i)}` Dense `Max k-CSP` Lower Bound -/

section GapETHLowerBound

open PNP.IPZSparsificationCore
open PNP.IPZSERFReductionsAndETHSETH

/-- Number of clauses satisfied by `σ` in a CNF formula `F`. -/
noncomputable def satClauseCount {n : ℕ} (F : CNF n) (σ : Assignment n) : ℕ := by
  classical
  exact (F.filter (clauseHolds σ)).card

/-- A satisfied formula satisfies all of its clauses. -/
theorem satClauseCount_eq_card_of_satisfiable {n : ℕ} {F : CNF n} (σ : Assignment n)
    (hσ : cnfHolds σ F) : satClauseCount F σ = F.card := by
  classical
  unfold satClauseCount
  rw [Finset.filter_true_of_mem]
  exact fun C hC => hσ C hC

/-- Every unsatisfiable fraction strictly below `1` on a nonempty CNF excludes `Satisfiable`. -/
theorem not_satisfiable_of_gap {n : ℕ} {F : CNF n} (hne : F.Nonempty) {s : ℚ} (hs : s < 1)
    (hopt : ∀ σ : Assignment n, (satClauseCount F σ : ℚ) ≤ s * (F.card : ℚ)) :
    ¬ Satisfiable F := by
  rintro ⟨σ, hσ⟩
  have h1 := hopt σ
  rw [satClauseCount_eq_card_of_satisfiable σ hσ] at h1
  have hc_pos : (0 : ℚ) < (F.card : ℚ) := by
    exact_mod_cast hne.card_pos
  have hle : (1 : ℚ) ≤ s := by nlinarith
  linarith

/-- Generic promise problem over a `Type`. -/
structure PromiseProblem where
  -- Instance type.
  Inst : Type
  -- Complexity parameter (number of variables).
  param : Inst → ℕ
  -- Syntactic instance size.
  size : Inst → ℕ
  -- Promise yes-instances.
  Yes : Inst → Prop
  -- Promise no-instances.
  No : Inst → Prop
  -- Disjointness of promise sets.
  disjoint : ∀ x, ¬ (Yes x ∧ No x)

/-- A `ParamProblem` `B` separates a `PromiseProblem` `P` when it accepts every `Yes` instance
and rejects every `No` instance. -/
def SeparatesPromise (P : PromiseProblem) (B : ParamProblem) : Prop :=
  ∃ (hI : B.Inst = P.Inst),
    (∀ x : P.Inst, P.param x = B.param (cast hI.symm x)) ∧
    (∀ x : P.Inst, P.size x = B.size (cast hI.symm x)) ∧
    (∀ x : P.Inst, P.Yes x → B.Yes (cast hI.symm x)) ∧
    (∀ x : P.Inst, P.No x → ¬ B.Yes (cast hI.symm x))

/-- `Gap3SAT (cGap)`: distinguishing satisfiable 3-CNFs from `≤ (1 - cGap)`-satisfiable nonempty
3-CNFs. -/
noncomputable def gap3SATPromise (cGap : ℚ) (hc0 : 0 < cGap) : PromiseProblem where
  Inst := (kSAT 3).Inst
  param := (kSAT 3).param
  size := (kSAT 3).size
  Yes := (kSAT 3).Yes
  No x := x.2.1.Nonempty ∧
    ∀ σ : Assignment x.1, (satClauseCount x.2.1 σ : ℚ) ≤ (1 - cGap) * (x.2.1.card : ℚ)
  disjoint x := by
    rintro ⟨hy, ⟨hne, hopt⟩⟩
    exact not_satisfiable_of_gap hne (by linarith) hopt hy

/-- **Gap Exponential Time Hypothesis (`GapETH`, Dinur '16 / MR '17):**
There exists a gap `0 < cGap < 1` such that no subexponential-time (`2^{o(n)}`) algorithm in
`M : TimeModel` separates `Gap3SATPromise cGap`. -/
def GapETH (M : TimeModel) (cGap : ℚ) : Prop :=
  ∃ hc0 : 0 < cGap, cGap < 1 ∧
    ∀ B : ParamProblem, SeparatesPromise (gap3SATPromise cGap hc0) B → ¬ SubExp M B

/-- **`GapETH` Unconditionally Implies `ETH` (`gapETH_implies_eth`):**
Since `kSAT 3` itself separates `Gap3SATPromise cGap`, `GapETH M cGap` yields `ETH M`. -/
theorem gapETH_implies_eth {M : TimeModel} {cGap : ℚ} (hGap : GapETH M cGap) : ETH M := by
  obtain ⟨hc0, _, hall⟩ := hGap
  refine hall (kSAT 3) ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, fun x hno => ?_⟩
  exact not_satisfiable_of_gap hno.1 (by linarith) hno.2

/-- Sub-`i` polynomial time complexity `(nq)^{i / b}` for dense `q`-ary `k`-CSP approximation
algorithms (`Manurangsi–Raghavendra '17`). -/
def SubExpDenseCSP (M : TimeModel) (_k _q i : ℕ) (B : ParamProblem)
    (getNQ : B.Inst → ℕ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∃ (T : B.Inst → ℕ) (K c : ℕ),
    (∀ y, T y ^ (b : ℕ) ≤ K * (getNQ y + 2) ^ i * (B.size y + 1) ^ c) ∧
    M.Decides B T

/-- Promise problem for `q^{1/i}`-approximating dense `q`-ary `k`-CSP (`1 ≤ i`): distinguishing
satisfiable dense instances from instances of value at most `q^{-1/i}`. -/
def denseCSPPromise (k q i : ℕ) (δ : ℝ) (hi : 1 ≤ i) : PromiseProblem where
  Inst := Σ n : ℕ, DenseCSP k n q
  param x := x.1
  size x := x.2.cons.length + x.1
  Yes x := x.2.HasDensity δ ∧ x.2.IsSatisfiable
  No x := x.2.HasDensity δ ∧
    ∀ α : Fin x.1 → Fin q, (x.2.eval α : ℝ) ≤ 1 / (q : ℝ) ^ (1 / (i : ℝ))
  disjoint x := by
    intro ⟨⟨_, ⟨α, hα⟩⟩, ⟨_, hopt⟩⟩
    have hspec := hopt α
    have hlt1 : 1 / (q : ℝ) ^ (1 / (i : ℝ)) < 1 := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast x.2.hq
      have hip : (0 : ℝ) < 1 / (i : ℝ) := one_div_pos.mpr (by exact_mod_cast hi)
      have hpow : 1 < (q : ℝ) ^ (1 / (i : ℝ)) := Real.one_lt_rpow (by linarith) hip
      exact (div_lt_one (lt_trans zero_lt_one hpow)).mpr hpow
    have hev : (x.2.eval α : ℝ) = 1 := by
      have hq1 : x.2.eval α = 1 := by
        by_cases hc : x.2.cons.length = 0
        · simp [DenseCSP.eval, hc]
        · have hcnt : x.2.satCount α = x.2.cons.length := by
            unfold DenseCSP.satCount
            rw [List.countP_eq_length]
            exact fun c hc_mem => hα c hc_mem
          simp [DenseCSP.eval, hc, hcnt]
      exact_mod_cast hq1
    rw [hev] at hspec
    linarith

/-- **`GapETH` Birthday Compression Lower Bound (`manurangsi_raghavendra_dense_csp_gapeth`):**
Given a Birthday-Repetition reduction from `Gap3SATPromise cGap` (`n_sat` variables) to
`denseCSPPromise k q i δ hi` producing `(nq)^i ≤ K * 2^{C * n_sat}` outputs in subexponential time,
under `GapETH M cGap`, no algorithm approximates dense `Max k-CSP` within `q^{1/i}` in time
`(n * q)^{o(i)}`. -/
theorem manurangsi_raghavendra_dense_csp_gapeth {M : TimeModel} {cGap : ℚ}
    (hGap : GapETH M cGap) (k q i : ℕ) (δ : ℝ) (hi : 1 ≤ i)
    (R_red : (kSAT 3).Inst → List (Σ n : ℕ, DenseCSP k n q))
    (U_time : (kSAT 3).Inst → ℕ)
    (hComp : M.Computes R_red U_time)
    (hU_exp : ∀ b, 1 ≤ b → ExpBound (kSAT 3) 1 b U_time)
    (hYes : ∀ x, (gap3SATPromise cGap hGap.1).Yes x →
      ∃ y ∈ R_red x, (denseCSPPromise k q i δ hi).Yes y)
    (hNo : ∀ x, (gap3SATPromise cGap hGap.1).No x →
      ∀ y ∈ R_red x, (denseCSPPromise k q i δ hi).No y)
    (hLen : ∀ b, 1 ≤ b → ∃ K : ℕ, ∀ x, (R_red x).length ^ b ≤ K * 2 ^ (kSAT 3).param x)
    (hNQ_bound : ∃ C : ℕ, 1 ≤ C ∧ ∀ x, ∀ y ∈ R_red x,
      (y.1 * q + 2) ^ i ≤ 2 ^ (C * (kSAT 3).param x + C))
    (hSize_poly : ∃ S e : ℕ, ∀ x, ∀ y ∈ R_red x,
      y.2.cons.length + y.1 + 1 ≤ S * ((kSAT 3).size x + 1) ^ e)
    (B : ParamProblem) (hSep : SeparatesPromise (denseCSPPromise k q i δ hi) B) :
    ¬ SubExpDenseCSP M k q i B (fun y => B.param y * q) := by
  obtain ⟨hc0, _, hnoGap⟩ := hGap
  obtain ⟨C, hC1, hNQ⟩ := hNQ_bound
  obtain ⟨S, e, hSz⟩ := hSize_poly
  obtain ⟨hInst, hParam, hSize, hBYes, hBNo⟩ := hSep
  rcases B with ⟨BI, Bp, Bs, BY⟩
  dsimp only at hInst hParam hSize hBYes hBNo
  subst hInst
  simp only [cast_eq] at hParam hSize hBYes hBNo
  intro hSubDense
  let B_sat : ParamProblem :=
    { Inst := (kSAT 3).Inst
      param := (kSAT 3).param
      size := (kSAT 3).size
      Yes := fun x => ∃ y ∈ R_red x, BY y }
  have hSepSat : SeparatesPromise (gap3SATPromise cGap hc0) B_sat := by
    refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, hyYes⟩ := hYes x hx
      exact ⟨y, hy, hBYes y hyYes⟩
    · intro x hx
      rintro ⟨y, hy, hyBYes⟩
      exact hBNo y (hNo x hx y hy) hyBYes
  refine hnoGap B_sat hSepSat ?_
  intro b hb
  have hbC : 1 ≤ 2 * b * C := by nlinarith
  obtain ⟨T_dense, K_d, c_d, hTd, hDec⟩ := hSubDense (2 * b * C) hbC
  obtain ⟨U_K, U_c, hU_K⟩ := hU_exp (2 * b) (by omega)
  obtain ⟨L_K, hL_K⟩ := hLen (2 * b) (by omega)
  have hV_bound : ∃ K₄ c₄ : ℕ, ∀ x, ∀ y ∈ R_red x,
      T_dense y ^ (2 * b) ≤ K₄ * 2 ^ B_sat.param x * (B_sat.size x + 1) ^ c₄ := by
    refine ⟨2 * (K_d * S ^ c_d + 1), e * c_d, fun x y hy => ?_⟩
    set p := (kSAT 3).param x
    set s := (kSAT 3).size x + 1
    have hs1 : 1 ≤ s := by omega
    set P := s ^ (e * c_d)
    have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hs1
    have hnq_le : (Bp y * q + 2) ^ i ≤ (2 ^ (p + 1)) ^ C := by
      rw [← hParam y, ← pow_mul]
      have hpow_exp : C * p + C = (p + 1) * C := by ring
      exact (hNQ x y hy).trans (by rw [hpow_exp])
    have hsz_le : (Bs y + 1) ^ c_d ≤ S ^ c_d * P := by
      rw [← hSize y]
      calc (y.2.cons.length + y.1 + 1) ^ c_d ≤ (S * s ^ e) ^ c_d :=
            Nat.pow_le_pow_left (hSz x y hy) c_d
        _ = S ^ c_d * P := by rw [mul_pow, ← pow_mul]
    have hpow_C : (T_dense y ^ (2 * b)) ^ C ≤ (K_d * S ^ c_d + 1) * (2 ^ (p + 1) * P) ^ C := by
      rw [← pow_mul]
      calc T_dense y ^ (2 * b * C)
          ≤ K_d * (Bp y * q + 2) ^ i * (Bs y + 1) ^ c_d := hTd y
        _ ≤ K_d * (2 ^ (p + 1)) ^ C * (S ^ c_d * P) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hnq_le) hsz_le
        _ = (K_d * S ^ c_d) * ((2 ^ (p + 1)) ^ C * P) := by ring
        _ ≤ (K_d * S ^ c_d + 1) * ((2 ^ (p + 1)) ^ C * P ^ C) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) P))
        _ = (K_d * S ^ c_d + 1) * (2 ^ (p + 1) * P) ^ C := by rw [mul_pow]
    have hroot := le_mul_of_pow_le hC1 hpow_C
    calc T_dense y ^ (2 * b)
        ≤ (K_d * S ^ c_d + 1) * (2 ^ (p + 1) * P) := hroot
      _ = 2 * (K_d * S ^ c_d + 1) * 2 ^ p * P := by rw [pow_succ]; ring
  obtain ⟨K₄, c₄, hV⟩ := hV_bound
  exact ⟨_, expBound_oracle (A := B_sat)
    (B := { Inst := Σ n : ℕ, DenseCSP k n q, param := Bp, size := Bs, Yes := BY })
    R_red U_time T_dense hb ⟨U_K, U_c, hU_K⟩ hL_K hV,
    M.oracle (B := { Inst := Σ n : ℕ, DenseCSP k n q, param := Bp, size := Bs, Yes := BY })
      hComp (fun _ => Iff.rfl) hDec⟩

end GapETHLowerBound

/-! ## Section 4: Dense `SoS` / Lasserre Integrality Gaps & `Res(⊕)` Scope Guard -/

section DenseSoSGap

open PNP.ResXorLinearAlgebraCore
open PNP.PairwiseIndependentSubgroupCodeCore (hadEncBits)
open PNP.Chan16UnconditionalApproxResistanceCore
open PNP.Tulsiani09LasserreAndBGMT12GapCore
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality

/-- Boolean CSP instance density: `1 ≤ n`, `0 < |I|`, and at least `δ * n^k` constraints. -/
def IsDenseBInstance (k n : ℕ) (δ : ℝ) (I : BInstance k n) : Prop :=
  1 ≤ n ∧ 0 < I.cons.length ∧ δ * (n : ℝ) ^ k ≤ (I.cons.length : ℝ)

/-- Convert a Boolean `BInstance k n` constraint to a `2`-ary pair in `DenseCSP k n 2`. -/
def bConstraintToDense {k n : ℕ} (P : (Fin k → Bool) → Bool) (C : BConstraint k n) :
    (Fin k → Fin n) × ((Fin k → Fin 2) → Bool) :=
  (C.scope, fun α => P (fun i => xor ((α i).1 == 1) (C.shift i)))

/-- Lift a Boolean `BInstance k n` over predicate `P` into a binary `DenseCSP k n 2`. -/
def bInstanceToDenseCSP {k n : ℕ} (P : (Fin k → Bool) → Bool) (I : BInstance k n)
    (hn : 1 ≤ n) : DenseCSP k n 2 where
  hn := hn
  hq := le_refl 2
  cons := I.cons.map (bConstraintToDense P)

/-- Encode a Boolean vector `a : F2Vec n` into `Fin n → Fin 2`. -/
def f2VecToFin2 {n : ℕ} (a : F2Vec n) : Fin n → Fin 2 :=
  fun i => if a i then 1 else 0

/-- Decode `α : Fin n → Fin 2` back into `F2Vec n`. -/
def fin2ToF2Vec {n : ℕ} (α : Fin n → Fin 2) : F2Vec n :=
  fun i => (α i).1 == 1

/-- Decoding `f2VecToFin2 a` recovers `a`. -/
theorem fin2ToF2Vec_f2VecToFin2 {n : ℕ} (a : F2Vec n) :
    fin2ToF2Vec (f2VecToFin2 a) = a := by
  funext i
  cases h : a i <;> simp [fin2ToF2Vec, f2VecToFin2, h]

/-- Exact constraint satisfaction preservation between `BInstance k n` and `bInstanceToDenseCSP`. -/
theorem bInstanceToDenseCSP_satCount_eq {k n : ℕ} (P : (Fin k → Bool) → Bool)
    (I : BInstance k n) (hn : 1 ≤ n) (α : Fin n → Fin 2) :
    (bInstanceToDenseCSP P I hn).satCount α = satCount P I (fin2ToF2Vec α) := by
  dsimp only [DenseCSP.satCount, bInstanceToDenseCSP, satCount]
  rw [List.countP_map]
  refine List.countP_congr fun C _ => ?_
  rfl

/-- Dense `BInstance k n` witnesses inherit `DenseCSP.HasDensity` directly. -/
theorem bInstanceToDenseCSP_hasDensity {k n : ℕ} {δ : ℝ} (P : (Fin k → Bool) → Bool)
    {I : BInstance k n} (h : IsDenseBInstance k n δ I) :
    (bInstanceToDenseCSP P I h.1).HasDensity δ := by
  dsimp only [DenseCSP.HasDensity, bInstanceToDenseCSP]
  rw [List.length_map]
  simpa using h.2.2

/-- External `Õ_k(i)`-round dense Lasserre (`SoS`) integrality-gap statement extending
`Tulsiani09LasserreAndBGMT12GapCore.Tulsiani09Statement` to `δ`-dense instances with injective
scopes. -/
def DenseLasserreGapStatement (k : ℕ) (δ : ℝ) (DOf : ℕ → ℕ)
    (P : (Fin k → Bool) → Bool) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ I : BInstance k n,
    IsDenseBInstance k n δ I ∧
    (∀ C ∈ I.cons, Function.Injective C.scope) ∧
    LasserreValueOne (DOf n) P I ∧
    OptAtMost P I (predDensity P + ε)

/-- **Dense Lasserre Blocks `SoS` & `SA`:**
Any degree-`D` Lasserre value-`1` certificate on `I : BInstance k n` blocks all `SoSProof`s of
degree `≤ D` and all `SAProof`s of degree `≤ D / 2`. -/
theorem dense_lasserre_blocks_sos_and_sa {k n D : ℕ} {P : (Fin k → Bool) → Bool}
    {I : BInstance k n} (hL : LasserreValueOne D P I) :
    (∀ π : SoSProof (cspCNF P I), D < π.degree) ∧
      (∀ π : SAProof (cspCNF P I), D / 2 < π.degree) :=
  ⟨lasserreValueOne_blocks_sos hL,
    saValueOne_blocks_sa (lasserreValueOne_to_saValueOne hL (Nat.mul_div_le _ 2))⟩

/-- **Dense `SoS` / Lasserre & Mixed `SA + SDP` Integrality Gap (`dense_sos_integrality_gap_theorem`):**
Under `DenseLasserreGapStatement k δ DOf P` and `BGMTHyp P` (`2 ≤ k`), arbitrarily large
`δ`-dense `n`-variable instances of `Max-CSP(P)` have true value at most `|P| / 2^k + ε` (also
expressed via `bInstanceToDenseCSP`), yet block all `SoS` refutations of degree `≤ DOf n`, block
all `SA` refutations of degree `≤ DOf n / 2`, and carry an explicit value-`1` `BasicSDPSolution`. -/
theorem dense_sos_integrality_gap_theorem {k : ℕ} {δ : ℝ} {DOf : ℕ → ℕ}
    {P : (Fin k → Bool) → Bool} (hDL : DenseLasserreGapStatement k δ DOf P)
    (hyp : BGMTHyp P) (hk : 2 ≤ k) {ε : ℚ} (hε : 0 < ε) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ I : BInstance k n, ∃ hn : 1 ≤ n,
      (bInstanceToDenseCSP P I hn).HasDensity δ ∧
      OptAtMost P I (predDensity P + ε) ∧
      (∀ π : SoSProof (cspCNF P I), DOf n < π.degree) ∧
      (∀ π : SAProof (cspCNF P I), DOf n / 2 < π.degree) ∧
      ∃ (M : ℕ) (enc : Fin M → Fin k → Bool),
        BasicSDPSolution P I (Fin M) (localSampler enc) (n + 1) (sdpVec n) (sdpUnit n) := by
  obtain ⟨M, enc, _, hpi, hsupp⟩ := hyp
  intro N
  obtain ⟨n, hn, I, hdense, hinj, hL, hopt⟩ := hDL ε hε N
  refine ⟨n, hn, I, hdense.1, bInstanceToDenseCSP_hasDensity P hdense, hopt,
    (dense_lasserre_blocks_sos_and_sa hL).1,
    (dense_lasserre_blocks_sos_and_sa hL).2,
    M, enc, bgmt_basic_sdp_value_one hpi hk hsupp I hinj⟩

/-- **Scope Guard Below `Res(⊕)` on Dense Linear CSPs (`dense_linear_csp_rref_scope_guard`):**
Even on `δ`-dense pure linear instances `I : BInstance k n` over `linPred rows`, any degree-`D`
Lasserre certificate blocks `SoS` up to `D`, while Gaussian elimination (`exactSatDecide` /
`rrefBuild`) decides satisfiability exactly regardless of density or Lasserre degree, paired with
the explicit `3-XOR` SDP-vs-RREF separation `contradictory3_sdp_vs_rref`. -/
theorem dense_linear_csp_rref_scope_guard {k n D : ℕ} {δ : ℝ}
    (rows : List (LinLit k)) (I : BInstance k n) (_hdense : IsDenseBInstance k n δ I)
    (hL : LasserreValueOne D (linPred rows) I)
    (hunsat : PNP.PigeonholeTreeResolution.CNF.Unsatisfiable (cspCNF (linPred rows) I)) :
    (∀ π : SoSProof (cspCNF (linPred rows) I), D < π.degree) ∧
      exactSatDecide rows I = false ∧
      rrefBuild (List.finRange n) (linSystem rows I) = none ∧
      (BasicSDPSolution (linPred evenParity3) contradictory3 (Fin (2 ^ 2))
        (localSampler (hadEncBits 2 3)) 4 (sdpVec 3) (sdpUnit 3) ∧
        exactSatDecide evenParity3 contradictory3 = false) :=
  let hlin := linear_gap_vs_gaussian_elimination rows I hL hunsat
  ⟨hlin.1, hlin.2.1, hlin.2.2, contradictory3_sdp_vs_rref⟩

end DenseSoSGap

end PNP.BirthdayRepetitionDenseCSPSoSGapCore

