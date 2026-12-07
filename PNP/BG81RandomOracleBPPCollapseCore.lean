/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BG81RandomOracleMeasureCore

/-!
# Bennett & Gill (1981) Theorem 4: Measure-1 Collapse `Pr_A[P^A = BPP^A] = 1`

This module formalizes Theorem 4 of Charles H. Bennett and John Gill,
*"Relative to a Random Oracle `A`, `P^A ≠ NP^A ≠ co-NP^A` with Probability `1`"*,
*SIAM Journal on Computing*, Vol. 10, Issue 1, pp. 96–113 (February 1981,
`doi:10.1137/0210008`), proving unconditionally in Cantor space `{0,1}^ℕ` that
`{A | P^A ≠ BPP^A}` and `{A | P^A ≠ RP^A}` have dyadic outer measure zero.

## Contents

1. **Exact Rational Moment-Generating-Function Majority Amplification (`Section 1`):**
   - Exact independence identity `∑_v 2^{badCount v} = (|α| + |bad|)^m` and Markov tail bound
     reducing `BPP` error from `≤ 1/3` to `≤ (2/3) * (8/9)^k`, yielding error `≤ 2^{-(3n + 3)}`
     at `m(n) = 36 * n + 37` independent repetitions.
2. **Compositional `RunsWithin` Cost Calculus and Polynomial Combinators (`Section 2`):**
   - Soundness rules for all 11 constructors of `OracleTerm`, plus certified polynomial-time
     combinators `addLenTerm`, `mulLenTerm`, `powLenTerm`, `polyUnaryTerm`, `gtLenTerm`,
     `patchTableTerm`, and `inRP_subset_inBPP` (`RP^A ⊆ BPP^A` via 2-fold OR amplification).
3. **Deterministic Oracle-Coin Simulator `detSimProg` (`Section 3`):**
   - For any `BPPOracleProg` `M`, `detSimProg M exc` deterministically extracts `36|x| + 37`
     fresh `coinLen |x|`-bit coin strings directly from oracle addresses `coinAddr` of length
     strictly exceeding `M`'s maximum query length `Q_M(|x|)`, runs `M.machine` on each, and
     outputs the majority (patched on the finite exception table `exc`).
4. **Disjoint-Cube Error Measure Bound, Union Bound, and Borel–Cantelli (`Section 4`):**
   - Conditioning on all non-coin oracle bits (which fix every answer to `M`'s queries),
     disjoint coin bits are uniformly random, giving error measure `≤ 2^{-(3n + 3)}` per word,
     `≤ 2^{-(2n + 3)}` per input length `n`, and measure zero for infinitely-often disagreement
     via `isMeasureZero_of_tail_covers`.
   - Countable union over `bppProgEquiv` yields `isMeasureZero_BPP_ne_P` and
     `isMeasureZero_RP_ne_P`.
-/

set_option autoImplicit false

namespace PNP.BG81RandomOracleBPPCollapseCore

open scoped BigOperators
open PNP.BG81RandomOracleMeasureCore

/-! ## Section 1: Exact Rational MGF Majority Amplification -/

/-- Number of bad trials among `m` outcomes `v : Fin m → α`. -/
def badCountTuple {α : Type*} {m : Nat} (bad : α → Bool) (v : Fin m → α) : Nat :=
  (Finset.univ.filter (fun t : Fin m => bad (v t) = true)).card

/-- Exact rational moment-generating identity:
`∑_{v : Fin m → α} 2^{badCountTuple bad v} = (|α| + |{a | bad a = true}|)^m`. -/
theorem sum_pow_two_badCount {α : Type*} [Fintype α] (bad : α → Bool) (m : Nat) :
    (Finset.univ : Finset (Fin m → α)).sum (fun v => (2 : ℚ) ^ (badCountTuple bad v)) =
      ((Fintype.card α + (Finset.univ.filter (fun a : α => bad a = true)).card : Nat) : ℚ) ^ m := by
  have hsingle : (Finset.univ : Finset α).sum (fun a => if bad a = true then (2 : ℚ) else 1) =
      ((Fintype.card α + (Finset.univ.filter (fun a : α => bad a = true)).card : Nat) : ℚ) := by
    have hsplit : (Finset.univ : Finset α).sum (fun a => if bad a = true then (2 : ℚ) else 1) =
        (Finset.univ : Finset α).sum (fun a => (1 : ℚ) + (if bad a = true then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> norm_num
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Finset.sum_boole]
    push_cast
    rfl
  have hterm : ∀ v : Fin m → α,
      (2 : ℚ) ^ (badCountTuple bad v) =
        (Finset.univ : Finset (Fin m)).prod (fun t => if bad (v t) = true then (2 : ℚ) else 1) := by
    intro v
    unfold badCountTuple
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin m => bad (v t) = true)]
    have h1 : (Finset.univ.filter (fun t : Fin m => bad (v t) = true)).prod
        (fun t => if bad (v t) = true then (2 : ℚ) else 1) =
        (2 : ℚ) ^ (Finset.univ.filter (fun t : Fin m => bad (v t) = true)).card := by
      calc
        _ = (Finset.univ.filter (fun t : Fin m => bad (v t) = true)).prod (fun _ => (2 : ℚ)) := by
              apply Finset.prod_congr rfl
              intro t ht
              simp [(Finset.mem_filter.mp ht).2]
        _ = (2 : ℚ) ^ (Finset.univ.filter (fun t : Fin m => bad (v t) = true)).card := by
              rw [Finset.prod_const]
    have h2 : (Finset.univ.filter (fun t : Fin m => ¬ bad (v t) = true)).prod
        (fun t => if bad (v t) = true then (2 : ℚ) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro t ht
      simp [(Finset.mem_filter.mp ht).2]
    rw [h1, h2, mul_one]
  calc
    (Finset.univ : Finset (Fin m → α)).sum (fun v => (2 : ℚ) ^ (badCountTuple bad v))
        = (Finset.univ : Finset (Fin m → α)).sum (fun v =>
            (Finset.univ : Finset (Fin m)).prod (fun t => if bad (v t) = true then (2 : ℚ) else 1)) := by
            exact Finset.sum_congr rfl (fun v _ => hterm v)
    _ = (Finset.univ : Finset (Fin m)).prod (fun _ =>
            (Finset.univ : Finset α).sum (fun a => if bad a = true then (2 : ℚ) else 1)) := by
            rw [Fintype.prod_sum]
    _ = (Finset.univ : Finset (Fin m)).prod (fun _ =>
            ((Fintype.card α + (Finset.univ.filter (fun a : α => bad a = true)).card : Nat) : ℚ)) := by
            apply Finset.prod_congr rfl
            intro _ _
            exact hsingle
    _ = ((Fintype.card α + (Finset.univ.filter (fun a : α => bad a = true)).card : Nat) : ℚ) ^ m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact rational Chernoff–Markov majority amplification bound: when a single trial has error
`≤ 1/3`, the majority of `2 * k + 1` independent trials errs with fraction at most `(2/3) * (8/9)^k`. -/
theorem chernoff_majority_bound {α : Type*} [Fintype α] [Nonempty α] (bad : α → Bool) (k : Nat)
    (hbad : 3 * (Finset.univ.filter (fun a : α => bad a = true)).card ≤ Fintype.card α) :
    ((Finset.univ.filter (fun v : Fin (2 * k + 1) → α =>
        2 * k + 1 < 2 * badCountTuple bad v)).card : ℚ) /
      ((Fintype.card α : ℚ) ^ (2 * k + 1)) ≤ (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ k := by
  let S := Finset.univ.filter (fun v : Fin (2 * k + 1) → α => 2 * k + 1 < 2 * badCountTuple bad v)
  have hmarkov : (2 : ℚ) ^ (k + 1) * (S.card : ℚ) ≤
      (Finset.univ : Finset (Fin (2 * k + 1) → α)).sum (fun v => (2 : ℚ) ^ (badCountTuple bad v)) := by
    calc
      (2 : ℚ) ^ (k + 1) * (S.card : ℚ)
          = S.sum (fun _ => (2 : ℚ) ^ (k + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ S.sum (fun v => (2 : ℚ) ^ (badCountTuple bad v)) := by
              apply Finset.sum_le_sum
              intro v hv
              have hgt : 2 * k + 1 < 2 * badCountTuple bad v := (Finset.mem_filter.mp hv).2
              have hge : k + 1 ≤ badCountTuple bad v := by omega
              exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hge
      _ ≤ (Finset.univ : Finset (Fin (2 * k + 1) → α)).sum (fun v => (2 : ℚ) ^ (badCountTuple bad v)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => by positivity)
  rw [sum_pow_two_badCount] at hmarkov
  have hbase : ((Fintype.card α + (Finset.univ.filter (fun a : α => bad a = true)).card : Nat) : ℚ) ≤
      (4 / 3 : ℚ) * (Fintype.card α : ℚ) := by
    have hq : (3 : ℚ) * ((Finset.univ.filter (fun a : α => bad a = true)).card : ℚ) ≤
        (Fintype.card α : ℚ) := by exact_mod_cast hbad
    push_cast
    linarith
  have hpow : ((Fintype.card α + (Finset.univ.filter (fun a : α => bad a = true)).card : Nat) : ℚ) ^ (2 * k + 1) ≤
      ((4 / 3 : ℚ) * (Fintype.card α : ℚ)) ^ (2 * k + 1) :=
    pow_le_pow_left₀ (by positivity) hbase (2 * k + 1)
  have hle : (2 : ℚ) ^ (k + 1) * (S.card : ℚ) ≤
      (4 / 3 : ℚ) ^ (2 * k + 1) * (Fintype.card α : ℚ) ^ (2 * k + 1) := by
    rw [mul_pow] at hpow
    exact le_trans hmarkov hpow
  have hcard_pos : (0 : ℚ) < (Fintype.card α : ℚ) ^ (2 * k + 1) := by
    have hpos : 0 < Fintype.card α := Fintype.card_pos
    positivity
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
  rw [div_le_iff₀ hcard_pos]
  have hratio : (4 / 3 : ℚ) ^ (2 * k + 1) = (2 : ℚ) ^ (k + 1) * ((2 / 3 : ℚ) * (8 / 9 : ℚ) ^ k) := by
    have h1 : (4 / 3 : ℚ) ^ (2 * k + 1) = (4 / 3 : ℚ) * ((4 / 3 : ℚ) ^ 2) ^ k := by
      rw [pow_succ, pow_mul]; ring
    have h2 : (2 : ℚ) ^ (k + 1) * ((2 / 3 : ℚ) * (8 / 9 : ℚ) ^ k) =
        (4 / 3 : ℚ) * ((2 : ℚ) * (8 / 9 : ℚ)) ^ k := by
      rw [pow_succ, mul_pow]; ring
    rw [h1, h2]
    norm_num
  rw [hratio] at hle
  have hle' : (2 : ℚ) ^ (k + 1) * (S.card : ℚ) ≤
      (2 : ℚ) ^ (k + 1) * ((2 / 3 : ℚ) * (8 / 9 : ℚ) ^ k * (Fintype.card α : ℚ) ^ (2 * k + 1)) := by
    linarith
  exact le_of_mul_le_mul_left hle' h2pos

/-- Repetition count `m(n) = 2 * (6 * (3 * n + 3)) + 1 = 36 * n + 37` used by Bennett–Gill's
derandomization simulator. -/
def repCount (n : Nat) : Nat := 2 * (6 * (3 * n + 3)) + 1

/-- Arithmetic identity `repCount n = 36 * n + 37`. -/
theorem repCount_eq (n : Nat) : repCount n = 36 * n + 37 := by
  unfold repCount; omega

/-- Majority threshold `halfRep(n) = 18 * n + 18`, satisfying `2 * count > repCount n ↔ halfRep n < count`. -/
def halfRep (n : Nat) : Nat := 18 * n + 18

/-- At `m = repCount n = 36 * n + 37`, majority error drops below `2^{-(3n + 3)}`. -/
theorem chernoff_bpp_majority_exp_bound {α : Type*} [Fintype α] [Nonempty α]
    (bad : α → Bool) (n : Nat)
    (hbad : 3 * (Finset.univ.filter (fun a : α => bad a = true)).card ≤ Fintype.card α) :
    ((Finset.univ.filter (fun v : Fin (repCount n) → α =>
        repCount n < 2 * badCountTuple bad v)).card : ℚ) /
      ((Fintype.card α : ℚ) ^ (repCount n)) ≤ (1 / 2 : ℚ) ^ (3 * n + 3) := by
  have hmain := chernoff_majority_bound bad (6 * (3 * n + 3)) hbad
  have hpow6 : (8 / 9 : ℚ) ^ 6 ≤ (1 / 2 : ℚ) := by norm_num
  have h89 : (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ (6 * (3 * n + 3)) ≤ (1 / 2 : ℚ) ^ (3 * n + 3) := by
    calc
      (2 / 3 : ℚ) * (8 / 9 : ℚ) ^ (6 * (3 * n + 3))
          ≤ 1 * (8 / 9 : ℚ) ^ (6 * (3 * n + 3)) := by
              have hnn : (0 : ℚ) ≤ (8 / 9 : ℚ) ^ (6 * (3 * n + 3)) := by positivity
              nlinarith
      _ = ((8 / 9 : ℚ) ^ 6) ^ (3 * n + 3) := by rw [one_mul, pow_mul]
      _ ≤ (1 / 2 : ℚ) ^ (3 * n + 3) := pow_le_pow_left₀ (by positivity) hpow6 _
  exact le_trans hmain h89

/-! ## Section 2: Compositional `RunsWithin` Cost Calculus and Polynomial Combinators -/

/-- Compositional fuel-bounded evaluation specification: `evalTerm A bound env t` halts with
output `v` and some query trace. -/
def RunsWithin (A : Oracle) (env : List Word) (t : OracleTerm) (v : Word) (bound : Nat) : Prop :=
  ∃ tr rem, evalTerm A bound env t = some (v, tr, rem)

/-- Fuel monotonicity for `RunsWithin`. -/
theorem runsWithin_mono {A : Oracle} {env : List Word} {t : OracleTerm} {v : Word} {b b' : Nat}
    (h : RunsWithin A env t v b) (hle : b ≤ b') : RunsWithin A env t v b' := by
  rcases h with ⟨tr, rem, hev⟩
  exact ⟨tr, rem + (b' - b), evalTerm_mono_fuel_le hev hle⟩

/-- Uniqueness of the output value under `RunsWithin` (independent of fuel bound). -/
theorem runsWithin_unique {A : Oracle} {env : List Word} {t : OracleTerm} {v₁ v₂ : Word}
    {b₁ b₂ : Nat} (h1 : RunsWithin A env t v₁ b₁) (h2 : RunsWithin A env t v₂ b₂) : v₁ = v₂ := by
  rcases h1 with ⟨tr1, r1, hev1⟩
  rcases h2 with ⟨tr2, r2, hev2⟩
  have h1' := evalTerm_mono_fuel_le hev1 (le_max_left b₁ b₂)
  have h2' := evalTerm_mono_fuel_le hev2 (le_max_right b₁ b₂)
  rw [h1'] at h2'
  simp only [Option.some.injEq, Prod.mk.injEq] at h2'
  exact h2'.1

/-- `RunsWithin` rule for `OracleTerm.var`. -/
theorem runsWithin_var (A : Oracle) (env : List Word) (i : Nat) :
    RunsWithin A env (.var i) (env.getD i []) 1 :=
  ⟨[], 0, by rw [evalTerm]⟩

/-- `RunsWithin` rule for `OracleTerm.constWord`. -/
theorem runsWithin_constWord (A : Oracle) (env : List Word) (w : Word) :
    RunsWithin A env (.constWord w) w 1 :=
  ⟨[], 0, by rw [evalTerm]⟩

/-- `RunsWithin` rule for `OracleTerm.consBit`. -/
theorem runsWithin_consBit {A : Oracle} {env : List Word} {e : OracleTerm} {v : Word} {b : Nat}
    (h : RunsWithin A env e v b) (bit : Bool) :
    RunsWithin A env (.consBit bit e) (bit :: v) (b + 1) := by
  rcases h with ⟨tr, rem, hev⟩
  exact ⟨tr, min rem b, by rw [evalTerm, hev]⟩

/-- `RunsWithin` rule for `OracleTerm.tailWord`. -/
theorem runsWithin_tailWord {A : Oracle} {env : List Word} {e : OracleTerm} {v : Word} {b : Nat}
    (h : RunsWithin A env e v b) :
    RunsWithin A env (.tailWord e) v.tail (b + 1) := by
  rcases h with ⟨tr, rem, hev⟩
  exact ⟨tr, min rem b, by rw [evalTerm, hev]⟩

/-- Leading singleton word helper matching `OracleTerm.headWord` semantics. -/
def wordHead : Word → Word
  | [] => []
  | c :: _ => [c]

/-- `RunsWithin` rule for `OracleTerm.headWord`. -/
theorem runsWithin_headWord {A : Oracle} {env : List Word} {e : OracleTerm} {v : Word} {b : Nat}
    (h : RunsWithin A env e v b) :
    RunsWithin A env (.headWord e) (wordHead v) (b + 1) := by
  rcases h with ⟨tr, rem, hev⟩
  refine ⟨tr, min rem b, ?_⟩
  rw [evalTerm, hev]
  cases v <;> rfl

/-- `RunsWithin` rule for `OracleTerm.eqWord`. -/
theorem runsWithin_eqWord {A : Oracle} {env : List Word} {e₁ e₂ : OracleTerm} {v₁ v₂ : Word}
    {b₁ b₂ : Nat} (h1 : RunsWithin A env e₁ v₁ b₁) (h2 : RunsWithin A env e₂ v₂ b₂) :
    RunsWithin A env (.eqWord e₁ e₂) (if v₁ == v₂ then [true] else []) (b₁ + b₂ + 1) := by
  rcases h1 with ⟨tr1, r1, hev1⟩
  rcases h2 with ⟨tr2, r2, hev2⟩
  have h1' := evalTerm_mono_fuel hev1 b₂
  have hrem1 := evalTerm_rem_le h1'
  have h2' := evalTerm_mono_fuel_le hev2 (Nat.le_add_left b₂ r1)
  refine ⟨tr1 ++ tr2, min (r2 + (r1 + b₂ - b₂)) (min (r1 + b₂) (b₁ + b₂)), ?_⟩
  rw [evalTerm, h1']; dsimp only
  rw [Nat.min_eq_left hrem1, h2']

/-- `RunsWithin` rule for `OracleTerm.ite`. -/
theorem runsWithin_ite {A : Oracle} {env : List Word} {c t e : OracleTerm} {vc v : Word}
    {bc bv : Nat} (hc : RunsWithin A env c vc bc)
    (hb : RunsWithin A env (if vc.isEmpty then e else t) v bv) :
    RunsWithin A env (.ite c t e) v (bc + bv + 1) := by
  rcases hc with ⟨trc, rc, hevc⟩
  rcases hb with ⟨trb, rb, hevb⟩
  have hc' := evalTerm_mono_fuel hevc bv
  have hremc := evalTerm_rem_le hc'
  have hb' := evalTerm_mono_fuel_le hevb (Nat.le_add_left bv rc)
  refine ⟨trc ++ trb, min (rb + (rc + bv - bv)) (min (rc + bv) (bc + bv)), ?_⟩
  rw [evalTerm, hc']; dsimp only
  rw [Nat.min_eq_left hremc, hb']

/-- `RunsWithin` rule for `OracleTerm.letIn`. -/
theorem runsWithin_letIn {A : Oracle} {env : List Word} {e₁ e₂ : OracleTerm} {v₁ v₂ : Word}
    {b₁ b₂ : Nat} (h1 : RunsWithin A env e₁ v₁ b₁) (h2 : RunsWithin A (v₁ :: env) e₂ v₂ b₂) :
    RunsWithin A env (.letIn e₁ e₂) v₂ (b₁ + b₂ + 1) := by
  rcases h1 with ⟨tr1, r1, hev1⟩
  rcases h2 with ⟨tr2, r2, hev2⟩
  have h1' := evalTerm_mono_fuel hev1 b₂
  have hrem1 := evalTerm_rem_le h1'
  have h2' := evalTerm_mono_fuel_le hev2 (Nat.le_add_left b₂ r1)
  refine ⟨tr1 ++ tr2, min (r2 + (r1 + b₂ - b₂)) (min (r1 + b₂) (b₁ + b₂)), ?_⟩
  rw [evalTerm, h1']; dsimp only
  rw [Nat.min_eq_left hrem1, h2']

/-- `RunsWithin` rule for `OracleTerm.query`. -/
theorem runsWithin_query {A : Oracle} {env : List Word} {e : OracleTerm} {q : Word} {b : Nat}
    (h : RunsWithin A env e q b) :
    RunsWithin A env (.query e) (if A (wordToNat q) then [true] else []) (b + 1) := by
  rcases h with ⟨tr, rem, hev⟩
  exact ⟨tr ++ [q], min rem b, by rw [evalTerm, hev]⟩

/-- `RunsWithin` rule for `OracleTerm.call2`. -/
theorem runsWithin_call2 {A : Oracle} {env : List Word} {e₁ e₂ sub : OracleTerm}
    {v₁ v₂ v₃ : Word} {b₁ b₂ b₃ : Nat}
    (h1 : RunsWithin A env e₁ v₁ b₁) (h2 : RunsWithin A env e₂ v₂ b₂)
    (h3 : RunsWithin A [v₁, v₂] sub v₃ b₃) :
    RunsWithin A env (.call2 e₁ e₂ sub) v₃ (b₁ + b₂ + b₃ + 1) := by
  rcases h1 with ⟨tr1, r1, hev1⟩
  rcases h2 with ⟨tr2, r2, hev2⟩
  rcases h3 with ⟨tr3, r3, hev3⟩
  have h1' := evalTerm_mono_fuel hev1 (b₂ + b₃)
  have hrem1 := evalTerm_rem_le h1'
  have h2' := evalTerm_mono_fuel_le hev2 (show b₂ ≤ r1 + (b₂ + b₃) by omega)
  have hrem2 := evalTerm_rem_le h2'
  have h3' := evalTerm_mono_fuel_le hev3 (show b₃ ≤ r2 + (r1 + (b₂ + b₃) - b₂) by omega)
  refine ⟨tr1 ++ tr2 ++ tr3,
    min (r3 + (r2 + (r1 + (b₂ + b₃) - b₂) - b₃))
      (min (r2 + (r1 + (b₂ + b₃) - b₂)) (min (r1 + (b₂ + b₃)) (b₁ + (b₂ + b₃)))), ?_⟩
  rw [show b₁ + b₂ + b₃ + 1 = (b₁ + (b₂ + b₃)) + 1 by omega]
  rw [evalTerm, h1']; dsimp only
  rw [Nat.min_eq_left hrem1, h2']; dsimp only
  rw [Nat.min_eq_left hrem2, h3']

/-- Loop invariant rule for `evalIter2`: if `step1` and `step2` execute within fuel `bs1` and
`bs2` updating `(a1, a2) ↦ (f1 a1 a2 vc, f2 a1 a2 vc)` at each step, then `evalIter2` completes
within `vc.length * (bs1 + bs2 + 1)` fuel. -/
theorem evalIter2_runsWithin {A : Oracle} {env : List Word} {s1 s2 : OracleTerm}
    {bs1 bs2 : Nat} (f1 f2 : Word → Word → Word → Word)
    (hstep : ∀ (a1 a2 vc : Word), vc ≠ [] →
      RunsWithin A (a1 :: a2 :: vc :: env) s1 (f1 a1 a2 vc) bs1 ∧
      RunsWithin A (a1 :: a2 :: vc :: env) s2 (f2 a1 a2 vc) bs2) :
    ∀ (vc a1 a2 : Word) (tr0 : List Word),
      ∃ tr rem,
        evalIter2 A (vc.length * (bs1 + bs2 + 1)) env s1 s2 vc a1 a2 tr0 =
          some ((vc.tails.dropLast.foldl
            (fun (p : Word × Word) (remVc : Word) => (f1 p.1 p.2 remVc, f2 p.1 p.2 remVc))
            (a1, a2)).1, tr, rem) := by
  intro vc
  induction vc with
  | nil =>
    intro a1 a2 tr0
    exact ⟨tr0, 0, by simp [evalIter2]⟩
  | cons b vc' ih =>
    intro a1 a2 tr0
    obtain ⟨hs1, hs2⟩ := hstep a1 a2 (b :: vc') (List.cons_ne_nil b vc')
    rcases hs1 with ⟨tr1, r1, hev1⟩
    rcases hs2 with ⟨tr2, r2, hev2⟩
    let L := vc'.length * (bs1 + bs2 + 1)
    have hfuel : (b :: vc').length * (bs1 + bs2 + 1) = (bs1 + (bs2 + L)) + 1 := by
      simp [L, Nat.succ_mul]; omega
    have h1' := evalTerm_mono_fuel hev1 (bs2 + L)
    have hrem1 := evalTerm_rem_le h1'
    have h2' := evalTerm_mono_fuel_le hev2 (show bs2 ≤ r1 + (bs2 + L) by omega)
    have hrem2 := evalTerm_rem_le h2'
    obtain ⟨trr, remr, hrec⟩ := ih (f1 a1 a2 (b :: vc')) (f2 a1 a2 (b :: vc')) (tr0 ++ tr1 ++ tr2)
    have hrec' := (evalTerm_and_iter_mono_fuel A (r2 + (r1 + (bs2 + L) - bs2) - L) L).2
      env s1 s2 vc' (f1 a1 a2 (b :: vc')) (f2 a1 a2 (b :: vc')) (tr0 ++ tr1 ++ tr2) _ trr remr hrec
    have hadd_eq : L + (r2 + (r1 + (bs2 + L) - bs2) - L) = r2 + (r1 + (bs2 + L) - bs2) := by omega
    rw [hadd_eq] at hrec'
    refine ⟨trr, remr + (r2 + (r1 + (bs2 + L) - bs2) - L), ?_⟩
    rw [hfuel, evalIter2, h1']; dsimp only
    rw [Nat.min_eq_left hrem1, h2']; dsimp only
    rw [Nat.min_eq_left hrem2, hrec']
    have htails : (b :: vc').tails.dropLast = (b :: vc') :: vc'.tails.dropLast := by
      simp [List.tails]
      cases vc' <;> simp [List.dropLast]
    rw [htails, List.foldl_cons]

/-- Simpler `evalIter2` rule when the step functions depend only on `(a1, a2)` (not on `vc`). -/
theorem evalIter2_runsWithin_simple {A : Oracle} {env : List Word} {s1 s2 : OracleTerm}
    {bs1 bs2 : Nat} (f1 f2 : Word → Word → Word)
    (hstep : ∀ (a1 a2 vc : Word), vc ≠ [] →
      RunsWithin A (a1 :: a2 :: vc :: env) s1 (f1 a1 a2) bs1 ∧
      RunsWithin A (a1 :: a2 :: vc :: env) s2 (f2 a1 a2) bs2) :
    ∀ (vc a1 a2 : Word) (tr0 : List Word),
      ∃ tr rem,
        evalIter2 A (vc.length * (bs1 + bs2 + 1)) env s1 s2 vc a1 a2 tr0 =
          some (((fun p : Word × Word => (f1 p.1 p.2, f2 p.1 p.2))^[vc.length] (a1, a2)).1,
            tr, rem) := by
  intro vc a1 a2 tr0
  obtain ⟨tr, rem, hev⟩ := evalIter2_runsWithin (fun a1 a2 _ => f1 a1 a2)
    (fun a1 a2 _ => f2 a1 a2) hstep vc a1 a2 tr0
  refine ⟨tr, rem, ?_⟩
  rw [hev]
  congr 1; congr 1
  have hfold : ∀ (l : List Word) (p : Word × Word),
      l.foldl (fun (q : Word × Word) (_ : Word) => (f1 q.1 q.2, f2 q.1 q.2)) p =
        (fun q : Word × Word => (f1 q.1 q.2, f2 q.1 q.2))^[l.length] p := by
    intro l
    induction l with
    | nil => intro p; rfl
    | cons _ t ih =>
      intro p
      simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
      exact ih _
  have hlen : vc.tails.dropLast.length = vc.length := by simp
  rw [hfold, hlen]

/-- Compositional `RunsWithin` rule for `OracleTerm.iter2` with `vc`-independent step functions. -/
theorem runsWithin_iter2_simple {A : Oracle} {env : List Word} {cnt i1 i2 s1 s2 : OracleTerm}
    {vc v1 v2 : Word} {bc b1 b2 bs1 bs2 : Nat} (f1 f2 : Word → Word → Word)
    (hc : RunsWithin A env cnt vc bc) (hi1 : RunsWithin A env i1 v1 b1)
    (hi2 : RunsWithin A env i2 v2 b2)
    (hstep : ∀ (a1 a2 vrem : Word), vrem ≠ [] →
      RunsWithin A (a1 :: a2 :: vrem :: env) s1 (f1 a1 a2) bs1 ∧
      RunsWithin A (a1 :: a2 :: vrem :: env) s2 (f2 a1 a2) bs2) :
    RunsWithin A env (.iter2 cnt i1 i2 s1 s2)
      (((fun p : Word × Word => (f1 p.1 p.2, f2 p.1 p.2))^[vc.length] (v1, v2)).1)
      (bc + b1 + b2 + vc.length * (bs1 + bs2 + 1) + 1) := by
  rcases hc with ⟨trc, rc, hevc⟩
  rcases hi1 with ⟨tr1, r1, hev1⟩
  rcases hi2 with ⟨tr2, r2, hev2⟩
  let L := vc.length * (bs1 + bs2 + 1)
  have hc' := evalTerm_mono_fuel hevc (b1 + b2 + L)
  have hremc := evalTerm_rem_le hc'
  have h1' := evalTerm_mono_fuel_le hev1 (show b1 ≤ rc + (b1 + b2 + L) by omega)
  have hrem1 := evalTerm_rem_le h1'
  have h2' := evalTerm_mono_fuel_le hev2 (show b2 ≤ r1 + (rc + (b1 + b2 + L) - b1) by omega)
  have hrem2 := evalTerm_rem_le h2'
  obtain ⟨trr, remr, hloop⟩ := evalIter2_runsWithin_simple f1 f2 hstep vc v1 v2 (trc ++ tr1 ++ tr2)
  let rem2 := r2 + (r1 + (rc + (b1 + b2 + L) - b1) - b2)
  have hleL : L ≤ rem2 := by omega
  have hloop' := (evalTerm_and_iter_mono_fuel A (rem2 - L) L).2
    env s1 s2 vc v1 v2 (trc ++ tr1 ++ tr2) _ trr remr hloop
  have hadd : L + (rem2 - L) = rem2 := Nat.add_sub_of_le hleL
  rw [hadd] at hloop'
  refine ⟨trr, remr + (rem2 - L), ?_⟩
  rw [show bc + b1 + b2 + L + 1 = (bc + (b1 + b2 + L)) + 1 by omega]
  rw [evalTerm, hc']; dsimp only
  rw [Nat.min_eq_left hremc, h1']; dsimp only
  rw [Nat.min_eq_left hrem1, h2']; dsimp only
  rw [Nat.min_eq_left hrem2]
  exact hloop'

/-- `OracleTerm` prepending `|cnt|` copies of `true` to `init` (unary length addition). -/
def addLenTerm (cnt init : OracleTerm) : OracleTerm :=
  .iter2 cnt init (.constWord []) (.consBit true (.var 0)) (.constWord [])

/-- Specification of `addLenTerm`: returns `List.replicate |vc| true ++ v1` within
`bc + b1 + 4 * |vc| + 2` steps. -/
theorem runsWithin_addLen {A : Oracle} {env : List Word} {cnt init : OracleTerm} {vc v1 : Word}
    {bc b1 : Nat} (hc : RunsWithin A env cnt vc bc) (h1 : RunsWithin A env init v1 b1) :
    RunsWithin A env (addLenTerm cnt init) (List.replicate vc.length true ++ v1)
      (bc + b1 + 1 + vc.length * (2 + 1 + 1) + 1) := by
  have h := runsWithin_iter2_simple (bs1 := 2) (bs2 := 1)
    (fun a1 _ => true :: a1) (fun _ _ => []) hc h1 (runsWithin_constWord A env [])
    (fun a1 a2 vrem _ => ⟨runsWithin_consBit (runsWithin_var A _ 0) true,
      runsWithin_constWord A _ []⟩)
  have hiter : ∀ (k : Nat) (a1 a2 : Word),
      ((fun p : Word × Word => (true :: p.1, ([] : Word)))^[k] (a1, a2)).1 =
        List.replicate k true ++ a1 := by
    intro k
    induction k with
    | zero => intro a1 a2; rfl
    | succ k ih =>
      intro a1 a2
      rw [Function.iterate_succ_apply, ih]
      calc
        List.replicate k true ++ true :: a1
            = (List.replicate k true ++ [true]) ++ a1 := by simp
        _ = List.replicate (k + 1) true ++ a1 := by rw [← List.replicate_succ']
  simpa [addLenTerm, hiter] using h

/-- `OracleTerm` multiplying the lengths of `cnt` and `base` in unary. -/
def mulLenTerm (cnt base : OracleTerm) : OracleTerm :=
  .iter2 cnt (.constWord []) base (addLenTerm (.var 1) (.var 0)) (.var 1)

/-- Specification of `mulLenTerm`: returns `List.replicate (|vc| * |vb|) true` within
`bc + bb + 1 + |vc| * (4 * |vb| + 6) + 1` steps. -/
theorem runsWithin_mulLen {A : Oracle} {env : List Word} {cnt base : OracleTerm} {vc vb : Word}
    {bc bb : Nat} (hc : RunsWithin A env cnt vc bc) (hb : RunsWithin A env base vb bb) :
    RunsWithin A env (mulLenTerm cnt base) (List.replicate (vc.length * vb.length) true)
      (bc + 1 + bb + vc.length * ((1 + 1 + 1 + vb.length * (2 + 1 + 1) + 1) + 1 + 1) + 1) := by
  -- Track `a2 = vb` as an invariant via `runsWithin_iter2_simple`?
  -- Wait: in `runsWithin_iter2_simple`, `bs1` must be uniform over all `a2`!
  -- Here `a2` stays fixed at `vb` throughout! So we prove a 10-line specialized `iter2` lemma
  -- keeping `a2 = vb` constant!
  have hloop : ∀ (w a1 : Word) (tr0 : List Word),
      ∃ tr rem,
        evalIter2 A (w.length * ((1 + 1 + 1 + vb.length * (2 + 1 + 1) + 1) + 1 + 1)) env
          (addLenTerm (.var 1) (.var 0)) (.var 1) w a1 vb tr0 =
          some (List.replicate (w.length * vb.length) true ++ a1, tr, rem) := by
    intro w
    induction w with
    | nil => intro a1 tr0; exact ⟨tr0, 0, by simp [evalIter2]⟩
    | cons b w' ih =>
      intro a1 tr0
      let bs1 := 1 + 1 + 1 + vb.length * (2 + 1 + 1) + 1
      let L := w'.length * (bs1 + 1 + 1)
      have h1 := runsWithin_addLen (A := A) (env := a1 :: vb :: (b :: w') :: env)
        (runsWithin_var A _ 1) (runsWithin_var A _ 0)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some] at h1
      rcases h1 with ⟨tr1, r1, hev1⟩
      have h1' := evalTerm_mono_fuel hev1 (1 + L)
      have hrem1 := evalTerm_rem_le h1'
      have h2 := runsWithin_var A (a1 :: vb :: (b :: w') :: env) 1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some] at h2
      rcases h2 with ⟨tr2, r2, hev2⟩
      have h2' := evalTerm_mono_fuel_le hev2 (show 1 ≤ r1 + (1 + L) by omega)
      have hrem2 := evalTerm_rem_le h2'
      obtain ⟨trr, remr, hrec⟩ := ih (List.replicate vb.length true ++ a1) (tr0 ++ tr1 ++ tr2)
      let rem2 := r2 + (r1 + (1 + L) - 1)
      have hrec' := (evalTerm_and_iter_mono_fuel A (rem2 - L) L).2
        env (addLenTerm (.var 1) (.var 0)) (.var 1) w'
        (List.replicate vb.length true ++ a1) vb (tr0 ++ tr1 ++ tr2) _ trr remr hrec
      rw [Nat.add_sub_of_le (show L ≤ rem2 by omega)] at hrec'
      refine ⟨trr, remr + (rem2 - L), ?_⟩
      rw [show (b :: w').length * (bs1 + 1 + 1) = (bs1 + (1 + L)) + 1 by simp [L, Nat.succ_mul]; omega]
      rw [evalIter2, h1']; dsimp only
      rw [Nat.min_eq_left hrem1, h2']; dsimp only
      rw [Nat.min_eq_left hrem2, hrec']
      congr 1; congr 1
      rw [List.length_cons, Nat.succ_mul, List.replicate_add, List.append_assoc]
  rcases hc with ⟨trc, rc, hevc⟩
  rcases hb with ⟨trb, rb, hevb⟩
  let bs1 := 1 + 1 + 1 + vb.length * (2 + 1 + 1) + 1
  let L := vc.length * (bs1 + 1 + 1)
  have hc' := evalTerm_mono_fuel hevc (1 + bb + L)
  have hremc := evalTerm_rem_le hc'
  have hi1' := evalTerm_mono_fuel_le (by rw [evalTerm] : evalTerm A 1 env (.constWord []) = some ([], [], 0))
    (show 1 ≤ rc + (1 + bb + L) by omega)
  have hrem1 := evalTerm_rem_le hi1'
  have hb' := evalTerm_mono_fuel_le hevb (show bb ≤ 0 + (rc + (1 + bb + L) - 1) by omega)
  have hrem2 := evalTerm_rem_le hb'
  obtain ⟨trr, remr, hlp⟩ := hloop vc [] (trc ++ [] ++ trb)
  let rem2 := rb + (rc + (1 + bb + L) - 1 - bb)
  have hlp' := (evalTerm_and_iter_mono_fuel A (rem2 - L) L).2
    env (addLenTerm (.var 1) (.var 0)) (.var 1) vc [] vb (trc ++ [] ++ trb) _ trr remr hlp
  rw [Nat.add_sub_of_le (show L ≤ rem2 by omega)] at hlp'
  refine ⟨trr, remr + (rem2 - L), ?_⟩
  rw [show bc + 1 + bb + L + 1 = (bc + (1 + bb + L)) + 1 by omega]
  unfold mulLenTerm
  rw [evalTerm, hc']; dsimp only
  rw [Nat.min_eq_left hremc, hi1']; dsimp only
  rw [Nat.min_eq_left hrem1, hb']; dsimp only
  rw [Nat.min_eq_left hrem2]
  simp only [Nat.zero_add, List.append_nil] at hlp' ⊢
  exact hlp'

/-- `OracleTerm` raising `|base|` to power `d` in unary. -/
def powLenTerm : Nat → OracleTerm → OracleTerm
  | 0, _ => .constWord [true]
  | d + 1, base => mulLenTerm (powLenTerm d base) base

/-- `OracleTerm` computing a unary word of exact length `polyBound c d |var 0| = c * (|var 0| + 1)^d + c`. -/
def polyUnaryTerm (c d : Nat) : OracleTerm :=
  addLenTerm (.constWord (List.replicate c true))
    (mulLenTerm (.constWord (List.replicate c true))
      (powLenTerm d (.consBit true (.var 0))))

/-- Polynomial fuel bound sufficient for `powLenTerm d (.consBit true (.var 0))`. -/
def powUnaryFuel : Nat → Nat → Nat
  | 0, _ => 1
  | d + 1, n => powUnaryFuel d n + 1 + 2 + (n + 1) ^ d * (4 * (n + 1) + 6) + 1

/-- Specification of `powLenTerm d (.consBit true (.var 0))`: computes `1^{(|x| + 1)^d}` within
`powUnaryFuel d |x|` steps. -/
theorem runsWithin_powUnary (d : Nat) (A : Oracle) (x : Word) (rest : List Word) :
    RunsWithin A (x :: rest) (powLenTerm d (.consBit true (.var 0)))
      (List.replicate ((x.length + 1) ^ d) true) (powUnaryFuel d x.length) := by
  induction d with
  | zero =>
    simpa [powLenTerm, powUnaryFuel] using runsWithin_constWord A (x :: rest) [true]
  | succ d ih =>
    have hbase : RunsWithin A (x :: rest) (.consBit true (.var 0)) (true :: x) 2 :=
      runsWithin_consBit (runsWithin_var A (x :: rest) 0) true
    have hm := runsWithin_mulLen ih hbase
    have hlen : (List.replicate ((x.length + 1) ^ d) true).length * (true :: x).length =
        (x.length + 1) ^ (d + 1) := by
      simp [pow_succ]
    have hfuel : powUnaryFuel d x.length + 1 + 2 +
        (List.replicate ((x.length + 1) ^ d) true).length *
          ((1 + 1 + 1 + (true :: x).length * (2 + 1 + 1) + 1) + 1 + 1) + 1 =
        powUnaryFuel (d + 1) x.length := by
      simp [powUnaryFuel]; ring
    rw [hlen, hfuel] at hm
    exact hm

/-- Tight polynomial upper bound `powUnaryFuel d n ≤ (15 * d + 1) * (n + 1)^(d + 1)`. -/
theorem powUnaryFuel_le_poly (d n : Nat) :
    powUnaryFuel d n ≤ (15 * d + 1) * (n + 1) ^ (d + 1) := by
  induction d with
  | zero => simp [powUnaryFuel]
  | succ d ih =>
    simp only [powUnaryFuel]
    have hmono : (n + 1) ^ (d + 1) ≤ (n + 1) ^ (d + 2) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ _)
    have hterm : (n + 1) ^ d * (4 * (n + 1) + 6) ≤ 10 * (n + 1) ^ (d + 1) := by
      have h1 : 4 * (n + 1) + 6 ≤ 10 * (n + 1) := by omega
      calc
        (n + 1) ^ d * (4 * (n + 1) + 6) ≤ (n + 1) ^ d * (10 * (n + 1)) :=
          Nat.mul_le_mul_left _ h1
        _ = 10 * (n + 1) ^ (d + 1) := by rw [pow_succ]; ring
    have h4 : 4 ≤ 4 * (n + 1) ^ (d + 2) := by
      have : 1 ≤ (n + 1) ^ (d + 2) := Nat.one_le_pow _ _ (Nat.succ_pos n); omega
    have ha := Nat.mul_le_mul_left (15 * d + 1) hmono
    have hb := Nat.mul_le_mul_left 10 hmono
    calc
      powUnaryFuel d n + 1 + 2 + (n + 1) ^ d * (4 * (n + 1) + 6) + 1
          ≤ (15 * d + 1) * (n + 1) ^ (d + 1) + 4 + 10 * (n + 1) ^ (d + 1) := by omega
      _ ≤ (15 * d + 1) * (n + 1) ^ (d + 2) + 4 * (n + 1) ^ (d + 2) + 10 * (n + 1) ^ (d + 2) := by omega
      _ ≤ (15 * (d + 1) + 1) * (n + 1) ^ (d + 1 + 1) := by
            have : (15 * d + 1) * (n + 1) ^ (d + 2) + 4 * (n + 1) ^ (d + 2) +
                10 * (n + 1) ^ (d + 2) = (15 * d + 15) * (n + 1) ^ (d + 2) := by ring
            rw [this]
            exact Nat.mul_le_mul_right _ (by omega)

/-- Fuel upper bound for `polyUnaryTerm c d` on input length `n`. -/
def polyUnaryFuel (c d n : Nat) : Nat :=
  (15 * d + 14 * c + 12) * (n + 1) ^ (d + 1)

/-- Specification of `polyUnaryTerm c d`: computes `List.replicate (polyBound c d |x|) true`
within `polyUnaryFuel c d |x|` steps. -/
theorem runsWithin_polyUnary (c d : Nat) (A : Oracle) (x : Word) (rest : List Word) :
    RunsWithin A (x :: rest) (polyUnaryTerm c d)
      (List.replicate (polyBound c d x.length) true) (polyUnaryFuel c d x.length) := by
  have hpow := runsWithin_powUnary d A x rest
  have hmul := runsWithin_mulLen (runsWithin_constWord A (x :: rest) (List.replicate c true)) hpow
  have hadd := runsWithin_addLen (runsWithin_constWord A (x :: rest) (List.replicate c true)) hmul
  have hval : List.replicate (List.replicate c true).length true ++
      List.replicate ((List.replicate c true).length * (List.replicate ((x.length + 1) ^ d) true).length) true =
      List.replicate (polyBound c d x.length) true := by
    rw [List.length_replicate, List.length_replicate,
      List.replicate_append_replicate, polyBound, Nat.add_comm]
  rw [hval] at hadd
  refine runsWithin_mono hadd ?_
  have hpf := powUnaryFuel_le_poly d x.length
  have h1 : 1 ≤ (x.length + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos x.length)
  have hmono : (x.length + 1) ^ d ≤ (x.length + 1) ^ (d + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_succ d)
  simp only [List.length_replicate, polyUnaryFuel]
  have hmul_c : c * (4 * (x.length + 1) ^ d + 6) ≤ 10 * c * (x.length + 1) ^ (d + 1) := by
    calc
      c * (4 * (x.length + 1) ^ d + 6)
          ≤ c * (4 * (x.length + 1) ^ (d + 1) + 6 * (x.length + 1) ^ (d + 1)) := by
              apply Nat.mul_le_mul_left; omega
      _ = 10 * c * (x.length + 1) ^ (d + 1) := by ring
  have h4c : 4 * c ≤ 4 * c * (x.length + 1) ^ (d + 1) := Nat.le_mul_of_pos_right _ h1
  have h12 : 12 ≤ 12 * (x.length + 1) ^ (d + 1) := Nat.le_mul_of_pos_right _ h1
  nlinarith

/-- `OracleTerm` testing `|t₁| > |t₂|` by popping `|t₂|` elements from `t₁`. -/
def gtLenTerm (t₁ t₂ : OracleTerm) : OracleTerm :=
  .iter2 t₂ t₁ (.constWord []) (.tailWord (.var 0)) (.constWord [])

/-- Specification of `gtLenTerm`: returns `v₁.drop v₂.length` (non-empty iff `|v₂| < |v₁|`). -/
theorem runsWithin_gtLen {A : Oracle} {env : List Word} {t₁ t₂ : OracleTerm} {v₁ v₂ : Word}
    {b₁ b₂ : Nat} (h1 : RunsWithin A env t₁ v₁ b₁) (h2 : RunsWithin A env t₂ v₂ b₂) :
    RunsWithin A env (gtLenTerm t₁ t₂) (v₁.drop v₂.length)
      (b₂ + b₁ + 1 + v₂.length * (2 + 1 + 1) + 1) := by
  have h := runsWithin_iter2_simple (bs1 := 2) (bs2 := 1)
    (fun a1 _ => a1.tail) (fun _ _ => []) h2 h1 (runsWithin_constWord A env [])
    (fun a1 a2 vrem _ => ⟨runsWithin_tailWord (runsWithin_var A _ 0),
      runsWithin_constWord A _ []⟩)
  have hiter : ∀ (k : Nat) (a1 a2 : Word),
      ((fun p : Word × Word => (p.1.tail, ([] : Word)))^[k] (a1, a2)).1 = a1.drop k := by
    intro k
    induction k with
    | zero => intro a1 a2; simp
    | succ k ih =>
      intro a1 a2
      rw [Function.iterate_succ_apply, ih]
      cases a1 <;> simp
  simpa [gtLenTerm, hiter] using h

/-- Finite exception-table lookup wrapping `fallback`: if `var 0` matches the first `(w, b)` in
`exc`, outputs `[true]` if `b` else `[]`; otherwise runs `fallback`. -/
def patchTableTerm : List (Word × Bool) → OracleTerm → OracleTerm
  | [], fallback => fallback
  | (w, b) :: rest, fallback =>
      .ite (.eqWord (.var 0) (.constWord w))
        (.constWord (if b then [true] else []))
        (patchTableTerm rest fallback)

/-- Reference lookup in a finite exception table `exc : List (Word × Bool)`. -/
def lookupTable (exc : List (Word × Bool)) (x : Word) : Option Bool :=
  match exc with
  | [] => none
  | (w, b) :: rest => if x == w then some b else lookupTable rest x

/-- Specification of `patchTableTerm`: evaluates to the patched bit on hits and to `fallback`
on misses, adding at most `5 * exc.length` fuel. -/
theorem runsWithin_patchTable {A : Oracle} {x : Word} {restEnv : List Word}
    (exc : List (Word × Bool)) {fallback : OracleTerm} {vf : Word} {bf : Nat}
    (hf : RunsWithin A (x :: restEnv) fallback vf bf) :
    RunsWithin A (x :: restEnv) (patchTableTerm exc fallback)
      (match lookupTable exc x with
       | some b => if b then [true] else []
       | none => vf)
      (bf + 5 * exc.length) := by
  induction exc with
  | nil =>
    simpa [patchTableTerm, lookupTable] using hf
  | cons wb rest ih =>
    rcases wb with ⟨w, b⟩
    have heq : RunsWithin A (x :: restEnv) (.eqWord (.var 0) (.constWord w))
        (if x == w then [true] else []) 3 :=
      runsWithin_eqWord (runsWithin_var A (x :: restEnv) 0) (runsWithin_constWord A (x :: restEnv) w)
    cases hxw : (x == w) with
    | true =>
      have hite := runsWithin_ite (t := .constWord (if b then [true] else []))
        (e := patchTableTerm rest fallback) heq
        (by simpa [hxw] using runsWithin_constWord A (x :: restEnv) (if b then [true] else []))
      refine runsWithin_mono ?_ (show 3 + 1 + 1 ≤ bf + 5 * (rest.length + 1) by omega)
      simpa [patchTableTerm, lookupTable, hxw] using hite
    | false =>
      have hite := runsWithin_ite (t := .constWord (if b then [true] else []))
        (e := patchTableTerm rest fallback) heq (by simpa [hxw] using ih)
      refine runsWithin_mono ?_ (show 3 + (bf + 5 * rest.length) + 1 ≤ bf + 5 * (rest.length + 1) by omega)
      simpa [patchTableTerm, lookupTable, hxw] using hite

/-- Two-fold OR amplification `RP^A ⊆ BPP^A` (`inRP_subset_inBPP`), using `polyUnaryTerm` to split
a `2 * R`-bit coin string into two independent `R`-bit strings. -/
theorem inRP_subset_inBPP {A : Oracle} {L : Word → Prop} (h : InRP A L) : InBPP A L := by
  rcases h with ⟨M, ⟨hM_halt, hM_rp⟩, hM_dec⟩
  -- Split `r` (in `var 1`, length `2 * R`) into `r1 = (r.take R).reverse` and `r2 = r.drop R`:
  -- Wait: inside `iter2` over `R_word` (in env `[x, r]`):
  --   `a1` starts `[]`, `a2` starts `var 1` (`r`).
  --   `step1`: `ite (headWord (var 1)) (consBit true (var 0)) (consBit false (var 0))` — wait,
  --   `headWord` returns `[b]` which is non-empty for BOTH `true` and `false`!
  --   Instead test `eqWord (headWord (var 1)) (constWord [true])`!
  --   `step2`: `tailWord (var 1)`.
  -- After `R` steps: `a1 = (r.take R).reverse`!
  -- And `r2 = r.drop R` is simply `gtLenTerm (var 1) R_word` (which literally returns `r.drop R`!!)!
  let split1Term : OracleTerm :=
    .iter2 (.var 0) (.constWord []) (.var 2)
      (.ite (.eqWord (.headWord (.var 1)) (.constWord [true]))
        (.consBit true (.var 0)) (.consBit false (.var 0)))
      (.tailWord (.var 1))
  let bodyTerm : OracleTerm :=
    .letIn (polyUnaryTerm M.rC M.rD)
      (.ite (.call2 (.var 1) split1Term M.machine)
        (.constWord [true])
        (.call2 (.var 1) (gtLenTerm (.var 2) (.var 0)) M.machine))
  -- Compute explicit polynomial fuel `(c', d')` dominating `bodyTerm`:
  let deg := max (M.rD + 1) M.tD
  let coeff := 15 * M.rD + 50 * M.rC + 4 * M.tC + 30
  let B : BPPOracleProg :=
    { machine := bodyTerm
      rC := 2 * M.rC
      rD := M.rD
      tC := coeff
      tD := deg }
  have hcl : ∀ n, B.coinLen n = 2 * M.coinLen n := by
    intro n; simp [B, BPPOracleProg.coinLen, polyBound]; ring
  have hsplit1 : ∀ (x r : Word) (R : Nat), R ≤ r.length →
      RunsWithin A [List.replicate R true, x, r] split1Term (r.take R).reverse
        (1 + 1 + 1 + R * (9 + 2 + 1) + 1) := by
    intro x r R hR
    have hstep : ∀ (a1 a2 vrem : Word), vrem ≠ [] →
        RunsWithin A (a1 :: a2 :: vrem :: [List.replicate R true, x, r])
          (.ite (.eqWord (.headWord (.var 1)) (.constWord [true]))
            (.consBit true (.var 0)) (.consBit false (.var 0)))
          ((match a2 with | [] => false | b :: _ => b) :: a1) 9 ∧
        RunsWithin A (a1 :: a2 :: vrem :: [List.replicate R true, x, r])
          (.tailWord (.var 1)) a2.tail 2 := by
      intro a1 a2 vrem _
      refine ⟨?_, runsWithin_tailWord (runsWithin_var A _ 1)⟩
      have hhd := runsWithin_headWord (runsWithin_var A (a1 :: a2 :: vrem :: [List.replicate R true, x, r]) 1)
      have heq := runsWithin_eqWord hhd (runsWithin_constWord A _ [true])
      cases a2 with
      | nil =>
        have hfalse : (wordHead [] == [true]) = false := rfl
        have hite := runsWithin_ite (t := .consBit true (.var 0)) (e := .consBit false (.var 0))
          heq (by simpa [hfalse] using runsWithin_consBit (runsWithin_var A _ 0) false)
        exact runsWithin_mono (by simpa [hfalse] using hite) (by omega)
      | cons b tl =>
        cases b with
        | true =>
          have htrue : (wordHead (true :: tl) == [true]) = true := rfl
          have hite := runsWithin_ite (t := .consBit true (.var 0)) (e := .consBit false (.var 0))
            heq (by simpa [htrue] using runsWithin_consBit (runsWithin_var A _ 0) true)
          exact runsWithin_mono (by simpa [htrue] using hite) (by omega)
        | false =>
          have hfalse : (wordHead (false :: tl) == [true]) = false := rfl
          have hite := runsWithin_ite (t := .consBit true (.var 0)) (e := .consBit false (.var 0))
            heq (by simpa [hfalse] using runsWithin_consBit (runsWithin_var A _ 0) false)
          exact runsWithin_mono (by simpa [hfalse] using hite) (by omega)
    have hrun := runsWithin_iter2_simple (bs1 := 9) (bs2 := 2)
      (fun a1 a2 => (match a2 with | [] => false | b :: _ => b) :: a1)
      (fun _ a2 => a2.tail)
      (runsWithin_var A _ 0) (runsWithin_constWord A _ []) (runsWithin_var A _ 2) hstep
    have hiter : ∀ (k : Nat) (a1 a2 : Word), k ≤ a2.length →
        ((fun p : Word × Word => ((match p.2 with | [] => false | b :: _ => b) :: p.1, p.2.tail))^[k]
          (a1, a2)).1 = (a2.take k).reverse ++ a1 := by
      intro k
      induction k with
      | zero => intro a1 a2 _; simp
      | succ k ih =>
        intro a1 a2 hk
        cases a2 with
        | nil => simp at hk
        | cons b tl =>
          rw [Function.iterate_succ_apply]
          simp only [List.tail_cons]
          rw [ih (b :: a1) tl (by simp at hk; omega)]
          simp [List.take_succ_cons, List.reverse_cons]
    have hval := hiter R [] r hR
    simpa [split1Term, hval] using hrun
  have hB_run : ∀ (x r : Word), r.length = 2 * M.coinLen x.length →
      ∃ v, RunsWithin A [x, r] bodyTerm v (B.fuel x.length) ∧
        (!v.isEmpty) = (M.evalCoin A x (r.take (M.coinLen x.length)).reverse ||
          M.evalCoin A x (r.drop (M.coinLen x.length))) := by
    intro x r hr
    set R := M.coinLen x.length
    have hRle : R ≤ r.length := by omega
    have hlen1 : (r.take R).reverse.length = R := by simp [List.length_take, hRle]
    have hlen2 : (r.drop R).length = R := by simp [List.length_drop]; omega
    rcases Option.isSome_iff_exists.mp (hM_halt x (r.take R).reverse hlen1) with ⟨⟨v1, tr1, rem1⟩, hv1⟩
    rcases Option.isSome_iff_exists.mp (hM_halt x (r.drop R) hlen2) with ⟨⟨v2, tr2, rem2⟩, hv2⟩
    have hpu := runsWithin_polyUnary M.rC M.rD A x [r]
    have hsp := hsplit1 x r R hRle
    have hc1 : RunsWithin A [List.replicate R true, x, r]
        (.call2 (.var 1) split1Term M.machine) v1
        (1 + (1 + 1 + 1 + R * (9 + 2 + 1) + 1) + M.fuel x.length + 1) :=
      runsWithin_call2 (runsWithin_var A _ 1) hsp ⟨tr1, rem1, hv1⟩
    have hgt : RunsWithin A [List.replicate R true, x, r]
        (gtLenTerm (.var 2) (.var 0)) (r.drop R)
        (1 + 1 + 1 + R * (2 + 1 + 1) + 1) := by
      simpa using runsWithin_gtLen (runsWithin_var A [List.replicate R true, x, r] 2)
        (runsWithin_var A [List.replicate R true, x, r] 0)
    have hc2 : RunsWithin A [List.replicate R true, x, r]
        (.call2 (.var 1) (gtLenTerm (.var 2) (.var 0)) M.machine) v2
        (1 + (1 + 1 + 1 + R * (2 + 1 + 1) + 1) + M.fuel x.length + 1) :=
      runsWithin_call2 (runsWithin_var A _ 1) hgt ⟨tr2, rem2, hv2⟩
    have hfuel_ok : ∀ n,
        polyUnaryFuel M.rC M.rD n +
          ((1 + (1 + 1 + 1 + M.coinLen n * (9 + 2 + 1) + 1) + M.fuel n + 1) +
            (1 + (1 + 1 + 1 + M.coinLen n * (2 + 1 + 1) + 1) + M.fuel n + 1) + 1) + 1 ≤
          B.fuel n := by
      intro n
      have h1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hpow1 : (n + 1) ^ (M.rD + 1) ≤ (n + 1) ^ deg :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
      have hpow2 : (n + 1) ^ M.rD ≤ (n + 1) ^ deg :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (Nat.le_succ _) (le_max_left _ _))
      have hpow3 : (n + 1) ^ M.tD ≤ (n + 1) ^ deg :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
      have hR_le : M.coinLen n ≤ 2 * M.rC * (n + 1) ^ deg := by
        simp only [BPPOracleProg.coinLen, polyBound]
        have ha := Nat.mul_le_mul_left M.rC hpow2
        have hb : M.rC ≤ M.rC * (n + 1) ^ deg := Nat.le_mul_of_pos_right _ h1
        nlinarith
      have hF_le : M.fuel n ≤ 2 * M.tC * (n + 1) ^ deg := by
        simp only [BPPOracleProg.fuel, polyBound]
        have ha := Nat.mul_le_mul_left M.tC hpow3
        have hb : M.tC ≤ M.tC * (n + 1) ^ deg := Nat.le_mul_of_pos_right _ h1
        nlinarith
      have hPU_le : polyUnaryFuel M.rC M.rD n ≤ (15 * M.rD + 14 * M.rC + 12) * (n + 1) ^ deg := by
        exact Nat.mul_le_mul_left _ hpow1
      have hB_ge : (15 * M.rD + 50 * M.rC + 4 * M.tC + 30) * (n + 1) ^ deg ≤ B.fuel n := by
        simp only [B, BPPOracleProg.fuel, polyBound, coeff]
        omega
      have h16 : 16 * M.coinLen n ≤ 32 * M.rC * (n + 1) ^ deg := by nlinarith
      have h2f : 2 * M.fuel n ≤ 4 * M.tC * (n + 1) ^ deg := by nlinarith
      have h18 : 18 ≤ 18 * (n + 1) ^ deg := Nat.le_mul_of_pos_right _ h1
      calc
        polyUnaryFuel M.rC M.rD n +
            ((1 + (1 + 1 + 1 + M.coinLen n * (9 + 2 + 1) + 1) + M.fuel n + 1) +
              (1 + (1 + 1 + 1 + M.coinLen n * (2 + 1 + 1) + 1) + M.fuel n + 1) + 1) + 1
            = polyUnaryFuel M.rC M.rD n + 16 * M.coinLen n + 2 * M.fuel n + 14 := by ring
        _ ≤ (15 * M.rD + 14 * M.rC + 12) * (n + 1) ^ deg + 32 * M.rC * (n + 1) ^ deg +
              4 * M.tC * (n + 1) ^ deg + 18 * (n + 1) ^ deg := by omega
        _ = (15 * M.rD + 46 * M.rC + 4 * M.tC + 30) * (n + 1) ^ deg := by ring
        _ ≤ (15 * M.rD + 50 * M.rC + 4 * M.tC + 30) * (n + 1) ^ deg :=
              Nat.mul_le_mul_right _ (by omega)
        _ ≤ B.fuel n := hB_ge
    have hM1 : M.evalCoin A x (r.take R).reverse = !v1.isEmpty := by
      simp [BPPOracleProg.evalCoin, hv1]
    have hM2 : M.evalCoin A x (r.drop R) = !v2.isEmpty := by
      simp [BPPOracleProg.evalCoin, hv2]
    cases hv1e : v1.isEmpty with
    | false =>
      have hite := runsWithin_ite (t := .constWord [true])
        (e := .call2 (.var 1) (gtLenTerm (.var 2) (.var 0)) M.machine)
        hc1 (by simpa [hv1e] using runsWithin_constWord A _ [true])
      have hlet := runsWithin_letIn hpu hite
      refine ⟨[true], runsWithin_mono hlet (le_trans (by omega) (hfuel_ok x.length)), ?_⟩
      simp [hM1, hv1e]
    | true =>
      have hite := runsWithin_ite (t := .constWord [true])
        (e := .call2 (.var 1) (gtLenTerm (.var 2) (.var 0)) M.machine)
        hc1 (by simpa [hv1e] using hc2)
      have hlet := runsWithin_letIn hpu hite
      refine ⟨v2, runsWithin_mono hlet (hfuel_ok x.length), ?_⟩
      simp [hM1, hM2, hv1e]
  -- Count `B.acceptCount A x` via product bijection `(Fin (2*R) → Bool) ≃ (Fin R → Bool) × (Fin R → Bool)`:
  have hB_count : ∀ x : Word,
      2 ^ (2 * M.coinLen x.length) - B.acceptCount A x =
        (2 ^ (M.coinLen x.length) - M.acceptCount A x) *
        (2 ^ (M.coinLen x.length) - M.acceptCount A x) := by
    intro x
    set R := M.coinLen x.length with hR_def
    have hcl' : B.coinLen x.length = 2 * R := by rw [hcl, hR_def]
    have hBeval : ∀ r : Word, r.length = 2 * R →
        B.evalCoin A x r = (M.evalCoin A x (r.take R).reverse || M.evalCoin A x (r.drop R)) := by
      intro r hr
      obtain ⟨v, ⟨tr, rem, hev⟩, hv⟩ := hB_run x r hr
      have h1 : B.evalCoin A x r = !v.isEmpty := by
        unfold BPPOracleProg.evalCoin; dsimp only [B]; rw [hev]
      rw [h1, hv]
    let ePair : (Fin (B.coinLen x.length) → Bool) ≃ (Fin R → Bool) × (Fin R → Bool) :=
      { toFun := fun f =>
          (fun i => f ⟨R - 1 - i.val, by rw [hcl']; omega⟩,
           fun i => f ⟨R + i.val, by rw [hcl']; omega⟩)
        invFun := fun p i =>
          if h : i.val < R then p.1 ⟨R - 1 - i.val, by omega⟩
          else p.2 ⟨i.val - R, by have hi : i.val < 2 * R := (by rw [← hcl']; exact i.isLt); omega⟩
        left_inv := fun f => by
          funext i
          by_cases h : i.val < R
          · simp only [h, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨g1, g2⟩ => by
          ext i
          · have hlt : R - 1 - i.val < R := by omega
            simp only [hlt, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
          · have hge : ¬ (R + i.val < R) := by omega
            simp only [hge, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega }
    have htake : ∀ f : Fin (B.coinLen x.length) → Bool,
        ((List.ofFn f).take R).reverse = List.ofFn (ePair f).1 := by
      intro f
      apply List.ext_getElem
      · simp [hcl']; omega
      · intro i hi1 hi2
        simp only [List.getElem_reverse, List.getElem_take, List.getElem_ofFn,
          List.length_take, List.length_ofFn, ePair]
        congr 1
        apply Fin.ext
        simp only [hcl']
        have hmin : min R (2 * R) = R := by omega
        omega
    have hdrop : ∀ f : Fin (B.coinLen x.length) → Bool,
        (List.ofFn f).drop R = List.ofFn (ePair f).2 := by
      intro f
      apply List.ext_getElem
      · simp [hcl']; omega
      · intro i hi1 hi2
        simp only [List.getElem_drop, List.getElem_ofFn, ePair]
        congr 1
    have hrej : (Finset.univ.filter (fun f : Fin (B.coinLen x.length) → Bool =>
        B.evalCoin A x (List.ofFn f) = false)).card =
        (Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A x (List.ofFn g) = false)).card *
        (Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A x (List.ofFn g) = false)).card := by
      let S := Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A x (List.ofFn g) = false)
      have heq_card : (Finset.univ.filter (fun f : Fin (B.coinLen x.length) → Bool =>
          B.evalCoin A x (List.ofFn f) = false)).card = (S ×ˢ S).card := by
        apply Finset.card_bij (fun f _ => ePair f)
        · intro f hf
          rw [Finset.mem_filter] at hf
          have hfl := hBeval (List.ofFn f) (by rw [List.length_ofFn, hcl'])
          rw [htake f, hdrop f, hf.2] at hfl
          have hboth : M.evalCoin A x (List.ofFn (ePair f).1) = false ∧
              M.evalCoin A x (List.ofFn (ePair f).2) = false := by
            cases h1 : M.evalCoin A x (List.ofFn (ePair f).1) <;>
            cases h2 : M.evalCoin A x (List.ofFn (ePair f).2) <;>
            · rw [h1, h2] at hfl; first | exact ⟨rfl, rfl⟩ | cases hfl
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩⟩
        · intro f1 _ f2 _ h; exact ePair.injective h
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          refine ⟨ePair.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ePair.apply_symm_apply p⟩
          rw [hBeval (List.ofFn (ePair.symm p)) (by rw [List.length_ofFn, hcl']), htake, hdrop,
            ePair.apply_symm_apply]
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          rw [h1', h2']
          rfl
      rw [heq_card, Finset.card_product]
    have hcompB : B.acceptCount A x + (Finset.univ.filter (fun f : Fin (B.coinLen x.length) → Bool =>
        B.evalCoin A x (List.ofFn f) = false)).card = 2 ^ (2 * R) := by
      unfold BPPOracleProg.acceptCount
      have hdisj : Disjoint
          (Finset.univ.filter (fun f : Fin (B.coinLen x.length) → Bool => B.evalCoin A x (List.ofFn f) = true))
          (Finset.univ.filter (fun f : Fin (B.coinLen x.length) → Bool => B.evalCoin A x (List.ofFn f) = false)) := by
        rw [Finset.disjoint_left]
        intro f h1 h2
        rw [Finset.mem_filter] at h1 h2
        rw [h1.2] at h2; cases h2.2
      have hunion :
          (Finset.univ.filter (fun f : Fin (B.coinLen x.length) → Bool => B.evalCoin A x (List.ofFn f) = true)) ∪
          (Finset.univ.filter (fun f : Fin (B.coinLen x.length) → Bool => B.evalCoin A x (List.ofFn f) = false)) =
          Finset.univ := by
        ext f
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases B.evalCoin A x (List.ofFn f) <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      simp [hcl']
    have hcompM : M.acceptCount A x + (Finset.univ.filter (fun g : Fin R → Bool =>
        M.evalCoin A x (List.ofFn g) = false)).card = 2 ^ R := by
      unfold BPPOracleProg.acceptCount
      have hdisj : Disjoint
          (Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A x (List.ofFn g) = true))
          (Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A x (List.ofFn g) = false)) := by
        rw [Finset.disjoint_left]
        intro g h1 h2
        rw [Finset.mem_filter] at h1 h2
        rw [h1.2] at h2; cases h2.2
      have hunion :
          (Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A x (List.ofFn g) = true)) ∪
          (Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A x (List.ofFn g) = false)) =
          Finset.univ := by
        ext g
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases M.evalCoin A x (List.ofFn g) <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      simp
    have hsubB : 2 ^ (2 * R) - B.acceptCount A x =
        (Finset.univ.filter (fun f : Fin (B.coinLen x.length) → Bool =>
          B.evalCoin A x (List.ofFn f) = false)).card := by omega
    have hsubM : 2 ^ R - M.acceptCount A x =
        (Finset.univ.filter (fun g : Fin R → Bool =>
          M.evalCoin A x (List.ofFn g) = false)).card := by omega
    rw [hsubB, hsubM]
    exact hrej
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · intro x r hr
    obtain ⟨v, ⟨tr, rem, hev⟩, _⟩ := hB_run x r (by rwa [hcl] at hr)
    simp [B, hev]
  · intro x
    have hc := hB_count x
    have hleB : B.acceptCount A x ≤ 2 ^ (2 * M.coinLen x.length) := by
      unfold BPPOracleProg.acceptCount
      have := Finset.card_le_card (Finset.filter_subset
        (fun f : Fin (B.coinLen x.length) → Bool => B.evalCoin A x (List.ofFn f) = true) Finset.univ)
      simpa [hcl] using this
    have hleM : M.acceptCount A x ≤ 2 ^ (M.coinLen x.length) := by
      unfold BPPOracleProg.acceptCount
      have := Finset.card_le_card (Finset.filter_subset
        (fun f : Fin (M.coinLen x.length) → Bool => M.evalCoin A x (List.ofFn f) = true) Finset.univ)
      simpa using this
    have hpow2 : 2 ^ (2 * M.coinLen x.length) = 2 ^ (M.coinLen x.length) * 2 ^ (M.coinLen x.length) := by
      rw [← pow_add]; congr 1; omega
    have haddB : B.acceptCount A x + (2 ^ (2 * M.coinLen x.length) - B.acceptCount A x) =
        2 ^ (2 * M.coinLen x.length) := Nat.add_sub_of_le hleB
    rw [hcl]
    rcases hM_rp x with hhi | hzero
    · left
      have hrej_le : 2 * (2 ^ (M.coinLen x.length) - M.acceptCount A x) ≤ 2 ^ (M.coinLen x.length) := by omega
      have hsq : 4 * ((2 ^ (M.coinLen x.length) - M.acceptCount A x) *
          (2 ^ (M.coinLen x.length) - M.acceptCount A x)) ≤
          2 ^ (M.coinLen x.length) * 2 ^ (M.coinLen x.length) := by nlinarith
      omega
    · right
      rw [hzero, Nat.sub_zero, ← hpow2] at hc
      omega
  · intro x
    have hc := hB_count x
    have hleB : B.acceptCount A x ≤ 2 ^ (2 * M.coinLen x.length) := by
      unfold BPPOracleProg.acceptCount
      have := Finset.card_le_card (Finset.filter_subset
        (fun f : Fin (B.coinLen x.length) → Bool => B.evalCoin A x (List.ofFn f) = true) Finset.univ)
      simpa [hcl] using this
    have hleM : M.acceptCount A x ≤ 2 ^ (M.coinLen x.length) := by
      unfold BPPOracleProg.acceptCount
      have := Finset.card_le_card (Finset.filter_subset
        (fun f : Fin (M.coinLen x.length) → Bool => M.evalCoin A x (List.ofFn f) = true) Finset.univ)
      simpa using this
    have hpow2 : 2 ^ (2 * M.coinLen x.length) = 2 ^ (M.coinLen x.length) * 2 ^ (M.coinLen x.length) := by
      rw [← pow_add]; congr 1; omega
    have haddB : B.acceptCount A x + (2 ^ (2 * M.coinLen x.length) - B.acceptCount A x) =
        2 ^ (2 * M.coinLen x.length) := Nat.add_sub_of_le hleB
    have hpos : 0 < 2 ^ (M.coinLen x.length) := Nat.two_pow_pos _
    have hpos2 : 0 < 2 ^ (2 * M.coinLen x.length) := Nat.two_pow_pos _
    rw [← hM_dec x]
    unfold BPPOracleProg.maj
    rw [hcl, decide_eq_true_eq]
    rcases hM_rp x with hhi | hzero
    · have hrej_le : 2 * (2 ^ (M.coinLen x.length) - M.acceptCount A x) ≤ 2 ^ (M.coinLen x.length) := by omega
      have hsq : 4 * ((2 ^ (M.coinLen x.length) - M.acceptCount A x) *
          (2 ^ (M.coinLen x.length) - M.acceptCount A x)) ≤
          2 ^ (M.coinLen x.length) * 2 ^ (M.coinLen x.length) := by nlinarith
      have hMpos : 0 < M.acceptCount A x := by omega
      have hBgt : 2 ^ (2 * M.coinLen x.length) < 2 * B.acceptCount A x := by omega
      exact ⟨fun _ => hMpos, fun _ => hBgt⟩
    · rw [hzero, Nat.sub_zero, ← hpow2] at hc
      have hB0 : B.acceptCount A x = 0 := by omega
      simp [hB0, hzero]

/-! ## Section 3: Deterministic Oracle-Coin Simulator `detSimProg` -/

/-- Polynomial degree dominating `M.coinLen`, `M.fuel`, and linear input length. -/
def bppQueryDeg (M : BPPOracleProg) : Nat :=
  max M.rD (max M.tD 1)

/-- Polynomial coefficient dominating `M`'s maximum query length on inputs of length `n`. -/
def bppQueryCoeff (M : BPPOracleProg) : Nat :=
  M.rC + M.tC + maxConstLen M.machine + 2

/-- Polynomial upper bound `Q_M(n)` on the length of every oracle query asked by `M` on any
input of length `n` and any coin string of length `M.coinLen n`. -/
def bppQueryBound (M : BPPOracleProg) (n : Nat) : Nat :=
  polyBound (bppQueryCoeff M) (bppQueryDeg M) n

/-- Proof that `bppQueryBound M x.length` dominates
`max (maxEnvLen [x, r]) (maxConstLen M.machine) + M.fuel x.length`. -/
theorem bppQueryBound_ge (M : BPPOracleProg) (x r : Word) (hr : r.length = M.coinLen x.length) :
    max (maxEnvLen [x, r]) (maxConstLen M.machine) + M.fuel x.length ≤
      bppQueryBound M x.length := by
  set n := x.length
  set d := bppQueryDeg M
  have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  have hpow1 : n + 1 ≤ (n + 1) ^ d := by
    have hge1 : 1 ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos n) hge1
  have hpowR : (n + 1) ^ M.rD ≤ (n + 1) ^ d :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have hpowT : (n + 1) ^ M.tD ≤ (n + 1) ^ d :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hR : M.coinLen n ≤ M.rC * (n + 1) ^ d + M.rC := by
    simp only [BPPOracleProg.coinLen, polyBound]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hpowR) _
  have hT : M.fuel n ≤ M.tC * (n + 1) ^ d + M.tC := by
    simp only [BPPOracleProg.fuel, polyBound]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hpowT) _
  have hC : maxConstLen M.machine ≤ maxConstLen M.machine * (n + 1) ^ d :=
    Nat.le_mul_of_pos_right _ h1
  have hQ : bppQueryBound M n =
      (M.rC + M.tC + maxConstLen M.machine + 2) * (n + 1) ^ d +
      (M.rC + M.tC + maxConstLen M.machine + 2) := rfl
  have hmax : max (maxEnvLen [x, r]) (maxConstLen M.machine) ≤
      max (max n (M.coinLen n)) (maxConstLen M.machine) := by
    simp only [maxEnvLen, hr]; omega
  have hx_le : n ≤ 2 * (n + 1) ^ d := by omega
  have hmul_sum :
      (M.rC + M.tC + maxConstLen M.machine + 2) * (n + 1) ^ d =
        M.rC * (n + 1) ^ d + M.tC * (n + 1) ^ d +
        maxConstLen M.machine * (n + 1) ^ d + 2 * (n + 1) ^ d := by ring
  rw [hQ, hmul_sum]
  omega

/-- If two oracles agree on all indices `< 2^(bppQueryBound M x.length + 1)`, then `M` has
identical halting status, coin outputs, accept counts, and majority bit on `x`. -/
theorem bpp_agree_of_prefix_agree (M : BPPOracleProg) {A B : Oracle} {x : Word}
    (hag : ∀ i < 2 ^ (bppQueryBound M x.length + 1), A i = B i) :
    (∀ r : Word, r.length = M.coinLen x.length →
      evalTerm A (M.fuel x.length) [x, r] M.machine =
        evalTerm B (M.fuel x.length) [x, r] M.machine) ∧
    M.acceptCount A x = M.acceptCount B x ∧
    M.maj A x = M.maj B x := by
  have hev : ∀ r : Word, r.length = M.coinLen x.length →
      evalTerm A (M.fuel x.length) [x, r] M.machine =
        evalTerm B (M.fuel x.length) [x, r] M.machine := fun r hr =>
    evalTerm_eq_of_prefix_agree (bppQueryBound_ge M x r hr) hag
  have hcnt : M.acceptCount A x = M.acceptCount B x := by
    unfold BPPOracleProg.acceptCount
    congr 1
    apply Finset.filter_congr
    intro f _
    simp only [BPPOracleProg.evalCoin, hev (List.ofFn f) List.length_ofFn]
  refine ⟨hev, hcnt, ?_⟩
  simp [BPPOracleProg.maj, hcnt]

/-- Fresh disjoint oracle coin address for repetition `t` and bit offset `j`:
`0^{t * R + j} 1 1 1^Q`, having exact length `t * R + j + Q + 2 > Q`. -/
def coinAddr (Q R t j : Nat) : Word :=
  List.replicate (t * R + j) false ++ true :: true :: List.replicate Q true

/-- Exact length of `coinAddr Q R t j`. -/
@[simp]
theorem coinAddr_length (Q R t j : Nat) :
    (coinAddr Q R t j).length = t * R + j + Q + 2 := by
  simp [coinAddr]; omega

/-- Every coin address encodes to an oracle index `≥ 2^(Q + 1)`, strictly above all queries
made by a `BPP` machine whose query lengths are bounded by `Q`. -/
theorem coinAddr_ge_query_horizon (Q R t j : Nat) :
    2 ^ (Q + 1) ≤ wordToNat (coinAddr Q R t j) := by
  have hl := wordToNat_lower (coinAddr Q R t j)
  rw [coinAddr_length] at hl
  have hpow : 2 ^ (Q + 2) ≤ 2 ^ (t * R + j + Q + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 ≤ 2 ^ (Q + 1) := Nat.one_le_two_pow
  rw [show Q + 2 = (Q + 1) + 1 by omega, pow_succ] at hpow
  omega

/-- Strict upper bound on `wordToNat (coinAddr Q R t j)` for `t < m` and `j < R`. -/
theorem coinAddr_lt_top (Q R m t j : Nat) (ht : t < m) (hj : j < R) :
    wordToNat (coinAddr Q R t j) < 2 ^ (Q + m * R + 3) := by
  apply wordToNat_lt_pow_of_le
  rw [coinAddr_length]
  have h1 : (t + 1) * R ≤ m * R := Nat.mul_le_mul_right R ht
  have h2 : t * R + j < (t + 1) * R := by rw [Nat.succ_mul]; omega
  omega

/-- Injectivity of `(t, j) ↦ wordToNat (coinAddr Q R t j)` on `Fin m × Fin R`. -/
theorem coinAddr_injective (Q R m : Nat) :
    Function.Injective (fun p : Fin m × Fin R =>
      wordToNat (coinAddr Q R p.1.val (R - 1 - p.2.val))) := by
  rintro ⟨t1, j1⟩ ⟨t2, j2⟩ h
  have hlen := congrArg List.length (wordToNat_injective h)
  simp only [coinAddr_length] at hlen
  have hsum : t1.val * R + (R - 1 - j1.val) = t2.val * R + (R - 1 - j2.val) := by omega
  have hlt1 : R - 1 - j1.val < R := by omega
  have hlt2 : R - 1 - j2.val < R := by omega
  have ht_eq : t1.val = t2.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t1.val + 1) * R ≤ t2.val * R := Nat.mul_le_mul_right R hlt
      rw [Nat.succ_mul] at this; omega
    · have : (t2.val + 1) * R ≤ t1.val * R := Nat.mul_le_mul_right R hgt
      rw [Nat.succ_mul] at this; omega
  have hj_eq : j1.val = j2.val := by
    rw [ht_eq] at hsum; omega
  exact Prod.ext (Fin.ext ht_eq) (Fin.ext hj_eq)

/-- Concrete `R`-bit coin string extracted from oracle `A` for trial `t` of machine `M` on
input length `n`. -/
def extractedCoin (M : BPPOracleProg) (A : Oracle) (n : Nat) (t : Nat) : Word :=
  List.ofFn (fun j : Fin (M.coinLen n) =>
    A (wordToNat (coinAddr (bppQueryBound M n) (M.coinLen n) t (M.coinLen n - 1 - j.val))))

/-- Exact length of `extractedCoin M A n t`. -/
@[simp]
theorem extractedCoin_length (M : BPPOracleProg) (A : Oracle) (n t : Nat) :
    (extractedCoin M A n t).length = M.coinLen n :=
  List.length_ofFn

/-- Number of accepting trials among the `repCount x.length` deterministically extracted
oracle-coin trials of `M` on `(A, x)`. -/
def detSimAcceptCount (M : BPPOracleProg) (A : Oracle) (x : Word) : Nat :=
  (Finset.univ.filter (fun t : Fin (repCount x.length) =>
    M.evalCoin A x (extractedCoin M A x.length t.val) = true)).card

/-- Inner `OracleTerm` extracting `R` coin bits from consecutive oracle addresses starting at `var 1`,
iterating over `R_word` in `var 6`. -/
def extractCoinTerm : OracleTerm :=
  .iter2 (.var 6) (.constWord []) (.var 1)
    (.ite (.query (.var 1)) (.consBit true (.var 0)) (.consBit false (.var 0)))
    (.consBit false (.var 1))

/-- Core deterministic majority-simulation `OracleTerm` for `BPPOracleProg` `M` in environment `[x]`. -/
def detSimCoreTerm (M : BPPOracleProg) : OracleTerm :=
  .letIn (polyUnaryTerm M.rC M.rD)
    (.letIn (.call2 (.var 1) (.constWord []) (polyUnaryTerm (bppQueryCoeff M) (bppQueryDeg M)))
      (.letIn (addLenTerm (.constWord (List.replicate 37 true))
          (mulLenTerm (.constWord (List.replicate 36 true)) (.var 2)))
        (.letIn (addLenTerm (.constWord (List.replicate 18 true))
            (mulLenTerm (.constWord (List.replicate 18 true)) (.var 3)))
          (gtLenTerm
            (.iter2 (.var 1) (.constWord []) (.consBit true (.consBit true (.var 2)))
              (.ite (.call2 (.var 7) extractCoinTerm M.machine) (.consBit true (.var 0)) (.var 0))
              (.iter2 (.var 6) (.var 1) (.constWord []) (.consBit false (.var 0)) (.constWord [])))
            (.var 0)))))

/-- Polynomial degree sufficient for `detSimProg M exc`. -/
def detSimDeg (M : BPPOracleProg) : Nat :=
  max (bppQueryDeg M + 1) (max (M.rD + 2) (M.tD + 1))

/-- Polynomial coefficient sufficient for `detSimProg M exc`. -/
def detSimCoeff (M : BPPOracleProg) (exc : List (Word × Bool)) : Nat :=
  15 * bppQueryDeg M + 14 * bppQueryCoeff M + 15 * M.rD + 1100 * M.rC + 80 * M.tC +
    5 * exc.length + 1300

/-- Bennett & Gill's concrete deterministic oracle-coin simulator `detSimProg M exc : DetOracleProg`,
combining majority extraction from fresh disjoint oracle bits with finite exception-table patching. -/
def detSimProg (M : BPPOracleProg) (exc : List (Word × Bool)) : DetOracleProg where
  term := patchTableTerm exc (detSimCoreTerm M)
  c := detSimCoeff M exc
  d := detSimDeg M

/-- Specification of `extractCoinTerm`: extracts `extractedCoin M A x.length t` from
starting address `coinAddr Q R t 0` within `1 + 1 + 1 + R * 9 + 1` steps. -/
theorem runsWithin_extractCoin (M : BPPOracleProg) (A : Oracle) (x : Word)
    (a1 vrem hW mW pW : Word) (t : Nat) :
    let Q := bppQueryBound M x.length
    let R := M.coinLen x.length
    RunsWithin A
      (a1 :: coinAddr Q R t 0 :: vrem :: [hW, mW, pW, List.replicate R true, x])
      extractCoinTerm (extractedCoin M A x.length t)
      (1 + 1 + 1 + R * (6 + 2 + 1) + 1) := by
  intro Q R
  let env0 := a1 :: coinAddr Q R t 0 :: vrem :: [hW, mW, pW, List.replicate R true, x]
  have hstep : ∀ (b1 b2 br : Word), br ≠ [] →
      RunsWithin A (b1 :: b2 :: br :: env0)
        (.ite (.query (.var 1)) (.consBit true (.var 0)) (.consBit false (.var 0)))
        (A (wordToNat b2) :: b1) 6 ∧
      RunsWithin A (b1 :: b2 :: br :: env0) (.consBit false (.var 1)) (false :: b2) 2 := by
    intro b1 b2 br _
    refine ⟨?_, runsWithin_consBit (runsWithin_var A _ 1) false⟩
    have hq := runsWithin_query (runsWithin_var A (b1 :: b2 :: br :: env0) 1)
    cases hAb : A (wordToNat b2) with
    | true =>
      have hite := runsWithin_ite (t := .consBit true (.var 0)) (e := .consBit false (.var 0))
        hq (by simpa [hAb] using runsWithin_consBit (runsWithin_var A _ 0) true)
      exact runsWithin_mono (by simpa [hAb] using hite) (by omega)
    | false =>
      have hite := runsWithin_ite (t := .consBit true (.var 0)) (e := .consBit false (.var 0))
        hq (by simpa [hAb] using runsWithin_consBit (runsWithin_var A _ 0) false)
      exact runsWithin_mono (by simpa [hAb] using hite) (by omega)
  have hrun := runsWithin_iter2_simple (bs1 := 6) (bs2 := 2)
    (fun b1 b2 => A (wordToNat b2) :: b1) (fun _ b2 => false :: b2)
    (runsWithin_var A env0 6) (runsWithin_constWord A env0 []) (runsWithin_var A env0 1) hstep
  have hiter : ∀ (k j : Nat) (acc : Word),
      ((fun p : Word × Word => (A (wordToNat p.2) :: p.1, false :: p.2))^[k]
        (acc, coinAddr Q R t j)).1 =
      List.ofFn (fun i : Fin k => A (wordToNat (coinAddr Q R t (j + k - 1 - i.val)))) ++ acc := by
    intro k
    induction k with
    | zero => intro j acc; simp
    | succ k ih =>
      intro j acc
      rw [Function.iterate_succ_apply]
      have haddr : false :: coinAddr Q R t j = coinAddr Q R t (j + 1) := by
        unfold coinAddr
        rw [← List.cons_append, ← List.replicate_succ, Nat.add_assoc]
      rw [haddr, ih (j + 1) (A (wordToNat (coinAddr Q R t j)) :: acc)]
      have heq : List.ofFn (fun i : Fin k => A (wordToNat (coinAddr Q R t (j + 1 + k - 1 - i.val)))) ++
          (A (wordToNat (coinAddr Q R t j)) :: acc) =
          List.ofFn (fun i : Fin (k + 1) => A (wordToNat (coinAddr Q R t (j + (k + 1) - 1 - i.val)))) ++ acc := by
        have hcat : List.ofFn (fun i : Fin (k + 1) => A (wordToNat (coinAddr Q R t (j + (k + 1) - 1 - i.val)))) =
            List.ofFn (fun i : Fin k => A (wordToNat (coinAddr Q R t (j + 1 + k - 1 - i.val)))) ++
            [A (wordToNat (coinAddr Q R t j))] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
            by_cases hlt : i < k
            · simp only [hlt, ↓reduceDIte]
              congr 3; omega
            · have hik : i = k := by simp at hi1; omega
              simp only [hlt, ↓reduceDIte]
              congr 3; omega
        rw [hcat, List.append_assoc, List.singleton_append]
      exact heq
  have hres := hiter R 0 []
  simp only [Nat.zero_add, List.append_nil] at hres
  have hvar6 : env0.getD 6 [] = List.replicate R true := rfl
  have hvar1 : env0.getD 1 [] = coinAddr Q R t 0 := rfl
  rw [hvar6, hvar1, List.length_replicate, hres] at hrun
  exact hrun

/-- Exact halting and functional specification of `detSimProg M exc` whenever `M` halts on all
valid coin strings for `(A, x)`. -/
theorem detSimProg_eval_spec (M : BPPOracleProg) (exc : List (Word × Bool)) (A : Oracle)
    (x : Word)
    (hhalt : ∀ r : Word, r.length = M.coinLen x.length →
      (evalTerm A (M.fuel x.length) [x, r] M.machine).isSome) :
    (evalTerm A ((detSimProg M exc).fuel x.length) [x] (detSimProg M exc).term).isSome ∧
    (detSimProg M exc).eval A x =
      match lookupTable exc x with
      | some b => b
      | none => decide (halfRep x.length < detSimAcceptCount M A x) := by
  set n := x.length
  set R := M.coinLen n
  set Q := bppQueryBound M n
  set m := repCount n
  set half := halfRep n
  -- Step 1: evaluate the 4 precomputed words in `detSimCoreTerm M`:
  have hR_run := runsWithin_polyUnary M.rC M.rD A x []
  have hQ_run : RunsWithin A [List.replicate R true, x]
      (.call2 (.var 1) (.constWord []) (polyUnaryTerm (bppQueryCoeff M) (bppQueryDeg M)))
      (List.replicate Q true)
      (1 + 1 + polyUnaryFuel (bppQueryCoeff M) (bppQueryDeg M) n + 1) :=
    runsWithin_call2 (runsWithin_var A _ 1) (runsWithin_constWord A _ [])
      (runsWithin_polyUnary (bppQueryCoeff M) (bppQueryDeg M) A x [[]])
  let env2 := [List.replicate Q true, List.replicate R true, x]
  have hm_run : RunsWithin A env2
      (addLenTerm (.constWord (List.replicate 37 true))
        (mulLenTerm (.constWord (List.replicate 36 true)) (.var 2)))
      (List.replicate m true)
      (1 + (1 + 1 + 1 + 36 * ((1 + 1 + 1 + n * (2 + 1 + 1) + 1) + 1 + 1) + 1) + 1 +
        37 * (2 + 1 + 1) + 1) := by
    have hmul := runsWithin_mulLen (runsWithin_constWord A env2 (List.replicate 36 true))
      (runsWithin_var A env2 2)
    have hadd := runsWithin_addLen (runsWithin_constWord A env2 (List.replicate 37 true)) hmul
    have hval : List.replicate (List.replicate 37 true).length true ++
        List.replicate ((List.replicate 36 true).length * (env2.getD 2 []).length) true =
        List.replicate m true := by
      have h2 : env2.getD 2 [] = x := rfl
      rw [h2, List.length_replicate, List.length_replicate, List.replicate_append_replicate]
      congr 1; unfold m; rw [repCount_eq]; omega
    rw [hval] at hadd
    simpa [env2] using hadd
  let env3 := [List.replicate m true, List.replicate Q true, List.replicate R true, x]
  have hhalf_run : RunsWithin A env3
      (addLenTerm (.constWord (List.replicate 18 true))
        (mulLenTerm (.constWord (List.replicate 18 true)) (.var 3)))
      (List.replicate half true)
      (1 + (1 + 1 + 1 + 18 * ((1 + 1 + 1 + n * (2 + 1 + 1) + 1) + 1 + 1) + 1) + 1 +
        18 * (2 + 1 + 1) + 1) := by
    have hmul := runsWithin_mulLen (runsWithin_constWord A env3 (List.replicate 18 true))
      (runsWithin_var A env3 3)
    have hadd := runsWithin_addLen (runsWithin_constWord A env3 (List.replicate 18 true)) hmul
    have hval : List.replicate (List.replicate 18 true).length true ++
        List.replicate ((List.replicate 18 true).length * (env3.getD 3 []).length) true =
        List.replicate half true := by
      have h3 : env3.getD 3 [] = x := rfl
      rw [h3, List.length_replicate, List.replicate_append_replicate]
      congr 1; unfold half halfRep; omega
    rw [hval] at hadd
    simpa [env3] using hadd
  -- Step 2: outer `iter2` loop over `m` repetitions:
  let env4 := [List.replicate half true, List.replicate m true, List.replicate Q true,
    List.replicate R true, x]
  let bs1 := (1 + (1 + 1 + 1 + R * (6 + 2 + 1) + 1) + M.fuel n + 1) + 2 + 1
  let bs2 := 1 + 1 + 1 + R * (2 + 1 + 1) + 1
  have houter_loop : ∀ (k t : Nat) (acc : Word) (tr0 : List Word),
      ∃ tr rem,
        evalIter2 A (k * (bs1 + bs2 + 1)) env4
          (.ite (.call2 (.var 7) extractCoinTerm M.machine) (.consBit true (.var 0)) (.var 0))
          (.iter2 (.var 6) (.var 1) (.constWord []) (.consBit false (.var 0)) (.constWord []))
          (List.replicate k true) acc (coinAddr Q R t 0) tr0 =
          some (List.replicate ((Finset.range k).filter (fun d =>
            M.evalCoin A x (extractedCoin M A n (t + d)) = true)).card true ++ acc, tr, rem) := by
    intro k
    induction k with
    | zero =>
      intro t acc tr0
      refine ⟨tr0, 0, ?_⟩
      simp [evalIter2]
    | succ k ih =>
      intro t acc tr0
      let loopEnv := acc :: coinAddr Q R t 0 :: (true :: List.replicate k true) :: env4
      have hex := runsWithin_extractCoin M A x acc (true :: List.replicate k true)
        (List.replicate half true) (List.replicate m true) (List.replicate Q true) t
      rcases Option.isSome_iff_exists.mp (hhalt (extractedCoin M A n t) (extractedCoin_length M A n t))
        with ⟨⟨vm, trm, remm⟩, hvm⟩
      have hcall : RunsWithin A loopEnv (.call2 (.var 7) extractCoinTerm M.machine) vm
          (1 + (1 + 1 + 1 + R * (6 + 2 + 1) + 1) + M.fuel n + 1) :=
        runsWithin_call2 (runsWithin_var A loopEnv 7) hex ⟨trm, remm, hvm⟩
      have hMeval : M.evalCoin A x (extractedCoin M A n t) = !vm.isEmpty := by
        unfold BPPOracleProg.evalCoin
        rw [show x.length = n from rfl, hvm]
      have hs1 : RunsWithin A loopEnv
          (.ite (.call2 (.var 7) extractCoinTerm M.machine) (.consBit true (.var 0)) (.var 0))
          (if M.evalCoin A x (extractedCoin M A n t) = true then true :: acc else acc) bs1 := by
        cases hvme : vm.isEmpty with
        | false =>
          have hite := runsWithin_ite (t := .consBit true (.var 0)) (e := .var 0) hcall
            (by simpa [hvme, loopEnv] using runsWithin_consBit (runsWithin_var A loopEnv 0) true)
          simpa [hMeval, hvme, loopEnv, bs1] using hite
        | true =>
          have hite := runsWithin_ite (t := .consBit true (.var 0)) (e := .var 0) hcall
            (by simpa [hvme, loopEnv] using runsWithin_var A loopEnv 0)
          exact runsWithin_mono (by simpa [hMeval, hvme, loopEnv] using hite) (by omega)
      have hs2 : RunsWithin A loopEnv
          (.iter2 (.var 6) (.var 1) (.constWord []) (.consBit false (.var 0)) (.constWord []))
          (coinAddr Q R (t + 1) 0) bs2 := by
        have hadv := runsWithin_iter2_simple (bs1 := 2) (bs2 := 1)
          (fun b1 _ => false :: b1) (fun _ _ => [])
          (runsWithin_var A loopEnv 6) (runsWithin_var A loopEnv 1) (runsWithin_constWord A loopEnv [])
          (fun b1 b2 br _ => ⟨runsWithin_consBit (runsWithin_var A _ 0) false,
            runsWithin_constWord A _ []⟩)
        have hiter : ∀ (j : Nat) (b1 b2 : Word),
            ((fun p : Word × Word => (false :: p.1, ([] : Word)))^[j] (b1, b2)).1 =
              List.replicate j false ++ b1 := by
          intro j
          induction j with
          | zero => intro b1 b2; rfl
          | succ j ihj =>
            intro b1 b2
            rw [Function.iterate_succ_apply, ihj]
            calc List.replicate j false ++ false :: b1
                = (List.replicate j false ++ [false]) ++ b1 := by simp
              _ = List.replicate (j + 1) false ++ b1 := by rw [← List.replicate_succ']
        have hvar6 : loopEnv.getD 6 [] = List.replicate R true := rfl
        have hvar1 : loopEnv.getD 1 [] = coinAddr Q R t 0 := rfl
        rw [hvar6, hvar1, List.length_replicate, hiter] at hadv
        have haddr : List.replicate R false ++ coinAddr Q R t 0 = coinAddr Q R (t + 1) 0 := by
          unfold coinAddr
          rw [← List.append_assoc, List.replicate_append_replicate]
          congr 2; rw [Nat.succ_mul]; omega
        rw [haddr] at hadv
        exact hadv
      rcases hs1 with ⟨tr1, r1, hev1⟩
      rcases hs2 with ⟨tr2, r2, hev2⟩
      let L := k * (bs1 + bs2 + 1)
      have h1' := evalTerm_mono_fuel hev1 (bs2 + L)
      have hrem1 := evalTerm_rem_le h1'
      have h2' := evalTerm_mono_fuel_le hev2 (show bs2 ≤ r1 + (bs2 + L) by omega)
      have hrem2 := evalTerm_rem_le h2'
      dsimp only [loopEnv] at h1' h2'
      let nextAcc := if M.evalCoin A x (extractedCoin M A n t) = true then true :: acc else acc
      obtain ⟨trr, remr, hrec⟩ := ih (t + 1) nextAcc (tr0 ++ tr1 ++ tr2)
      let rem2 := r2 + (r1 + (bs2 + L) - bs2)
      have hrec' := (evalTerm_and_iter_mono_fuel A (rem2 - L) L).2
        env4
        (.ite (.call2 (.var 7) extractCoinTerm M.machine) (.consBit true (.var 0)) (.var 0))
        (.iter2 (.var 6) (.var 1) (.constWord []) (.consBit false (.var 0)) (.constWord []))
        (List.replicate k true) nextAcc (coinAddr Q R (t + 1) 0) (tr0 ++ tr1 ++ tr2) _ trr remr hrec
      rw [Nat.add_sub_of_le (show L ≤ rem2 by omega)] at hrec'
      refine ⟨trr, remr + (rem2 - L), ?_⟩
      rw [show (k + 1) * (bs1 + bs2 + 1) = (bs1 + (bs2 + L)) + 1 by simp [L, Nat.succ_mul]; omega]
      rw [List.replicate_succ, evalIter2, h1']; dsimp only
      rw [Nat.min_eq_left hrem1, h2']; dsimp only
      rw [Nat.min_eq_left hrem2, hrec']
      congr 1; congr 1
      have hcard_shift :
          ((Finset.range (k + 1)).filter (fun d => M.evalCoin A x (extractedCoin M A n (t + d)) = true)).card =
          ((Finset.range k).filter (fun d => M.evalCoin A x (extractedCoin M A n (t + 1 + d)) = true)).card +
            (if M.evalCoin A x (extractedCoin M A n t) = true then 1 else 0) := by
        have hrange : Finset.range (k + 1) = insert 0 ((Finset.range k).image Nat.succ) := by
          ext d
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          cases d with
          | zero => simp
          | succ d => simp
        rw [hrange, Finset.filter_insert]
        have h0not : 0 ∉ ((Finset.range k).image Nat.succ).filter
            (fun d => M.evalCoin A x (extractedCoin M A n (t + d)) = true) := by
          simp
        have himg : (((Finset.range k).image Nat.succ).filter
            (fun d => M.evalCoin A x (extractedCoin M A n (t + d)) = true)).card =
            ((Finset.range k).filter
              (fun d => M.evalCoin A x (extractedCoin M A n (t + 1 + d)) = true)).card := by
          rw [Finset.filter_image]
          rw [Finset.card_image_of_injective _ Nat.succ_injective]
          congr 1
          ext d
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h => ⟨h.1, by rw [show t + 1 + d = t + d.succ by omega]; exact h.2⟩,
            fun h => ⟨h.1, by rw [show t + d.succ = t + 1 + d by omega]; exact h.2⟩⟩
        cases ht : M.evalCoin A x (extractedCoin M A n t) with
        | true =>
          simp only [↓reduceIte, Finset.card_insert_of_notMem h0not, himg]
        | false =>
          simp only [Nat.add_zero, Bool.false_eq_true, ↓reduceIte, himg]
      rw [hcard_shift]
      dsimp only [nextAcc]
      cases ht : M.evalCoin A x (extractedCoin M A n t) with
      | true =>
        simp only [↓reduceIte]
        rw [List.replicate_add, List.replicate_one, List.append_assoc, List.singleton_append]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  -- Assemble the full `detSimCoreTerm` via `RunsWithin`:
  have houter_rw : RunsWithin A env4
      (.iter2 (.var 1) (.constWord []) (.consBit true (.consBit true (.var 2)))
        (.ite (.call2 (.var 7) extractCoinTerm M.machine) (.consBit true (.var 0)) (.var 0))
        (.iter2 (.var 6) (.var 1) (.constWord []) (.consBit false (.var 0)) (.constWord [])))
      (List.replicate (detSimAcceptCount M A x) true)
      (1 + 1 + 3 + m * (bs1 + bs2 + 1) + 1) := by
    let L := m * (bs1 + bs2 + 1)
    have hc' := evalTerm_mono_fuel
      (by rw [evalTerm]; rfl : evalTerm A 1 env4 (.var 1) = some (List.replicate m true, [], 0))
      (1 + 3 + L)
    have hremc := evalTerm_rem_le hc'
    have hi1' := evalTerm_mono_fuel_le (by rw [evalTerm] : evalTerm A 1 env4 (.constWord []) = some ([], [], 0))
      (show 1 ≤ 0 + (1 + 3 + L) by omega)
    have hrem1 := evalTerm_rem_le hi1'
    have hi2_rw : RunsWithin A env4 (.consBit true (.consBit true (.var 2))) (coinAddr Q R 0 0) 3 := by
      have h := runsWithin_consBit (runsWithin_consBit (runsWithin_var A env4 2) true) true
      simpa [env4, coinAddr] using h
    rcases hi2_rw with ⟨tr2, r2, hev2⟩
    have hi2' := evalTerm_mono_fuel_le hev2 (show 3 ≤ (1 + 3 + L) - 1 by omega)
    have hrem2 := evalTerm_rem_le hi2'
    obtain ⟨trr, remr, hlp⟩ := houter_loop m 0 [] ([] ++ [] ++ tr2)
    let rem2 := r2 + ((1 + 3 + L) - 1 - 3)
    have hlp' := (evalTerm_and_iter_mono_fuel A (rem2 - L) L).2
      env4 _ _ (List.replicate m true) [] (coinAddr Q R 0 0) ([] ++ [] ++ tr2) _ trr remr hlp
    rw [Nat.add_sub_of_le (show L ≤ rem2 by omega)] at hlp'
    have hcard_eq : ((Finset.range m).filter (fun d => M.evalCoin A x (extractedCoin M A n (0 + d)) = true)).card =
        detSimAcceptCount M A x := by
      unfold detSimAcceptCount
      apply Finset.card_bij (fun d hd => ⟨d, (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)⟩)
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using (Finset.mem_filter.mp hd).2
      · intro d1 _ d2 _ h; exact congrArg Fin.val h
      · intro t ht
        refine ⟨t.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t.isLt, ?_⟩, rfl⟩
        simpa using (Finset.mem_filter.mp ht).2
    refine ⟨trr, remr + (rem2 - L), ?_⟩
    rw [show 1 + 1 + 3 + L + 1 = (1 + (1 + 3 + L)) + 1 by omega]
    rw [evalTerm, hc']; dsimp only
    rw [Nat.min_eq_left hremc, hi1']; dsimp only
    rw [Nat.min_eq_left hrem1]
    simp only [Nat.zero_add] at hi2' ⊢
    rw [hi2']; dsimp only
    rw [Nat.min_eq_left hrem2]
    rw [hcard_eq] at hlp'
    simp only [List.append_nil, List.nil_append] at hlp' ⊢
    exact hlp'
  have hgt_rw := runsWithin_gtLen houter_rw (runsWithin_var A env4 0)
  have hcore_rw := runsWithin_letIn hR_run
    (runsWithin_letIn hQ_run
      (runsWithin_letIn hm_run
        (runsWithin_letIn hhalf_run hgt_rw)))
  have hpatch_rw := runsWithin_patchTable exc hcore_rw
  -- Bound the total fuel by `(detSimProg M exc).fuel n`:
  have hfuel_le :
      polyUnaryFuel M.rC M.rD n +
        ((1 + 1 + polyUnaryFuel (bppQueryCoeff M) (bppQueryDeg M) n + 1) +
          ((1 + (1 + 1 + 1 + 36 * ((1 + 1 + 1 + n * (2 + 1 + 1) + 1) + 1 + 1) + 1) + 1 +
              37 * (2 + 1 + 1) + 1) +
            ((1 + (1 + 1 + 1 + 18 * ((1 + 1 + 1 + n * (2 + 1 + 1) + 1) + 1 + 1) + 1) + 1 +
                18 * (2 + 1 + 1) + 1) +
              (1 + (1 + 1 + 3 + m * (bs1 + bs2 + 1) + 1) + 1 +
                (env4.getD 0 []).length * (2 + 1 + 1) + 1) + 1) + 1) + 1) + 1 +
        5 * exc.length ≤ (detSimProg M exc).fuel n := by
    set D := detSimDeg M
    have h1 : 1 ≤ (n + 1) ^ D := Nat.one_le_pow D (n + 1) (Nat.succ_pos n)
    have hpowQ1 : (n + 1) ^ (bppQueryDeg M + 1) ≤ (n + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
    have hpowR1 : (n + 1) ^ (M.rD + 1) ≤ (n + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos n)
        (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hpowR2 : (n + 1) ^ (M.rD + 2) ≤ (n + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hpowT1 : (n + 1) ^ (M.tD + 1) ≤ (n + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hpowLin : n + 1 ≤ (n + 1) ^ D := by
      have hD1 : 1 ≤ D := by
        unfold D detSimDeg; omega
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos n) hD1
    have hPU_R : polyUnaryFuel M.rC M.rD n ≤ (15 * M.rD + 14 * M.rC + 12) * (n + 1) ^ D :=
      Nat.mul_le_mul_left _ hpowR1
    have hPU_Q : polyUnaryFuel (bppQueryCoeff M) (bppQueryDeg M) n ≤
        (15 * bppQueryDeg M + 14 * bppQueryCoeff M + 12) * (n + 1) ^ D :=
      Nat.mul_le_mul_left _ hpowQ1
    have hm_le : m ≤ 37 * (n + 1) := by unfold m; rw [repCount_eq]; omega
    have hR_le : R ≤ 2 * M.rC * (n + 1) ^ M.rD := by
      simp only [R, BPPOracleProg.coinLen, polyBound]
      have h1r : 1 ≤ (n + 1) ^ M.rD := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hc : M.rC ≤ M.rC * (n + 1) ^ M.rD := Nat.le_mul_of_pos_right _ h1r
      nlinarith
    have hF_le : M.fuel n ≤ 2 * M.tC * (n + 1) ^ M.tD := by
      simp only [BPPOracleProg.fuel, polyBound]
      have h1t : 1 ≤ (n + 1) ^ M.tD := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hc : M.tC ≤ M.tC * (n + 1) ^ M.tD := Nat.le_mul_of_pos_right _ h1t
      nlinarith
    have hmR : m * R ≤ 74 * M.rC * (n + 1) ^ D := by
      calc
        m * R ≤ (37 * (n + 1)) * (2 * M.rC * (n + 1) ^ M.rD) := Nat.mul_le_mul hm_le hR_le
        _ = 74 * M.rC * (n + 1) ^ (M.rD + 1) := by rw [pow_succ]; ring
        _ ≤ 74 * M.rC * (n + 1) ^ D := Nat.mul_le_mul_left _ hpowR1
    have hmF : m * M.fuel n ≤ 74 * M.tC * (n + 1) ^ D := by
      calc
        m * M.fuel n ≤ (37 * (n + 1)) * (2 * M.tC * (n + 1) ^ M.tD) := Nat.mul_le_mul hm_le hF_le
        _ = 74 * M.tC * (n + 1) ^ (M.tD + 1) := by rw [pow_succ]; ring
        _ ≤ 74 * M.tC * (n + 1) ^ D := Nat.mul_le_mul_left _ hpowT1
    have hloop_le : m * (bs1 + bs2 + 1) ≤ (962 * M.rC + 74 * M.tC + 555) * (n + 1) ^ D := by
      have hexp : m * (bs1 + bs2 + 1) = 13 * (m * R) + m * M.fuel n + 14 * m := by
        simp only [bs1, bs2]; ring
      rw [hexp]
      have h14m : 14 * m ≤ 518 * (n + 1) ^ D := by nlinarith
      nlinarith
    have hhalf_len : (env4.getD 0 []).length = 18 * n + 18 := by simp [env4, half, halfRep]
    have hlin_terms : 288 * n + 72 * n + 4 * (18 * n + 18) + 600 ≤ 1100 * (n + 1) ^ D := by
      have : 288 * n + 72 * n + 4 * (18 * n + 18) + 600 = 432 * n + 672 := by ring
      rw [this]; nlinarith
    have hexc_le : 5 * exc.length ≤ 5 * exc.length * (n + 1) ^ D := Nat.le_mul_of_pos_right _ h1
    have hfuel_def : (detSimCoeff M exc) * (n + 1) ^ D ≤ (detSimProg M exc).fuel n := by
      simp only [detSimProg, DetOracleProg.fuel, polyBound, D]; omega
    have hsum_le :
        polyUnaryFuel M.rC M.rD n +
          ((1 + 1 + polyUnaryFuel (bppQueryCoeff M) (bppQueryDeg M) n + 1) +
            ((1 + (1 + 1 + 1 + 36 * ((1 + 1 + 1 + n * (2 + 1 + 1) + 1) + 1 + 1) + 1) + 1 +
                37 * (2 + 1 + 1) + 1) +
              ((1 + (1 + 1 + 1 + 18 * ((1 + 1 + 1 + n * (2 + 1 + 1) + 1) + 1 + 1) + 1) + 1 +
                  18 * (2 + 1 + 1) + 1) +
                (1 + (1 + 1 + 3 + m * (bs1 + bs2 + 1) + 1) + 1 +
                  (env4.getD 0 []).length * (2 + 1 + 1) + 1) + 1) + 1) + 1) + 1 +
          5 * exc.length ≤
        (detSimCoeff M exc) * (n + 1) ^ D := by
      rw [hhalf_len]
      simp only [detSimCoeff]
      have h1_rhs :
          (15 * bppQueryDeg M + 14 * bppQueryCoeff M + 15 * M.rD + 1100 * M.rC + 80 * M.tC +
            5 * exc.length + 1300) * (n + 1) ^ D =
          (15 * M.rD + 14 * M.rC + 12) * (n + 1) ^ D +
          (15 * bppQueryDeg M + 14 * bppQueryCoeff M + 12) * (n + 1) ^ D +
          (962 * M.rC + 74 * M.tC + 555) * (n + 1) ^ D +
          5 * exc.length * (n + 1) ^ D +
          124 * M.rC * (n + 1) ^ D + 6 * M.tC * (n + 1) ^ D + 721 * (n + 1) ^ D := by ring
      have hsmall :
          polyUnaryFuel M.rC M.rD n +
            ((1 + 1 + polyUnaryFuel (bppQueryCoeff M) (bppQueryDeg M) n + 1) +
              ((1 + (1 + 1 + 1 + 36 * ((1 + 1 + 1 + n * (2 + 1 + 1) + 1) + 1 + 1) + 1) + 1 +
                  37 * (2 + 1 + 1) + 1) +
                ((1 + (1 + 1 + 1 + 18 * ((1 + 1 + 1 + n * (2 + 1 + 1) + 1) + 1 + 1) + 1) + 1 +
                    18 * (2 + 1 + 1) + 1) +
                  (1 + (1 + 1 + 3 + m * (bs1 + bs2 + 1) + 1) + 1 +
                    (18 * n + 18) * (2 + 1 + 1) + 1) + 1) + 1) + 1) + 1 +
            5 * exc.length ≤
          polyUnaryFuel M.rC M.rD n + polyUnaryFuel (bppQueryCoeff M) (bppQueryDeg M) n +
            m * (bs1 + bs2 + 1) + 5 * exc.length + (288 * n + 660) := by omega
      have h288 : 288 * n + 660 ≤ 721 * (n + 1) ^ D := by nlinarith
      rw [h1_rhs]
      omega
    exact le_trans hsum_le hfuel_def
  rcases runsWithin_mono hpatch_rw hfuel_le with ⟨tr, rem, hev⟩
  have hterm_eq : (detSimProg M exc).term = patchTableTerm exc (detSimCoreTerm M) := rfl
  have hev' : evalTerm A ((detSimProg M exc).fuel x.length) [x] (detSimProg M exc).term =
      some (match lookupTable exc x with
        | some b => if b then [true] else []
        | none => (List.replicate (detSimAcceptCount M A x) true).drop (env4.getD 0 []).length,
        tr, rem) := by
    simpa only [detSimProg, detSimCoreTerm, n] using hev
  refine ⟨by rw [hev']; rfl, ?_⟩
  have hev_eval : (detSimProg M exc).eval A x =
      !(match lookupTable exc x with
        | some b => if b then [true] else []
        | none => (List.replicate (detSimAcceptCount M A x) true).drop (env4.getD 0 []).length).isEmpty := by
    unfold DetOracleProg.eval; rw [hev']
  rw [hev_eval]
  cases hlu : lookupTable exc x with
  | some b => cases b <;> rfl
  | none =>
    have h0len : (env4.getD 0 []).length = half := by simp [env4]
    rw [h0len, List.drop_replicate]
    cases hlt : decide (half < detSimAcceptCount M A x) with
    | true =>
      have hgt : 0 < detSimAcceptCount M A x - half := by
        have := of_decide_eq_true hlt; omega
      obtain ⟨k, hk⟩ : ∃ k, detSimAcceptCount M A x - half = k + 1 :=
        Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [hk]; rfl
    | false =>
      have hle : detSimAcceptCount M A x - half = 0 := by
        have hnot : ¬ (half < detSimAcceptCount M A x) := of_decide_eq_false hlt; omega
      rw [hle]; rfl

/-! ## Section 4: Disjoint-Cube Error Measure Bound, Union Bound, and Borel–Cantelli -/

/-- Enumerates all `2^n` binary words of exact length `n`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWordsOfLen n).map (false :: ·) ++ (allWordsOfLen n).map (true :: ·)

/-- Exact length of `allWordsOfLen n` is `2^n`. -/
theorem allWordsOfLen_length (n : Nat) : (allWordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allWordsOfLen, ih, pow_succ]; omega

/-- Membership in `allWordsOfLen n` is equivalent to `w.length = n`. -/
theorem mem_allWordsOfLen {n : Nat} {w : Word} : w ∈ allWordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [allWordsOfLen]
  | succ n ih =>
    simp only [allWordsOfLen, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [ih.mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b u =>
        cases b
        · exact Or.inl ⟨u, ih.mpr (by simpa using hlen), rfl⟩
        · exact Or.inr ⟨u, ih.mpr (by simpa using hlen), rfl⟩

/-- Enumerates all binary words of length strictly less than `N₀`. -/
def allWordsLt : Nat → List Word
  | 0 => []
  | n + 1 => allWordsOfLen n ++ allWordsLt n

/-- Membership in `allWordsLt N₀` is equivalent to `w.length < N₀`. -/
theorem mem_allWordsLt {N₀ : Nat} {w : Word} : w ∈ allWordsLt N₀ ↔ w.length < N₀ := by
  induction N₀ with
  | zero => simp [allWordsLt]
  | succ n ih =>
    simp only [allWordsLt, List.mem_append, mem_allWordsOfLen, ih]
    omega

/-- Lookup in `(ws.map (fun w => (w, f w)))` returns `some (f x)` iff `x ∈ ws`. -/
theorem lookupTable_map (ws : List Word) (f : Word → Bool) (x : Word) :
    lookupTable (ws.map (fun w => (w, f w))) x = if x ∈ ws then some (f x) else none := by
  induction ws with
  | nil => simp [lookupTable]
  | cons w rest ih =>
    simp only [List.map_cons, lookupTable, List.mem_cons]
    by_cases hxw : x = w
    · subst hxw; simp
    · have hbeq : (x == w) = false := beq_false_of_ne hxw
      simp [hbeq, hxw, ih]

/-- Extend a finite prefix assignment `f : Fin L → Bool` to a full oracle by padding `false`. -/
def extendPrefix {L : Nat} (f : Fin L → Bool) : Oracle :=
  fun i => if h : i < L then f ⟨i, h⟩ else false

/-- **Per-word disjoint-cube error measure bound:**
For any `BPPOracleProg` `M` and any fixed word `x` of length `n`, the set of oracles on which
`M` satisfies its `BPP` promise on `x` yet `detSimProg M []` disagrees with `M.maj` on `x`
is covered by a finite list of cylinders of total weight `≤ 2^{-(3n + 3)}`. -/
theorem badWord_cylinder_cover (M : BPPOracleProg) (x : Word) :
    ∃ cs : List Cylinder,
      (∀ A : Oracle, M.isBPP A → (detSimProg M []).eval A x ≠ M.maj A x →
        ∃ c ∈ cs, c.mem A) ∧
      (cs.map Cylinder.weight).sum ≤ (1 / 2 : ℚ) ^ (3 * x.length + 3) := by
  set n := x.length
  set Q := bppQueryBound M n
  set R := M.coinLen n
  set m := repCount n
  set L := 2 ^ (Q + m * R + 3)
  let coinIdx : Fin m × Fin R → Fin L := fun p =>
    ⟨wordToNat (coinAddr Q R p.1.val (R - 1 - p.2.val)),
      coinAddr_lt_top Q R m p.1.val (R - 1 - p.2.val) p.1.isLt (by omega)⟩
  have hcoin_inj : Function.Injective coinIdx := by
    intro p1 p2 h
    exact coinAddr_injective Q R m (congrArg Fin.val h)
  let coinSet : Finset (Fin L) := Finset.univ.image coinIdx
  have hcoin_card : coinSet.card = m * R := by
    rw [Finset.card_image_of_injective _ hcoin_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hbase_disj : ∀ i : Fin L, i.val < 2 ^ (Q + 1) → i ∉ coinSet := by
    intro i hi hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨t, j⟩, _, hEq⟩
    have hge := coinAddr_ge_query_horizon Q R t.val (R - 1 - j.val)
    have hval : i.val = wordToNat (coinAddr Q R t.val (R - 1 - j.val)) := congrArg Fin.val hEq.symm
    omega
  -- Direct equivalence splitting `Fin L → Bool` into non-coin bits `α` and `m × R` coin bits `γ`:
  let eCube : (Fin L → Bool) ≃ (({i : Fin L // i ∉ coinSet} → Bool) × (Fin m → Fin R → Bool)) :=
    { toFun := fun f => (fun a => f a.1, fun t j => f (coinIdx (t, j)))
      invFun := fun p i =>
        if h : i ∈ coinSet then
          let q := Classical.choose (Finset.mem_image.mp h)
          p.2 q.1 q.2
        else p.1 ⟨i, h⟩
      left_inv := fun f => by
        funext i
        by_cases h : i ∈ coinSet
        · simp only [h, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp h)).2
          exact congrArg f hspec
        · simp [h]
      right_inv := fun ⟨α, γ⟩ => by
        apply Prod.ext
        · funext a
          simp [a.2]
        · funext t j
          have hmem : coinIdx (t, j) ∈ coinSet :=
            Finset.mem_image.mpr ⟨(t, j), Finset.mem_univ _, rfl⟩
          simp only [hmem, ↓reduceDIte]
          have hch : Classical.choose (Finset.mem_image.mp hmem) = (t, j) :=
            hcoin_inj (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [hch] }
  let isBadPrefix (f : Fin L → Bool) : Prop :=
    let A := extendPrefix f
    (2 * 2 ^ R ≤ 3 * M.acceptCount A x ∨ 3 * M.acceptCount A x ≤ 2 ^ R) ∧
    decide (halfRep n < detSimAcceptCount M A x) ≠ M.maj A x
  let _ : DecidablePred isBadPrefix := Classical.decPred _
  let BadF : Finset (Fin L → Bool) := Finset.univ.filter isBadPrefix
  -- Key observation: for every fixed background `α`, all `γ` agree below `2^(Q + 1)` and extract `γ`!
  have hfiber_bound : ∀ α : {i : Fin L // i ∉ coinSet} → Bool,
      ((Finset.univ.filter (fun γ : Fin m → Fin R → Bool =>
          isBadPrefix (eCube.symm (α, γ)))).card : ℚ) ≤
        (1 / 2 : ℚ) ^ (3 * n + 3) * (2 : ℚ) ^ (m * R) := by
    intro α
    let A₀ : Oracle := extendPrefix (eCube.symm (α, fun _ _ => false))
    have hagree_base : ∀ (γ : Fin m → Fin R → Bool) (i : Nat), i < 2 ^ (Q + 1) →
        extendPrefix (eCube.symm (α, γ)) i = A₀ i := by
      intro γ i hi
      have hiL : i < L := by
        have : Q + 1 ≤ Q + m * R + 3 := by omega
        exact lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) this)
      simp only [extendPrefix, hiL, ↓reduceDIte, A₀]
      have hnot : (⟨i, hiL⟩ : Fin L) ∉ coinSet := hbase_disj ⟨i, hiL⟩ hi
      simp [eCube, hnot]
    have hcoin_read : ∀ (γ : Fin m → Fin R → Bool) (t : Fin m),
        extractedCoin M (extendPrefix (eCube.symm (α, γ))) n t.val = List.ofFn (γ t) := by
      intro γ t
      unfold extractedCoin
      apply List.ext_getElem
      · simp [R]
      · intro j hj1 hj2
        simp only [List.getElem_ofFn]
        have hjR : j < R := by simpa [R] using hj2
        let p : Fin m × Fin R := (t, ⟨j, hjR⟩)
        have hltL : wordToNat (coinAddr Q R t.val (R - 1 - j)) < L :=
          coinAddr_lt_top Q R m t.val (R - 1 - j) t.isLt (by omega)
        change extendPrefix (eCube.symm (α, γ)) (wordToNat (coinAddr Q R t.val (R - 1 - j))) = γ t ⟨j, hjR⟩
        simp only [extendPrefix, hltL, ↓reduceDIte]
        have hmem : coinIdx p ∈ coinSet := Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
        have hidx_eq : (⟨wordToNat (coinAddr Q R t.val (R - 1 - j)), hltL⟩ : Fin L) = coinIdx p := rfl
        rw [hidx_eq]
        have hch : Classical.choose (Finset.mem_image.mp hmem) = p :=
          hcoin_inj (Classical.choose_spec (Finset.mem_image.mp hmem)).2
        simp only [eCube, Equiv.coe_fn_symm_mk, hmem, ↓reduceDIte, hch, p]
    by_cases hgap : 2 * 2 ^ R ≤ 3 * M.acceptCount A₀ x ∨ 3 * M.acceptCount A₀ x ≤ 2 ^ R
    · let majBit := M.maj A₀ x
      let bad : (Fin R → Bool) → Bool := fun g => (M.evalCoin A₀ x (List.ofFn g) != majBit)
      have hbad_le : 3 * (Finset.univ.filter (fun g : Fin R → Bool => bad g = true)).card ≤
          Fintype.card (Fin R → Bool) := by
        have hcardR : Fintype.card (Fin R → Bool) = 2 ^ R := by simp
        rw [hcardR]
        have hcomp : M.acceptCount A₀ x + (Finset.univ.filter (fun g : Fin R → Bool =>
            M.evalCoin A₀ x (List.ofFn g) = false)).card = 2 ^ R := by
          unfold BPPOracleProg.acceptCount
          have hdisj : Disjoint
              (Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A₀ x (List.ofFn g) = true))
              (Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A₀ x (List.ofFn g) = false)) := by
            rw [Finset.disjoint_left]; intro g h1 h2
            rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
          have hunion :
              (Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A₀ x (List.ofFn g) = true)) ∪
              (Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A₀ x (List.ofFn g) = false)) =
              Finset.univ := by
            ext g; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases M.evalCoin A₀ x (List.ofFn g) <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
          simp [R]
        rcases hgap with hhi | hlo
        · have hmajT : majBit = true := by
            dsimp only [majBit]; unfold BPPOracleProg.maj; apply decide_eq_true
            change 2 ^ R < 2 * M.acceptCount A₀ x
            have hpos : 0 < 2 ^ R := Nat.two_pow_pos R
            omega
          have hfilt : Finset.univ.filter (fun g : Fin R → Bool => bad g = true) =
              Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A₀ x (List.ofFn g) = false) := by
            ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, hmajT]
            cases M.evalCoin A₀ x (List.ofFn g) <;> simp
          rw [hfilt]; omega
        · have hmajF : majBit = false := by
            dsimp only [majBit]; unfold BPPOracleProg.maj; apply decide_eq_false
            change ¬ (2 ^ R < 2 * M.acceptCount A₀ x)
            omega
          have hfilt : Finset.univ.filter (fun g : Fin R → Bool => bad g = true) =
              Finset.univ.filter (fun g : Fin R → Bool => M.evalCoin A₀ x (List.ofFn g) = true) := by
            ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, hmajF]
            cases M.evalCoin A₀ x (List.ofFn g) <;> simp
          rw [hfilt]
          exact hlo
      have hsub_chernoff :
          Finset.univ.filter (fun γ : Fin m → Fin R → Bool => isBadPrefix (eCube.symm (α, γ))) ⊆
          Finset.univ.filter (fun γ : Fin m → Fin R → Bool => m < 2 * badCountTuple bad γ) := by
        intro γ hγ
        rw [Finset.mem_filter] at hγ ⊢
        refine ⟨Finset.mem_univ γ, ?_⟩
        obtain ⟨_, hneq⟩ := hγ.2
        have hag := bpp_agree_of_prefix_agree M (hagree_base γ)
        rw [hag.2.2] at hneq
        have hcnt_eq : detSimAcceptCount M (extendPrefix (eCube.symm (α, γ))) x =
            (Finset.univ.filter (fun t : Fin m => M.evalCoin A₀ x (List.ofFn (γ t)) = true)).card := by
          unfold detSimAcceptCount
          congr 1; ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hcoin_read γ t]
          unfold BPPOracleProg.evalCoin
          rw [hag.1 (List.ofFn (γ t)) (List.length_ofFn)]
        rw [hcnt_eq] at hneq
        have htot_m :
            (Finset.univ.filter (fun t : Fin m => M.evalCoin A₀ x (List.ofFn (γ t)) = true)).card +
            (Finset.univ.filter (fun t : Fin m => M.evalCoin A₀ x (List.ofFn (γ t)) = false)).card = m := by
          have hdisj : Disjoint
              (Finset.univ.filter (fun t : Fin m => M.evalCoin A₀ x (List.ofFn (γ t)) = true))
              (Finset.univ.filter (fun t : Fin m => M.evalCoin A₀ x (List.ofFn (γ t)) = false)) := by
            rw [Finset.disjoint_left]; intro t h1 h2
            rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
          have hunion :
              (Finset.univ.filter (fun t : Fin m => M.evalCoin A₀ x (List.ofFn (γ t)) = true)) ∪
              (Finset.univ.filter (fun t : Fin m => M.evalCoin A₀ x (List.ofFn (γ t)) = false)) =
              Finset.univ := by
            ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases M.evalCoin A₀ x (List.ofFn (γ t)) <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        have hm_half : m = 2 * halfRep n + 1 := by unfold m halfRep; rw [repCount_eq]; omega
        cases hmb : majBit with
        | true =>
          change decide (halfRep n < _) ≠ majBit at hneq
          rw [hmb] at hneq
          have hle : (Finset.univ.filter (fun t : Fin m => M.evalCoin A₀ x (List.ofFn (γ t)) = true)).card ≤
              halfRep n := by
            by_contra hgt; push Not at hgt
            exact hneq (decide_eq_true hgt)
          have hbad_eq : badCountTuple bad γ =
              (Finset.univ.filter (fun t : Fin m => M.evalCoin A₀ x (List.ofFn (γ t)) = false)).card := by
            unfold badCountTuple; congr 1; ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, hmb]
            cases M.evalCoin A₀ x (List.ofFn (γ t)) <;> simp
          rw [hbad_eq]; omega
        | false =>
          change decide (halfRep n < _) ≠ majBit at hneq
          rw [hmb] at hneq
          have hgt : halfRep n <
              (Finset.univ.filter (fun t : Fin m => M.evalCoin A₀ x (List.ofFn (γ t)) = true)).card := by
            by_contra hle; exact hneq (decide_eq_false hle)
          have hbad_eq : badCountTuple bad γ =
              (Finset.univ.filter (fun t : Fin m => M.evalCoin A₀ x (List.ofFn (γ t)) = true)).card := by
            unfold badCountTuple; congr 1; ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, hmb]
            cases M.evalCoin A₀ x (List.ofFn (γ t)) <;> simp
          rw [hbad_eq]; omega
      have hch := chernoff_bpp_majority_exp_bound bad n hbad_le
      have hcard_eq : (Fintype.card (Fin R → Bool) : ℚ) ^ m = (2 : ℚ) ^ (m * R) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        rw [← pow_mul, mul_comm]
      rw [hcard_eq] at hch
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (m * R) := by positivity
      have hch' : ((Finset.univ.filter (fun γ : Fin m → Fin R → Bool => m < 2 * badCountTuple bad γ)).card : ℚ) ≤
          (1 / 2 : ℚ) ^ (3 * n + 3) * (2 : ℚ) ^ (m * R) :=
        (div_le_iff₀ hpos).mp hch
      have hmono : ((Finset.univ.filter (fun γ : Fin m → Fin R → Bool =>
            isBadPrefix (eCube.symm (α, γ)))).card : ℚ) ≤
          ((Finset.univ.filter (fun γ : Fin m → Fin R → Bool => m < 2 * badCountTuple bad γ)).card : ℚ) := by
        exact_mod_cast Finset.card_le_card hsub_chernoff
      exact le_trans hmono hch'
    · have hempty : Finset.univ.filter (fun γ : Fin m → Fin R → Bool => isBadPrefix (eCube.symm (α, γ))) = ∅ := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hgap', _⟩
        have hag := bpp_agree_of_prefix_agree M (hagree_base γ)
        rw [hag.2.1] at hgap'
        exact hgap hgap'
      rw [hempty, Finset.card_empty]
      positivity
  -- Sum the fiber bound over all `α : {i : Fin L // i ∉ coinSet} → Bool`:
  have hBadF_card : (BadF.card : ℚ) ≤ (1 / 2 : ℚ) ^ (3 * n + 3) * (2 : ℚ) ^ L := by
    have hbij : BadF.card =
        (Finset.univ : Finset ({i : Fin L // i ∉ coinSet} → Bool)).sum (fun α =>
          (Finset.univ.filter (fun γ : Fin m → Fin R → Bool => isBadPrefix (eCube.symm (α, γ)))).card) := by
      have h1 : BadF.card = (Finset.univ.filter (fun p : ({i : Fin L // i ∉ coinSet} → Bool) ×
          (Fin m → Fin R → Bool) => isBadPrefix (eCube.symm p))).card := by
        apply Finset.card_bij (fun f _ => eCube f)
        · intro f hf
          rw [Finset.mem_filter] at hf ⊢
          exact ⟨Finset.mem_univ _, by simpa using hf.2⟩
        · intro f1 _ f2 _ h; exact eCube.injective h
        · intro p hp
          rw [Finset.mem_filter] at hp
          exact ⟨eCube.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, eCube.apply_symm_apply p⟩
      rw [h1, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro α _
      rw [Finset.card_filter]
    have hbg_card : Fintype.card ({i : Fin L // i ∉ coinSet} → Bool) = 2 ^ (L - m * R) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
        Fintype.card_coe, hcoin_card, Fintype.card_fin]
    have hle_L : m * R ≤ L := by
      have h1 : m * R ≤ Q + m * R + 3 := by omega
      exact le_trans h1 (le_of_lt Nat.lt_two_pow_self)
    calc
      (BadF.card : ℚ)
          = (Finset.univ : Finset ({i : Fin L // i ∉ coinSet} → Bool)).sum (fun α =>
              ((Finset.univ.filter (fun γ : Fin m → Fin R → Bool =>
                isBadPrefix (eCube.symm (α, γ)))).card : ℚ)) := by
              rw [hbij]; push_cast; rfl
      _ ≤ (Finset.univ : Finset ({i : Fin L // i ∉ coinSet} → Bool)).sum (fun _ =>
            (1 / 2 : ℚ) ^ (3 * n + 3) * (2 : ℚ) ^ (m * R)) :=
            Finset.sum_le_sum (fun α _ => hfiber_bound α)
      _ = (Fintype.card ({i : Fin L // i ∉ coinSet} → Bool) : ℚ) *
            ((1 / 2 : ℚ) ^ (3 * n + 3) * (2 : ℚ) ^ (m * R)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (1 / 2 : ℚ) ^ (3 * n + 3) * ((2 : ℚ) ^ (L - m * R) * (2 : ℚ) ^ (m * R)) := by
            rw [hbg_card]; push_cast; ring
      _ = (1 / 2 : ℚ) ^ (3 * n + 3) * (2 : ℚ) ^ L := by
            rw [← pow_add, Nat.sub_add_cancel hle_L]
  -- Emit the finite cylinder cover from `BadF`:
  refine ⟨BadF.toList.map (Cylinder.ofFin L), ?_, ?_⟩
  · intro A hBPP hneq
    let fA : Fin L → Bool := fun i => A i.val
    have hagreeL : ∀ i < L, extendPrefix fA i = A i := by
      intro i hi; simp [extendPrefix, hi, fA]
    have hagreeQ : ∀ i < 2 ^ (Q + 1), extendPrefix fA i = A i := fun i hi =>
      hagreeL i (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega)))
    have hAg := bpp_agree_of_prefix_agree M hagreeQ
    have hdet_eq : detSimAcceptCount M (extendPrefix fA) x = detSimAcceptCount M A x := by
      unfold detSimAcceptCount
      congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcoin_eq : extractedCoin M (extendPrefix fA) n t.val = extractedCoin M A n t.val := by
        unfold extractedCoin; congr 1; funext j
        exact hagreeL _ (coinAddr_lt_top Q R m t.val (R - 1 - j.val) t.isLt (by omega))
      rw [hcoin_eq]
      unfold BPPOracleProg.evalCoin
      rw [hAg.1 _ (extractedCoin_length M A n t.val)]
    have hspec := detSimProg_eval_spec M [] A x (fun r hr => hBPP.1 x r hr)
    have hsimA : (detSimProg M []).eval A x = decide (halfRep n < detSimAcceptCount M A x) := by
      simpa [lookupTable] using hspec.2
    have hbadA : fA ∈ BadF := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hAg.2.1]; exact hBPP.2 x
      · rw [hdet_eq, hAg.2.2, ← hsimA]; exact hneq
    refine ⟨Cylinder.ofFin L fA,
      List.mem_map.mpr ⟨fA, Finset.mem_toList.mpr hbadA, rfl⟩,
      Cylinder.mem_ofFin.mpr (fun _ => rfl)⟩
  · have hmap : (BadF.toList.map (Cylinder.ofFin L)).map Cylinder.weight =
        List.replicate BadF.toList.length ((1 / 2 : ℚ) ^ L) := by
      simp only [List.map_map]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    rw [hmap, List.sum_replicate, nsmul_eq_mul, Finset.length_toList]
    have hpow_ne : (2 : ℚ) ^ L ≠ 0 := by positivity
    calc
      (BadF.card : ℚ) * (1 / 2 : ℚ) ^ L
          ≤ ((1 / 2 : ℚ) ^ (3 * n + 3) * (2 : ℚ) ^ L) * (1 / 2 : ℚ) ^ L :=
            mul_le_mul_of_nonneg_right hBadF_card (by positivity)
      _ = (1 / 2 : ℚ) ^ (3 * n + 3) * ((2 : ℚ) * (1 / 2 : ℚ)) ^ L := by
            rw [mul_pow]; ring
      _ = (1 / 2 : ℚ) ^ (3 * n + 3) := by norm_num

/-- Union bound over all `2^n` inputs of length `n`: total error measure `≤ 2^{-(2n + 3)}`. -/
theorem badLen_cylinder_cover (M : BPPOracleProg) (n : Nat) :
    ∃ cs : List Cylinder,
      (∀ A : Oracle, M.isBPP A →
        (∃ x : Word, x.length = n ∧ (detSimProg M []).eval A x ≠ M.maj A x) →
        ∃ c ∈ cs, c.mem A) ∧
      (cs.map Cylinder.weight).sum ≤ (1 / 2 : ℚ) ^ (2 * n + 3) := by
  choose cov hcov hwt using fun x : Word => badWord_cylinder_cover M x
  let cs : List Cylinder := (allWordsOfLen n).flatMap cov
  refine ⟨cs, ?_, ?_⟩
  · rintro A hBPP ⟨x, hxlen, hneq⟩
    obtain ⟨c, hc_mem, hcA⟩ := hcov x A hBPP hneq
    exact ⟨c, List.mem_flatMap.mpr ⟨x, mem_allWordsOfLen.mpr hxlen, hc_mem⟩, hcA⟩
  · have hsum_flat : ∀ (ws : List Word),
        (∀ w ∈ ws, ((cov w).map Cylinder.weight).sum ≤ (1 / 2 : ℚ) ^ (3 * n + 3)) →
        ((ws.flatMap cov).map Cylinder.weight).sum ≤ (ws.length : ℚ) * (1 / 2 : ℚ) ^ (3 * n + 3) := by
      intro ws
      induction ws with
      | nil => intro _; simp
      | cons w rest ih =>
        intro h
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons]
        have h1 := h w (List.mem_cons_self)
        have h2 := ih (fun u hu => h u (List.mem_cons_of_mem w hu))
        push_cast
        linarith
    have hle := hsum_flat (allWordsOfLen n) (fun w hw => by
      have hwlen := mem_allWordsOfLen.mp hw
      simpa [hwlen] using hwt w)
    rw [allWordsOfLen_length] at hle
    calc
      (cs.map Cylinder.weight).sum
          ≤ ((2 ^ n : Nat) : ℚ) * (1 / 2 : ℚ) ^ (3 * n + 3) := hle
      _ = (2 : ℚ) ^ n * ((1 / 2 : ℚ) ^ n * (1 / 2 : ℚ) ^ (2 * n + 3)) := by
            push_cast; rw [← pow_add]; congr 2; omega
      _ = ((2 : ℚ) * (1 / 2 : ℚ)) ^ n * (1 / 2 : ℚ) ^ (2 * n + 3) := by
            rw [mul_pow]; ring
      _ = (1 / 2 : ℚ) ^ (2 * n + 3) := by norm_num

/-- For every fixed `BPPOracleProg` `M`, the set of oracles on which `M` satisfies its `BPP`
promise yet `detSimProg M []` errs on infinitely many input lengths has Cantor measure zero. -/
theorem isMeasureZero_detSim_infOften_err (M : BPPOracleProg) :
    IsMeasureZero {A : Oracle | M.isBPP A ∧
      ∀ N₀ : Nat, ∃ x : Word, N₀ ≤ x.length ∧ (detSimProg M []).eval A x ≠ M.maj A x} := by
  choose cov hcov hwt using fun n : Nat => badLen_cylinder_cover M n
  let E : Nat → Set Oracle := fun n =>
    {A : Oracle | M.isBPP A ∧ ∃ x : Word, x.length = n ∧ (detSimProg M []).eval A x ≠ M.maj A x}
  apply isMeasureZero_of_tail_covers (E := E) (covers := cov)
    (bound := fun n => (1 / 2 : ℚ) ^ (2 * n + 3))
  · intro N₀ A hA
    obtain ⟨x, hxge, hneq⟩ := hA.2 N₀
    exact Set.mem_iUnion.mpr ⟨x.length - N₀,
      ⟨hA.1, x, by omega, hneq⟩⟩
  · intro n A hA
    exact hcov n A hA.1 hA.2
  · exact hwt
  · intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_pow_half_lt hε
    refine ⟨N₀, fun K => ?_⟩
    have hterm_le : ∀ k : Nat, (1 / 2 : ℚ) ^ (2 * (N₀ + k) + 3) ≤
        (1 / 2 : ℚ) ^ N₀ * (1 / 2 : ℚ) ^ (k + 1) := by
      intro k
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc
      (Finset.range K).sum (fun k => (1 / 2 : ℚ) ^ (2 * (N₀ + k) + 3))
          ≤ (Finset.range K).sum (fun k => (1 / 2 : ℚ) ^ N₀ * (1 / 2 : ℚ) ^ (k + 1)) :=
            Finset.sum_le_sum (fun k _ => hterm_le k)
      _ = (1 / 2 : ℚ) ^ N₀ * (Finset.range K).sum (fun k => (1 / 2 : ℚ) ^ (k + 1)) := by
            rw [← Finset.mul_sum]
      _ < (1 / 2 : ℚ) ^ N₀ * 1 :=
            mul_lt_mul_of_pos_left (geom_half_sum_lt_one K) (by positivity)
      _ = (1 / 2 : ℚ) ^ N₀ := mul_one _
      _ < ε := hN₀

/-- If `detSimProg M []` disagrees with `M.maj` on only finitely many lengths, then patching the
finite exception table puts the language decided by `M^A` inside `P^A`. -/
theorem inP_of_detSim_eventually_agree {M : BPPOracleProg} {A : Oracle} {L : Word → Prop}
    (hdec : M.decides A L)
    (hfin : ∃ N₀ : Nat, ∀ x : Word, N₀ ≤ x.length → (detSimProg M []).eval A x = M.maj A x) :
    InP A L := by
  obtain ⟨N₀, hN₀⟩ := hfin
  let exc : List (Word × Bool) := (allWordsLt N₀).map (fun w => (w, M.maj A w))
  refine ⟨detSimProg M exc, ?_, ?_⟩
  · intro x
    exact (detSimProg_eval_spec M exc A x (fun r hr => hdec.1.1 x r hr)).1
  · intro x
    have hspec := (detSimProg_eval_spec M exc A x (fun r hr => hdec.1.1 x r hr)).2
    rw [hspec, lookupTable_map]
    by_cases hlt : x.length < N₀
    · have hmem : x ∈ allWordsLt N₀ := mem_allWordsLt.mpr hlt
      simp only [hmem, ↓reduceIte]
      exact hdec.2 x
    · have hnot : x ∉ allWordsLt N₀ := fun hm => hlt (mem_allWordsLt.mp hm)
      simp only [hnot, ↓reduceIte]
      have hbase := (detSimProg_eval_spec M [] A x (fun r hr => hdec.1.1 x r hr)).2
      have heq0 : decide (halfRep x.length < detSimAcceptCount M A x) = (detSimProg M []).eval A x := by
        simpa [lookupTable] using hbase.symm
      rw [heq0, hN₀ x (Nat.le_of_not_lt hlt)]
      exact hdec.2 x

/-- **Bennett & Gill (1981) Theorem 4 (`Pr_A[P^A = BPP^A] = 1`):**
The set of oracles relative to which `P^A ≠ BPP^A` has Cantor dyadic outer measure zero. -/
theorem isMeasureZero_BPP_ne_P :
    IsMeasureZero {A : Oracle | ¬ (∀ L : Word → Prop, InP A L ↔ InBPP A L)} := by
  have hsub : {A : Oracle | ¬ (∀ L : Word → Prop, InP A L ↔ InBPP A L)} ⊆
      ⋃ k : Nat, {A : Oracle | (bppProgEquiv.symm k).isBPP A ∧
        ∀ N₀ : Nat, ∃ x : Word, N₀ ≤ x.length ∧
          (detSimProg (bppProgEquiv.symm k) []).eval A x ≠ (bppProgEquiv.symm k).maj A x} := by
    intro A hA
    have hex : ∃ L : Word → Prop, InBPP A L ∧ ¬ InP A L := by
      by_contra hnone
      push Not at hnone
      apply hA
      intro L
      exact ⟨inP_subset_inBPP, fun hB => hnone L hB⟩
    rcases hex with ⟨L, ⟨M, hM⟩, hnP⟩
    refine Set.mem_iUnion.mpr ⟨bppProgEquiv M, ?_⟩
    rw [Equiv.symm_apply_apply]
    refine ⟨hM.1, ?_⟩
    by_contra hfin
    push Not at hfin
    exact hnP (inP_of_detSim_eventually_agree hM hfin)
  exact isMeasureZero_mono hsub (isMeasureZero_iUnion (fun k =>
    isMeasureZero_detSim_infOften_err (bppProgEquiv.symm k)))

/-- **Bennett & Gill (1981) Corollary (`Pr_A[P^A = RP^A] = 1`):**
The set of oracles relative to which `P^A ≠ RP^A` has Cantor dyadic outer measure zero. -/
theorem isMeasureZero_RP_ne_P :
    IsMeasureZero {A : Oracle | ¬ (∀ L : Word → Prop, InP A L ↔ InRP A L)} := by
  apply isMeasureZero_mono _ isMeasureZero_BPP_ne_P
  intro A hRP hBPP
  apply hRP
  intro L
  exact ⟨inP_subset_inRP, fun hR => (hBPP L).mpr (inRP_subset_inBPP hR)⟩

end PNP.BG81RandomOracleBPPCollapseCore
