/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PNP.HRST17SipserFunctionCore

/-!
# HRST17 Block-Preserving Random Projections and Projection Switching Lemma

This module formalizes the block-preserving random projection distribution and Projection Switching
Lemma underlying Håstad, Rossman, Servedio, & Tan (*J. ACM* 64(5):Article 35, 2017; *FOCS* 2015),
*An Average-Case Depth Hierarchy Theorem for Boolean Circuits*, entirely in exact rational
arithmetic (`ℚ`).

## Overview

Given `M` blocks of size `B` with coordinate biases `q : Fin M → Fin B → ℚ` (`0 ≤ q b j ≤ qMax`),
a block projection `π : BlockProj B` has an `alive : Bool` flag and a Boolean mask
`vec : Fin B → Bool`, acting on a fresh block variable `y : Bool` by
`applyBlockProj π y j = if π.alive then (if π.vec j then y else false) else π.vec j`
(and dually `applyDualBlockProj π y j = !(applyBlockProj π (!y) j)` for `AND`-blocks).

We define the 3-parameter hybrid projection distribution `hybridBlockProjWeight` (`ℳ_{q, λ, α}`),
which:
1. **Couples with zero total-variation error (`blockProj_exact_coupling`,
   `multiProj_exact_coupling`):** applying `π` to independent fresh bits `y_b ~ Bern(1 - r₀(b))`
   reproduces the exact target product distribution `prodWeight (q b)` on every block `b`, with
   fresh-bit rare probability `r₀(b) ≤ qMax` (and direct sampling on rare blocks where
   `p₀ > λ · qMax` or `p₀ > 1/2`).
2. **Self-reduces Sipser bottom gates (`orBlock_under_projection`, `andBlock_under_dualProjection`):**
   every surviving `OR_B` (respectively `AND_B`) block collapses deterministically to its fresh bit
   `y_b`, while dead blocks collapse to constants.
3. **Controls conditional second moments (`blockProj_condProb_moments`):** the conditional rare
   probability `X(π) = Pr_y[OR_B(applyBlockProj π y) = false]` has mean `p₀` and second moment at
   most `p₀² + α · p₀ + p₀² / (λ · qMax)` uniformly across both normal and rare blocks, enabling
   pure-`ℚ` variance contraction across all depths `d ≥ 2` without Chernoff bounds.
4. **Satisfies Håstad's Projection Switching Lemma (`hrst17_projection_switching_lemma`,
   `hrst17_dual_projection_switching_lemma`, `hrst17_family_projection_switching`):** for every
   width-`k` DNF or CNF `F` over `Fin M × Fin B`, the canonical decision tree `scdt F none π`
   over the surviving block variables `y : Fin M → Bool` has depth `≥ t` with probability at most
   `(32 · λ · k / α)^t`.
-/

namespace PNP.HRST17

open scoped BigOperators
open PNP.HRST17SipserFunctionCore

/-! ### Section 1: Elementary Combinatorial & Rational Helpers -/

/-- Product of `(1 - a_i)` over a finite set is at least `1 - ∑ a_i` when all `a_i ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℚ) (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    have h1x : 0 ≤ 1 - a x := by linarith
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih h1x
    have hexp : 1 - (a x + ∑ i ∈ s, a i) ≤ (1 - a x) * (1 - ∑ i ∈ s, a i) := by
      have hprod : 0 ≤ a x * ∑ i ∈ s, a i := mul_nonneg hx0 hsum_nonneg
      linarith
    linarith

/-- Pointwise product monotonicity on `ℚ` for nonnegative factors. -/
theorem rat_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx := hf x (Finset.mem_insert_self x s)
    have hfgx := hfg x (Finset.mem_insert_self x s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs hfgs
    have hg_nonneg : 0 ≤ g x := le_trans hfx hfgx
    have hps_nonneg : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hfgx hih hps_nonneg hg_nonneg

/-- Binomial coefficient bound: `Nat.choose n k ≤ n ^ k`. -/
theorem nat_choose_le_pow : ∀ n k : ℕ, n.choose k ≤ n ^ k
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, k + 1 => by
    rw [Nat.choose_succ_succ]
    have h1 := nat_choose_le_pow n k
    have h2 := nat_choose_le_pow n (k + 1)
    have hpow : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
    calc n.choose k + n.choose (k + 1)
        ≤ n ^ k + n ^ (k + 1) := Nat.add_le_add h1 h2
      _ = (n + 1) * n ^ k := by rw [pow_succ']; ring
      _ ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul_left (n + 1) hpow
      _ = (n + 1) ^ (k + 1) := by rw [pow_succ']

/-- Finite geometric series bound: `∑ i ∈ range n, (1/2)^(i+1) ≤ 1`. -/
theorem sum_half_pow_succ_le_one (n : ℕ) :
    ∑ i ∈ Finset.range n, ((1 / 2 : ℚ) ^ (i + 1)) ≤ 1 := by
  have hEq : ∑ i ∈ Finset.range n, ((1 / 2 : ℚ) ^ (i + 1)) = 1 - (1 / 2 : ℚ) ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [hEq]
  have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ n := by positivity
  linarith

/-- Sum over `Icc 1 n` of `(1/2)^s` is at most `1`. -/
theorem sum_Icc_half_pow_le_one (n : ℕ) :
    ∑ s ∈ Finset.Icc 1 n, ((1 / 2 : ℚ) ^ s) ≤ 1 := by
  have hEq : ∑ s ∈ Finset.Icc 1 n, ((1 / 2 : ℚ) ^ s) =
      ∑ i ∈ Finset.range n, ((1 / 2 : ℚ) ^ (i + 1)) := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih]
      ring
  rw [hEq]
  exact sum_half_pow_succ_le_one n

/-! ### Section 2: Split-Variable DNF/CNF & Decision Tree Conversion -/

/-- A literal over `M` blocks of size `B`: `(block, coord, polarity)` where `polarity = true`
denotes `x_{block, coord}` and `polarity = false` denotes `¬x_{block, coord}`. -/
abbrev SplitLit (M B : ℕ) := Fin M × Fin B × Bool

/-- A conjunctive term of literals over `Fin M × Fin B`. -/
abbrev SplitTerm (M B : ℕ) := List (SplitLit M B)

/-- A DNF formula (disjunction of terms) over `Fin M × Fin B`. -/
abbrev SplitDNF (M B : ℕ) := List (SplitTerm M B)

/-- Evaluate a `SplitLit M B` on a block-structured input `x : Fin M → Fin B → Bool`. -/
def evalSplitLit {M B : ℕ} (l : SplitLit M B) (x : Fin M → Fin B → Bool) : Bool :=
  if l.2.2 then x l.1 l.2.1 else !(x l.1 l.2.1)

/-- Evaluate a `SplitTerm M B` (conjunction of literals) on `x : Fin M → Fin B → Bool`. -/
def evalSplitTerm {M B : ℕ} (T : SplitTerm M B) (x : Fin M → Fin B → Bool) : Bool :=
  T.all (fun l => evalSplitLit l x)

/-- Evaluate a `SplitDNF M B` (disjunction of terms) on `x : Fin M → Fin B → Bool`. -/
def evalSplitDNF {M B : ℕ} (F : SplitDNF M B) (x : Fin M → Fin B → Bool) : Bool :=
  F.any (fun T => evalSplitTerm T x)

/-- Evaluate a `SplitTerm M B` as a disjunctive clause (for CNF formulas). -/
def evalSplitClause {M B : ℕ} (C : SplitTerm M B) (x : Fin M → Fin B → Bool) : Bool :=
  C.any (fun l => evalSplitLit l x)

/-- Evaluate a `SplitDNF M B` as a CNF formula (conjunction of clauses). -/
def evalSplitCNF {M B : ℕ} (F : SplitDNF M B) (x : Fin M → Fin B → Bool) : Bool :=
  F.all (fun C => evalSplitClause C x)

/-- Flip the polarity of every literal in a `SplitDNF` (dualizes input negation). -/
def flipSplitDNF {M B : ℕ} (F : SplitDNF M B) : SplitDNF M B :=
  F.map (fun T => T.map (fun l => (l.1, l.2.1, !l.2.2)))

/-- Evaluation of `flipSplitDNF` equals evaluation on negated inputs. -/
theorem evalSplitDNF_flip {M B : ℕ} (F : SplitDNF M B) (x : Fin M → Fin B → Bool) :
    evalSplitDNF (flipSplitDNF F) x = evalSplitDNF F (fun b j => !(x b j)) := by
  unfold evalSplitDNF flipSplitDNF
  rw [List.any_map]
  congr 1
  funext T
  simp only [Function.comp, evalSplitTerm, List.all_map]
  congr 1
  funext l
  simp only [Function.comp, evalSplitLit]
  cases l.2.2 <;> simp

/-- De Morgan negation of a CNF equals the flipped DNF. -/
theorem evalSplitCNF_eq_not_flipDNF {M B : ℕ} (F : SplitDNF M B) (x : Fin M → Fin B → Bool) :
    evalSplitCNF F x = !(evalSplitDNF (flipSplitDNF F) x) := by
  unfold evalSplitCNF evalSplitDNF flipSplitDNF
  rw [List.any_map]
  induction F with
  | nil => simp
  | cons C rest ih =>
    simp only [List.all_cons, List.any_cons, Function.comp, Bool.not_or, ih]
    congr 1
    unfold evalSplitClause evalSplitTerm
    rw [List.all_map]
    induction C with
    | nil => simp
    | cons l ls ih2 =>
      simp only [List.any_cons, List.all_cons, Function.comp, Bool.not_and, ih2]
      congr 1
      unfold evalSplitLit
      cases l.2.2 <;> simp

/-- A `SplitTerm` is normalized of width `≤ k` if its length is at most `k` and no coordinate
`(b, j)` occurs twice. -/
def IsNormWidthTerm {M B : ℕ} (k : ℕ) (T : SplitTerm M B) : Prop :=
  T.length ≤ k ∧ (T.map (fun l => (l.1, l.2.1))).Nodup

/-- A `SplitDNF` is normalized of width `≤ k` if every term satisfies `IsNormWidthTerm k`. -/
def IsNormWidthDNF {M B : ℕ} (k : ℕ) (F : SplitDNF M B) : Prop :=
  ∀ T ∈ F, IsNormWidthTerm k T

/-- Normalize a `SplitTerm` by deduplicating repeated literals and returning `none` if complementary
literals on the same `(b, j)` appear. -/
def normalizeSplitTerm {M B : ℕ} : SplitTerm M B → Option (SplitTerm M B)
  | [] => some []
  | l :: rest =>
    match normalizeSplitTerm rest with
    | none => none
    | some acc =>
      if acc.any (fun l' => decide (l'.1 = l.1 ∧ l'.2.1 = l.2.1 ∧ l'.2.2 = !l.2.2)) then
        none
      else if acc.any (fun l' => decide (l'.1 = l.1 ∧ l'.2.1 = l.2.1 ∧ l'.2.2 = l.2.2)) then
        some acc
      else
        some (l :: acc)

/-- Normalized term has no duplicate coordinates and length `≤ T.length`. -/
theorem normalizeSplitTerm_spec {M B : ℕ} :
    ∀ (T : SplitTerm M B),
      (normalizeSplitTerm T = none → ∀ x, evalSplitTerm T x = false) ∧
      (∀ acc, normalizeSplitTerm T = some acc →
        acc.length ≤ T.length ∧
        (acc.map (fun l => (l.1, l.2.1))).Nodup ∧
        ∀ x, evalSplitTerm acc x = evalSplitTerm T x)
  | [] => by
    constructor
    · intro h; simp [normalizeSplitTerm] at h
    · intro acc h
      simp [normalizeSplitTerm] at h
      subst h
      exact ⟨le_rfl, List.nodup_nil, fun _ => rfl⟩
  | l :: rest => by
    have ⟨hNone, hSome⟩ := normalizeSplitTerm_spec rest
    unfold normalizeSplitTerm
    cases hrec : normalizeSplitTerm rest with
    | none =>
      constructor
      · intro _ x
        have hrf : evalSplitTerm rest x = false := hNone hrec x
        unfold evalSplitTerm at hrf ⊢
        simp [hrf]
      · intro _ h; cases h
    | some acc =>
      have ⟨hlen, hnd, heval⟩ := hSome acc hrec
      dsimp only
      split_ifs with h1 h2
      · constructor
        · intro _ x
          rw [List.any_eq_true] at h1
          rcases h1 with ⟨l', hl'mem, hl'eq⟩
          simp only [decide_eq_true_eq] at hl'eq
          rcases hl'eq with ⟨hb, hj, hp⟩
          have hevx := heval x
          unfold evalSplitTerm at hevx ⊢
          simp only [List.all_cons, ← hevx]
          by_cases hlv : evalSplitLit l x = true
          · have hfl : evalSplitLit l' x = false := by
              unfold evalSplitLit at hlv ⊢
              rw [hb, hj, hp]
              cases hl2 : l.2.2 <;> simp_all
            have hall : acc.all (fun l => evalSplitLit l x) = false := by
              rw [List.all_eq_false]
              exact ⟨l', hl'mem, by simp [hfl]⟩
            simp [hlv, hall]
          · simp [Bool.eq_false_iff.mpr hlv]
        · intro _ h; cases h
      · constructor
        · intro h; cases h
        · intro acc' h
          injection h with hacc
          subst hacc
          refine ⟨Nat.le_succ_of_le hlen, hnd, ?_⟩
          intro x
          rw [List.any_eq_true] at h2
          rcases h2 with ⟨l', hl'mem, hl'eq⟩
          simp only [decide_eq_true_eq] at hl'eq
          rcases hl'eq with ⟨hb, hj, hp⟩
          have hevx := heval x
          unfold evalSplitTerm at hevx ⊢
          simp only [List.all_cons, ← hevx]
          have hlit_eq : evalSplitLit l' x = evalSplitLit l x := by
            unfold evalSplitLit; rw [hb, hj, hp]
          cases haccx : acc.all (fun l => evalSplitLit l x) with
          | false => simp
          | true =>
            have hl'true : evalSplitLit l' x = true :=
              (List.all_eq_true.mp haccx) l' hl'mem
            rw [hlit_eq] at hl'true
            simp [hl'true]
      · constructor
        · intro h; cases h
        · intro acc' h
          injection h with hacc
          subst hacc
          refine ⟨Nat.succ_le_succ hlen, ?_, ?_⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, hnd⟩
            intro hmem
            rw [List.mem_map] at hmem
            rcases hmem with ⟨l', hl'mem, hl'eq⟩
            have hpair := Prod.mk.inj hl'eq
            have hb : l'.1 = l.1 := hpair.1
            have hj : l'.2.1 = l.2.1 := hpair.2
            by_cases hp : l'.2.2 = l.2.2
            · apply h2
              rw [List.any_eq_true]
              exact ⟨l', hl'mem, by simp [hb, hj, hp]⟩
            · have hp' : l'.2.2 = !l.2.2 := by
                cases h1p : l'.2.2 <;> cases h2p : l.2.2 <;> simp_all
              apply h1
              rw [List.any_eq_true]
              exact ⟨l', hl'mem, by simp [hb, hj, hp']⟩
          · intro x
            have hevx := heval x
            unfold evalSplitTerm at hevx ⊢
            simp only [List.all_cons, hevx]

/-- Normalize an entire `SplitDNF`, dropping contradictory terms and deduplicating coordinates. -/
def normalizeSplitDNF {M B : ℕ} (F : SplitDNF M B) : SplitDNF M B :=
  F.filterMap normalizeSplitTerm

/-- `normalizeSplitDNF` preserves semantics and enforces `IsNormWidthDNF k`. -/
theorem normalizeSplitDNF_spec {M B : ℕ} (k : ℕ) (F : SplitDNF M B)
    (hW : ∀ T ∈ F, T.length ≤ k) :
    IsNormWidthDNF k (normalizeSplitDNF F) ∧
    ∀ x, evalSplitDNF (normalizeSplitDNF F) x = evalSplitDNF F x := by
  constructor
  · intro acc hmem
    unfold normalizeSplitDNF at hmem
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨T, hTmem, hnorm⟩
    have ⟨hlen, hnd, _⟩ := (normalizeSplitTerm_spec T).2 acc hnorm
    exact ⟨le_trans hlen (hW T hTmem), hnd⟩
  · intro x
    induction F with
    | nil => rfl
    | cons T rest ih =>
      have ih' := ih (fun T' hT' => hW T' (List.mem_cons_of_mem _ hT'))
      unfold normalizeSplitDNF evalSplitDNF at ih' ⊢
      simp only [List.filterMap_cons, List.any_cons]
      cases hnorm : normalizeSplitTerm T with
      | none =>
        have hfalse := (normalizeSplitTerm_spec T).1 hnorm x
        simp only [hfalse, Bool.false_or, ih']
      | some acc =>
        have heq := (normalizeSplitTerm_spec T).2 acc hnorm |>.2.2 x
        simp only [List.any_cons, heq, ih']

/-- Flip the input queries of a `BoolDT M` (so `dtFlipInputs dt` evaluates `dt` on negated inputs). -/
def dtFlipInputs {M : ℕ} : BoolDT M → BoolDT M
  | .leaf b => .leaf b
  | .branch i lo hi => .branch i (dtFlipInputs hi) (dtFlipInputs lo)

/-- Evaluation of `dtFlipInputs`. -/
theorem dtFlipInputs_eval {M : ℕ} (y : Fin M → Bool) :
    ∀ dt : BoolDT M, (dtFlipInputs dt).eval y = dt.eval (fun b => !(y b))
  | .leaf _ => rfl
  | .branch i lo hi => by
    simp only [dtFlipInputs, BoolDT.eval]
    by_cases hy : y i = true
    · simp [hy, dtFlipInputs_eval]
    · have hyf : y i = false := Bool.eq_false_iff.mpr hy
      simp [hyf, dtFlipInputs_eval]

/-- `dtFlipInputs` preserves depth. -/
theorem dtFlipInputs_depth {M : ℕ} :
    ∀ dt : BoolDT M, (dtFlipInputs dt).depth = dt.depth
  | .leaf _ => rfl
  | .branch _ lo hi => by
    simp only [dtFlipInputs, BoolDT.depth, dtFlipInputs_depth, max_comm]

/-- Negate the leaf outputs of a `BoolDT M`. -/
def dtNegate {M : ℕ} : BoolDT M → BoolDT M
  | .leaf b => .leaf (!b)
  | .branch i lo hi => .branch i (dtNegate lo) (dtNegate hi)

/-- Evaluation of `dtNegate`. -/
theorem dtNegate_eval {M : ℕ} (y : Fin M → Bool) :
    ∀ dt : BoolDT M, (dtNegate dt).eval y = !(dt.eval y)
  | .leaf _ => rfl
  | .branch i lo hi => by
    simp only [dtNegate, BoolDT.eval]
    cases y i <;> simp [dtNegate_eval]

/-- `dtNegate` preserves depth. -/
theorem dtNegate_depth {M : ℕ} :
    ∀ dt : BoolDT M, (dtNegate dt).depth = dt.depth
  | .leaf _ => rfl
  | .branch _ lo hi => by
    simp only [dtNegate, BoolDT.depth, dtNegate_depth]

/-- Convert a `BoolDT M` into an equivalent DNF (list of conjunctive literal lists) of width
`≤ dt.depth`. -/
def dtToDNF {M : ℕ} : BoolDT M → List (List (Fin M × Bool))
  | .leaf false => []
  | .leaf true => [[]]
  | .branch i lo hi =>
    (dtToDNF lo).map (fun T => (i, false) :: T) ++ (dtToDNF hi).map (fun T => (i, true) :: T)

/-- Width bound for `dtToDNF`. -/
theorem dtToDNF_width {M : ℕ} :
    ∀ (dt : BoolDT M) (T : List (Fin M × Bool)), T ∈ dtToDNF dt → T.length ≤ dt.depth
  | .leaf false, _, h => by simp [dtToDNF] at h
  | .leaf true, T, h => by
    simp only [dtToDNF, List.mem_singleton] at h
    subst h; simp [BoolDT.depth]
  | .branch i lo hi, T, h => by
    simp only [dtToDNF, List.mem_append, List.mem_map] at h
    rcases h with ⟨T', hT', rfl⟩ | ⟨T', hT', rfl⟩
    · have h1 := dtToDNF_width lo T' hT'
      simp only [List.length_cons, BoolDT.depth]
      omega
    · have h1 := dtToDNF_width hi T' hT'
      simp only [List.length_cons, BoolDT.depth]
      omega

/-- Exact evaluation equivalence for `dtToDNF`. -/
theorem dtToDNF_eval {M : ℕ} (y : Fin M → Bool) :
    ∀ dt : BoolDT M,
      (dtToDNF dt).any (fun T => T.all (fun l => if l.2 then y l.1 else !(y l.1))) = dt.eval y
  | .leaf false => rfl
  | .leaf true => rfl
  | .branch i lo hi => by
    simp only [dtToDNF, List.any_append, List.any_map, BoolDT.eval, Function.comp_def]
    cases hy : y i with
    | false =>
      have hhi : (List.any (dtToDNF hi) (fun T =>
          ((i, true) :: T).all (fun l => if l.2 then y l.1 else !(y l.1)))) = false := by
        rw [List.any_eq_false]
        intro T _; simp [hy]
      have hlo : (List.any (dtToDNF lo) (fun T =>
          ((i, false) :: T).all (fun l => if l.2 then y l.1 else !(y l.1)))) =
          (dtToDNF lo).any (fun T => T.all (fun l => if l.2 then y l.1 else !(y l.1))) := by
        congr 1; funext T; simp [hy]
      rw [hlo, hhi, Bool.or_false, dtToDNF_eval y lo]
      simp
    | true =>
      have hlo : (List.any (dtToDNF lo) (fun T =>
          ((i, false) :: T).all (fun l => if l.2 then y l.1 else !(y l.1)))) = false := by
        rw [List.any_eq_false]
        intro T _; simp [hy]
      have hhi : (List.any (dtToDNF hi) (fun T =>
          ((i, true) :: T).all (fun l => if l.2 then y l.1 else !(y l.1)))) =
          (dtToDNF hi).any (fun T => T.all (fun l => if l.2 then y l.1 else !(y l.1))) := by
        congr 1; funext T; simp [hy]
      rw [hlo, hhi, Bool.false_or, dtToDNF_eval y hi]
      simp

/-- Convert a `BoolDT M` into an equivalent CNF (list of disjunctive literal clauses) of width
`≤ dt.depth`. -/
def dtToCNF {M : ℕ} : BoolDT M → List (List (Fin M × Bool))
  | .leaf true => []
  | .leaf false => [[]]
  | .branch i lo hi =>
    (dtToCNF lo).map (fun C => (i, true) :: C) ++ (dtToCNF hi).map (fun C => (i, false) :: C)

/-- Width bound for `dtToCNF`. -/
theorem dtToCNF_width {M : ℕ} :
    ∀ (dt : BoolDT M) (C : List (Fin M × Bool)), C ∈ dtToCNF dt → C.length ≤ dt.depth
  | .leaf true, _, h => by simp [dtToCNF] at h
  | .leaf false, C, h => by
    simp only [dtToCNF, List.mem_singleton] at h
    subst h; simp [BoolDT.depth]
  | .branch i lo hi, C, h => by
    simp only [dtToCNF, List.mem_append, List.mem_map] at h
    rcases h with ⟨C', hC', rfl⟩ | ⟨C', hC', rfl⟩
    · have h1 := dtToCNF_width lo C' hC'
      simp only [List.length_cons, BoolDT.depth]
      omega
    · have h1 := dtToCNF_width hi C' hC'
      simp only [List.length_cons, BoolDT.depth]
      omega

/-- Exact evaluation equivalence for `dtToCNF`. -/
theorem dtToCNF_eval {M : ℕ} (y : Fin M → Bool) :
    ∀ dt : BoolDT M,
      (dtToCNF dt).all (fun C => C.any (fun l => if l.2 then y l.1 else !(y l.1))) = dt.eval y
  | .leaf true => rfl
  | .leaf false => rfl
  | .branch i lo hi => by
    simp only [dtToCNF, List.all_append, List.all_map, BoolDT.eval, Function.comp_def]
    cases hy : y i with
    | false =>
      have hhi : (List.all (dtToCNF hi) (fun C =>
          ((i, false) :: C).any (fun l => if l.2 then y l.1 else !(y l.1)))) = true := by
        rw [List.all_eq_true]
        intro C _; simp [hy]
      have hlo : (List.all (dtToCNF lo) (fun C =>
          ((i, true) :: C).any (fun l => if l.2 then y l.1 else !(y l.1)))) =
          (dtToCNF lo).all (fun C => C.any (fun l => if l.2 then y l.1 else !(y l.1))) := by
        congr 1; funext C; simp [hy]
      rw [hlo, hhi, Bool.and_true, dtToCNF_eval y lo]
      simp
    | true =>
      have hlo : (List.all (dtToCNF lo) (fun C =>
          ((i, true) :: C).any (fun l => if l.2 then y l.1 else !(y l.1)))) = true := by
        rw [List.all_eq_true]
        intro C _; simp [hy]
      have hhi : (List.all (dtToCNF hi) (fun C =>
          ((i, false) :: C).any (fun l => if l.2 then y l.1 else !(y l.1)))) =
          (dtToCNF hi).all (fun C => C.any (fun l => if l.2 then y l.1 else !(y l.1))) := by
        congr 1; funext C; simp [hy]
      rw [hlo, hhi, Bool.true_and, dtToCNF_eval y hi]
      simp

/-! ### Section 3: The 3-Parameter Block-Preserving Random Projection `ℳ_{q, λ, α}` -/

/-- A single-block projection over `Fin B`: if `alive = true`, active coordinates (`vec j = true`)
receive the fresh block variable `y` and inactive coordinates (`vec j = false`) are fixed to
`false`; if `alive = false`, every coordinate `j` is fixed to `vec j`. -/
structure BlockProj (B : ℕ) where
  -- Whether this block stays alive and receives a fresh variable `y`.
  alive : Bool
  -- Coordinate mask (`alive = true`) or fixed assignment (`alive = false`).
  vec : Fin B → Bool
  deriving DecidableEq

/-- `Fintype` instance on `BlockProj B` via `Bool × (Fin B → Bool)`. -/
instance instFintypeBlockProj (B : ℕ) : Fintype (BlockProj B) :=
  Fintype.ofEquiv (Bool × (Fin B → Bool))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun π => (π.alive, π.vec)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- The all-`false` vector on `Fin B`. -/
def allFalseVec (B : ℕ) : Fin B → Bool := fun _ => false

/-- Primal (`OR`-block) application of a single-block projection `π` to a fresh bit `y`. -/
def applyBlockProj {B : ℕ} (π : BlockProj B) (y : Bool) (j : Fin B) : Bool :=
  if π.alive then (if π.vec j then y else false) else π.vec j

/-- Dual (`AND`-block) application of a single-block projection `π` to a fresh bit `y`. -/
def applyDualBlockProj {B : ℕ} (π : BlockProj B) (y : Bool) (j : Fin B) : Bool :=
  !(applyBlockProj π (!y) j)

/-- Multi-block primal projection application. -/
def applyMultiProj {M B : ℕ} (π : Fin M → BlockProj B) (y : Fin M → Bool)
    (b : Fin M) (j : Fin B) : Bool :=
  applyBlockProj (π b) (y b) j

/-- Multi-block dual projection application. -/
def applyDualMultiProj {M B : ℕ} (π : Fin M → BlockProj B) (y : Fin M → Bool)
    (b : Fin M) (j : Fin B) : Bool :=
  applyDualBlockProj (π b) (y b) j

/-- Exact `OR`-block collapse under `applyBlockProj`. -/
theorem orBlock_under_projection {B : ℕ} (π : BlockProj B) (y : Bool) :
    decide (∃ j : Fin B, applyBlockProj π y j = true) =
      if π.alive then (if π.vec = allFalseVec B then false else y)
      else decide (π.vec ≠ allFalseVec B) := by
  by_cases ha : π.alive = true
  · simp only [ha, ↓reduceIte, applyBlockProj]
    by_cases hv : π.vec = allFalseVec B
    · simp [hv, allFalseVec]
    · have hex : ∃ j : Fin B, π.vec j = true := by
        by_contra h
        push Not at h
        apply hv
        funext j
        exact Bool.eq_false_iff.mpr (h j)
      simp only [hv, ↓reduceIte]
      cases y with
      | false => simp
      | true =>
        simp only [decide_eq_true_eq]
        rcases hex with ⟨j, hj⟩
        exact ⟨j, by simp [hj]⟩
  · have ha' : π.alive = false := Bool.eq_false_iff.mpr ha
    simp only [ha', Bool.false_eq_true, ↓reduceIte, applyBlockProj]
    by_cases hv : π.vec = allFalseVec B
    · simp [hv, allFalseVec]
    · have hex : ∃ j : Fin B, π.vec j = true := by
        by_contra h
        push Not at h
        apply hv
        funext j
        exact Bool.eq_false_iff.mpr (h j)
      simp [hv, hex]

/-- Exact `AND`-block collapse under `applyDualBlockProj`. -/
theorem andBlock_under_dualProjection {B : ℕ} (π : BlockProj B) (y : Bool) :
    decide (∀ j : Fin B, applyDualBlockProj π y j = true) =
      if π.alive then (if π.vec = allFalseVec B then true else y)
      else decide (π.vec = allFalseVec B) := by
  have hnot : decide (∀ j : Fin B, applyDualBlockProj π y j = true) =
      !(decide (∃ j : Fin B, applyBlockProj π (!y) j = true)) := by
    unfold applyDualBlockProj
    by_cases h : ∀ j : Fin B, !(applyBlockProj π (!y) j) = true
    · have hno : ¬ ∃ j : Fin B, applyBlockProj π (!y) j = true := by
        rintro ⟨j, hj⟩
        have h1 := h j
        rw [hj] at h1
        simp at h1
      have hfa : ∀ j : Fin B, applyBlockProj π (!y) j = false := by
        intro j
        exact Bool.eq_false_iff.mpr (fun hj => hno ⟨j, hj⟩)
      simp [hfa]
    · have hex : ∃ j : Fin B, applyBlockProj π (!y) j = true := by
        by_contra hno
        push Not at hno
        apply h
        intro j
        have hf := Bool.eq_false_iff.mpr (hno j)
        simp [hf]
      have hnotall : ¬ ∀ j : Fin B, applyBlockProj π (!y) j = false := by
        intro hall
        rcases hex with ⟨j, hj⟩
        have := hall j
        rw [hj] at this
        cases this
      simp [hex, hnotall]
  rw [hnot, orBlock_under_projection]
  cases π.alive <;> by_cases hv : π.vec = allFalseVec B <;> simp [hv]

/-- All-false probability `p₀(q) = ∏ j, (1 - q j)` of a single block. -/
def blockZeroProb {B : ℕ} (q : Fin B → ℚ) : ℚ :=
  ∏ j : Fin B, (1 - q j)

/-- `blockZeroProb q` equals `prodWeight q (allFalseVec B)`. -/
theorem blockZeroProb_eq_prodWeight {B : ℕ} (q : Fin B → ℚ) :
    blockZeroProb q = prodWeight q (allFalseVec B) := by
  unfold blockZeroProb prodWeight allFalseVec bernWeight
  simp

/-- `blockZeroProb q ∈ [0, 1]` when all `q j ∈ [0, 1]`. -/
theorem blockZeroProb_bounds {B : ℕ} {q : Fin B → ℚ} (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) :
    0 ≤ blockZeroProb q ∧ blockZeroProb q ≤ 1 := by
  rw [blockZeroProb_eq_prodWeight]
  refine ⟨prodWeight_nonneg hq _, ?_⟩
  have h1 : prodWeight q (allFalseVec B) ≤ ∑ x : Fin B → Bool, prodWeight q x :=
    Finset.single_le_sum (fun x _ => prodWeight_nonneg hq x) (Finset.mem_univ _)
  rw [sum_prodWeight_eq_one] at h1
  exact h1

/-- Normal-block admissibility predicate for the 3-parameter projection `ℳ_{q, λ, α}`:
`p₀ ≤ λ * qMax` and `p₀ ≤ 1 / 2`. When false (a "rare" block), the hybrid projection samples the
block directly as a fixed dead assignment (`alive = false`) so fresh-bit bias never exceeds `qMax`. -/
def isNormalBlock {B : ℕ} (q : Fin B → ℚ) (lam qMax : ℚ) : Prop :=
  blockZeroProb q ≤ lam * qMax ∧ blockZeroProb q ≤ 1 / 2

/-- Decidable instance for `isNormalBlock`. -/
instance instDecidableIsNormalBlock {B : ℕ} (q : Fin B → ℚ) (lam qMax : ℚ) :
    Decidable (isNormalBlock q lam qMax) := by
  unfold isNormalBlock
  infer_instance

/-- The 3-parameter hybrid block projection weight `ℳ_{q, λ, α}`:
- On a normal block (`p₀ ≤ λ · qMax` and `p₀ ≤ 1/2`):
  - `w(false, 0) = (1 - λ) · α · p₀`,
  - `w(false, v ≠ 0) = (1 - λ) · ((1 - α · p₀) / (1 - p₀)) · prodWeight q v`,
  - `w(true, 0) = 0`,
  - `w(true, v ≠ 0) = (λ / (1 - p₀)) · prodWeight q v`.
- On a rare block: `w(false, v) = prodWeight q v` and `w(true, v) = 0`. -/
def hybridBlockProjWeight {B : ℕ} (q : Fin B → ℚ) (lam alpha qMax : ℚ)
    (π : BlockProj B) : ℚ :=
  let p0 := blockZeroProb q
  if isNormalBlock q lam qMax then
    if π.alive then
      if π.vec = allFalseVec B then 0
      else (lam / (1 - p0)) * prodWeight q π.vec
    else
      if π.vec = allFalseVec B then (1 - lam) * alpha * p0
      else (1 - lam) * ((1 - alpha * p0) / (1 - p0)) * prodWeight q π.vec
  else
    if π.alive then 0 else prodWeight q π.vec

/-- Fresh-bit false-probability `r₀(q, λ, α, qMax)` paired with `hybridBlockProjWeight`:
on normal blocks, `r₀ = p₀ · (1 - (1 - λ) · α) / λ ≤ qMax`; on rare blocks, `r₀ = 0`. -/
def hybridFreshZeroProb {B : ℕ} (q : Fin B → ℚ) (lam alpha qMax : ℚ) : ℚ :=
  let p0 := blockZeroProb q
  if isNormalBlock q lam qMax then
    p0 * (1 - (1 - lam) * alpha) / lam
  else
    0

/-- `hybridFreshZeroProb` lies in `[0, qMax]` (and `[0, 1]`). -/
theorem hybridFreshZeroProb_bounds {B : ℕ} {q : Fin B → ℚ} {lam alpha qMax : ℚ}
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hqMax0 : 0 ≤ qMax) :
    0 ≤ hybridFreshZeroProb q lam alpha qMax ∧
    hybridFreshZeroProb q lam alpha qMax ≤ qMax := by
  unfold hybridFreshZeroProb
  have ⟨hp0, _⟩ := blockZeroProb_bounds hq
  split_ifs with hn
  · have h1ma : 0 ≤ 1 - (1 - lam) * alpha := by nlinarith
    have h1ma_le : 1 - (1 - lam) * alpha ≤ 1 := by nlinarith
    constructor
    · exact div_nonneg (mul_nonneg hp0 h1ma) (le_of_lt hlam0)
    · rw [div_le_iff₀ hlam0]
      have hmul : blockZeroProb q * (1 - (1 - lam) * alpha) ≤ blockZeroProb q * 1 :=
        mul_le_mul_of_nonneg_left h1ma_le hp0
      linarith [hn.1]
  · exact ⟨le_rfl, hqMax0⟩

/-- Every weight in `hybridBlockProjWeight` is nonnegative. -/
theorem hybridBlockProjWeight_nonneg {B : ℕ} {q : Fin B → ℚ} {lam alpha qMax : ℚ}
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (π : BlockProj B) :
    0 ≤ hybridBlockProjWeight q lam alpha qMax π := by
  unfold hybridBlockProjWeight
  have ⟨hp0, hp1⟩ := blockZeroProb_bounds hq
  have hw := prodWeight_nonneg hq π.vec
  split_ifs with hn halive hzero
  · exact le_rfl
  · have hpos : 0 < 1 - blockZeroProb q := by linarith [hn.2]
    exact mul_nonneg (div_nonneg hlam0 (le_of_lt hpos)) hw
  · exact mul_nonneg (mul_nonneg (by linarith) ha0) hp0
  · have hpos : 0 < 1 - blockZeroProb q := by linarith [hn.2]
    have hnum : 0 ≤ 1 - alpha * blockZeroProb q := by nlinarith
    exact mul_nonneg (mul_nonneg (by linarith) (div_nonneg hnum (le_of_lt hpos))) hw
  · exact le_rfl
  · exact hw

/-- Sum of `prodWeight q v` over all nonzero `v ≠ allFalseVec B` equals `1 - blockZeroProb q`. -/
theorem sum_prodWeight_nonzero {B : ℕ} (q : Fin B → ℚ) :
    ∑ v : Fin B → Bool, (if v = allFalseVec B then (0 : ℚ) else prodWeight q v) =
      1 - blockZeroProb q := by
  have htot : ∑ v : Fin B → Bool, prodWeight q v = 1 := sum_prodWeight_eq_one q
  have hsplit : ∑ v : Fin B → Bool, prodWeight q v =
      (∑ v : Fin B → Bool, if v = allFalseVec B then prodWeight q v else 0) +
      (∑ v : Fin B → Bool, if v = allFalseVec B then 0 else prodWeight q v) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> ring
  have hzero : (∑ v : Fin B → Bool, if v = allFalseVec B then prodWeight q v else 0) =
      blockZeroProb q := by
    rw [Finset.sum_ite_eq' Finset.univ (allFalseVec B)]
    simp [blockZeroProb_eq_prodWeight]
  linarith

/-- Sum over `BlockProj B` splits into `(alive = false)` plus `(alive = true)`. -/
theorem sum_blockProj_eq {B : ℕ} (f : BlockProj B → ℚ) :
    ∑ π : BlockProj B, f π =
      (∑ v : Fin B → Bool, f ⟨false, v⟩) + (∑ v : Fin B → Bool, f ⟨true, v⟩) := by
  let e : Bool × (Fin B → Bool) ≃ BlockProj B :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun π => (π.alive, π.vec)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk]
  ring

/-- `hybridBlockProjWeight` is a probability distribution (sums to `1`). -/
theorem sum_hybridBlockProjWeight_eq_one {B : ℕ} (q : Fin B → ℚ) (lam alpha qMax : ℚ) :
    ∑ π : BlockProj B, hybridBlockProjWeight q lam alpha qMax π = 1 := by
  rw [sum_blockProj_eq]
  unfold hybridBlockProjWeight
  by_cases hn : isNormalBlock q lam qMax
  · simp only [hn, ↓reduceIte, Bool.false_eq_true]
    have hne : 1 - blockZeroProb q ≠ 0 := by linarith [hn.2]
    have hfalse : ∑ v : Fin B → Bool,
        (if v = allFalseVec B then (1 - lam) * alpha * blockZeroProb q
         else (1 - lam) * ((1 - alpha * blockZeroProb q) / (1 - blockZeroProb q)) *
           prodWeight q v) = 1 - lam := by
      have hsplit : ∀ v : Fin B → Bool,
          (if v = allFalseVec B then (1 - lam) * alpha * blockZeroProb q
           else (1 - lam) * ((1 - alpha * blockZeroProb q) / (1 - blockZeroProb q)) *
             prodWeight q v) =
          (if v = allFalseVec B then (1 - lam) * alpha * blockZeroProb q else 0) +
          ((1 - lam) * ((1 - alpha * blockZeroProb q) / (1 - blockZeroProb q))) *
            (if v = allFalseVec B then 0 else prodWeight q v) := by
        intro v; split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_prodWeight_nonzero]
      rw [Finset.sum_ite_eq' Finset.univ (allFalseVec B)]
      simp only [Finset.mem_univ, ↓reduceIte]
      field_simp [hne]
      ring
    have htrue : ∑ v : Fin B → Bool,
        (if v = allFalseVec B then (0 : ℚ)
         else lam / (1 - blockZeroProb q) * prodWeight q v) = lam := by
      have hfac : ∀ v : Fin B → Bool,
          (if v = allFalseVec B then (0 : ℚ)
           else lam / (1 - blockZeroProb q) * prodWeight q v) =
          (lam / (1 - blockZeroProb q)) *
            (if v = allFalseVec B then 0 else prodWeight q v) := by
        intro v; split_ifs <;> ring
      simp_rw [hfac, ← Finset.mul_sum, sum_prodWeight_nonzero]
      field_simp [hne]
    rw [hfalse, htrue]
    ring
  · simp only [hn, ↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, add_zero]
    exact sum_prodWeight_eq_one q

/-- **Exact Zero-TV-Error Single-Block Coupling Theorem:** sampling `π ~ hybridBlockProjWeight` and
an independent fresh bit `y ~ Bern(1 - r₀)` and applying `applyBlockProj π y` induces the EXACT
product distribution `prodWeight q` on `Fin B → Bool`, with zero total-variation error. -/
theorem blockProj_exact_coupling {B : ℕ} (q : Fin B → ℚ) (lam alpha qMax : ℚ)
    (hlam0 : 0 < lam) (g : (Fin B → Bool) → ℚ) :
    ∑ π : BlockProj B, hybridBlockProjWeight q lam alpha qMax π *
        (∑ y : Bool, bernWeight (1 - hybridFreshZeroProb q lam alpha qMax) y *
          g (applyBlockProj π y)) =
      ∑ x : Fin B → Bool, prodWeight q x * g x := by
  rw [sum_blockProj_eq]
  unfold hybridBlockProjWeight hybridFreshZeroProb
  by_cases hn : isNormalBlock q lam qMax
  · simp only [hn, ↓reduceIte, Bool.false_eq_true]
    set p0 := blockZeroProb q
    set r0 := p0 * (1 - (1 - lam) * alpha) / lam
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
    have hp0_ne : 1 - p0 ≠ 0 := by linarith [hn.2]
    have hlam_r0 : lam * r0 = p0 * (1 - (1 - lam) * alpha) := by
      dsimp only [r0]
      field_simp [hlam_ne]
    -- Dead-block contribution: `applyBlockProj ⟨false, v⟩ y = v`.
    have hDead : ∑ v : Fin B → Bool,
        (if v = allFalseVec B then (1 - lam) * alpha * p0
         else (1 - lam) * ((1 - alpha * p0) / (1 - p0)) * prodWeight q v) *
        (∑ y : Bool, bernWeight (1 - r0) y * g (applyBlockProj ⟨false, v⟩ y)) =
        (1 - lam) * alpha * p0 * g (allFalseVec B) +
        (1 - lam) * ((1 - alpha * p0) / (1 - p0)) *
          ∑ v : Fin B → Bool, (if v = allFalseVec B then 0 else prodWeight q v * g v) := by
      have hinner : ∀ v : Fin B → Bool,
          ∑ y : Bool, bernWeight (1 - r0) y * g (applyBlockProj ⟨false, v⟩ y) = g v := by
        intro v
        have h1 : ∀ y : Bool, applyBlockProj ⟨false, v⟩ y = v := fun _ => rfl
        simp_rw [h1, ← Finset.sum_mul]
        rw [Fintype.sum_bool]
        unfold bernWeight
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      simp_rw [hinner]
      have hsplit : ∀ v : Fin B → Bool,
          (if v = allFalseVec B then (1 - lam) * alpha * p0
           else (1 - lam) * ((1 - alpha * p0) / (1 - p0)) * prodWeight q v) * g v =
          (if v = allFalseVec B then (1 - lam) * alpha * p0 * g (allFalseVec B) else 0) +
          ((1 - lam) * ((1 - alpha * p0) / (1 - p0))) *
            (if v = allFalseVec B then 0 else prodWeight q v * g v) := by
        intro v; split_ifs with hv
        · subst hv; ring
        · ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ (allFalseVec B)]
      simp
    -- Alive-block contribution: `y = false` yields `allFalseVec B`, `y = true` yields `v`.
    have hAlive : ∑ v : Fin B → Bool,
        (if v = allFalseVec B then 0 else lam / (1 - p0) * prodWeight q v) *
        (∑ y : Bool, bernWeight (1 - r0) y * g (applyBlockProj ⟨true, v⟩ y)) =
        lam * r0 * g (allFalseVec B) +
        (lam / (1 - p0)) * (1 - r0) *
          ∑ v : Fin B → Bool, (if v = allFalseVec B then 0 else prodWeight q v * g v) := by
      have hinner : ∀ v : Fin B → Bool,
          ∑ y : Bool, bernWeight (1 - r0) y * g (applyBlockProj ⟨true, v⟩ y) =
          (1 - r0) * g v + r0 * g (allFalseVec B) := by
        intro v
        rw [Fintype.sum_bool]
        have htrue : applyBlockProj ⟨true, v⟩ true = v := by
          funext j; unfold applyBlockProj; cases hv : v j <;> simp [hv]
        have hfalse : applyBlockProj ⟨true, v⟩ false = allFalseVec B := by
          funext j; unfold applyBlockProj allFalseVec; cases hv : v j <;> simp [hv]
        rw [htrue, hfalse]
        unfold bernWeight
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      simp_rw [hinner]
      have hsplit : ∀ v : Fin B → Bool,
          (if v = allFalseVec B then (0 : ℚ) else lam / (1 - p0) * prodWeight q v) *
            ((1 - r0) * g v + r0 * g (allFalseVec B)) =
          ((lam / (1 - p0)) * r0 * g (allFalseVec B)) *
            (if v = allFalseVec B then 0 else prodWeight q v) +
          ((lam / (1 - p0)) * (1 - r0)) *
            (if v = allFalseVec B then 0 else prodWeight q v * g v) := by
        intro v; split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_prodWeight_nonzero]
      congr 1
      have hsimp : lam / (1 - p0) * r0 * g (allFalseVec B) * (1 - p0) =
          lam * r0 * g (allFalseVec B) := by
        field_simp [hp0_ne]
      exact hsimp
    rw [hDead, hAlive]
    -- Combine coefficients of `g (allFalseVec B)` and the nonzero sum.
    have hcoef0 : (1 - lam) * alpha * p0 + lam * r0 = p0 := by linarith [hlam_r0]
    have hcoef1 : (1 - lam) * ((1 - alpha * p0) / (1 - p0)) + lam / (1 - p0) * (1 - r0) = 1 := by
      have hnum : (1 - lam) * (1 - alpha * p0) + lam * (1 - r0) = 1 - p0 := by
        linarith [hlam_r0]
      calc (1 - lam) * ((1 - alpha * p0) / (1 - p0)) + lam / (1 - p0) * (1 - r0)
          = ((1 - lam) * (1 - alpha * p0) + lam * (1 - r0)) / (1 - p0) := by ring
        _ = (1 - p0) / (1 - p0) := by rw [hnum]
        _ = 1 := div_self hp0_ne
    have hRHS : ∑ x : Fin B → Bool, prodWeight q x * g x =
        p0 * g (allFalseVec B) +
        ∑ v : Fin B → Bool, (if v = allFalseVec B then 0 else prodWeight q v * g v) := by
      have hsp : ∀ x : Fin B → Bool,
          prodWeight q x * g x =
          (if x = allFalseVec B then p0 * g (allFalseVec B) else 0) +
          (if x = allFalseVec B then 0 else prodWeight q x * g x) := by
        intro x; split_ifs with hx
        · subst hx; dsimp only [p0]; rw [blockZeroProb_eq_prodWeight]; ring
        · ring
      calc ∑ x : Fin B → Bool, prodWeight q x * g x
          = ∑ x : Fin B → Bool,
              ((if x = allFalseVec B then p0 * g (allFalseVec B) else 0) +
              (if x = allFalseVec B then 0 else prodWeight q x * g x)) :=
            Finset.sum_congr rfl (fun x _ => hsp x)
        _ = (∑ x : Fin B → Bool, if x = allFalseVec B then p0 * g (allFalseVec B) else 0) +
            ∑ v : Fin B → Bool, (if v = allFalseVec B then 0 else prodWeight q v * g v) :=
            Finset.sum_add_distrib
        _ = p0 * g (allFalseVec B) +
            ∑ v : Fin B → Bool, (if v = allFalseVec B then 0 else prodWeight q v * g v) := by
            rw [Finset.sum_ite_eq' Finset.univ (allFalseVec B)]
            simp only [Finset.mem_univ, ↓reduceIte]
    rw [hRHS]
    calc (1 - lam) * alpha * p0 * g (allFalseVec B) +
          (1 - lam) * ((1 - alpha * p0) / (1 - p0)) *
            (∑ v : Fin B → Bool, if v = allFalseVec B then 0 else prodWeight q v * g v) +
          (lam * r0 * g (allFalseVec B) +
          lam / (1 - p0) * (1 - r0) *
            (∑ v : Fin B → Bool, if v = allFalseVec B then 0 else prodWeight q v * g v))
        = ((1 - lam) * alpha * p0 + lam * r0) * g (allFalseVec B) +
          ((1 - lam) * ((1 - alpha * p0) / (1 - p0)) + lam / (1 - p0) * (1 - r0)) *
            (∑ v : Fin B → Bool, if v = allFalseVec B then 0 else prodWeight q v * g v) := by ring
      _ = p0 * g (allFalseVec B) +
          ∑ v : Fin B → Bool, if v = allFalseVec B then 0 else prodWeight q v * g v := by
            rw [hcoef0, hcoef1, one_mul]
  · simp only [hn, ↓reduceIte, Bool.false_eq_true, zero_mul, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro v _
    have h1 : ∀ y : Bool, applyBlockProj ⟨false, v⟩ y = v := fun _ => rfl
    simp_rw [h1, ← Finset.sum_mul, Fintype.sum_bool]
    unfold bernWeight
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

/-- **Dual Exact Zero-TV-Error Single-Block Coupling Theorem (`AND`-blocks):** sampling
`π ~ hybridBlockProjWeight r lam alpha qMax` and `y ~ Bern(r₀)` and applying
`applyDualBlockProj π y` induces the exact product distribution `prodWeight (fun j => 1 - r j)`. -/
theorem dualBlockProj_exact_coupling {B : ℕ} (r : Fin B → ℚ) (lam alpha qMax : ℚ)
    (hlam0 : 0 < lam) (g : (Fin B → Bool) → ℚ) :
    ∑ π : BlockProj B, hybridBlockProjWeight r lam alpha qMax π *
        (∑ y : Bool, bernWeight (hybridFreshZeroProb r lam alpha qMax) y *
          g (applyDualBlockProj π y)) =
      ∑ x : Fin B → Bool, prodWeight (fun j => 1 - r j) x * g x := by
  let g' : (Fin B → Bool) → ℚ := fun z => g (fun j => !(z j))
  have hprimal := blockProj_exact_coupling r lam alpha qMax hlam0 g'
  have hLHS : ∑ π : BlockProj B, hybridBlockProjWeight r lam alpha qMax π *
      (∑ y : Bool, bernWeight (hybridFreshZeroProb r lam alpha qMax) y *
        g (applyDualBlockProj π y)) =
      ∑ π : BlockProj B, hybridBlockProjWeight r lam alpha qMax π *
      (∑ y : Bool, bernWeight (1 - hybridFreshZeroProb r lam alpha qMax) y *
        g' (applyBlockProj π y)) := by
    apply Finset.sum_congr rfl
    intro π _
    congr 1
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have heqT : g (applyDualBlockProj π true) = g' (applyBlockProj π false) := rfl
    have heqF : g (applyDualBlockProj π false) = g' (applyBlockProj π true) := rfl
    rw [heqT, heqF]
    unfold bernWeight
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  have hRHS : ∑ x : Fin B → Bool, prodWeight (fun j => 1 - r j) x * g x =
      ∑ z : Fin B → Bool, prodWeight r z * g' z := by
    let e : (Fin B → Bool) ≃ (Fin B → Bool) :=
      { toFun := fun x j => !(x j)
        invFun := fun z j => !(z j)
        left_inv := fun x => by funext j; simp
        right_inv := fun z => by funext j; simp }
    rw [← Fintype.sum_equiv e (fun x => prodWeight (fun j => 1 - r j) x * g x)
        (fun z => prodWeight r z * g' z)]
    intro x
    congr 1
    · unfold prodWeight bernWeight
      apply Finset.prod_congr rfl
      intro j _
      cases hx : x j <;> simp [e, hx]
    · simp only [g', e, Equiv.coe_fn_mk, Bool.not_not]
  rw [hLHS, hRHS]
  exact hprimal

/-- Product weight over `M` independent blocks using `hybridBlockProjWeight`. -/
def multiProjWeight {M B : ℕ} (q : Fin M → Fin B → ℚ) (lam alpha qMax : ℚ)
    (π : Fin M → BlockProj B) : ℚ :=
  ∏ b : Fin M, hybridBlockProjWeight (q b) lam alpha qMax (π b)

/-- `multiProjWeight` is nonnegative. -/
theorem multiProjWeight_nonneg {M B : ℕ} {q : Fin M → Fin B → ℚ} {lam alpha qMax : ℚ}
    (hq : ∀ b j, 0 ≤ q b j ∧ q b j ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (π : Fin M → BlockProj B) :
    0 ≤ multiProjWeight q lam alpha qMax π :=
  Finset.prod_nonneg (fun b _ => hybridBlockProjWeight_nonneg (hq b) hlam0 hlam1 ha0 ha1 (π b))

/-- `multiProjWeight` sums to `1`. -/
theorem sum_multiProjWeight_eq_one {M B : ℕ} (q : Fin M → Fin B → ℚ) (lam alpha qMax : ℚ) :
    ∑ π : Fin M → BlockProj B, multiProjWeight q lam alpha qMax π = 1 := by
  unfold multiProjWeight
  rw [← Fintype.prod_sum]
  simp_rw [sum_hybridBlockProjWeight_eq_one]
  simp

/-- Generic multi-block Fubini/coupling helper: if each coordinate `b : Fin M` satisfies a
single-block expectation identity `∑ π_b, w_b π_b * ∑ y_b, u_b y_b * h (app π_b y_b) =
∑ x_b, v_b x_b * h x_b`, then the product over all `M` blocks satisfies the full multi-block
expectation identity. -/
theorem multi_block_coupling_gen {M : ℕ} {P Y X : Type*}
    [Fintype P] [Fintype Y] [Fintype X] [DecidableEq X]
    (w : Fin M → P → ℚ) (u : Fin M → Y → ℚ) (v : Fin M → X → ℚ)
    (app : P → Y → X)
    (hstep : ∀ (b : Fin M) (h : X → ℚ),
      ∑ p : P, w b p * (∑ y : Y, u b y * h (app p y)) = ∑ x : X, v b x * h x)
    (g : (Fin M → X) → ℚ) :
    ∑ π : Fin M → P, (∏ b : Fin M, w b (π b)) *
        (∑ y : Fin M → Y, (∏ b : Fin M, u b (y b)) * g (fun b => app (π b) (y b))) =
      ∑ x : Fin M → X, (∏ b : Fin M, v b (x b)) * g x := by
  -- Express `g` as a linear combination of point indicators `δ_x` so the sum factors per block!
  have hpoint : ∀ (z : Fin M → X),
      g z = ∑ x : Fin M → X, g x * ∏ b : Fin M, (if z b = x b then (1 : ℚ) else 0) := by
    intro z
    have hprod : ∀ x : Fin M → X,
        ∏ b : Fin M, (if z b = x b then (1 : ℚ) else 0) = if z = x then 1 else 0 := by
      intro x
      by_cases hzx : z = x
      · subst hzx; simp
      · have hex : ∃ b : Fin M, z b ≠ x b := by
          by_contra h; push Not at h; exact hzx (funext h)
        rcases hex with ⟨b, hb⟩
        simp only [hzx, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])
    simp_rw [hprod]
    rw [Finset.sum_eq_single z]
    · simp
    · intro x _ hxz
      have hne : z ≠ x := fun h => hxz h.symm
      simp [hne]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  have hLHS : ∑ π : Fin M → P, (∏ b : Fin M, w b (π b)) *
      (∑ y : Fin M → Y, (∏ b : Fin M, u b (y b)) * g (fun b => app (π b) (y b))) =
      ∑ x : Fin M → X, g x *
        ∏ b : Fin M, (∑ p : P, w b p * (∑ y : Y, u b y * (if app p y = x b then (1 : ℚ) else 0))) := by
    calc ∑ π : Fin M → P, (∏ b : Fin M, w b (π b)) *
          (∑ y : Fin M → Y, (∏ b : Fin M, u b (y b)) * g (fun b => app (π b) (y b)))
        = ∑ π : Fin M → P, ∑ y : Fin M → Y, ∑ x : Fin M → X,
            g x * ∏ b : Fin M, (w b (π b) * (u b (y b) * (if app (π b) (y b) = x b then 1 else 0))) := by
          apply Finset.sum_congr rfl; intro π _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          rw [hpoint (fun b => app (π b) (y b)), Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          simp only [Finset.prod_mul_distrib]
          ring
      _ = ∑ x : Fin M → X, g x *
          ∑ π : Fin M → P, ∑ y : Fin M → Y,
            ∏ b : Fin M, (w b (π b) * (u b (y b) * (if app (π b) (y b) = x b then 1 else 0))) := by
          conv_lhs =>
            arg 2; ext π
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro π _
          rw [Finset.mul_sum]
      _ = ∑ x : Fin M → X, g x *
          ∏ b : Fin M, (∑ p : P, w b p * (∑ y : Y, u b y * (if app p y = x b then (1 : ℚ) else 0))) := by
          apply Finset.sum_congr rfl; intro x _
          congr 1
          have hinner : ∀ π : Fin M → P,
              ∑ y : Fin M → Y,
                ∏ b : Fin M, (w b (π b) * (u b (y b) * (if app (π b) (y b) = x b then 1 else 0))) =
              ∏ b : Fin M, (w b (π b) * ∑ y : Y, u b y * (if app (π b) y = x b then (1 : ℚ) else 0)) := by
            intro π
            have hfac : ∀ y : Fin M → Y,
                (∏ b : Fin M, w b (π b) * (u b (y b) * (if app (π b) (y b) = x b then 1 else 0))) =
                (∏ b : Fin M, w b (π b)) *
                  ∏ b : Fin M, (u b (y b) * (if app (π b) (y b) = x b then 1 else 0)) :=
              fun y => Finset.prod_mul_distrib
            simp_rw [hfac]
            rw [← Finset.mul_sum]
            rw [← Fintype.prod_sum (fun b y => u b y * (if app (π b) y = x b then (1 : ℚ) else 0))]
            rw [← Finset.prod_mul_distrib]
          simp_rw [hinner]
          exact (Fintype.prod_sum (fun b p =>
            w b p * ∑ y : Y, u b y * (if app p y = x b then (1 : ℚ) else 0))).symm
  rw [hLHS]
  apply Finset.sum_congr rfl
  intro x _
  have hsingle : ∀ b : Fin M,
      ∑ p : P, w b p * (∑ y : Y, u b y * (if app p y = x b then (1 : ℚ) else 0)) = v b (x b) := by
    intro b
    rw [hstep b (fun z => if z = x b then 1 else 0)]
    rw [Finset.sum_eq_single (x b)]
    · simp
    · intro z _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsingle]
  ring

/-- **Exact Multi-Block Primal Coupling Theorem:** applying `applyMultiProj π y` with
`π ~ multiProjWeight q lam alpha qMax` and `y_b ~ Bern(1 - r₀(b))` reproduces the EXACT product
distribution `∏ b, prodWeight (q b) (x b)` across all `M` blocks with zero TV error. -/
theorem multiProj_exact_coupling {M B : ℕ} (q : Fin M → Fin B → ℚ) (lam alpha qMax : ℚ)
    (hlam0 : 0 < lam) (g : (Fin M → Fin B → Bool) → ℚ) :
    ∑ π : Fin M → BlockProj B, multiProjWeight q lam alpha qMax π *
        (∑ y : Fin M → Bool,
          prodWeight (fun b => 1 - hybridFreshZeroProb (q b) lam alpha qMax) y *
          g (applyMultiProj π y)) =
      ∑ x : Fin M → Fin B → Bool, (∏ b : Fin M, prodWeight (q b) (x b)) * g x := by
  exact multi_block_coupling_gen
    (fun b => hybridBlockProjWeight (q b) lam alpha qMax)
    (fun b => bernWeight (1 - hybridFreshZeroProb (q b) lam alpha qMax))
    (fun b => prodWeight (q b))
    applyBlockProj
    (fun b h => blockProj_exact_coupling (q b) lam alpha qMax hlam0 h)
    g

/-- **Exact Multi-Block Dual Coupling Theorem (`AND`-blocks):** applying `applyDualMultiProj π y`
with `π ~ multiProjWeight r lam alpha qMax` and `y_b ~ Bern(r₀(b))` reproduces the EXACT product
distribution `∏ b, prodWeight (fun j => 1 - r b j) (x b)` across all `M` blocks. -/
theorem dualMultiProj_exact_coupling {M B : ℕ} (r : Fin M → Fin B → ℚ) (lam alpha qMax : ℚ)
    (hlam0 : 0 < lam) (g : (Fin M → Fin B → Bool) → ℚ) :
    ∑ π : Fin M → BlockProj B, multiProjWeight r lam alpha qMax π *
        (∑ y : Fin M → Bool,
          prodWeight (fun b => hybridFreshZeroProb (r b) lam alpha qMax) y *
          g (applyDualMultiProj π y)) =
      ∑ x : Fin M → Fin B → Bool,
        (∏ b : Fin M, prodWeight (fun j => 1 - r b j) (x b)) * g x := by
  exact multi_block_coupling_gen
    (fun b => hybridBlockProjWeight (r b) lam alpha qMax)
    (fun b => bernWeight (hybridFreshZeroProb (r b) lam alpha qMax))
    (fun b => prodWeight (fun j => 1 - r b j))
    applyDualBlockProj
    (fun b h => dualBlockProj_exact_coupling (r b) lam alpha qMax hlam0 h)
    g

/-! ### Section 4: Uniform Conditional Second-Moment Bound for Sipser Variance Contraction -/

/-- The conditional rare-event probability `X(π) = Pr_y[OR_B(applyBlockProj π y) = false]` of a
single block given `π : BlockProj B` (equivalently `Pr_y[AND_B(applyDualBlockProj π y) = true]`
for a dual block). -/
def blockCondRareProb {B : ℕ} (q : Fin B → ℚ) (lam alpha qMax : ℚ)
    (π : BlockProj B) : ℚ :=
  if π.alive then
    if π.vec = allFalseVec B then 1 else hybridFreshZeroProb q lam alpha qMax
  else
    if π.vec = allFalseVec B then 1 else 0

/-- `blockCondRareProb` equals the exact conditional probability that `OR_B(applyBlockProj π y) = false`. -/
theorem blockCondRareProb_eq_orFalse {B : ℕ} (q : Fin B → ℚ) (lam alpha qMax : ℚ)
    (π : BlockProj B) :
    blockCondRareProb q lam alpha qMax π =
      ∑ y : Bool, bernWeight (1 - hybridFreshZeroProb q lam alpha qMax) y *
        (if decide (∃ j : Fin B, applyBlockProj π y j = true) = false then 1 else 0) := by
  rw [Fintype.sum_bool]
  simp_rw [orBlock_under_projection]
  unfold blockCondRareProb bernWeight
  cases π.alive <;> by_cases hv : π.vec = allFalseVec B <;> simp [hv]

/-- `blockCondRareProb` equals the exact conditional probability that
`AND_B(applyDualBlockProj π y) = true`. -/
theorem blockCondRareProb_eq_andTrue {B : ℕ} (r : Fin B → ℚ) (lam alpha qMax : ℚ)
    (π : BlockProj B) :
    blockCondRareProb r lam alpha qMax π =
      ∑ y : Bool, bernWeight (hybridFreshZeroProb r lam alpha qMax) y *
        (if decide (∀ j : Fin B, applyDualBlockProj π y j = true) = true then 1 else 0) := by
  rw [Fintype.sum_bool]
  simp_rw [andBlock_under_dualProjection]
  unfold blockCondRareProb bernWeight
  cases π.alive <;> by_cases hv : π.vec = allFalseVec B <;> simp [hv]

/-- `blockCondRareProb` always lies in `[0, 1]`. -/
theorem blockCondRareProb_bounds {B : ℕ} {q : Fin B → ℚ} {lam alpha qMax : ℚ}
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1)
    (π : BlockProj B) :
    0 ≤ blockCondRareProb q lam alpha qMax π ∧ blockCondRareProb q lam alpha qMax π ≤ 1 := by
  have ⟨hr0, hr1⟩ := hybridFreshZeroProb_bounds hq hlam0 hlam1 ha0 ha1 hqMax0
  unfold blockCondRareProb
  split_ifs <;> constructor <;> linarith

/-- **Exact First and Second Moments of `blockCondRareProb`:**
For EVERY block (both normal AND rare!), under `π ~ hybridBlockProjWeight q lam alpha qMax`:
1. `𝔼[X(π)] = p₀`,
2. `𝔼[X(π)²] ≤ p₀² + α · p₀ + p₀² / (λ · qMax)`.

Note how the hybrid threshold `p₀ > λ · qMax` (or `p₀ > 1/2`) seamlessly ensures that even on rare
blocks, `𝔼[X²] = p₀ ≤ p₀² / (λ · qMax)` (when `p₀ > λ · qMax`) or `p₀ ≤ 2 · p₀² ≤ p₀² / (λ · qMax)`
(when `p₀ > 1/2` and `λ · qMax ≤ 1/2`). -/
theorem blockProj_condProb_moments {B : ℕ} {q : Fin B → ℚ} {lam alpha qMax : ℚ}
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hqMax0 : 0 < qMax) (hqMax1 : qMax ≤ 1)
    (hlq_le : lam * qMax ≤ 1 / 2) :
    (∑ π : BlockProj B, hybridBlockProjWeight q lam alpha qMax π *
      blockCondRareProb q lam alpha qMax π = blockZeroProb q) ∧
    (∑ π : BlockProj B, hybridBlockProjWeight q lam alpha qMax π *
      (blockCondRareProb q lam alpha qMax π) ^ 2 ≤
        alpha * blockZeroProb q + (blockZeroProb q) ^ 2 / (lam * qMax)) := by
  have ⟨hp0, hp1⟩ := blockZeroProb_bounds hq
  have hlq_pos : 0 < lam * qMax := mul_pos hlam0 hqMax0
  rw [sum_blockProj_eq, sum_blockProj_eq]
  unfold hybridBlockProjWeight blockCondRareProb hybridFreshZeroProb
  by_cases hn : isNormalBlock q lam qMax
  · simp only [hn, ↓reduceIte, Bool.false_eq_true]
    set p0 := blockZeroProb q
    set r0 := p0 * (1 - (1 - lam) * alpha) / lam
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
    have hp0_ne : 1 - p0 ≠ 0 := by linarith [hn.2]
    have hlam_r0 : lam * r0 = p0 * (1 - (1 - lam) * alpha) := by
      dsimp only [r0]; field_simp [hlam_ne]
    have hsum_alive : ∑ v : Fin B → Bool,
        (if v = allFalseVec B then (0 : ℚ) else lam / (1 - p0) * prodWeight q v) = lam := by
      have hfac : ∀ v : Fin B → Bool,
          (if v = allFalseVec B then (0 : ℚ) else lam / (1 - p0) * prodWeight q v) =
          (lam / (1 - p0)) * (if v = allFalseVec B then 0 else prodWeight q v) := by
        intro v; split_ifs <;> ring
      simp_rw [hfac, ← Finset.mul_sum, sum_prodWeight_nonzero]
      exact div_mul_cancel₀ lam hp0_ne
    constructor
    · -- First moment: `(1 - lam) * alpha * p0 + lam * r0 = p0`.
      have h1 : ∑ v : Fin B → Bool,
          (if v = allFalseVec B then (1 - lam) * alpha * p0
           else (1 - lam) * ((1 - alpha * p0) / (1 - p0)) * prodWeight q v) *
          (if v = allFalseVec B then (1 : ℚ) else 0) = (1 - lam) * alpha * p0 := by
        have hsp : ∀ v : Fin B → Bool,
            (if v = allFalseVec B then (1 - lam) * alpha * p0
             else (1 - lam) * ((1 - alpha * p0) / (1 - p0)) * prodWeight q v) *
            (if v = allFalseVec B then (1 : ℚ) else 0) =
            if v = allFalseVec B then (1 - lam) * alpha * p0 else 0 := by
          intro v; split_ifs <;> ring
        simp_rw [hsp, Finset.sum_ite_eq' Finset.univ (allFalseVec B)]
        simp
      have h2 : ∑ v : Fin B → Bool,
          (if v = allFalseVec B then (0 : ℚ) else lam / (1 - p0) * prodWeight q v) *
          (if v = allFalseVec B then (1 : ℚ) else r0) = lam * r0 := by
        have hsp : ∀ v : Fin B → Bool,
            (if v = allFalseVec B then (0 : ℚ) else lam / (1 - p0) * prodWeight q v) *
            (if v = allFalseVec B then (1 : ℚ) else r0) =
            (if v = allFalseVec B then (0 : ℚ) else lam / (1 - p0) * prodWeight q v) * r0 := by
          intro v; split_ifs <;> ring
        simp_rw [hsp, ← Finset.sum_mul, hsum_alive]
      rw [h1, h2]
      linarith [hlam_r0]
    · -- Second moment: `(1 - lam) * alpha * p0 + lam * r0^2 ≤ alpha * p0 + p0^2 / (lam * qMax)`.
      have h1 : ∑ v : Fin B → Bool,
          (if v = allFalseVec B then (1 - lam) * alpha * p0
           else (1 - lam) * ((1 - alpha * p0) / (1 - p0)) * prodWeight q v) *
          (if v = allFalseVec B then (1 : ℚ) else 0) ^ 2 = (1 - lam) * alpha * p0 := by
        have hsp : ∀ v : Fin B → Bool,
            (if v = allFalseVec B then (1 - lam) * alpha * p0
             else (1 - lam) * ((1 - alpha * p0) / (1 - p0)) * prodWeight q v) *
            (if v = allFalseVec B then (1 : ℚ) else 0) ^ 2 =
            if v = allFalseVec B then (1 - lam) * alpha * p0 else 0 := by
          intro v; split_ifs <;> ring
        simp_rw [hsp, Finset.sum_ite_eq' Finset.univ (allFalseVec B)]
        simp
      have h2 : ∑ v : Fin B → Bool,
          (if v = allFalseVec B then (0 : ℚ) else lam / (1 - p0) * prodWeight q v) *
          (if v = allFalseVec B then (1 : ℚ) else r0) ^ 2 = lam * r0 ^ 2 := by
        have hsp : ∀ v : Fin B → Bool,
            (if v = allFalseVec B then (0 : ℚ) else lam / (1 - p0) * prodWeight q v) *
            (if v = allFalseVec B then (1 : ℚ) else r0) ^ 2 =
            (if v = allFalseVec B then (0 : ℚ) else lam / (1 - p0) * prodWeight q v) * r0 ^ 2 := by
          intro v; split_ifs <;> ring
        simp_rw [hsp, ← Finset.sum_mul, hsum_alive]
      rw [h1, h2]
      have hterm1 : (1 - lam) * alpha * p0 ≤ alpha * p0 := by
        have hap : 0 ≤ alpha * p0 := mul_nonneg ha0 hp0
        nlinarith
      have h1ma_le : 1 - (1 - lam) * alpha ≤ 1 := by nlinarith
      have h1ma_ge : 0 ≤ 1 - (1 - lam) * alpha := by nlinarith
      have hr0_le : r0 ≤ p0 / lam := by
        dsimp only [r0]
        rw [div_le_div_iff_of_pos_right hlam0]
        have hmul : p0 * (1 - (1 - lam) * alpha) ≤ p0 * 1 :=
          mul_le_mul_of_nonneg_left h1ma_le hp0
        linarith
      have hr0_ge : 0 ≤ r0 := div_nonneg (mul_nonneg hp0 h1ma_ge) (le_of_lt hlam0)
      have hterm2 : lam * r0 ^ 2 ≤ p0 ^ 2 / lam := by
        have hsq : r0 ^ 2 ≤ (p0 / lam) ^ 2 := by nlinarith
        have hmul : lam * r0 ^ 2 ≤ lam * (p0 / lam) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (le_of_lt hlam0)
        have heq : lam * (p0 / lam) ^ 2 = p0 ^ 2 / lam := by field_simp [hlam_ne]
        linarith
      have hterm2' : p0 ^ 2 / lam ≤ p0 ^ 2 / (lam * qMax) := by
        rw [div_le_div_iff₀ hlam0 hlq_pos]
        have hmul : p0 ^ 2 * (lam * qMax) ≤ p0 ^ 2 * lam := by
          have : lam * qMax ≤ lam * 1 := mul_le_mul_of_nonneg_left hqMax1 (le_of_lt hlam0)
          nlinarith [sq_nonneg p0]
        linarith
      linarith
  · -- Rare block: `X(π) = 1` iff `v = allFalseVec B`, so `𝔼[X] = 𝔼[X^2] = p0`.
    simp only [hn, ↓reduceIte, Bool.false_eq_true, zero_mul, Finset.sum_const_zero, add_zero]
    have h1 : ∑ v : Fin B → Bool,
        prodWeight q v * (if v = allFalseVec B then (1 : ℚ) else 0) = blockZeroProb q := by
      have hsp : ∀ v : Fin B → Bool,
          prodWeight q v * (if v = allFalseVec B then (1 : ℚ) else 0) =
          if v = allFalseVec B then prodWeight q v else 0 := by
        intro v; split_ifs <;> ring
      simp_rw [hsp, Finset.sum_ite_eq' Finset.univ (allFalseVec B)]
      simp [blockZeroProb_eq_prodWeight]
    have h2 : ∑ v : Fin B → Bool,
        prodWeight q v * (if v = allFalseVec B then (1 : ℚ) else 0) ^ 2 = blockZeroProb q := by
      have hsp : ∀ v : Fin B → Bool,
          prodWeight q v * (if v = allFalseVec B then (1 : ℚ) else 0) ^ 2 =
          if v = allFalseVec B then prodWeight q v else 0 := by
        intro v; split_ifs <;> ring
      simp_rw [hsp, Finset.sum_ite_eq' Finset.univ (allFalseVec B)]
      simp [blockZeroProb_eq_prodWeight]
    refine ⟨h1, ?_⟩
    rw [h2]
    -- Since `¬ isNormalBlock`, either `p0 > lam * qMax` or `p0 > 1/2 ≥ lam * qMax`, so `p0 ≥ lam * qMax`.
    have hp0_ge : lam * qMax ≤ blockZeroProb q := by
      unfold isNormalBlock at hn
      by_cases hlt : blockZeroProb q ≤ lam * qMax
      · have hgt : 1 / 2 < blockZeroProb q := by
          by_contra hle; exact hn ⟨hlt, not_lt.mp hle⟩
        linarith
      · linarith
    have hdiv : blockZeroProb q ≤ (blockZeroProb q) ^ 2 / (lam * qMax) := by
      rw [le_div_iff₀ hlq_pos]
      nlinarith
    have hap : 0 ≤ alpha * blockZeroProb q := mul_nonneg ha0 hp0
    linarith

/-! ### Section 5: Syntactic Partial Evaluation & Canonical Decision Tree `scdt` -/

/-- Syntactic evaluation of a split literal `(b, j, pos)` under partial block-variable assignment
`fixed : Fin M → Option Bool` and projection `π : Fin M → BlockProj B`. Returns `none` iff
`(π b).alive = true`, `(π b).vec j = true`, and `fixed b = none`. -/
def synLitEval {M B : ℕ} (fixed : Fin M → Option Bool) (π : Fin M → BlockProj B)
    (l : SplitLit M B) : Option Bool :=
  let (b, j, pos) := l
  if (π b).alive then
    if (π b).vec j then
      match fixed b with
      | some val => some (if pos then val else !val)
      | none => none
    else
      some (!pos)
  else
    some (if pos then (π b).vec j else !((π b).vec j))

/-- A term is syntactically falsified iff at least one literal evaluates to `some false`. -/
def synFalsified {M B : ℕ} (fixed : Fin M → Option Bool) (π : Fin M → BlockProj B)
    (T : SplitTerm M B) : Bool :=
  T.any (fun l => synLitEval fixed π l == some false)

/-- A term is syntactically satisfied iff every literal evaluates to `some true`. -/
def synSatisfied {M B : ℕ} (fixed : Fin M → Option Bool) (π : Fin M → BlockProj B)
    (T : SplitTerm M B) : Bool :=
  T.all (fun l => synLitEval fixed π l == some true)

/-- Exact duality between `some true` and negated-literal `some false` under `synLitEval`. -/
theorem synLitEval_eq_some_true_iff {M B : ℕ} (fixed : Fin M → Option Bool)
    (π : Fin M → BlockProj B) (b : Fin M) (j : Fin B) (pos : Bool) :
    (synLitEval fixed π (b, j, pos) == some true) =
      (synLitEval fixed π (b, j, !pos) == some false) := by
  unfold synLitEval
  cases hal : (π b).alive <;> cases hv : (π b).vec j <;> cases hfb : fixed b <;> cases pos <;>
    simp [hal, hv, hfb]

/-- Soundness of `synLitEval`: whenever `y` agrees with `fixed` and `synLitEval = some r`,
`evalSplitLit l (applyMultiProj π y) = r`. -/
theorem synLitEval_sound {M B : ℕ} (fixed : Fin M → Option Bool) (π : Fin M → BlockProj B)
    (y : Fin M → Bool) (hfix : ∀ b val, fixed b = some val → y b = val)
    (l : SplitLit M B) (r : Bool) (heval : synLitEval fixed π l = some r) :
    evalSplitLit l (applyMultiProj π y) = r := by
  rcases l with ⟨b, j, pos⟩
  unfold synLitEval at heval
  unfold evalSplitLit applyMultiProj applyBlockProj
  cases hal : (π b).alive with
  | false =>
    simp only [hal, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
    exact heval
  | true =>
    simp only [hal, ↓reduceIte] at heval ⊢
    cases hv : (π b).vec j with
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
      cases pos <;> simpa using heval
    | true =>
      simp only [hv, ↓reduceIte] at heval ⊢
      cases hfb : fixed b with
      | none => simp [hfb] at heval
      | some val =>
        simp only [hfb, Option.some.injEq] at heval
        rw [hfix b val hfb]
        exact heval

/-- Soundness of `synFalsified`. -/
theorem synFalsified_sound {M B : ℕ} (fixed : Fin M → Option Bool) (π : Fin M → BlockProj B)
    (y : Fin M → Bool) (hfix : ∀ b val, fixed b = some val → y b = val)
    (T : SplitTerm M B) (hf : synFalsified fixed π T = true) :
    evalSplitTerm T (applyMultiProj π y) = false := by
  unfold synFalsified at hf
  rw [List.any_eq_true] at hf
  rcases hf with ⟨l, hlmem, hleq⟩
  simp only [beq_iff_eq] at hleq
  have hfalse := synLitEval_sound fixed π y hfix l false hleq
  unfold evalSplitTerm
  rw [List.all_eq_false]
  exact ⟨l, hlmem, by simp [hfalse]⟩

/-- Soundness of `synSatisfied`. -/
theorem synSatisfied_sound {M B : ℕ} (fixed : Fin M → Option Bool) (π : Fin M → BlockProj B)
    (y : Fin M → Bool) (hfix : ∀ b val, fixed b = some val → y b = val)
    (T : SplitTerm M B) (hs : synSatisfied fixed π T = true) :
    evalSplitTerm T (applyMultiProj π y) = true := by
  unfold synSatisfied at hs
  rw [List.all_eq_true] at hs
  unfold evalSplitTerm
  rw [List.all_eq_true]
  intro l hlmem
  have hleq := hs l hlmem
  simp only [beq_iff_eq] at hleq
  exact synLitEval_sound fixed π y hfix l true hleq

/-- The deduplicated list of live blocks appearing in `T` under `(fixed, π)`. -/
def liveBlockList {M B : ℕ} (fixed : Fin M → Option Bool) (π : Fin M → BlockProj B)
    (T : SplitTerm M B) : List (Fin M) :=
  ((T.filter (fun l => synLitEval fixed π l == none)).map (fun l => l.1)).dedup

/-- Complete branching over a list of block variables `bs`, extending `fixed` on each branch. -/
def branchBlocks {M : ℕ} (bs : List (Fin M)) (fixed : Fin M → Option Bool)
    (cont : (Fin M → Option Bool) → BoolDT M) : BoolDT M :=
  match bs with
  | [] => cont fixed
  | b :: rest =>
    BoolDT.branch b
      (branchBlocks rest (fun x => if x = b then some false else fixed x) cont)
      (branchBlocks rest (fun x => if x = b then some true else fixed x) cont)

/-- Update `fixed` along a list of blocks using the actual values of `y`. -/
def fixList {M : ℕ} (bs : List (Fin M)) (fixed : Fin M → Option Bool) (y : Fin M → Bool) :
    Fin M → Option Bool :=
  match bs with
  | [] => fixed
  | b :: rest => fixList rest (fun x => if x = b then some (y b) else fixed x) y

/-- `branchBlocks` evaluates by running `cont` on `fixList bs fixed y`. -/
theorem branchBlocks_eval {M : ℕ} (bs : List (Fin M)) (fixed : Fin M → Option Bool)
    (cont : (Fin M → Option Bool) → BoolDT M) (y : Fin M → Bool) :
    (branchBlocks bs fixed cont).eval y = (cont (fixList bs fixed y)).eval y := by
  induction bs generalizing fixed with
  | nil => rfl
  | cons b rest ih =>
    simp only [branchBlocks, BoolDT.eval, fixList]
    cases hy : y b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih _
    | true => simp only [↓reduceIte]; exact ih _

/-- `fixList` preserves agreement with `y` and assigns every `b ∈ bs` to `some (y b)`. -/
theorem fixList_spec {M : ℕ} (bs : List (Fin M)) (fixed : Fin M → Option Bool) (y : Fin M → Bool)
    (hfix : ∀ b val, fixed b = some val → y b = val) :
    (∀ b val, fixList bs fixed y b = some val → y b = val) ∧
    (∀ b ∈ bs, fixList bs fixed y b = some (y b)) := by
  induction bs generalizing fixed with
  | nil => exact ⟨hfix, fun _ h => by cases h⟩
  | cons b0 rest ih =>
    have hfix' : ∀ b val, (if b = b0 then some (y b0) else fixed b) = some val → y b = val := by
      intro b val h
      by_cases hb : b = b0
      · subst hb; simp at h; exact h
      · simp [hb] at h; exact hfix b val h
    have ⟨h1, h2⟩ := ih _ hfix'
    refine ⟨h1, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · by_cases hbr : b ∈ rest
      · exact h2 b hbr
      · -- Show `fixList rest f y b = f b` whenever `b ∉ rest`.
        have hnot : ∀ (rs : List (Fin M)) (f : Fin M → Option Bool),
            b ∉ rs → fixList rs f y b = f b := by
          intro rs
          induction rs with
          | nil => intro f _; rfl
          | cons r0 rs' ihr =>
            intro f hnb
            have hne : b ≠ r0 := fun h => hnb (List.mem_cons.mpr (Or.inl h))
            have hnb' : b ∉ rs' := fun h => hnb (List.mem_cons.mpr (Or.inr h))
            simp only [fixList]
            rw [ihr _ hnb']
            simp [hne]
        simp only [fixList]
        rw [hnot rest _ hbr]
        simp
    · exact h2 b hmem

/-- Update `fixed` on a finite subset `Y : Finset (Fin M)` according to `β : Y → Bool`. -/
def fixUpdate {M : ℕ} (fixed : Fin M → Option Bool) (Y : Finset (Fin M))
    (β : Y → Bool) (x : Fin M) : Option Bool :=
  if hx : x ∈ Y then some (β ⟨x, hx⟩) else fixed x

/-- If `(branchBlocks bs fixed cont).depth ≥ t`, and `bs.Nodup` with `bs.toFinset = Y`, then
there exists an assignment `β : Y → Bool` such that `(cont (fixUpdate fixed Y β)).depth ≥ t - Y.card`. -/
theorem branchBlocks_depth_exists {M : ℕ} (bs : List (Fin M)) (hnd : bs.Nodup)
    (fixed : Fin M → Option Bool) (cont : (Fin M → Option Bool) → BoolDT M) (t : ℕ)
    (ht : t ≤ (branchBlocks bs fixed cont).depth) :
    ∃ β : bs.toFinset → Bool,
      t - bs.toFinset.card ≤ (cont (fixUpdate fixed bs.toFinset β)).depth := by
  induction bs generalizing fixed t with
  | nil =>
    refine ⟨fun x => False.elim (by simpa using x.2), ?_⟩
    have hfun : fixUpdate fixed ([] : List (Fin M)).toFinset
        (fun x => False.elim (by simpa using x.2)) = fixed := by
      funext x; unfold fixUpdate; simp
    rw [hfun]
    simpa [branchBlocks] using ht
  | cons b rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnb, hnd_rest⟩
    simp only [branchBlocks, BoolDT.depth] at ht
    have hcard : (b :: rest).toFinset.card = rest.toFinset.card + 1 := by
      rw [List.toFinset_cons, Finset.card_insert_of_notMem]
      simpa using hnb
    -- Either left branch (`b ↦ false`) or right branch (`b ↦ true`) achieves depth `≥ t - 1`.
    have hbranch : ∃ val : Bool,
        t - 1 ≤ (branchBlocks rest (fun x => if x = b then some val else fixed x) cont).depth := by
      by_cases hle :
          (branchBlocks rest (fun x => if x = b then some false else fixed x) cont).depth ≤
          (branchBlocks rest (fun x => if x = b then some true else fixed x) cont).depth
      · exact ⟨true, by rw [max_eq_right hle] at ht; omega⟩
      · exact ⟨false, by rw [max_eq_left (le_of_not_ge hle)] at ht; omega⟩
    rcases hbranch with ⟨val, hval⟩
    rcases ih hnd_rest (fun x => if x = b then some val else fixed x) (t - 1) hval with ⟨β', hβ'⟩
    let β : (b :: rest).toFinset → Bool := fun x =>
      if hx : x.1 ∈ rest.toFinset then β' ⟨x.1, hx⟩ else val
    refine ⟨β, ?_⟩
    have hfun : fixUpdate fixed (b :: rest).toFinset β =
        fixUpdate (fun x => if x = b then some val else fixed x) rest.toFinset β' := by
      funext x
      unfold fixUpdate
      by_cases hxr : x ∈ rest.toFinset
      · have hxc : x ∈ (b :: rest).toFinset := by
          rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem hxr
        simp only [hxc, hxr, ↓reduceDIte, β]
      · by_cases hxb : x = b
        · subst hxb
          have hxc : x ∈ (x :: rest).toFinset := by
            rw [List.toFinset_cons]; exact Finset.mem_insert_self _ _
          simp only [hxc, hxr, ↓reduceDIte, ↓reduceIte, β]
        · have hxc : x ∉ (b :: rest).toFinset := by
            rw [List.toFinset_cons, Finset.mem_insert]
            push Not
            exact ⟨hxb, hxr⟩
          simp only [hxc, hxr, ↓reduceDIte, hxb, ↓reduceIte]
    rw [hfun, hcard]
    have hsub : t - (rest.toFinset.card + 1) = (t - 1) - rest.toFinset.card := by omega
    rw [hsub]
    exact hβ'

/-- Canonical decision tree `scdt F fixed π` over the surviving block variables `y : Fin M → Bool`
for a `SplitDNF F` under partial block assignment `fixed` and projection `π`. -/
def scdt {M B : ℕ} :
    SplitDNF M B → (Fin M → Option Bool) → (Fin M → BlockProj B) → BoolDT M
  | [], _, _ => BoolDT.leaf false
  | T :: F', fixed, π =>
    if synFalsified fixed π T then
      scdt F' fixed π
    else if synSatisfied fixed π T then
      BoolDT.leaf true
    else
      branchBlocks (liveBlockList fixed π T) fixed (fun fixed' =>
        if synSatisfied fixed' π T then BoolDT.leaf true else scdt F' fixed' π)

/-- **Exact Semantic Equivalence of `scdt`:** for every `y : Fin M → Bool` agreeing with `fixed`,
`(scdt F fixed π).eval y = evalSplitDNF F (applyMultiProj π y)`. -/
theorem scdt_eval {M B : ℕ} :
    ∀ (F : SplitDNF M B) (fixed : Fin M → Option Bool) (π : Fin M → BlockProj B)
      (y : Fin M → Bool),
      (∀ b val, fixed b = some val → y b = val) →
      (scdt F fixed π).eval y = evalSplitDNF F (applyMultiProj π y)
  | [], _, _, _, _ => rfl
  | T :: F', fixed, π, y, hfix => by
    unfold scdt
    simp only [evalSplitDNF, List.any_cons]
    by_cases hf : synFalsified fixed π T = true
    · simp only [hf, ↓reduceIte]
      rw [synFalsified_sound fixed π y hfix T hf, Bool.false_or]
      exact scdt_eval F' fixed π y hfix
    · have hff : synFalsified fixed π T = false := Bool.eq_false_iff.mpr hf
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      by_cases hs : synSatisfied fixed π T = true
      · simp only [hs, ↓reduceIte, BoolDT.eval]
        rw [synSatisfied_sound fixed π y hfix T hs, Bool.true_or]
      · have hsf : synSatisfied fixed π T = false := Bool.eq_false_iff.mpr hs
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        rw [branchBlocks_eval]
        set bs := liveBlockList fixed π T
        set fixed' := fixList bs fixed y
        have ⟨hfix', hmem'⟩ := fixList_spec bs fixed y hfix
        by_cases hs' : synSatisfied fixed' π T = true
        · simp only [hs', ↓reduceIte, BoolDT.eval]
          rw [synSatisfied_sound fixed' π y hfix' T hs', Bool.true_or]
        · have hsf' : synSatisfied fixed' π T = false := Bool.eq_false_iff.mpr hs'
          simp only [hsf', Bool.false_eq_true, ↓reduceIte]
          -- Show `evalSplitTerm T (applyMultiProj π y) = false` because every literal of `T`
          -- is now resolved under `fixed'`, and not all are `some true`.
          have hTfalse : evalSplitTerm T (applyMultiProj π y) = false := by
            have hnotall : ¬ ∀ l ∈ T, synLitEval fixed' π l = some true := by
              intro hall
              apply hs'
              unfold synSatisfied
              rw [List.all_eq_true]
              intro l hl; simp [hall l hl]
            push Not at hnotall
            rcases hnotall with ⟨l, hlmem, hlne⟩
            have hres : ∃ r : Bool, synLitEval fixed' π l = some r := by
              cases h0 : synLitEval fixed π l with
              | some r =>
                -- If already resolved under `fixed`, it evaluates to the same `r` under `fixed'`.
                rcases l with ⟨b, j, pos⟩
                unfold synLitEval at h0 ⊢
                cases hal : (π b).alive <;> simp only [hal, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
                · exact ⟨_, h0⟩
                · cases hv : (π b).vec j <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
                  · exact ⟨_, h0⟩
                  · cases hfb : fixed b with
                    | none => simp [hfb] at h0
                    | some val =>
                      simp only [hfb, Option.some.injEq] at h0
                      have hyval := hfix b val hfb
                      cases hfb' : fixed' b with
                      | none =>
                        -- Actually `fixed' b` can't be `none` since `fixed b = some val`.
                        exfalso
                        have hkeep : ∀ (rs : List (Fin M)) (f : Fin M → Option Bool),
                            f b ≠ none → fixList rs f y b ≠ none := by
                          intro rs
                          induction rs with
                          | nil => intro f hf; exact hf
                          | cons r0 rs' ihr =>
                            intro f hfb0
                            apply ihr
                            by_cases hbr : b = r0
                            · simp [hbr]
                            · simp [hbr, hfb0]
                        exact hkeep bs fixed (by simp [hfb]) hfb'
                      | some val' =>
                        exact ⟨_, rfl⟩
              | none =>
                have hbin : l.1 ∈ bs := by
                  dsimp only [bs]
                  unfold liveBlockList
                  rw [List.mem_dedup, List.mem_map]
                  exact ⟨l, List.mem_filter.mpr ⟨hlmem, by simp [h0]⟩, rfl⟩
                have hfb' := hmem' l.1 hbin
                rcases l with ⟨b, j, pos⟩
                unfold synLitEval at h0 ⊢
                cases hal : (π b).alive <;> simp only [hal, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
                · exact ⟨_, rfl⟩
                · cases hv : (π b).vec j <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
                  · exact ⟨_, rfl⟩
                  · dsimp only at hfb'
                    dsimp only [fixed']
                    rw [hfb']
                    exact ⟨_, rfl⟩
            rcases hres with ⟨r, hr⟩
            have hrfalse : r = false := by
              cases r
              · rfl
              · exact absurd hr hlne
            subst hrfalse
            have hlitf := synLitEval_sound fixed' π y hfix' l false hr
            unfold evalSplitTerm
            rw [List.all_eq_false]
            exact ⟨l, hlmem, by simp [hlitf]⟩
          rw [hTfalse, Bool.false_or]
          exact scdt_eval F' fixed' π y hfix'

/-! ### Section 6: Single-Block Ratio Bound & Pinned Product Measure -/

/-- Pinned product weight over `Fin M → BlockProj B`: pinned blocks `pinned b = some pb` are
clamped to `pb`, and unpinned blocks `pinned b = none` are drawn independently from
`hybridBlockProjWeight (q b) lam alpha qMax`. -/
def pinnedProjWeight {M B : ℕ} (q : Fin M → Fin B → ℚ) (lam alpha qMax : ℚ)
    (pinned : Fin M → Option (BlockProj B)) (π : Fin M → BlockProj B) : ℚ :=
  ∏ b : Fin M,
    match pinned b with
    | some pb => if π b = pb then 1 else 0
    | none => hybridBlockProjWeight (q b) lam alpha qMax (π b)

/-- `pinnedProjWeight` is nonnegative. -/
theorem pinnedProjWeight_nonneg {M B : ℕ} {q : Fin M → Fin B → ℚ} {lam alpha qMax : ℚ}
    (hq : ∀ b j, 0 ≤ q b j ∧ q b j ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (pinned : Fin M → Option (BlockProj B)) (π : Fin M → BlockProj B) :
    0 ≤ pinnedProjWeight q lam alpha qMax pinned π := by
  unfold pinnedProjWeight
  apply Finset.prod_nonneg
  intro b _
  cases hpb : pinned b with
  | some pb => dsimp only; split_ifs <;> norm_num
  | none => exact hybridBlockProjWeight_nonneg (hq b) hlam0 hlam1 ha0 ha1 (π b)

/-- Probability of an event `E : (Fin M → BlockProj B) → Bool` under `pinnedProjWeight`. -/
def pinnedProb {M B : ℕ} (q : Fin M → Fin B → ℚ) (lam alpha qMax : ℚ)
    (pinned : Fin M → Option (BlockProj B)) (E : (Fin M → BlockProj B) → Bool) : ℚ :=
  ∑ π : Fin M → BlockProj B, if E π then pinnedProjWeight q lam alpha qMax pinned π else 0

/-- When `pinned = fun _ => none`, `pinnedProjWeight` equals `multiProjWeight`. -/
theorem pinnedProjWeight_none {M B : ℕ} (q : Fin M → Fin B → ℚ) (lam alpha qMax : ℚ)
    (π : Fin M → BlockProj B) :
    pinnedProjWeight q lam alpha qMax (fun _ => none) π =
      multiProjWeight q lam alpha qMax π := by
  rfl

/-- `pinnedProb` is nonnegative. -/
theorem pinnedProb_nonneg {M B : ℕ} {q : Fin M → Fin B → ℚ} {lam alpha qMax : ℚ}
    (hq : ∀ b j, 0 ≤ q b j ∧ q b j ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (pinned : Fin M → Option (BlockProj B)) (E : (Fin M → BlockProj B) → Bool) :
    0 ≤ pinnedProb q lam alpha qMax pinned E := by
  unfold pinnedProb
  apply Finset.sum_nonneg
  intro π _
  split_ifs
  · exact pinnedProjWeight_nonneg hq hlam0 hlam1 ha0 ha1 pinned π
  · exact le_rfl

/-- Monotonicity of `pinnedProb`. -/
theorem pinnedProb_mono {M B : ℕ} {q : Fin M → Fin B → ℚ} {lam alpha qMax : ℚ}
    (hq : ∀ b j, 0 ≤ q b j ∧ q b j ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (pinned : Fin M → Option (BlockProj B))
    {E₁ E₂ : (Fin M → BlockProj B) → Bool}
    (himp : ∀ π, E₁ π = true → E₂ π = true) :
    pinnedProb q lam alpha qMax pinned E₁ ≤ pinnedProb q lam alpha qMax pinned E₂ := by
  unfold pinnedProb
  apply Finset.sum_le_sum
  intro π _
  cases h1 : E₁ π with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact pinnedProjWeight_nonneg hq hlam0 hlam1 ha0 ha1 pinned π
    · exact le_rfl
  | true =>
    have h2 := himp π h1
    simp [h2]

/-- Partitioning `pinnedProb` by a Boolean predicate `P`. -/
theorem pinnedProb_split {M B : ℕ} (q : Fin M → Fin B → ℚ) (lam alpha qMax : ℚ)
    (pinned : Fin M → Option (BlockProj B))
    (E P : (Fin M → BlockProj B) → Bool) :
    pinnedProb q lam alpha qMax pinned E =
      pinnedProb q lam alpha qMax pinned (fun π => E π && P π) +
      pinnedProb q lam alpha qMax pinned (fun π => E π && !(P π)) := by
  unfold pinnedProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro π _
  cases hE : E π <;> cases hP : P π <;> simp [hE, hP]

/-- Update `pinned` by pinning every block in `Y` to `π_Y`. -/
def pinUpdate {M B : ℕ} (pinned : Fin M → Option (BlockProj B)) (Y : Finset (Fin M))
    (π_Y : Y → BlockProj B) (b : Fin M) : Option (BlockProj B) :=
  if hb : b ∈ Y then some (π_Y ⟨b, hb⟩) else pinned b

/-- Conditioning `pinnedProb` on the realization of an unpinned subset `Y : Finset (Fin M)`. -/
theorem pinnedProb_disintegrate {M B : ℕ} (q : Fin M → Fin B → ℚ) (lam alpha qMax : ℚ)
    (pinned : Fin M → Option (BlockProj B)) (Y : Finset (Fin M))
    (hunpin : ∀ b ∈ Y, pinned b = none)
    (E : (Fin M → BlockProj B) → Bool) :
    pinnedProb q lam alpha qMax pinned E =
      ∑ π_Y : Y → BlockProj B,
        (∏ b : Y, hybridBlockProjWeight (q b.1) lam alpha qMax (π_Y b)) *
        pinnedProb q lam alpha qMax (pinUpdate pinned Y π_Y) E := by
  unfold pinnedProb
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  -- Only `π_Y = fun b => π b.1` gives a nonzero inner weight!
  let π0 : Y → BlockProj B := fun b => π b.1
  rw [Finset.sum_eq_single π0]
  · cases hE : E π with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      unfold pinnedProjWeight
      rw [← Finset.prod_mul_prod_compl Y]
      have hY : ∏ b ∈ Y, (match pinned b with
          | some pb => if π b = pb then 1 else 0
          | none => hybridBlockProjWeight (q b) lam alpha qMax (π b)) =
          ∏ b : Y, hybridBlockProjWeight (q b.1) lam alpha qMax (π0 b) := by
        rw [← Finset.prod_attach Y]
        apply Finset.prod_congr rfl
        intro b _
        rw [hunpin b.1 b.2]
      have hpin : (∏ b : Fin M, match pinUpdate pinned Y π0 b with
          | some pb => if π b = pb then (1 : ℚ) else 0
          | none => hybridBlockProjWeight (q b) lam alpha qMax (π b)) =
          ∏ b ∈ Yᶜ, (match pinned b with
          | some pb => if π b = pb then (1 : ℚ) else 0
          | none => hybridBlockProjWeight (q b) lam alpha qMax (π b)) := by
        rw [← Finset.prod_mul_prod_compl Y]
        have h1 : ∏ b ∈ Y, (match pinUpdate pinned Y π0 b with
            | some pb => if π b = pb then (1 : ℚ) else 0
            | none => hybridBlockProjWeight (q b) lam alpha qMax (π b)) = 1 := by
          apply Finset.prod_eq_one
          intro b hb
          simp [pinUpdate, hb, π0]
        have h2 : ∏ b ∈ Yᶜ, (match pinUpdate pinned Y π0 b with
            | some pb => if π b = pb then (1 : ℚ) else 0
            | none => hybridBlockProjWeight (q b) lam alpha qMax (π b)) =
            ∏ b ∈ Yᶜ, (match pinned b with
            | some pb => if π b = pb then (1 : ℚ) else 0
            | none => hybridBlockProjWeight (q b) lam alpha qMax (π b)) := by
          apply Finset.prod_congr rfl
          intro b hb
          have hnb : b ∉ Y := Finset.mem_compl.mp hb
          simp [pinUpdate, hnb]
        rw [h1, one_mul, h2]
      rw [hY, hpin]
  · intro π_Y _ hne
    have hex : ∃ b : Y, π b.1 ≠ π_Y b := by
      by_contra h
      push Not at h
      exact hne (funext fun b => (h b).symm)
    rcases hex with ⟨b, hb⟩
    have hzero : pinnedProjWeight q lam alpha qMax (pinUpdate pinned Y π_Y) π = 0 := by
      unfold pinnedProjWeight
      apply Finset.prod_eq_zero (Finset.mem_univ b.1)
      simp [pinUpdate, b.2, hb]
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Key fiber-sum identity for `prodWeight`: summing `prodWeight q v` over all `v` agreeing with
`v'` outside a coordinate subset `N` (where `v'` is `false` on `N`) equals
`prodWeight q v' / ∏ j ∈ N, (1 - q j)`, hence is at most `2 * prodWeight q v'` whenever
`N.card * qMax ≤ 1 / 2`. -/
theorem sum_prodWeight_fiber_le {B : ℕ} {q : Fin B → ℚ} {qMax : ℚ} {k : ℕ}
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ qMax) (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1)
    (hkq : (k : ℚ) * qMax ≤ 1 / 2)
    (N : Finset (Fin B)) (hN : N.card ≤ k)
    (v' : Fin B → Bool) (hv' : ∀ j ∈ N, v' j = false) :
    ∑ v : Fin B → Bool, (if ∀ j ∉ N, v j = v' j then prodWeight q v else 0) ≤
      2 * prodWeight q v' := by
  have hq1 : ∀ j, 0 ≤ q j ∧ q j ≤ 1 := fun j => ⟨(hq j).1, le_trans (hq j).2 hqMax1⟩
  -- Exact identity: `(∏ j ∈ N, (1 - q j)) * ∑_{v agreeing outside N} prodWeight q v = prodWeight q v'`.
  have hsum_eq : ∑ v : Fin B → Bool, (if ∀ j ∉ N, v j = v' j then prodWeight q v else 0) =
      ∏ j ∈ Nᶜ, bernWeight (q j) (v' j) := by
    let e : (Fin B → Bool) ≃ ((↥N → Bool) × ({ j // j ∉ N } → Bool)) :=
      Equiv.piEquivPiSubtypeProd (fun j => j ∈ N) (fun _ => Bool)
    rw [Fintype.sum_equiv e
        (fun v => if ∀ j ∉ N, v j = v' j then prodWeight q v else 0)
        (fun p => if p.2 = (fun j => v' j.1) then
          (∏ j : ↥N, bernWeight (q j.1) (p.1 j)) *
          (∏ j : { j // j ∉ N }, bernWeight (q j.1) (p.2 j)) else 0)]
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ p1 : ↥N → Bool,
          ∑ p2 : { j // j ∉ N } → Bool,
            (if p2 = (fun j => v' j.1) then
              (∏ j : ↥N, bernWeight (q j.1) (p1 j)) *
              (∏ j : { j // j ∉ N }, bernWeight (q j.1) (p2 j)) else 0) =
          (∏ j : ↥N, bernWeight (q j.1) (p1 j)) *
          (∏ j : { j // j ∉ N }, bernWeight (q j.1) (v' j.1)) := by
        intro p1
        rw [Finset.sum_ite_eq' Finset.univ (fun j : { j // j ∉ N } => v' j.1)]
        simp
      simp_rw [hinner, ← Finset.sum_mul, ← Fintype.prod_sum]
      have h1 : ∏ j : ↥N, ∑ b : Bool, bernWeight (q j.1) b = 1 := by
        apply Finset.prod_eq_one
        intro j _
        rw [Fintype.sum_bool]
        unfold bernWeight
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      rw [h1, one_mul]
      rw [← Finset.prod_attach Nᶜ]
      apply Finset.prod_nbij (fun j => ⟨j.1, Finset.mem_compl.mpr j.2⟩)
      · intro j _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro j _
        exact ⟨⟨j.1, Finset.mem_compl.mp j.2⟩, Finset.mem_univ _, rfl⟩
      · intro j _; rfl
    · intro v
      have hcond : (∀ j ∉ N, v j = v' j) ↔ (e v).2 = (fun j => v' j.1) := by
        constructor
        · intro h; funext j; exact h j.1 j.2
        · intro h j hj; exact congrFun h ⟨j, hj⟩
      have hprod : prodWeight q v =
          (∏ j : ↥N, bernWeight (q j.1) ((e v).1 j)) *
          (∏ j : { j // j ∉ N }, bernWeight (q j.1) ((e v).2 j)) := by
        unfold prodWeight
        rw [← Finset.prod_mul_prod_compl N]
        congr 1
        · rw [← Finset.prod_attach N]; rfl
        · rw [← Finset.prod_attach Nᶜ]
          apply Finset.prod_nbij (fun j => ⟨j.1, Finset.mem_compl.mp j.2⟩)
          · intro j _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)
          · intro j _
            exact ⟨⟨j.1, Finset.mem_compl.mpr j.2⟩, Finset.mem_univ _, rfl⟩
          · intro j _; rfl
      by_cases hc : ∀ j ∉ N, v j = v' j
      · have hc2 := hcond.mp hc
        rw [ite_eq_left_iff.mpr (fun h => absurd hc h),
            ite_eq_left_iff.mpr (fun h => absurd hc2 h)]
        exact hprod
      · have hc2 := mt hcond.mpr hc
        rw [ite_eq_right_iff.mpr (fun h => absurd h hc),
            ite_eq_right_iff.mpr (fun h => absurd h hc2)]
  have hprod_v' : prodWeight q v' =
      (∏ j ∈ N, (1 - q j)) * (∏ j ∈ Nᶜ, bernWeight (q j) (v' j)) := by
    unfold prodWeight
    rw [← Finset.prod_mul_prod_compl N]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [hv' j hj]
    unfold bernWeight
    simp
  have hNprod : (1 / 2 : ℚ) ≤ ∏ j ∈ N, (1 - q j) := by
    have h1 := one_sub_sum_le_prod_one_sub N q (fun j _ => (hq j).1) (fun j _ => (hq1 j).2)
    have hsum : ∑ j ∈ N, q j ≤ (k : ℚ) * qMax := by
      calc ∑ j ∈ N, q j ≤ ∑ _j ∈ N, qMax := Finset.sum_le_sum (fun j _ => (hq j).2)
        _ = (N.card : ℚ) * qMax := by simp
        _ ≤ (k : ℚ) * qMax := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hqMax0
    linarith
  have hrem_nonneg : 0 ≤ ∏ j ∈ Nᶜ, bernWeight (q j) (v' j) :=
    Finset.prod_nonneg (fun j _ => bernWeight_nonneg (hq1 j).1 (hq1 j).2 _)
  rw [hsum_eq, hprod_v']
  nlinarith

/-- **Single-Block Projection Weight Ratio Lemma:**
For a single block of size `B` with `q j ∈ [0, qMax]`, `k · qMax ≤ 1/2`, `0 < lam ≤ 1/2`,
`0 < alpha ≤ 1`, and ANY subset `N ⊆ Fin B` of size `|N| ≤ k` and ANY vector `v'` with
`v' j = false` on `N`, the total weight of all alive blocks `(true, v)` projecting onto `(false, v')`
(i.e. `v` agreeing with `v'` outside `N`) satisfies:
`∑_{v agreeing outside N} w(true, v) ≤ (8 * lam / alpha) * w(false, v')`. -/
theorem single_block_ratio_le {B : ℕ} {q : Fin B → ℚ} {lam alpha qMax : ℚ} {k : ℕ}
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ qMax) (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1)
    (hkq : (k : ℚ) * qMax ≤ 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (N : Finset (Fin B)) (hN : N.card ≤ k)
    (v' : Fin B → Bool) (hv' : ∀ j ∈ N, v' j = false) :
    ∑ v : Fin B → Bool,
        (if ∀ j ∉ N, v j = v' j then hybridBlockProjWeight q lam alpha qMax ⟨true, v⟩ else 0) ≤
      (8 * lam / alpha) * hybridBlockProjWeight q lam alpha qMax ⟨false, v'⟩ := by
  have hq1 : ∀ j, 0 ≤ q j ∧ q j ≤ 1 := fun j => ⟨(hq j).1, le_trans (hq j).2 hqMax1⟩
  have hfiber : ∑ v : Fin B → Bool, (if ∀ j ∉ N, v j = v' j then prodWeight q v else 0) ≤
      2 * prodWeight q v' :=
    sum_prodWeight_fiber_le hq hqMax0 hqMax1 hkq N hN v' hv'
  unfold hybridBlockProjWeight
  by_cases hn : isNormalBlock q lam qMax
  · simp only [hn, ↓reduceIte, Bool.false_eq_true]
    set p0 := blockZeroProb q
    have hp0_ge : 0 ≤ p0 := (blockZeroProb_bounds hq1).1
    have hp0_le : p0 ≤ 1 / 2 := hn.2
    have h1mp0 : (1 / 2 : ℚ) ≤ 1 - p0 := by linarith
    have h1mp0_pos : 0 < 1 - p0 := by linarith
    have hlam_div : lam / (1 - p0) ≤ 2 * lam := by
      rw [div_le_iff₀ h1mp0_pos]; nlinarith
    have hLHS : ∑ v : Fin B → Bool,
        (if ∀ j ∉ N, v j = v' j then
          (if v = allFalseVec B then (0 : ℚ) else lam / (1 - p0) * prodWeight q v) else 0) ≤
        4 * lam * prodWeight q v' := by
      calc ∑ v : Fin B → Bool,
            (if ∀ j ∉ N, v j = v' j then
              (if v = allFalseVec B then (0 : ℚ) else lam / (1 - p0) * prodWeight q v) else 0)
          ≤ ∑ v : Fin B → Bool,
            (2 * lam) * (if ∀ j ∉ N, v j = v' j then prodWeight q v else 0) := by
              apply Finset.sum_le_sum
              intro v _
              have hw := prodWeight_nonneg hq1 v
              split_ifs
              · exact mul_nonneg (by linarith) hw
              · exact mul_le_mul_of_nonneg_right hlam_div hw
              · norm_num
        _ = (2 * lam) * ∑ v : Fin B → Bool,
              (if ∀ j ∉ N, v j = v' j then prodWeight q v else 0) := by
              rw [← Finset.mul_sum]
        _ ≤ (2 * lam) * (2 * prodWeight q v') :=
              mul_le_mul_of_nonneg_left hfiber (by linarith)
        _ = 4 * lam * prodWeight q v' := by ring
    have hRHS : 4 * lam * prodWeight q v' ≤
        (8 * lam / alpha) *
          (if v' = allFalseVec B then (1 - lam) * alpha * p0
           else (1 - lam) * ((1 - alpha * p0) / (1 - p0)) * prodWeight q v') := by
      have ha_ne : alpha ≠ 0 := ne_of_gt ha0
      by_cases hv0 : v' = allFalseVec B
      · simp only [hv0, ↓reduceIte]
        have hp0_eq : prodWeight q (allFalseVec B) = p0 := (blockZeroProb_eq_prodWeight q).symm
        rw [hp0_eq]
        have heq : (8 * lam / alpha) * ((1 - lam) * alpha * p0) = 8 * lam * (1 - lam) * p0 := by
          field_simp [ha_ne]
        rw [heq]
        have h4 : 4 * lam ≤ 8 * lam * (1 - lam) := by nlinarith
        exact mul_le_mul_of_nonneg_right h4 hp0_ge
      · simp only [hv0, ↓reduceIte]
        have hfrac : (1 : ℚ) ≤ (1 - alpha * p0) / (1 - p0) := by
          rw [one_le_div h1mp0_pos]
          nlinarith
        have h1mlam : (1 / 2 : ℚ) ≤ 1 - lam := by linarith
        have hw' := prodWeight_nonneg hq1 v'
        have hlb : (1 / 2 : ℚ) * prodWeight q v' ≤
            (1 - lam) * ((1 - alpha * p0) / (1 - p0)) * prodWeight q v' := by
          have hprod_ge : (1 / 2 : ℚ) ≤ (1 - lam) * ((1 - alpha * p0) / (1 - p0)) := by nlinarith
          exact mul_le_mul_of_nonneg_right hprod_ge hw'
        have h8 : 8 * lam ≤ 8 * lam / alpha := by
          rw [le_div_iff₀ ha0]; nlinarith
        have hmul1 : 4 * lam * prodWeight q v' ≤
            (8 * lam) * ((1 - lam) * ((1 - alpha * p0) / (1 - p0)) * prodWeight q v') := by
          nlinarith
        have hpos_r : 0 ≤ (1 - lam) * ((1 - alpha * p0) / (1 - p0)) * prodWeight q v' :=
          le_trans (mul_nonneg (by norm_num) hw') hlb
        exact le_trans hmul1 (mul_le_mul_of_nonneg_right h8 hpos_r)
    exact le_trans hLHS hRHS
  · -- Rare block: `w(true, v) = 0`, trivial!
    simp only [hn, ↓reduceIte, Bool.false_eq_true, ite_self, Finset.sum_const_zero]
    exact mul_nonneg (div_nonneg (by linarith) (le_of_lt ha0)) (prodWeight_nonneg hq1 v')

/-! ### Section 7: Multi-Block Injection & Håstad's Projection Switching Lemma -/

/-- Event that every term in a conditioning list `G` is syntactically falsified under `(fixed, π)`. -/
def evG {M B : ℕ} (fixed : Fin M → Option Bool) (G : List (SplitTerm M B))
    (π : Fin M → BlockProj B) : Bool :=
  G.all (fun T => synFalsified fixed π T)

/-- Set of distinct blocks appearing in a term `T`. -/
def termBlocks {M B : ℕ} (T : SplitTerm M B) : Finset (Fin M) :=
  (T.map (fun l => l.1)).toFinset

/-- Cardinality of `termBlocks T` is at most `T.length`. -/
theorem termBlocks_card_le {M B : ℕ} (T : SplitTerm M B) :
    (termBlocks T).card ≤ T.length := by
  unfold termBlocks
  calc (T.map (fun l => l.1)).toFinset.card ≤ (T.map (fun l => l.1)).length :=
        List.toFinset_card_le _
    _ = T.length := List.length_map _

/-- Set of negative-literal coordinates of `T` in block `b`. -/
def negCoords {M B : ℕ} (T : SplitTerm M B) (b : Fin M) : Finset (Fin B) :=
  ((T.filter (fun l => decide (l.1 = b ∧ l.2.2 = false))).map (fun l => l.2.1)).toFinset

/-- Cardinality of `negCoords T b` is at most `T.length`. -/
theorem negCoords_card_le {M B : ℕ} (T : SplitTerm M B) (b : Fin M) :
    (negCoords T b).card ≤ T.length := by
  unfold negCoords
  calc ((T.filter (fun l => decide (l.1 = b ∧ l.2.2 = false))).map (fun l => l.2.1)).toFinset.card
      ≤ ((T.filter (fun l => decide (l.1 = b ∧ l.2.2 = false))).map (fun l => l.2.1)).length :=
        List.toFinset_card_le _
    _ = (T.filter (fun l => decide (l.1 = b ∧ l.2.2 = false))).length := List.length_map _
    _ ≤ T.length := List.length_filter_le _ _

/-- Projection shift map on a subset `Y : Finset (Fin M)` for a term `T₁`: for every `b ∈ Y`,
kill block `b` (`alive := false`) and zero out the negative-literal coordinates `negCoords T₁ b`
of `T₁` in block `b`. -/
def shiftProj {M B : ℕ} (T₁ : SplitTerm M B) (Y : Finset (Fin M))
    (π : Fin M → BlockProj B) (b : Fin M) : BlockProj B :=
  if b ∈ Y then
    ⟨false, fun j => if j ∈ negCoords T₁ b then false else (π b).vec j⟩
  else
    π b

/-- Monotonicity of `synFalsified` under `shiftProj`: if every `b ∈ Y` has `fixed b = none` and
`(π b).alive = true`, then every syntactically falsified term stays syntactically falsified under
`shiftProj T₁ Y π`. -/
theorem synFalsified_shiftProj {M B : ℕ} (fixed : Fin M → Option Bool) (T₁ : SplitTerm M B)
    (Y : Finset (Fin M)) (π : Fin M → BlockProj B)
    (hfixed : ∀ b ∈ Y, fixed b = none)
    (halive : ∀ b ∈ Y, (π b).alive = true)
    (T : SplitTerm M B) (hf : synFalsified fixed π T = true) :
    synFalsified fixed (shiftProj T₁ Y π) T = true := by
  unfold synFalsified at hf ⊢
  rw [List.any_eq_true] at hf ⊢
  rcases hf with ⟨⟨b, j, pos⟩, hlmem, hleq⟩
  refine ⟨(b, j, pos), hlmem, ?_⟩
  simp only [beq_iff_eq] at hleq ⊢
  by_cases hb : b ∈ Y
  · -- Since `fixed b = none` and `(π b).alive = true`, `synLitEval = some false` forces
    -- `(π b).vec j = false` and `pos = true`!
    unfold synLitEval at hleq ⊢
    have hal := halive b hb
    have hfb := hfixed b hb
    simp only [hal, ↓reduceIte] at hleq
    cases hv : (π b).vec j with
    | true => simp [hv, hfb] at hleq
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hleq
      have hpos : pos = true := by cases pos <;> simp_all
      subst hpos
      simp [shiftProj, hb, hv]
  · simp only [synLitEval, shiftProj, hb, ↓reduceIte] at hleq ⊢
    exact hleq

/-- Preservation of `¬synFalsified T₁` under `shiftProj`: if `T₁` is normalized (`Nodup`
coordinates), `fixed b = none` and `(π b).alive = true` on `Y`, and `synFalsified fixed π T₁ = false`,
then `synFalsified fixed (shiftProj T₁ Y π) T₁ = false`. -/
theorem not_synFalsified_shiftProj {M B : ℕ} (fixed : Fin M → Option Bool) (T₁ : SplitTerm M B)
    (hnd : (T₁.map (fun l => (l.1, l.2.1))).Nodup)
    (Y : Finset (Fin M)) (π : Fin M → BlockProj B)
    (halive : ∀ b ∈ Y, (π b).alive = true)
    (hnf : synFalsified fixed π T₁ = false) :
    synFalsified fixed (shiftProj T₁ Y π) T₁ = false := by
  unfold synFalsified at hnf ⊢
  rw [List.any_eq_false] at hnf ⊢
  intro ⟨b, j, pos⟩ hlmem
  have h1 := hnf (b, j, pos) hlmem
  simp only [beq_iff_eq] at h1 ⊢
  by_cases hb : b ∈ Y
  · unfold synLitEval at h1 ⊢
    simp only [shiftProj, hb, ↓reduceIte, Bool.false_eq_true]
    cases pos with
    | false =>
      have hjmem : j ∈ negCoords T₁ b := by
        unfold negCoords
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨(b, j, false), List.mem_filter.mpr ⟨hlmem, by simp⟩, rfl⟩
      simp [hjmem]
    | true =>
      -- Since `T₁` has `Nodup` coordinates and `(b, j, true) ∈ T₁`, `j ∉ negCoords T₁ b`.
      have hjnot : j ∉ negCoords T₁ b := by
        intro hjmem
        unfold negCoords at hjmem
        rw [List.mem_toFinset, List.mem_map] at hjmem
        rcases hjmem with ⟨l', hl'f, hl'j⟩
        rcases List.mem_filter.mp hl'f with ⟨hl'mem, hl'p⟩
        simp only [decide_eq_true_eq] at hl'p
        rcases l' with ⟨b', j', pos'⟩
        dsimp only at hl'j hl'p
        subst hl'j
        rcases hl'p with ⟨rfl, rfl⟩
        -- Both `(b', j', true)` and `(b', j', false)` are in `T₁`, contradicting `Nodup` of coords!
        have hne_lits : (b', j', true) ≠ (b', j', false) := fun h => by cases h
        have hpair : ∀ (L : SplitTerm M B), (L.map (fun l => (l.1, l.2.1))).Nodup →
            ∀ l₁ l₂, l₁ ∈ L → l₂ ∈ L → (l₁.1, l₁.2.1) = (l₂.1, l₂.2.1) → l₁ = l₂ := by
          intro L
          induction L with
          | nil => intro _ _ _ h; cases h
          | cons a as ihl =>
            intro hndL l₁ l₂ hm1 hm2 heq
            rw [List.map_cons, List.nodup_cons] at hndL
            rcases List.mem_cons.mp hm1 with rfl | hm1' <;>
            rcases List.mem_cons.mp hm2 with rfl | hm2'
            · rfl
            · exfalso; exact hndL.1 (List.mem_map.mpr ⟨l₂, hm2', heq.symm⟩)
            · exfalso; exact hndL.1 (List.mem_map.mpr ⟨l₁, hm1', heq⟩)
            · exact ihl hndL.2 l₁ l₂ hm1' hm2' heq
        exact hne_lits (hpair T₁ hnd (b', j', true) (b', j', false) hlmem hl'mem rfl)
      -- Also `(π b).vec j = true` because `(π b).alive = true` and `synLitEval ≠ some false`.
      have hvtrue : (π b).vec j = true := by
        have hal := halive b hb
        simp only [hal, ↓reduceIte] at h1
        cases hv : (π b).vec j with
        | true => rfl
        | false => simp [hv] at h1
      simp [hjnot, hvtrue]
  · simp only [synLitEval, shiftProj, hb, ↓reduceIte] at h1 ⊢
    exact h1

/-- **Multi-Block Injection Weight Bound:**
For any unpinned subset `Y : Finset (Fin M)` with `fixed b = none` on `Y`, any normalized term `T₁`
of length `≤ k`, and any conditioning list `G`:
`pinnedProb (liveBlocks = Y ∧ ¬synFalsified T₁ ∧ evG G)` is at most
`(8 * lam / alpha) ^ Y.card * pinnedProb (¬synFalsified T₁ ∧ evG G)`. -/
theorem multi_block_injection_le {M B : ℕ} {q : Fin M → Fin B → ℚ} {lam alpha qMax : ℚ} {k : ℕ}
    (hq : ∀ b j, 0 ≤ q b j ∧ q b j ≤ qMax) (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1)
    (hkq : (k : ℚ) * qMax ≤ 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (fixed : Fin M → Option Bool) (pinned : Fin M → Option (BlockProj B))
    (G : List (SplitTerm M B)) (T₁ : SplitTerm M B) (hT₁ : IsNormWidthTerm k T₁)
    (Y : Finset (Fin M)) (hfixY : ∀ b ∈ Y, fixed b = none) (hunpinY : ∀ b ∈ Y, pinned b = none) :
    pinnedProb q lam alpha qMax pinned (fun π =>
      decide ((liveBlockList fixed π T₁).toFinset = Y) &&
      !(synFalsified fixed π T₁) && evG fixed G π) ≤
    (8 * lam / alpha) ^ Y.card *
    pinnedProb q lam alpha qMax pinned (fun π =>
      !(synFalsified fixed π T₁) && evG fixed G π) := by
  have hq1 : ∀ b j, 0 ≤ q b j ∧ q b j ≤ 1 := fun b j => ⟨(hq b j).1, le_trans (hq b j).2 hqMax1⟩
  let A : (Fin M → BlockProj B) → Bool := fun π =>
    decide ((liveBlockList fixed π T₁).toFinset = Y) &&
    !(synFalsified fixed π T₁) && evG fixed G π
  let B_ev : (Fin M → BlockProj B) → Bool := fun π =>
    !(synFalsified fixed π T₁) && evG fixed G π
  -- Every `π` with `A π = true` has `(π b).alive = true` on `Y`, and maps via `shiftProj T₁ Y`
  -- into `B_ev` with `(shiftProj T₁ Y π b).alive = false` on `Y`.
  have hA_alive : ∀ π, A π = true → ∀ b ∈ Y, (π b).alive = true := by
    intro π hA b hb
    simp only [A, Bool.and_eq_true, decide_eq_true_eq] at hA
    have hmem : b ∈ (liveBlockList fixed π T₁).toFinset := by rw [hA.1.1]; exact hb
    rw [List.mem_toFinset] at hmem
    unfold liveBlockList at hmem
    rw [List.mem_dedup, List.mem_map] at hmem
    rcases hmem with ⟨l, hlf, hlb⟩
    rcases List.mem_filter.mp hlf with ⟨_, hnone⟩
    simp only [beq_iff_eq] at hnone
    rcases l with ⟨b', j', pos'⟩
    dsimp only at hlb
    subst hlb
    unfold synLitEval at hnone
    cases hal : (π b').alive with
    | true => rfl
    | false => simp [hal] at hnone
  have hA_maps : ∀ π, A π = true → B_ev (shiftProj T₁ Y π) = true := by
    intro π hA
    have hal := hA_alive π hA
    simp only [A, Bool.and_eq_true, Bool.not_eq_true'] at hA
    simp only [B_ev, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨not_synFalsified_shiftProj fixed T₁ hT₁.2 Y π hal hA.1.2, ?_⟩
    unfold evG at hA ⊢
    rw [List.all_eq_true] at hA ⊢
    intro T hT
    exact synFalsified_shiftProj fixed T₁ Y π hfixY hal T (hA.2 T hT)
  -- Group `∑_{π ∈ A} w(π)` by image `π' = shiftProj T₁ Y π`.
  let okImg : (Fin M → BlockProj B) → Prop := fun π' =>
    B_ev π' = true ∧ ∀ b ∈ Y, (π' b).alive = false ∧ ∀ j ∈ negCoords T₁ b, (π' b).vec j = false
  have hgroup : pinnedProb q lam alpha qMax pinned A ≤
      ∑ π' : Fin M → BlockProj B,
        if okImg π' then
          ∑ π : Fin M → BlockProj B,
            (if shiftProj T₁ Y π = π' ∧ ∀ b ∈ Y, (π b).alive = true then
              pinnedProjWeight q lam alpha qMax pinned π else 0)
        else 0 := by
    unfold pinnedProb
    have hmove : ∀ π' : Fin M → BlockProj B,
        (if okImg π' then
          ∑ π : Fin M → BlockProj B,
            (if shiftProj T₁ Y π = π' ∧ ∀ b ∈ Y, (π b).alive = true then
              pinnedProjWeight q lam alpha qMax pinned π else 0)
        else 0) =
        ∑ π : Fin M → BlockProj B,
          (if shiftProj T₁ Y π = π' ∧ okImg π' ∧ ∀ b ∈ Y, (π b).alive = true then
            pinnedProjWeight q lam alpha qMax pinned π else 0) := by
      intro π'
      by_cases hc : okImg π'
      · simp only [hc, ↓reduceIte, true_and]
      · simp only [hc, ↓reduceIte, false_and, and_false, Finset.sum_const_zero]
    simp_rw [hmove]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro π _
    rw [Finset.sum_eq_single (shiftProj T₁ Y π)]
    · by_cases hA : A π = true
      · have hB := hA_maps π hA
        have hal := hA_alive π hA
        have hok : okImg (shiftProj T₁ Y π) :=
          ⟨hB, fun b hb => by
            dsimp only [shiftProj]
            simp only [hb, ↓reduceIte]
            exact ⟨trivial, fun j hj => by simp only [hj, ↓reduceIte]⟩⟩
        have ht : shiftProj T₁ Y π = shiftProj T₁ Y π ∧
            okImg (shiftProj T₁ Y π) ∧ ∀ b ∈ Y, (π b).alive = true := ⟨rfl, hok, hal⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd hA h),
            ite_eq_left_iff.mpr (fun h => absurd ht h)]
      · have hAf : A π = false := Bool.eq_false_iff.mpr hA
        simp only [hAf, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact pinnedProjWeight_nonneg hq1 (le_of_lt hlam0) (by linarith) (le_of_lt ha0) ha1 pinned π
        · exact le_rfl
    · intro π' _ hne
      have hne' : shiftProj T₁ Y π ≠ π' := fun h => hne h.symm
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Bound each fiber `∑_{shiftProj π = π', alive on Y} w(π) ≤ (8 * lam / alpha)^Y.card * w(π')`.
  have hfiber_bound : ∀ π' : Fin M → BlockProj B,
      (∀ b ∈ Y, (π' b).alive = false ∧ ∀ j ∈ negCoords T₁ b, (π' b).vec j = false) →
      (∑ π : Fin M → BlockProj B,
        (if shiftProj T₁ Y π = π' ∧ ∀ b ∈ Y, (π b).alive = true then
          pinnedProjWeight q lam alpha qMax pinned π else 0)) ≤
      (8 * lam / alpha) ^ Y.card * pinnedProjWeight q lam alpha qMax pinned π' := by
    intro π' hπ'
    let factor : Fin M → BlockProj B → ℚ := fun b pb =>
      if b ∈ Y then
        if pb.alive = true ∧ ∀ j ∉ negCoords T₁ b, pb.vec j = (π' b).vec j then
          hybridBlockProjWeight (q b) lam alpha qMax pb
        else 0
      else
        if pb = π' b then
          match pinned b with
          | some p0 => if pb = p0 then 1 else 0
          | none => hybridBlockProjWeight (q b) lam alpha qMax pb
        else 0
    have hprod_eq : ∀ π : Fin M → BlockProj B,
        (if shiftProj T₁ Y π = π' ∧ ∀ b ∈ Y, (π b).alive = true then
          pinnedProjWeight q lam alpha qMax pinned π else 0) =
        ∏ b : Fin M, factor b (π b) := by
      intro π
      have hcond : (shiftProj T₁ Y π = π' ∧ ∀ b ∈ Y, (π b).alive = true) ↔
          ∀ b : Fin M, if b ∈ Y then
            ((π b).alive = true ∧ ∀ j ∉ negCoords T₁ b, (π b).vec j = (π' b).vec j)
          else π b = π' b := by
        constructor
        · rintro ⟨hsh, hal⟩ b
          have hshb := congrFun hsh b
          by_cases hb : b ∈ Y
          · simp only [hb, ↓reduceIte]
            refine ⟨hal b hb, ?_⟩
            intro j hj
            have hvj := congrFun (congrArg BlockProj.vec hshb) j
            simpa [shiftProj, hb, hj] using hvj
          · simp only [hb, ↓reduceIte]
            simpa [shiftProj, hb] using hshb
        · intro hall
          constructor
          · funext b
            have hb_spec := hall b
            by_cases hb : b ∈ Y
            · simp only [hb, ↓reduceIte] at hb_spec
              cases hπ'b : π' b with
              | mk al' vec' =>
                have hal' : al' = false := by
                  have := (hπ' b hb).1; rw [hπ'b] at this; exact this
                subst hal'
                simp only [shiftProj, hb, ↓reduceIte]
                congr 1
                funext j
                by_cases hj : j ∈ negCoords T₁ b
                · have h0 := (hπ' b hb).2 j hj; rw [hπ'b] at h0
                  simp only [hj, ↓reduceIte]; exact h0.symm
                · have hv := hb_spec.2 j hj; rw [hπ'b] at hv
                  simp only [hj, ↓reduceIte]; exact hv
            · simp only [hb, ↓reduceIte] at hb_spec
              simp [shiftProj, hb, hb_spec]
          · intro b hb
            have hb_spec := hall b
            simp only [hb, ↓reduceIte] at hb_spec
            exact hb_spec.1
      by_cases hc : shiftProj T₁ Y π = π' ∧ ∀ b ∈ Y, (π b).alive = true
      · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
        unfold pinnedProjWeight
        apply Finset.prod_congr rfl
        intro b _
        have hb_spec := hcond.mp hc b
        dsimp only [factor]
        by_cases hb : b ∈ Y
        · simp only [hb, ↓reduceIte] at hb_spec ⊢
          rw [hunpinY b hb, ite_eq_left_iff.mpr (fun h => absurd hb_spec h)]
        · simp only [hb, ↓reduceIte] at hb_spec ⊢
          rw [ite_eq_left_iff.mpr (fun h => absurd hb_spec h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
        have hnot := mt hcond.mpr hc
        push Not at hnot
        rcases hnot with ⟨b, hb_bad⟩
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ b)
        dsimp only [factor]
        by_cases hb : b ∈ Y
        · simp only [hb, ↓reduceIte] at hb_bad ⊢; simp [hb_bad]
        · simp only [hb, ↓reduceIte] at hb_bad ⊢; simp [hb_bad]
    simp_rw [hprod_eq, ← Fintype.prod_sum]
    rw [← Finset.prod_mul_prod_compl Y]
    unfold pinnedProjWeight
    rw [← Finset.prod_mul_prod_compl Y]
    have hcompl : ∏ b ∈ Yᶜ, ∑ pb : BlockProj B, factor b pb =
        ∏ b ∈ Yᶜ, match pinned b with
          | some p0 => if π' b = p0 then 1 else 0
          | none => hybridBlockProjWeight (q b) lam alpha qMax (π' b) := by
      apply Finset.prod_congr rfl
      intro b hb
      have hnb : b ∉ Y := Finset.mem_compl.mp hb
      dsimp only [factor]
      simp only [hnb, ↓reduceIte]
      rw [Finset.sum_ite_eq' Finset.univ (π' b)]
      simp
    have hYprod : ∏ b ∈ Y, ∑ pb : BlockProj B, factor b pb ≤
        ∏ b ∈ Y, ((8 * lam / alpha) *
          match pinned b with
          | some p0 => if π' b = p0 then 1 else 0
          | none => hybridBlockProjWeight (q b) lam alpha qMax (π' b)) := by
      apply rat_prod_le_prod
      · intro b hb
        apply Finset.sum_nonneg
        intro pb _
        dsimp only [factor]
        simp only [hb, ↓reduceIte]
        split_ifs
        · exact hybridBlockProjWeight_nonneg (hq1 b) (le_of_lt hlam0) (by linarith)
            (le_of_lt ha0) ha1 pb
        · exact le_rfl
      · intro b hb
        rw [hunpinY b hb]
        dsimp only [factor]
        simp only [hb, ↓reduceIte]
        rw [sum_blockProj_eq]
        simp only [Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero, zero_add,
          true_and]
        have hπ'b : π' b = ⟨false, (π' b).vec⟩ := by
          cases h : π' b with
          | mk al v =>
            have hal : al = false := by have := (hπ' b hb).1; rw [h] at this; exact this
            subst hal; rfl
        rw [hπ'b]
        exact single_block_ratio_le (hq b) hqMax0 hqMax1 hkq hlam0 hlam1 ha0 ha1
          (negCoords T₁ b) (le_trans (negCoords_card_le T₁ b) hT₁.1)
          (π' b).vec (hπ' b hb).2
    rw [hcompl]
    have hcompl_nonneg : 0 ≤ ∏ b ∈ Yᶜ, match pinned b with
        | some p0 => if π' b = p0 then 1 else 0
        | none => hybridBlockProjWeight (q b) lam alpha qMax (π' b) := by
      apply Finset.prod_nonneg
      intro b _
      cases hpb : pinned b with
      | some p0 => dsimp only; split_ifs <;> norm_num
      | none =>
        exact hybridBlockProjWeight_nonneg (hq1 b) (le_of_lt hlam0) (by linarith)
          (le_of_lt ha0) ha1 (π' b)
    have hYsimp : ∏ b ∈ Y, ((8 * lam / alpha) *
        match pinned b with
        | some p0 => if π' b = p0 then 1 else 0
        | none => hybridBlockProjWeight (q b) lam alpha qMax (π' b)) =
        (8 * lam / alpha) ^ Y.card *
        ∏ b ∈ Y, match pinned b with
        | some p0 => if π' b = p0 then 1 else 0
        | none => hybridBlockProjWeight (q b) lam alpha qMax (π' b) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hYsimp] at hYprod
    have hmul := mul_le_mul_of_nonneg_right hYprod hcompl_nonneg
    linarith
  -- Combine `hgroup` and `hfiber_bound`.
  calc pinnedProb q lam alpha qMax pinned A
      ≤ ∑ π' : Fin M → BlockProj B,
          if okImg π' then
            ∑ π : Fin M → BlockProj B,
              (if shiftProj T₁ Y π = π' ∧ ∀ b ∈ Y, (π b).alive = true then
                pinnedProjWeight q lam alpha qMax pinned π else 0)
          else 0 := hgroup
    _ ≤ ∑ π' : Fin M → BlockProj B,
          if B_ev π' then
            (8 * lam / alpha) ^ Y.card * pinnedProjWeight q lam alpha qMax pinned π'
          else 0 := by
        apply Finset.sum_le_sum
        intro π' _
        by_cases hok : okImg π'
        · simp only [hok, hok.1, ↓reduceIte]
          exact hfiber_bound π' hok.2
        · simp only [hok, ↓reduceIte]
          split_ifs
          · exact mul_nonneg (pow_nonneg (div_nonneg (by linarith) (le_of_lt ha0)) _)
              (pinnedProjWeight_nonneg hq1 (le_of_lt hlam0) (by linarith) (le_of_lt ha0) ha1 pinned π')
          · exact le_rfl
    _ = (8 * lam / alpha) ^ Y.card * pinnedProb q lam alpha qMax pinned B_ev := by
        unfold pinnedProb
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro π' _
        split_ifs <;> ring

/-- Filter a conditioning list `G` given a concrete realization `π_Y : Y → BlockProj B` on an
unfixed subset `Y`: drop terms already syntactically falsified by some `Y`-literal, and strip
all `Y`-literals from the remaining terms. -/
def filterG {M B : ℕ} (Y : Finset (Fin M)) (π_Y : Y → BlockProj B)
    (G : List (SplitTerm M B)) : List (SplitTerm M B) :=
  G.filterMap (fun T =>
    if T.any (fun l =>
        if hb : l.1 ∈ Y then
          let pb := π_Y ⟨l.1, hb⟩
          if pb.alive then
            if pb.vec l.2.1 then false else l.2.2
          else
            (if l.2.2 then pb.vec l.2.1 else !(pb.vec l.2.1)) == false
        else false) then
      none
    else
      some (T.filter (fun l => decide (l.1 ∉ Y))))

/-- Exact equivalence between `evG fixed G π` and `evG (fixUpdate fixed Y β) (filterG Y π_Y G) π`
for every `π` agreeing with `π_Y` on `Y` (where `fixed b = none` on `Y`). -/
theorem evG_filterG_iff {M B : ℕ} (fixed : Fin M → Option Bool) (Y : Finset (Fin M))
    (hfixY : ∀ b ∈ Y, fixed b = none) (π_Y : Y → BlockProj B) (β : Y → Bool)
    (G : List (SplitTerm M B)) (π : Fin M → BlockProj B)
    (hπY : ∀ (b : Y), π b.1 = π_Y b) :
    evG (fixUpdate fixed Y β) (filterG Y π_Y G) π = evG fixed G π := by
  -- Helper: for `l` with `l.1 ∈ Y`, the literal falsification test matches `synLitEval fixed π l == some false`.
  have hlitY : ∀ (l : SplitLit M B) (hb : l.1 ∈ Y),
      (let pb := π_Y ⟨l.1, hb⟩
       if pb.alive then
         if pb.vec l.2.1 then false else l.2.2
       else
         (if l.2.2 then pb.vec l.2.1 else !(pb.vec l.2.1)) == false) =
      (synLitEval fixed π l == some false) := by
    intro ⟨b, j, pos⟩ hb
    dsimp only
    have hpb : π_Y ⟨b, hb⟩ = π b := (hπY ⟨b, hb⟩).symm
    rw [hpb]
    unfold synLitEval
    dsimp only
    rw [hfixY b hb]
    cases (π b).alive <;> cases (π b).vec j <;> cases pos <;> simp
  -- Helper: for `l` with `l.1 ∉ Y`, `synLitEval (fixUpdate fixed Y β) π l = synLitEval fixed π l`.
  have hlitNotY : ∀ (l : SplitLit M B), l.1 ∉ Y →
      synLitEval (fixUpdate fixed Y β) π l = synLitEval fixed π l := by
    intro ⟨b, j, pos⟩ hnb
    unfold synLitEval fixUpdate
    simp [hnb]
  induction G with
  | nil => rfl
  | cons T rest ih =>
    unfold evG filterG at ih ⊢
    simp only [List.filterMap_cons, List.all_cons]
    by_cases hYfal : T.any (fun l =>
        if hb : l.1 ∈ Y then
          let pb := π_Y ⟨l.1, hb⟩
          if pb.alive then
            if pb.vec l.2.1 then false else l.2.2
          else
            (if l.2.2 then pb.vec l.2.1 else !(pb.vec l.2.1)) == false
        else false) = true
    · simp only [hYfal, ↓reduceIte]
      have hTfal : synFalsified fixed π T = true := by
        rw [List.any_eq_true] at hYfal
        rcases hYfal with ⟨l, hlmem, hlval⟩
        by_cases hb : l.1 ∈ Y
        · simp only [hb, ↓reduceDIte] at hlval
          rw [hlitY l hb] at hlval
          unfold synFalsified
          rw [List.any_eq_true]
          exact ⟨l, hlmem, hlval⟩
        · simp [hb] at hlval
      simp only [hTfal, Bool.true_and]
      exact ih
    · have hYff : T.any (fun l =>
          if hb : l.1 ∈ Y then
            let pb := π_Y ⟨l.1, hb⟩
            if pb.alive then
              if pb.vec l.2.1 then false else l.2.2
            else
              (if l.2.2 then pb.vec l.2.1 else !(pb.vec l.2.1)) == false
          else false) = false := Bool.eq_false_iff.mpr hYfal
      simp only [hYff, Bool.false_eq_true, ↓reduceIte, List.all_cons, ih]
      congr 1
      -- Show `synFalsified (fixUpdate fixed Y β) π (T.filter (·.1 ∉ Y)) = synFalsified fixed π T`.
      unfold synFalsified
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨l, ⟨hlmem, hnb⟩, hleq⟩
        rw [hlitNotY l hnb] at hleq
        exact ⟨l, hlmem, hleq⟩
      · rintro ⟨l, hlmem, hleq⟩
        by_cases hb : l.1 ∈ Y
        · exfalso
          apply hYfal
          rw [List.any_eq_true]
          refine ⟨l, hlmem, ?_⟩
          simp only [hb, ↓reduceDIte]
          rw [hlitY l hb]
          exact hleq
        · refine ⟨l, ⟨hlmem, hb⟩, ?_⟩
          rw [hlitNotY l hb]
          exact hleq

/-- **Main Inductive Projection Switching Lemma:**
For every normalized width-`k` `SplitDNF F`, depth threshold `t`, partial assignment `fixed`,
pinned blocks `pinned` (with `pinned b ≠ none → fixed b ≠ none`), and conditioning list `G`:
`pinnedProb (depth (scdt F fixed π) ≥ t ∧ evG fixed G π) ≤ (32 * lam * k / alpha)^t * pinnedProb (evG fixed G)`. -/
theorem projection_switching_ind {M B : ℕ} {q : Fin M → Fin B → ℚ} {lam alpha qMax : ℚ} {k : ℕ}
    (hq : ∀ b j, 0 ≤ q b j ∧ q b j ≤ qMax) (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1)
    (hkq : (k : ℚ) * qMax ≤ 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (ha0 : 0 < alpha) (ha1 : alpha ≤ 1) :
    ∀ (F : SplitDNF M B), IsNormWidthDNF k F →
      ∀ (t : ℕ) (fixed : Fin M → Option Bool) (pinned : Fin M → Option (BlockProj B))
        (_hdom : ∀ b, pinned b ≠ none → fixed b ≠ none)
        (G : List (SplitTerm M B)),
        pinnedProb q lam alpha qMax pinned
          (fun π => decide (t ≤ (scdt F fixed π).depth) && evG fixed G π) ≤
        (32 * lam * (k : ℚ) / alpha) ^ t *
          pinnedProb q lam alpha qMax pinned (evG fixed G) := by
  have hq1 : ∀ b j, 0 ≤ q b j ∧ q b j ≤ 1 := fun b j => ⟨(hq b j).1, le_trans (hq b j).2 hqMax1⟩
  let η : ℚ := 8 * lam / alpha
  have hη_nonneg : 0 ≤ η := div_nonneg (by linarith) (le_of_lt ha0)
  have hγ_eq : 32 * lam * (k : ℚ) / alpha = 4 * η * (k : ℚ) := by dsimp only [η]; ring
  intro F
  induction F with
  | nil =>
    intro _ t fixed pinned _ G
    cases t with
    | zero =>
      simp only [pow_zero, one_mul, Nat.zero_le, decide_true, Bool.true_and]
      exact le_rfl
    | succ t' =>
      have hzero : pinnedProb q lam alpha qMax pinned
          (fun π => decide (t' + 1 ≤ (scdt ([] : SplitDNF M B) fixed π).depth) && evG fixed G π) = 0 := by
        unfold pinnedProb scdt BoolDT.depth
        simp
      rw [hzero]
      exact mul_nonneg (pow_nonneg (div_nonneg (by positivity) (le_of_lt ha0)) _)
        (pinnedProb_nonneg hq1 (le_of_lt hlam0) (by linarith) (le_of_lt ha0) ha1 pinned _)
  | cons T₁ F' ih =>
    intro hF t fixed pinned hdom G
    have hT₁ : IsNormWidthTerm k T₁ := hF T₁ (List.mem_cons_self)
    have hF' : IsNormWidthDNF k F' := fun T hT => hF T (List.mem_cons_of_mem _ hT)
    -- If `t = 0`, trivial!
    cases t with
    | zero =>
      simp only [pow_zero, one_mul, Nat.zero_le, decide_true, Bool.true_and]
      exact le_rfl
    | succ t' =>
      set t := t' + 1
      -- If `4 * η * k ≥ 1`, then `(4 * η * k)^t ≥ 1`, so trivial!
      by_cases hsmall : 4 * η * (k : ℚ) ≤ 1
      · -- Split by `synFalsified fixed π T₁`.
        rw [pinnedProb_split q lam alpha qMax pinned _ (fun π => synFalsified fixed π T₁)]
        rw [pinnedProb_split q lam alpha qMax pinned (evG fixed G) (fun π => synFalsified fixed π T₁)]
        rw [mul_add]
        apply add_le_add
        · -- Subcase A: `synFalsified fixed π T₁ = true` -> IH on `(F', t, fixed, pinned, T₁ :: G)`.
          have hAeq : pinnedProb q lam alpha qMax pinned
              (fun π => (decide (t ≤ (scdt (T₁ :: F') fixed π).depth) && evG fixed G π) &&
                synFalsified fixed π T₁) =
              pinnedProb q lam alpha qMax pinned
                (fun π => decide (t ≤ (scdt F' fixed π).depth) && evG fixed (T₁ :: G) π) := by
            unfold pinnedProb
            apply Finset.sum_congr rfl
            intro π _
            by_cases hf : synFalsified fixed π T₁ = true
            · simp [scdt, evG, hf]
            · have hff : synFalsified fixed π T₁ = false := Bool.eq_false_iff.mpr hf
              simp [evG, hff]
          have hGeq : pinnedProb q lam alpha qMax pinned
              (fun π => evG fixed G π && synFalsified fixed π T₁) =
              pinnedProb q lam alpha qMax pinned (evG fixed (T₁ :: G)) := by
            unfold pinnedProb
            apply Finset.sum_congr rfl
            intro π _
            simp [evG, Bool.and_comm]
          rw [hAeq, hGeq]
          exact ih hF' t fixed pinned hdom (T₁ :: G)
        · -- Subcase B: `synFalsified fixed π T₁ = false`.
          -- Every surviving `π` with `depth ≥ t ≥ 1` has `¬synSatisfied`, hence nonempty
          -- `Y = (liveBlockList fixed π T₁).toFinset ⊆ termBlocks T₁` with `fixed b = none` on `Y`.
          let S : Finset (Fin M) := (termBlocks T₁).filter (fun b => fixed b == none)
          have hS_card : S.card ≤ k :=
            le_trans (Finset.card_filter_le _ _) (le_trans (termBlocks_card_le T₁) hT₁.1)
          have hS_fix : ∀ b ∈ S, fixed b = none := by
            intro b hb
            have := (Finset.mem_filter.mp hb).2
            simpa using this
          have hS_unpin : ∀ b ∈ S, pinned b = none := by
            intro b hb
            by_contra hne
            exact hdom b hne (hS_fix b hb)
          -- Union bound over nonempty `Y ⊆ S`.
          have hunionY : pinnedProb q lam alpha qMax pinned
              (fun π => (decide (t ≤ (scdt (T₁ :: F') fixed π).depth) && evG fixed G π) &&
                !(synFalsified fixed π T₁)) ≤
              ∑ Y ∈ S.powerset.filter (fun Y => Y.Nonempty),
                pinnedProb q lam alpha qMax pinned
                  (fun π => decide (t ≤ (scdt (T₁ :: F') fixed π).depth) &&
                    decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                    !(synFalsified fixed π T₁) && evG fixed G π) := by
            unfold pinnedProb
            rw [Finset.sum_comm]
            apply Finset.sum_le_sum
            intro π _
            by_cases hE : ((decide (t ≤ (scdt (T₁ :: F') fixed π).depth) && evG fixed G π) &&
                !(synFalsified fixed π T₁)) = true
            · simp only [hE, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hE
              rcases hE with ⟨⟨hdep, hG⟩, hnf⟩
              have hns : synSatisfied fixed π T₁ = false := by
                by_contra hsat
                have hst := Bool.eq_true_of_not_eq_false hsat
                have h0 : (scdt (T₁ :: F') fixed π).depth = 0 := by
                  simp [scdt, hnf, hst, BoolDT.depth]
                omega
              let Y0 := (liveBlockList fixed π T₁).toFinset
              have hY0_sub : Y0 ⊆ S := by
                intro b hb
                rw [List.mem_toFinset] at hb
                unfold liveBlockList at hb
                rw [List.mem_dedup, List.mem_map] at hb
                rcases hb with ⟨l, hlf, rfl⟩
                rcases List.mem_filter.mp hlf with ⟨hlmem, hnone⟩
                simp only [beq_iff_eq] at hnone
                rw [Finset.mem_filter]
                refine ⟨?_, ?_⟩
                · unfold termBlocks; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hlmem, rfl⟩)
                · rcases l with ⟨b, j, pos⟩
                  unfold synLitEval at hnone
                  dsimp only at hnone
                  cases hal : (π b).alive with
                  | false => simp [hal] at hnone
                  | true =>
                    simp only [hal, ↓reduceIte] at hnone
                    cases hv : (π b).vec j with
                    | false => simp [hv] at hnone
                    | true =>
                      simp only [hv, ↓reduceIte] at hnone
                      cases hfb : fixed b with
                      | none => simp
                      | some val => simp [hfb] at hnone
              have hY0_ne : Y0.Nonempty := by
                unfold synSatisfied at hns
                rw [List.all_eq_false] at hns
                rcases hns with ⟨l, hlmem, hlne⟩
                have hlnotfalse : synLitEval fixed π l ≠ some false := by
                  unfold synFalsified at hnf
                  have := List.any_eq_false.mp hnf l hlmem
                  simpa using this
                have hlnone : synLitEval fixed π l = none := by
                  cases h0 : synLitEval fixed π l with
                  | none => rfl
                  | some b =>
                    cases b
                    · exact absurd h0 hlnotfalse
                    · simp [h0] at hlne
                refine ⟨l.1, List.mem_toFinset.mpr ?_⟩
                unfold liveBlockList
                rw [List.mem_dedup, List.mem_map]
                exact ⟨l, List.mem_filter.mpr ⟨hlmem, by simp [hlnone]⟩, rfl⟩
              have hY0_mem : Y0 ∈ S.powerset.filter (fun Y => Y.Nonempty) :=
                Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY0_sub, hY0_ne⟩
              have hle := Finset.single_le_sum
                (f := fun Y => if (decide (t ≤ (scdt (T₁ :: F') fixed π).depth) &&
                    decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                    !(synFalsified fixed π T₁) && evG fixed G π) = true then
                    pinnedProjWeight q lam alpha qMax pinned π else 0)
                (fun Y _ => by
                  split_ifs
                  · exact pinnedProjWeight_nonneg hq1 (le_of_lt hlam0) (by linarith)
                      (le_of_lt ha0) ha1 pinned π
                  · exact le_rfl)
                hY0_mem
              simpa [hdep, hnf, hG, Y0] using hle
            · have hEf : ((decide (t ≤ (scdt (T₁ :: F') fixed π).depth) && evG fixed G π) &&
                  !(synFalsified fixed π T₁)) = false := Bool.eq_false_iff.mpr hE
              simp only [hEf, Bool.false_eq_true, ↓reduceIte]
              apply Finset.sum_nonneg
              intro Y _
              split_ifs
              · exact pinnedProjWeight_nonneg hq1 (le_of_lt hlam0) (by linarith)
                  (le_of_lt ha0) ha1 pinned π
              · exact le_rfl
          -- Bound each term `Y ∈ S.powerset.filter Nonempty`.
          have hY_bound : ∀ Y ∈ S.powerset.filter (fun Y => Y.Nonempty),
              pinnedProb q lam alpha qMax pinned
                (fun π => decide (t ≤ (scdt (T₁ :: F') fixed π).depth) &&
                  decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                  !(synFalsified fixed π T₁) && evG fixed G π) ≤
              (2 * η) ^ Y.card * (4 * η * (k : ℚ)) ^ (t - Y.card) *
                pinnedProb q lam alpha qMax pinned
                  (fun π => evG fixed G π && !(synFalsified fixed π T₁)) := by
            intro Y hYmem
            rcases Finset.mem_filter.mp hYmem with ⟨hYpow, hYne⟩
            have hYsub : Y ⊆ S := Finset.mem_powerset.mp hYpow
            have hfixY : ∀ b ∈ Y, fixed b = none := fun b hb => hS_fix b (hYsub hb)
            have hunpinY : ∀ b ∈ Y, pinned b = none := fun b hb => hS_unpin b (hYsub hb)
            -- Case split: `Y.card ≥ t` vs `Y.card < t`.
            by_cases hge : t ≤ Y.card
            · -- When `Y.card ≥ t`, `t - Y.card = 0`, no union bound over `β` needed!
              have hsub0 : t - Y.card = 0 := Nat.sub_eq_zero_of_le hge
              rw [hsub0, pow_zero, mul_one]
              have hdrop : pinnedProb q lam alpha qMax pinned
                  (fun π => decide (t ≤ (scdt (T₁ :: F') fixed π).depth) &&
                    decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                    !(synFalsified fixed π T₁) && evG fixed G π) ≤
                  pinnedProb q lam alpha qMax pinned
                    (fun π => decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                      !(synFalsified fixed π T₁) && evG fixed G π) := by
                apply pinnedProb_mono hq1 (le_of_lt hlam0) (by linarith) (le_of_lt ha0) ha1 pinned
                intro π h
                simp only [Bool.and_eq_true] at h ⊢
                exact ⟨⟨h.1.1.2, h.1.2⟩, h.2⟩
              have hinj := multi_block_injection_le hq hqMax0 hqMax1 hkq hlam0 hlam1 ha0 ha1
                fixed pinned G T₁ hT₁ Y hfixY hunpinY
              have hcomm : pinnedProb q lam alpha qMax pinned
                  (fun π => !(synFalsified fixed π T₁) && evG fixed G π) =
                  pinnedProb q lam alpha qMax pinned
                  (fun π => evG fixed G π && !(synFalsified fixed π T₁)) := by
                unfold pinnedProb; apply Finset.sum_congr rfl; intro π _; simp [Bool.and_comm]
              rw [hcomm] at hinj
              have hpow : η ^ Y.card ≤ (2 * η) ^ Y.card :=
                pow_le_pow_left₀ hη_nonneg (by linarith) Y.card
              have hpnn := pinnedProb_nonneg (qMax := qMax) hq1 (le_of_lt hlam0) (by linarith)
                (le_of_lt ha0) ha1 pinned (fun π => evG fixed G π && !(synFalsified fixed π T₁))
              exact le_trans hdrop (le_trans hinj (mul_le_mul_of_nonneg_right hpow hpnn))
            · -- Main case `Y.card < t`: union bound over `β : Y → Bool` (`2 ^ Y.card` terms),
              -- disintegrate on `π_Y`, apply IH on `F'` at depth `t - Y.card`, then apply injection!
              have hβ_union : pinnedProb q lam alpha qMax pinned
                  (fun π => decide (t ≤ (scdt (T₁ :: F') fixed π).depth) &&
                    decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                    !(synFalsified fixed π T₁) && evG fixed G π) ≤
                  ∑ β : Y → Bool, pinnedProb q lam alpha qMax pinned
                    (fun π => decide (t - Y.card ≤ (scdt F' (fixUpdate fixed Y β) π).depth) &&
                      decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                      !(synFalsified fixed π T₁) && evG fixed G π) := by
                unfold pinnedProb
                rw [Finset.sum_comm]
                apply Finset.sum_le_sum
                intro π _
                by_cases hE : (decide (t ≤ (scdt (T₁ :: F') fixed π).depth) &&
                    decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                    !(synFalsified fixed π T₁) && evG fixed G π) = true
                · simp only [hE, ↓reduceIte]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hE
                  rcases hE with ⟨⟨⟨hdep, hlive⟩, hnf⟩, hG⟩
                  have hns : synSatisfied fixed π T₁ = false := by
                    by_contra hsat
                    have hst := Bool.eq_true_of_not_eq_false hsat
                    have h0 : (scdt (T₁ :: F') fixed π).depth = 0 := by
                      simp [scdt, hnf, hst, BoolDT.depth]
                    omega
                  have hscdt : scdt (T₁ :: F') fixed π =
                      branchBlocks (liveBlockList fixed π T₁) fixed (fun fixed' =>
                        if synSatisfied fixed' π T₁ then BoolDT.leaf true else scdt F' fixed' π) := by
                    simp [scdt, hnf, hns]
                  rw [hscdt] at hdep
                  have hnd_live : (liveBlockList fixed π T₁).Nodup := List.nodup_dedup _
                  rcases branchBlocks_depth_exists (liveBlockList fixed π T₁) hnd_live fixed _ t hdep
                    with ⟨β0, hβ0⟩
                  -- Transport `β0` along `hlive : (liveBlockList fixed π T₁).toFinset = Y`.
                  let β : Y → Bool := fun x => β0 ⟨x.1, hlive.symm ▸ x.2⟩
                  have hfix_eq : fixUpdate fixed (liveBlockList fixed π T₁).toFinset β0 =
                      fixUpdate fixed Y β := by
                    funext x; unfold fixUpdate
                    by_cases hx : x ∈ Y
                    · have hx' : x ∈ (liveBlockList fixed π T₁).toFinset := hlive.symm ▸ hx
                      simp [hx, hx', β]
                    · have hx' : x ∉ (liveBlockList fixed π T₁).toFinset := by rwa [hlive]
                      simp [hx, hx']
                  rw [hfix_eq, hlive] at hβ0
                  have hdepF' : t - Y.card ≤ (scdt F' (fixUpdate fixed Y β) π).depth := by
                    by_cases hsat' : synSatisfied (fixUpdate fixed Y β) π T₁ = true
                    · simp only [hsat', ↓reduceIte, BoolDT.depth] at hβ0
                      omega
                    · simpa [hsat'] using hβ0
                  have hle := Finset.single_le_sum
                    (f := fun β1 : Y → Bool =>
                      if (decide (t - Y.card ≤ (scdt F' (fixUpdate fixed Y β1) π).depth) &&
                          decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                          !(synFalsified fixed π T₁) && evG fixed G π) = true then
                        pinnedProjWeight q lam alpha qMax pinned π else 0)
                    (fun _ _ => by
                      split_ifs
                      · exact pinnedProjWeight_nonneg hq1 (le_of_lt hlam0) (by linarith)
                          (le_of_lt ha0) ha1 pinned π
                      · exact le_rfl)
                    (Finset.mem_univ β)
                  simpa [hdepF', hlive, hnf, hG] using hle
                · have hEf := Bool.eq_false_iff.mpr hE
                  simp only [hEf, Bool.false_eq_true, ↓reduceIte]
                  apply Finset.sum_nonneg
                  intro _ _
                  split_ifs
                  · exact pinnedProjWeight_nonneg hq1 (le_of_lt hlam0) (by linarith)
                      (le_of_lt ha0) ha1 pinned π
                  · exact le_rfl
              -- For each fixed `β : Y → Bool`, disintegrate on `π_Y` and apply IH on `F'`!
              have hβ_single : ∀ β : Y → Bool,
                  pinnedProb q lam alpha qMax pinned
                    (fun π => decide (t - Y.card ≤ (scdt F' (fixUpdate fixed Y β) π).depth) &&
                      decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                      !(synFalsified fixed π T₁) && evG fixed G π) ≤
                  (4 * η * (k : ℚ)) ^ (t - Y.card) *
                  pinnedProb q lam alpha qMax pinned
                    (fun π => decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                      !(synFalsified fixed π T₁) && evG fixed G π) := by
                intro β
                rw [pinnedProb_disintegrate q lam alpha qMax pinned Y hunpinY]
                rw [pinnedProb_disintegrate q lam alpha qMax pinned Y hunpinY]
                rw [Finset.mul_sum]
                apply Finset.sum_le_sum
                intro π_Y _
                rw [← mul_assoc, mul_comm ((4 * η * (k : ℚ)) ^ (t - Y.card)), mul_assoc]
                apply mul_le_mul_of_nonneg_left
                · -- Check whether `π_Y` is compatible with `liveBlocks = Y ∧ ¬synFalsified T₁`.
                  let goodY : Bool :=
                    @decide (∀ b : Y, (π_Y b).alive = true ∧
                      (∀ l ∈ T₁, l.1 = b.1 → l.2.2 = true → (π_Y b).vec l.2.1 = true) ∧
                      (∃ l ∈ T₁, l.1 = b.1 ∧ (π_Y b).vec l.2.1 = true)) (Classical.propDecidable _)
                  -- For any `π` in the support of `pinUpdate pinned Y π_Y` (i.e. `∀ b : Y, π b.1 = π_Y b`),
                  -- `(liveBlocks = Y ∧ ¬synFalsified T₁)` holds iff `goodY = true` AND every
                  -- non-`Y` literal `l ∈ T₁` has `synLitEval fixed π l = some true`!
                  let T₁_out : List (SplitTerm M B) :=
                    (T₁.filter (fun l => decide (l.1 ∉ Y))).map (fun l => [(l.1, l.2.1, !l.2.2)])
                  let G_rem : List (SplitTerm M B) := filterG Y π_Y G ++ T₁_out
                  have hcompat : ∀ π : Fin M → BlockProj B,
                      (∀ b : Y, π b.1 = π_Y b) →
                      (decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                        !(synFalsified fixed π T₁) && evG fixed G π) =
                      (goodY && evG (fixUpdate fixed Y β) G_rem π) := by
                    intro π hπY
                    have hevG_eq : evG (fixUpdate fixed Y β) (filterG Y π_Y G) π = evG fixed G π :=
                      evG_filterG_iff fixed Y hfixY π_Y β G π hπY
                    have hT1_out_eq : evG (fixUpdate fixed Y β) T₁_out π =
                        (T₁.filter (fun l => decide (l.1 ∉ Y))).all
                          (fun l => synLitEval fixed π l == some true) := by
                      unfold evG T₁_out
                      rw [List.all_map]
                      apply Bool.eq_iff_iff.mpr
                      simp only [List.all_eq_true, Function.comp, synFalsified, List.any_cons,
                        List.any_nil, Bool.or_false]
                      constructor <;> intro hall l hl
                      · have h1 := hall l hl
                        rcases List.mem_filter.mp hl with ⟨_, hnb⟩
                        simp only [decide_eq_true_eq] at hnb
                        rcases l with ⟨b, j, pos⟩
                        have hnotY : synLitEval (fixUpdate fixed Y β) π (b, j, !pos) =
                            synLitEval fixed π (b, j, !pos) := by
                          unfold synLitEval fixUpdate; simp [hnb]
                        rw [hnotY, ← synLitEval_eq_some_true_iff] at h1
                        exact h1
                      · have h1 := hall l hl
                        rcases List.mem_filter.mp hl with ⟨_, hnb⟩
                        simp only [decide_eq_true_eq] at hnb
                        rcases l with ⟨b, j, pos⟩
                        have hnotY : synLitEval (fixUpdate fixed Y β) π (b, j, !pos) =
                            synLitEval fixed π (b, j, !pos) := by
                          unfold synLitEval fixUpdate; simp [hnb]
                        rw [hnotY, ← synLitEval_eq_some_true_iff]
                        exact h1
                    have hGrem : evG (fixUpdate fixed Y β) G_rem π =
                        (evG fixed G π &&
                          (T₁.filter (fun l => decide (l.1 ∉ Y))).all
                            (fun l => synLitEval fixed π l == some true)) := by
                      unfold G_rem evG
                      rw [List.all_append]
                      exact congrArg₂ (· && ·) hevG_eq hT1_out_eq
                    rw [hGrem]
                    -- Show `(liveBlocks = Y ∧ ¬synFalsified T₁) ↔ (goodY ∧ non-Y lits of T₁ are some true)`.
                    apply Bool.eq_iff_iff.mpr
                    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
                    constructor
                    · rintro ⟨⟨hlive, hnf⟩, hGtrue⟩
                      refine ⟨?_, ⟨hGtrue, ?_⟩⟩
                      · -- Prove `goodY = true`.
                        dsimp only [goodY]
                        rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
                        intro b
                        have hbm : b.1 ∈ (liveBlockList fixed π T₁).toFinset := by
                          rw [hlive]; exact b.2
                        rw [List.mem_toFinset] at hbm
                        unfold liveBlockList at hbm
                        rw [List.mem_dedup, List.mem_map] at hbm
                        rcases hbm with ⟨l0, hl0f, hl0b⟩
                        rcases List.mem_filter.mp hl0f with ⟨hl0mem, hl0none⟩
                        simp only [beq_iff_eq] at hl0none
                        have hal : (π b.1).alive = true := by
                          rcases l0 with ⟨b0, j0, p0⟩; dsimp only at hl0b; subst hl0b
                          unfold synLitEval at hl0none
                          cases h1 : (π b.1).alive
                          · simp [h1] at hl0none
                          · rfl
                        have hv0 : (π b.1).vec l0.2.1 = true := by
                          rcases l0 with ⟨b0, j0, p0⟩; dsimp only at hl0b; subst hl0b
                          unfold synLitEval at hl0none
                          simp only [hal, ↓reduceIte] at hl0none
                          cases h1 : (π b.1).vec j0
                          · simp [h1] at hl0none
                          · rfl
                        rw [← hπY b]
                        refine ⟨hal, ?_, ⟨l0, hl0mem, hl0b, hv0⟩⟩
                        intro l hlmem hlb hlpos
                        have hnotf := List.any_eq_false.mp hnf l hlmem
                        simp only [beq_iff_eq] at hnotf
                        rcases l with ⟨b1, j1, p1⟩
                        dsimp only at hlb hlpos
                        subst hlb; subst hlpos
                        unfold synLitEval at hnotf
                        simp only [hal, ↓reduceIte] at hnotf
                        cases h1 : (π b.1).vec j1
                        · simp [h1] at hnotf
                        · rfl
                      · -- Prove all non-`Y` lits of `T₁` evaluate to `some true`.
                        rw [List.all_eq_true]
                        intro l hlf
                        rcases List.mem_filter.mp hlf with ⟨hlmem, hnb⟩
                        simp only [decide_eq_true_eq] at hnb
                        have hnotf := List.any_eq_false.mp hnf l hlmem
                        have hnotnone : synLitEval fixed π l ≠ none := by
                          intro hnone
                          have hbin : l.1 ∈ (liveBlockList fixed π T₁).toFinset := by
                            rw [List.mem_toFinset]
                            unfold liveBlockList
                            rw [List.mem_dedup, List.mem_map]
                            exact ⟨l, List.mem_filter.mpr ⟨hlmem, by simp [hnone]⟩, rfl⟩
                          rw [hlive] at hbin
                          exact hnb hbin
                        simp only [beq_iff_eq] at hnotf ⊢
                        cases hval : synLitEval fixed π l with
                        | none => exact absurd hval hnotnone
                        | some r =>
                          cases r
                          · exact absurd hval hnotf
                          · rfl
                    · rintro ⟨hgood, ⟨hGtrue, hout⟩⟩
                      dsimp only [goodY] at hgood
                      rw [@decide_eq_true_iff _ (Classical.propDecidable _)] at hgood
                      rw [List.all_eq_true] at hout
                      refine ⟨⟨?_, ?_⟩, hGtrue⟩
                      · -- Prove `(liveBlockList fixed π T₁).toFinset = Y`.
                        ext b
                        rw [List.mem_toFinset]
                        unfold liveBlockList
                        rw [List.mem_dedup, List.mem_map]
                        constructor
                        · rintro ⟨l, hlf, rfl⟩
                          rcases List.mem_filter.mp hlf with ⟨hlmem, hnone⟩
                          simp only [beq_iff_eq] at hnone
                          by_contra hnb
                          have htrue := hout l (List.mem_filter.mpr ⟨hlmem, by simp [hnb]⟩)
                          simp [hnone] at htrue
                        · intro hb
                          rcases hgood ⟨b, hb⟩ with ⟨hal, _, ⟨l, hlmem, hlb, hv⟩⟩
                          rw [← hπY ⟨b, hb⟩] at hal hv
                          refine ⟨l, List.mem_filter.mpr ⟨hlmem, ?_⟩, hlb⟩
                          simp only [beq_iff_eq]
                          rcases l with ⟨b1, j1, p1⟩
                          dsimp only at hlb hv
                          subst hlb
                          unfold synLitEval
                          simp [hal, hv, hfixY b1 hb]
                      · -- Prove `synFalsified fixed π T₁ = false`.
                        unfold synFalsified
                        rw [List.any_eq_false]
                        intro l hlmem
                        simp only [beq_iff_eq]
                        by_cases hb : l.1 ∈ Y
                        · rcases hgood ⟨l.1, hb⟩ with ⟨hal, hpos_ok, _⟩
                          rw [← hπY ⟨l.1, hb⟩] at hal hpos_ok
                          rcases l with ⟨b1, j1, p1⟩
                          unfold synLitEval
                          simp only [hal, ↓reduceIte]
                          cases p1 with
                          | true =>
                            have hv := hpos_ok (b1, j1, true) hlmem rfl rfl
                            simp [hv, hfixY b1 hb]
                          | false =>
                            cases (π b1).vec j1 <;> simp [hfixY b1 hb]
                        · have htrue := hout l (List.mem_filter.mpr ⟨hlmem, by simp [hb]⟩)
                          simp only [beq_iff_eq] at htrue
                          rw [htrue]; decide
                  -- Now apply IH on `F'` when `goodY = true`, or both sides are `0` when `goodY = false`!
                  by_cases hgY : goodY = true
                  · have hLHS_eq : pinnedProb q lam alpha qMax (pinUpdate pinned Y π_Y)
                        (fun π => decide (t - Y.card ≤ (scdt F' (fixUpdate fixed Y β) π).depth) &&
                          decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                          !(synFalsified fixed π T₁) && evG fixed G π) =
                        pinnedProb q lam alpha qMax (pinUpdate pinned Y π_Y)
                        (fun π => decide (t - Y.card ≤ (scdt F' (fixUpdate fixed Y β) π).depth) &&
                          evG (fixUpdate fixed Y β) G_rem π) := by
                      unfold pinnedProb
                      apply Finset.sum_congr rfl
                      intro π _
                      by_cases hπY : ∀ b : Y, π b.1 = π_Y b
                      · have hc := hcompat π hπY
                        simp only [hgY, Bool.true_and] at hc
                        have hrew : (decide (t - Y.card ≤ (scdt F' (fixUpdate fixed Y β) π).depth) &&
                            decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                            !(synFalsified fixed π T₁) && evG fixed G π) =
                            (decide (t - Y.card ≤ (scdt F' (fixUpdate fixed Y β) π).depth) &&
                            (decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                            !(synFalsified fixed π T₁) && evG fixed G π)) := by
                          simp [Bool.and_assoc]
                        dsimp only
                        simp only [hrew, hc]
                      · push Not at hπY
                        rcases hπY with ⟨b, hb⟩
                        have hz : pinnedProjWeight q lam alpha qMax (pinUpdate pinned Y π_Y) π = 0 := by
                          unfold pinnedProjWeight
                          apply Finset.prod_eq_zero (Finset.mem_univ b.1)
                          simp [pinUpdate, b.2, hb]
                        simp [hz]
                    have hRHS_eq : pinnedProb q lam alpha qMax (pinUpdate pinned Y π_Y)
                        (fun π => decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                          !(synFalsified fixed π T₁) && evG fixed G π) =
                        pinnedProb q lam alpha qMax (pinUpdate pinned Y π_Y)
                        (evG (fixUpdate fixed Y β) G_rem) := by
                      unfold pinnedProb
                      apply Finset.sum_congr rfl
                      intro π _
                      by_cases hπY : ∀ b : Y, π b.1 = π_Y b
                      · have hc := hcompat π hπY
                        simp only [hgY, Bool.true_and] at hc
                        dsimp only
                        simp only [hc]
                      · push Not at hπY
                        rcases hπY with ⟨b, hb⟩
                        have hz : pinnedProjWeight q lam alpha qMax (pinUpdate pinned Y π_Y) π = 0 := by
                          unfold pinnedProjWeight
                          apply Finset.prod_eq_zero (Finset.mem_univ b.1)
                          simp [pinUpdate, b.2, hb]
                        simp [hz]
                    rw [hLHS_eq, hRHS_eq, ← hγ_eq]
                    have hdom' : ∀ b, pinUpdate pinned Y π_Y b ≠ none →
                        fixUpdate fixed Y β b ≠ none := by
                      intro b hb
                      unfold pinUpdate at hb
                      unfold fixUpdate
                      by_cases hby : b ∈ Y
                      · simp [hby]
                      · simp only [hby, ↓reduceDIte] at hb ⊢
                        exact hdom b hb
                    exact ih hF' (t - Y.card) (fixUpdate fixed Y β) (pinUpdate pinned Y π_Y) hdom' G_rem
                  · have hgYf : goodY = false := Bool.eq_false_iff.mpr hgY
                    have hLHS_zero : pinnedProb q lam alpha qMax (pinUpdate pinned Y π_Y)
                        (fun π => decide (t - Y.card ≤ (scdt F' (fixUpdate fixed Y β) π).depth) &&
                          decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                          !(synFalsified fixed π T₁) && evG fixed G π) = 0 := by
                      unfold pinnedProb
                      apply Finset.sum_eq_zero
                      intro π _
                      by_cases hπY : ∀ b : Y, π b.1 = π_Y b
                      · have hc := hcompat π hπY
                        simp only [hgYf, Bool.false_and] at hc
                        have hrew : (decide (t - Y.card ≤ (scdt F' (fixUpdate fixed Y β) π).depth) &&
                            decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                            !(synFalsified fixed π T₁) && evG fixed G π) =
                            (decide (t - Y.card ≤ (scdt F' (fixUpdate fixed Y β) π).depth) &&
                            (decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                            !(synFalsified fixed π T₁) && evG fixed G π)) := by
                          simp [Bool.and_assoc]
                        dsimp only
                        simp only [hrew, hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                      · push Not at hπY
                        rcases hπY with ⟨b, hb⟩
                        have hz : pinnedProjWeight q lam alpha qMax (pinUpdate pinned Y π_Y) π = 0 := by
                          unfold pinnedProjWeight
                          apply Finset.prod_eq_zero (Finset.mem_univ b.1)
                          simp [pinUpdate, b.2, hb]
                        simp [hz]
                    rw [hLHS_zero]
                    exact mul_nonneg (pow_nonneg (by positivity) _)
                      (pinnedProb_nonneg hq1 (le_of_lt hlam0) (by linarith) (le_of_lt ha0) ha1 _ _)
                · exact Finset.prod_nonneg (fun b _ =>
                    hybridBlockProjWeight_nonneg (hq1 b.1) (le_of_lt hlam0) (by linarith)
                      (le_of_lt ha0) ha1 (π_Y b))
              -- Sum `hβ_single` over all `2 ^ Y.card` functions `β : Y → Bool`, then apply injection!
              have hcard_β : Fintype.card (Y → Bool) = 2 ^ Y.card := by
                simp
              have hsum_β : ∑ β : Y → Bool,
                  pinnedProb q lam alpha qMax pinned
                    (fun π => decide (t - Y.card ≤ (scdt F' (fixUpdate fixed Y β) π).depth) &&
                      decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                      !(synFalsified fixed π T₁) && evG fixed G π) ≤
                  (2 : ℚ) ^ Y.card * (4 * η * (k : ℚ)) ^ (t - Y.card) *
                  pinnedProb q lam alpha qMax pinned
                    (fun π => decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                      !(synFalsified fixed π T₁) && evG fixed G π) := by
                calc ∑ β : Y → Bool,
                      pinnedProb q lam alpha qMax pinned
                        (fun π => decide (t - Y.card ≤ (scdt F' (fixUpdate fixed Y β) π).depth) &&
                          decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                          !(synFalsified fixed π T₁) && evG fixed G π)
                    ≤ ∑ _β : Y → Bool,
                        ((4 * η * (k : ℚ)) ^ (t - Y.card) *
                          pinnedProb q lam alpha qMax pinned
                            (fun π => decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                              !(synFalsified fixed π T₁) && evG fixed G π)) :=
                      Finset.sum_le_sum (fun β _ => hβ_single β)
                  _ = ((Fintype.card (Y → Bool) : ℚ)) *
                        ((4 * η * (k : ℚ)) ^ (t - Y.card) *
                          pinnedProb q lam alpha qMax pinned
                            (fun π => decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                              !(synFalsified fixed π T₁) && evG fixed G π)) := by
                      simp
                  _ = (2 : ℚ) ^ Y.card * (4 * η * (k : ℚ)) ^ (t - Y.card) *
                        pinnedProb q lam alpha qMax pinned
                          (fun π => decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                            !(synFalsified fixed π T₁) && evG fixed G π) := by
                      rw [hcard_β]; push_cast; ring
              have hinj := multi_block_injection_le hq hqMax0 hqMax1 hkq hlam0 hlam1 ha0 ha1
                fixed pinned G T₁ hT₁ Y hfixY hunpinY
              have hcomm : pinnedProb q lam alpha qMax pinned
                  (fun π => !(synFalsified fixed π T₁) && evG fixed G π) =
                  pinnedProb q lam alpha qMax pinned
                  (fun π => evG fixed G π && !(synFalsified fixed π T₁)) := by
                unfold pinnedProb; apply Finset.sum_congr rfl; intro π _; simp [Bool.and_comm]
              rw [hcomm] at hinj
              calc pinnedProb q lam alpha qMax pinned
                    (fun π => decide (t ≤ (scdt (T₁ :: F') fixed π).depth) &&
                      decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                      !(synFalsified fixed π T₁) && evG fixed G π)
                  ≤ (2 : ℚ) ^ Y.card * (4 * η * (k : ℚ)) ^ (t - Y.card) *
                      pinnedProb q lam alpha qMax pinned
                        (fun π => decide ((liveBlockList fixed π T₁).toFinset = Y) &&
                          !(synFalsified fixed π T₁) && evG fixed G π) :=
                    le_trans hβ_union hsum_β
                _ ≤ (2 : ℚ) ^ Y.card * (4 * η * (k : ℚ)) ^ (t - Y.card) *
                      (η ^ Y.card * pinnedProb q lam alpha qMax pinned
                        (fun π => evG fixed G π && !(synFalsified fixed π T₁))) :=
                    mul_le_mul_of_nonneg_left hinj (by positivity)
                _ = (2 * η) ^ Y.card * (4 * η * (k : ℚ)) ^ (t - Y.card) *
                      pinnedProb q lam alpha qMax pinned
                        (fun π => evG fixed G π && !(synFalsified fixed π T₁)) := by
                    rw [mul_pow]; ring
          -- Group nonempty `Y ⊆ S` by size `s = Y.card ∈ Icc 1 S.card` and sum!
          have hsum_coeff : ∑ Y ∈ S.powerset.filter (fun Y => Y.Nonempty),
              ((2 * η) ^ Y.card * (4 * η * (k : ℚ)) ^ (t - Y.card)) ≤
              (4 * η * (k : ℚ)) ^ t := by
            have hbi2 : ∑ Y ∈ S.powerset.filter (fun Y => Y.Nonempty),
                ((2 * η) ^ Y.card * (4 * η * (k : ℚ)) ^ (t - Y.card)) =
                ∑ s ∈ Finset.Icc 1 S.card,
                  ((S.card.choose s : ℚ) * ((2 * η) ^ s * (4 * η * (k : ℚ)) ^ (t - s))) := by
              have hpart : S.powerset.filter (fun Y => Y.Nonempty) =
                  (Finset.Icc 1 S.card).biUnion (fun s => S.powersetCard s) := by
                ext Y
                simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
                  Finset.mem_Icc, Finset.mem_powersetCard]
                constructor
                · rintro ⟨hsub, hne⟩
                  exact ⟨Y.card, ⟨Finset.card_pos.mpr hne, Finset.card_le_card hsub⟩, hsub, rfl⟩
                · rintro ⟨s, ⟨hs1, _⟩, hsub, hcard⟩
                  exact ⟨hsub, Finset.card_pos.mp (by omega)⟩
              rw [hpart, Finset.sum_biUnion]
              · apply Finset.sum_congr rfl
                intro s _
                have hconst : ∑ Y ∈ S.powersetCard s,
                    ((2 * η) ^ Y.card * (4 * η * (k : ℚ)) ^ (t - Y.card)) =
                    ∑ _Y ∈ S.powersetCard s,
                      ((2 * η) ^ s * (4 * η * (k : ℚ)) ^ (t - s)) := by
                  apply Finset.sum_congr rfl
                  intro Y hY
                  rw [(Finset.mem_powersetCard.mp hY).2]
                rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
              · intro s₁ _ s₂ _ hne
                exact Finset.disjoint_left.mpr fun Y h1 h2 =>
                  hne ((Finset.mem_powersetCard.mp h1).2.symm.trans
                    (Finset.mem_powersetCard.mp h2).2)
            rw [hbi2]
            calc ∑ s ∈ Finset.Icc 1 S.card,
                  ((S.card.choose s : ℚ) * ((2 * η) ^ s * (4 * η * (k : ℚ)) ^ (t - s)))
                ≤ ∑ s ∈ Finset.Icc 1 S.card,
                    ((1 / 2 : ℚ) ^ s * (4 * η * (k : ℚ)) ^ t) := by
                  apply Finset.sum_le_sum
                  intro s _
                  have hch : (S.card.choose s : ℚ) ≤ (k : ℚ) ^ s := by
                    have h1 : S.card.choose s ≤ S.card ^ s := nat_choose_le_pow S.card s
                    have h2 : S.card ^ s ≤ k ^ s := Nat.pow_le_pow_left hS_card s
                    exact_mod_cast le_trans h1 h2
                  have hmul1 : (S.card.choose s : ℚ) * ((2 * η) ^ s * (4 * η * (k : ℚ)) ^ (t - s)) ≤
                      (k : ℚ) ^ s * ((2 * η) ^ s * (4 * η * (k : ℚ)) ^ (t - s)) :=
                    mul_le_mul_of_nonneg_right hch (by positivity)
                  have hrew : (k : ℚ) ^ s * ((2 * η) ^ s * (4 * η * (k : ℚ)) ^ (t - s)) =
                      (1 / 2 : ℚ) ^ s * ((4 * η * (k : ℚ)) ^ s * (4 * η * (k : ℚ)) ^ (t - s)) := by
                    have h2k : (k : ℚ) ^ s * (2 * η) ^ s = (1 / 2 : ℚ) ^ s * (4 * η * (k : ℚ)) ^ s := by
                      rw [← mul_pow, ← mul_pow]
                      congr 1; ring
                    calc (k : ℚ) ^ s * ((2 * η) ^ s * (4 * η * (k : ℚ)) ^ (t - s))
                        = ((k : ℚ) ^ s * (2 * η) ^ s) * (4 * η * (k : ℚ)) ^ (t - s) := by ring
                      _ = ((1 / 2 : ℚ) ^ s * (4 * η * (k : ℚ)) ^ s) * (4 * η * (k : ℚ)) ^ (t - s) := by
                          rw [h2k]
                      _ = (1 / 2 : ℚ) ^ s * ((4 * η * (k : ℚ)) ^ s * (4 * η * (k : ℚ)) ^ (t - s)) := by
                          ring
                  rw [hrew] at hmul1
                  have hpow_le : (4 * η * (k : ℚ)) ^ s * (4 * η * (k : ℚ)) ^ (t - s) ≤
                      (4 * η * (k : ℚ)) ^ t := by
                    rw [← pow_add]
                    by_cases hst : s ≤ t
                    · rw [Nat.add_sub_of_le hst]
                    · have hsub0 : t - s = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hst)
                      rw [hsub0, add_zero]
                      exact pow_le_pow_of_le_one (by positivity) hsmall (le_of_not_ge hst)
                  exact le_trans hmul1 (mul_le_mul_of_nonneg_left hpow_le (by positivity))
              _ = (∑ s ∈ Finset.Icc 1 S.card, (1 / 2 : ℚ) ^ s) * (4 * η * (k : ℚ)) ^ t := by
                  rw [← Finset.sum_mul]
              _ ≤ 1 * (4 * η * (k : ℚ)) ^ t :=
                  mul_le_mul_of_nonneg_right (sum_Icc_half_pow_le_one S.card) (by positivity)
              _ = (4 * η * (k : ℚ)) ^ t := one_mul _
          have hpnn := pinnedProb_nonneg (qMax := qMax) hq1 (le_of_lt hlam0) (by linarith)
            (le_of_lt ha0) ha1 pinned (fun π => evG fixed G π && !(synFalsified fixed π T₁))
          rw [hγ_eq]
          calc pinnedProb q lam alpha qMax pinned
                (fun π => (decide (t ≤ (scdt (T₁ :: F') fixed π).depth) && evG fixed G π) &&
                  !(synFalsified fixed π T₁))
              ≤ ∑ Y ∈ S.powerset.filter (fun Y => Y.Nonempty),
                  ((2 * η) ^ Y.card * (4 * η * (k : ℚ)) ^ (t - Y.card) *
                    pinnedProb q lam alpha qMax pinned
                      (fun π => evG fixed G π && !(synFalsified fixed π T₁))) :=
                le_trans hunionY (Finset.sum_le_sum hY_bound)
            _ = (∑ Y ∈ S.powerset.filter (fun Y => Y.Nonempty),
                  ((2 * η) ^ Y.card * (4 * η * (k : ℚ)) ^ (t - Y.card))) *
                pinnedProb q lam alpha qMax pinned
                  (fun π => evG fixed G π && !(synFalsified fixed π T₁)) := by
                rw [← Finset.sum_mul]
            _ ≤ (4 * η * (k : ℚ)) ^ t *
                pinnedProb q lam alpha qMax pinned
                  (fun π => evG fixed G π && !(synFalsified fixed π T₁)) :=
                mul_le_mul_of_nonneg_right hsum_coeff hpnn
      · -- Trivial case `4 * η * k > 1`: `(4 * η * k)^t ≥ 1`.
        rw [hγ_eq]
        have hge1 : (1 : ℚ) ≤ (4 * η * (k : ℚ)) ^ t :=
          one_le_pow₀ (le_of_lt (not_le.mp hsmall))
        have hmono : pinnedProb q lam alpha qMax pinned
            (fun π => decide (t ≤ (scdt (T₁ :: F') fixed π).depth) && evG fixed G π) ≤
            pinnedProb q lam alpha qMax pinned (evG fixed G) := by
          apply pinnedProb_mono hq1 (le_of_lt hlam0) (by linarith) (le_of_lt ha0) ha1 pinned
          intro π h; simp only [Bool.and_eq_true] at h; exact h.2
        have hpnn := pinnedProb_nonneg (qMax := qMax) hq1 (le_of_lt hlam0) (by linarith)
          (le_of_lt ha0) ha1 pinned (evG fixed G)
        nlinarith

/-! ### Section 8: Public Projection Switching Theorems (Primal, Dual, CNF, & Family) -/

/-- **HRST17 Projection Switching Lemma (Primal `OR`-Block, Arbitrary Width-`k` DNF):**
Under `multiProjWeight q lam alpha qMax` (`0 < lam ≤ 1/2`, `0 < alpha ≤ 1`, `q b j ∈ [0, qMax]`,
`k · qMax ≤ 1/2`), every width-`k` `SplitDNF F` collapses via `scdt (normalizeSplitDNF F) none π`
to a decision tree of depth `< t` over the surviving block variables `y : Fin M → Bool`, except
with probability at most `(32 * lam * k / alpha) ^ t`. -/
theorem hrst17_projection_switching_lemma {M B : ℕ} {q : Fin M → Fin B → ℚ}
    {lam alpha qMax : ℚ} {k t : ℕ}
    (hq : ∀ b j, 0 ≤ q b j ∧ q b j ≤ qMax) (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1)
    (hkq : (k : ℚ) * qMax ≤ 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (F : SplitDNF M B) (hW : ∀ T ∈ F, T.length ≤ k) :
    (∀ π y, (scdt (normalizeSplitDNF F) (fun _ => none) π).eval y =
      evalSplitDNF F (applyMultiProj π y)) ∧
    ∑ π : Fin M → BlockProj B,
      (if t ≤ (scdt (normalizeSplitDNF F) (fun _ => none) π).depth then
        multiProjWeight q lam alpha qMax π else 0) ≤
      (32 * lam * (k : ℚ) / alpha) ^ t := by
  have ⟨hnormW, hnormEval⟩ := normalizeSplitDNF_spec k F hW
  constructor
  · intro π y
    rw [scdt_eval _ (fun _ => none) π y (fun _ _ h => by cases h)]
    exact hnormEval (applyMultiProj π y)
  · have hmain := projection_switching_ind hq hqMax0 hqMax1 hkq hlam0 hlam1 ha0 ha1
      (normalizeSplitDNF F) hnormW t (fun _ => none) (fun _ => none)
      (fun _ h => absurd rfl h) []
    have hG1 : pinnedProb q lam alpha qMax (fun _ => none) (evG (fun _ => none) []) = 1 := by
      unfold pinnedProb evG
      simp only [List.all_nil, ↓reduceIte, pinnedProjWeight_none]
      exact sum_multiProjWeight_eq_one q lam alpha qMax
    rw [hG1, mul_one] at hmain
    have hLHS : pinnedProb q lam alpha qMax (fun _ => none)
        (fun π => decide (t ≤ (scdt (normalizeSplitDNF F) (fun _ => none) π).depth) &&
          evG (fun _ => none) [] π) =
        ∑ π : Fin M → BlockProj B,
          (if t ≤ (scdt (normalizeSplitDNF F) (fun _ => none) π).depth then
            multiProjWeight q lam alpha qMax π else 0) := by
      unfold pinnedProb evG
      apply Finset.sum_congr rfl
      intro π _
      simp [pinnedProjWeight_none]
    rw [← hLHS]
    exact hmain

/-- **HRST17 Dual Projection Switching Lemma (`AND`-Block, Arbitrary Width-`k` DNF or CNF):**
Constructs a decision tree `dt(π)` over `y : Fin M → Bool` computing any width-`k` DNF or CNF
under `applyMultiProj` or `applyDualMultiProj`, with `Pr[dt.depth ≥ t] ≤ (32 * lam * k / alpha)^t`. -/
def switchedDT {M B : ℕ} (isDual isCNF : Bool) (F : SplitDNF M B)
    (π : Fin M → BlockProj B) : BoolDT M :=
  let F1 := if isCNF then flipSplitDNF F else F
  let F2 := if isDual then flipSplitDNF F1 else F1
  let dt0 := scdt (normalizeSplitDNF F2) (fun _ => none) π
  let dt1 := if isDual then dtFlipInputs dt0 else dt0
  if isCNF then dtNegate dt1 else dt1

/-- Unified evaluation and switching bound for `switchedDT` covering all 4 combinations of
`OR`-block / `AND`-block projections and DNF / CNF formulas. -/
theorem hrst17_unified_projection_switching {M B : ℕ} {q : Fin M → Fin B → ℚ}
    {lam alpha qMax : ℚ} {k t : ℕ}
    (hq : ∀ b j, 0 ≤ q b j ∧ q b j ≤ qMax) (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1)
    (hkq : (k : ℚ) * qMax ≤ 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (isDual isCNF : Bool) (F : SplitDNF M B) (hW : ∀ T ∈ F, T.length ≤ k) :
    (∀ π y, (switchedDT isDual isCNF F π).eval y =
      (if isCNF then evalSplitCNF F else evalSplitDNF F)
        (if isDual then applyDualMultiProj π y else applyMultiProj π y)) ∧
    ∑ π : Fin M → BlockProj B,
      (if t ≤ (switchedDT isDual isCNF F π).depth then
        multiProjWeight q lam alpha qMax π else 0) ≤
      (32 * lam * (k : ℚ) / alpha) ^ t := by
  let F1 := if isCNF then flipSplitDNF F else F
  let F2 := if isDual then flipSplitDNF F1 else F1
  have hflipW : ∀ (G : SplitDNF M B), (∀ T ∈ G, T.length ≤ k) →
      ∀ T ∈ flipSplitDNF G, T.length ≤ k := by
    intro G hG T hT
    unfold flipSplitDNF at hT
    rw [List.mem_map] at hT
    rcases hT with ⟨T0, hT0, rfl⟩
    rw [List.length_map]
    exact hG T0 hT0
  have hW1 : ∀ T ∈ F1, T.length ≤ k := by
    dsimp only [F1]; cases isCNF
    · exact hW
    · exact hflipW F hW
  have hW2 : ∀ T ∈ F2, T.length ≤ k := by
    dsimp only [F2]; cases isDual
    · exact hW1
    · exact hflipW F1 hW1
  have ⟨heval, hbound⟩ := hrst17_projection_switching_lemma
    hq hqMax0 hqMax1 hkq hlam0 hlam1 ha0 ha1 F2 hW2 (t := t)
  constructor
  · intro π y
    unfold switchedDT
    dsimp only
    cases isDual <;> cases isCNF <;> simp only [↓reduceIte, Bool.false_eq_true]
    · simpa [F1, F2] using heval π y
    · rw [dtNegate_eval, show (scdt (normalizeSplitDNF (flipSplitDNF F)) (fun _ => none) π).eval y =
          evalSplitDNF (flipSplitDNF F) (applyMultiProj π y) from by simpa [F1, F2] using heval π y,
        evalSplitCNF_eq_not_flipDNF]
    · rw [dtFlipInputs_eval,
        show (scdt (normalizeSplitDNF (flipSplitDNF F)) (fun _ => none) π).eval (fun b => !(y b)) =
          evalSplitDNF (flipSplitDNF F) (applyMultiProj π (fun b => !(y b))) from by
            simpa [F1, F2] using heval π (fun b => !(y b)),
        evalSplitDNF_flip]
      rfl
    · rw [dtNegate_eval, dtFlipInputs_eval,
        show (scdt (normalizeSplitDNF (flipSplitDNF (flipSplitDNF F))) (fun _ => none) π).eval
            (fun b => !(y b)) =
          evalSplitDNF (flipSplitDNF (flipSplitDNF F)) (applyMultiProj π (fun b => !(y b))) from by
            simpa [F1, F2] using heval π (fun b => !(y b)),
        evalSplitDNF_flip, evalSplitCNF_eq_not_flipDNF]
      rfl
  · have hdep_eq : ∀ π, (switchedDT isDual isCNF F π).depth =
        (scdt (normalizeSplitDNF F2) (fun _ => none) π).depth := by
      intro π
      unfold switchedDT
      dsimp only [F2, F1]
      cases isDual <;> cases isCNF <;>
        simp [dtNegate_depth, dtFlipInputs_depth]
    simp_rw [hdep_eq]
    exact hbound

/-- **HRST17 Family Projection Switching Union Bound:**
For any list `Fs` of width-`k` DNF/CNF formulas over `Fin M × Fin B`, the probability under
`multiProjWeight q lam alpha qMax` that at least one formula in `Fs` fails to switch to a decision
tree of depth `< t` is at most `Fs.length * (32 * lam * k / alpha) ^ t`. -/
theorem hrst17_family_projection_switching {M B : ℕ} {q : Fin M → Fin B → ℚ}
    {lam alpha qMax : ℚ} {k t : ℕ}
    (hq : ∀ b j, 0 ≤ q b j ∧ q b j ≤ qMax) (hqMax0 : 0 ≤ qMax) (hqMax1 : qMax ≤ 1)
    (hkq : (k : ℚ) * qMax ≤ 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (isDual isCNF : Bool)
    (Fs : List (SplitDNF M B)) (hW : ∀ F ∈ Fs, ∀ T ∈ F, T.length ≤ k) :
    ∑ π : Fin M → BlockProj B,
      (if Fs.any (fun F => decide (t ≤ (switchedDT isDual isCNF F π).depth)) then
        multiProjWeight q lam alpha qMax π else 0) ≤
      (Fs.length : ℚ) * (32 * lam * (k : ℚ) / alpha) ^ t := by
  have hq1 : ∀ b j, 0 ≤ q b j ∧ q b j ≤ 1 := fun b j => ⟨(hq b j).1, le_trans (hq b j).2 hqMax1⟩
  induction Fs with
  | nil => simp
  | cons F rest ih =>
    have hF := (hrst17_unified_projection_switching hq hqMax0 hqMax1 hkq hlam0 hlam1 ha0 ha1
      isDual isCNF F (hW F List.mem_cons_self) (t := t)).2
    have hrest := ih (fun G hG => hW G (List.mem_cons_of_mem _ hG))
    have hsplit : ∑ π : Fin M → BlockProj B,
        (if (F :: rest).any (fun G => decide (t ≤ (switchedDT isDual isCNF G π).depth)) then
          multiProjWeight q lam alpha qMax π else 0) ≤
        (∑ π : Fin M → BlockProj B,
          (if t ≤ (switchedDT isDual isCNF F π).depth then
            multiProjWeight q lam alpha qMax π else 0)) +
        (∑ π : Fin M → BlockProj B,
          (if rest.any (fun G => decide (t ≤ (switchedDT isDual isCNF G π).depth)) then
            multiProjWeight q lam alpha qMax π else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro π _
      have hw := multiProjWeight_nonneg (qMax := qMax) hq1 (le_of_lt hlam0) (by linarith)
        (le_of_lt ha0) ha1 π
      simp only [List.any_cons]
      by_cases h1 : t ≤ (switchedDT isDual isCNF F π).depth
      · by_cases h2 : rest.any (fun G => decide (t ≤ (switchedDT isDual isCNF G π).depth)) = true
        · simp [h1, h2, hw]
        · have h2f := Bool.eq_false_iff.mpr h2
          simp [h1, h2f]
      · by_cases h2 : rest.any (fun G => decide (t ≤ (switchedDT isDual isCNF G π).depth)) = true
        · simp [h1, h2]
        · have h2f := Bool.eq_false_iff.mpr h2
          simp [h1, h2f]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end PNP.HRST17
