/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 / MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.BussHierarchyArbitraryLevelFreeCut
import PNP.RelativizedBoundedArithmeticWitnessing

/-!
# Arbitrary-Level Relativized Oracle Algebra & Multi-Level Witness Trimming (`RelOraclePV1Func_i`)

This module constructs the relativized Cobham oracle function hierarchy `RelOraclePV1Func_i lvl k`
(`FP^{Σ^p_{lvl}(α)}`) and multi-level witness trimming infrastructure underlying arbitrary-level
witnessing over arbitrary unary natural-number oracles `α : Nat → Nat`:

1. **Relativized Level-`lvl` Cobham Oracle Functions (`RelOraclePV1Func_i lvl k`):**
   - Extends `RelPV1Func` with bounded oracle queries and bounded existential oracle operators
     `sigmaOracle` (`Σ^p_{lvl}(α)`), with exact level-`0` retraction `toRelPV1Zero`.
   - Proves polynomial bit-length bounds (`relOPV1_i_poly_bitLen`), `O(|B|)` binary-search
     maximization (`relBinSearchMax_i`, `relBinSearchLog_i`), sequence construction
     (`relBuildSeqOPV1_i`), and bounded quantifier combinators (`relAllSharpCheckOPV1_i`,
     `relExSharpFindOPV1_i`).
2. **Multi-Level Witness Checking & Canonical Trimming (`relWitnessBoolK`):**
   - Defines constructive multi-level witness checking `relWitnessBoolK` for `RelBussForm`,
     proves soundness (`relWitnessBoolK_implies_relSat`), renaming/substitution invariance,
     canonical witness trimming (`relTrimWitnessFunc2_spec_K`), and polynomial witness
     existence (`relSat_implies_bounded_witnessBoolK`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussHierarchyOracleAlgebra

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic hiding consEnv_succ
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithHierarchyCore
open PNP.RelativizedS22AndT22Calculi
open PNP.BussHierarchyArbitraryLevel

/-! ## Section 1: Relativized Level-`lvl` Cobham Oracle Function Algebra (`RelOraclePV1Func_i`) -/

/-- Relativized level-`lvl` polynomial-time oracle function algebra `RelOraclePV1Func_i lvl k`
representing `FP^{Σ^p_{lvl}(α)}` over an arbitrary unary oracle `α : Nat → Nat`. At `lvl = 0`, no
`sigmaOracle` constructor is inhabited, so `RelOraclePV1Func_i 0` equals pure `RelPV1Func` (`FP^α`). -/
inductive RelOraclePV1Func_i : Nat → Nat → Type
  | zero {lvl : Nat} (k : Nat) : RelOraclePV1Func_i lvl k
  | proj {lvl k : Nat} (i : Fin k) : RelOraclePV1Func_i lvl k
  | s0 {lvl : Nat} : RelOraclePV1Func_i lvl 1
  | s1 {lvl : Nat} : RelOraclePV1Func_i lvl 1
  | half {lvl : Nat} : RelOraclePV1Func_i lvl 1
  | smash {lvl : Nat} : RelOraclePV1Func_i lvl 2
  | cond {lvl : Nat} : RelOraclePV1Func_i lvl 3
  | eqB {lvl : Nat} : RelOraclePV1Func_i lvl 2
  | leB {lvl : Nat} : RelOraclePV1Func_i lvl 2
  | comp {lvl m k : Nat} (g : RelOraclePV1Func_i lvl m)
      (hs : Fin m → RelOraclePV1Func_i lvl k) : RelOraclePV1Func_i lvl k
  | lrn {lvl k : Nat} (base : RelOraclePV1Func_i lvl k)
      (step0 step1 : RelOraclePV1Func_i lvl (k + 2))
      (bound : RelOraclePV1Func_i lvl (k + 1)) : RelOraclePV1Func_i lvl (k + 1)
  | oracle {lvl : Nat} : RelOraclePV1Func_i lvl 2
  | sigmaOracle {lvl k : Nat} (bound : RelOraclePV1Func_i (lvl + 1) k)
      (pred : RelOraclePV1Func_i lvl (k + 1)) : RelOraclePV1Func_i (lvl + 1) k

/-- Unary `FP^{Σ^p_{lvl}(α)}` function alias (`RelOraclePV1Func_i lvl 1`). -/
abbrev RelFPSigmaPFunc (lvl : Nat) := RelOraclePV1Func_i lvl 1

/-- Standard-model computable evaluation of `RelOraclePV1Func_i lvl k` over oracle `α` and input
tuple `xs : Fin k → Nat`. -/
def evalRelOPV1_i (α : Oracle) : ∀ {lvl k : Nat}, RelOraclePV1Func_i lvl k → (Fin k → Nat) → Nat
  | _, _, .zero _, _ => 0
  | _, _, .proj i, xs => xs i
  | _, _, .s0, xs => 2 * xs 0
  | _, _, .s1, xs => 2 * xs 0 + 1
  | _, _, .half, xs => xs 0 / 2
  | _, _, .smash, xs => smash (xs 0) (xs 1)
  | _, _, .cond, xs => if xs 0 = 0 then xs 2 else xs 1
  | _, _, .eqB, xs => if xs 0 = xs 1 then 1 else 0
  | _, _, .leB, xs => if xs 0 ≤ xs 1 then 1 else 0
  | _, _, .comp g hs, xs => evalRelOPV1_i α g (fun j => evalRelOPV1_i α (hs j) xs)
  | _, _, .lrn base h0 h1 bound, xs =>
      let rest := tailEnv xs
      evalLRN (evalRelOPV1_i α base rest)
        (fun c p => evalRelOPV1_i α h0 (consEnv c (consEnv p rest)))
        (fun c p => evalRelOPV1_i α h1 (consEnv c (consEnv p rest)))
        (fun c => evalRelOPV1_i α bound (consEnv c rest))
        (xs 0)
  | _, _, .oracle, xs => Nat.min (α (xs 1)) (xs 0)
  | _, _, .sigmaOracle bound pred, xs =>
      let b := evalRelOPV1_i α bound xs
      if (List.range (b + 1)).any (fun w => evalRelOPV1_i α pred (consEnv w xs) != 0) then 1 else 0

/-- Exact bounded-existential semantics of `RelOraclePV1Func_i.sigmaOracle`. -/
theorem evalRelOPV1_i_sigmaOracle_iff (α : Oracle) {lvl k : Nat}
    (bound : RelOraclePV1Func_i (lvl + 1) k) (pred : RelOraclePV1Func_i lvl (k + 1))
    (xs : Fin k → Nat) :
    evalRelOPV1_i α (.sigmaOracle bound pred) xs = 1 ↔
      ∃ w ≤ evalRelOPV1_i α bound xs, evalRelOPV1_i α pred (consEnv w xs) ≠ 0 := by
  simp only [evalRelOPV1_i]
  cases h : (List.range (evalRelOPV1_i α bound xs + 1)).any
      (fun w => evalRelOPV1_i α pred (consEnv w xs) != 0) with
  | true =>
      simp only [↓reduceIte, true_iff]
      obtain ⟨w, hwMem, hne⟩ := List.any_eq_true.mp h
      rw [List.mem_range] at hwMem
      exact ⟨w, Nat.lt_succ_iff.mp hwMem, bne_iff_ne.mp hne⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Iff.intro (fun h0 => by cases h0) (fun ⟨w, hw, hne⟩ => ?_)
      have hmem : w ∈ List.range (evalRelOPV1_i α bound xs + 1) :=
        List.mem_range.mpr (Nat.lt_succ_of_le hw)
      have hbad := List.any_eq_false.mp h w hmem
      simp only [bne_iff_ne, ne_eq, Bool.not_eq_true'] at hbad
      exact False.elim (hne (by simpa using hbad))

/-- `sigmaOracle` always returns `0` or `1`. -/
theorem evalRelOPV1_i_sigmaOracle_le_one (α : Oracle) {lvl k : Nat}
    (bound : RelOraclePV1Func_i (lvl + 1) k) (pred : RelOraclePV1Func_i lvl (k + 1))
    (xs : Fin k → Nat) :
    evalRelOPV1_i α (.sigmaOracle bound pred) xs ≤ 1 := by
  simp only [evalRelOPV1_i]
  split <;> omega

/-- Non-zero evaluation semantics of `RelOraclePV1Func_i.sigmaOracle`. -/
theorem evalRelOPV1_i_sigmaOracle_ne_zero_iff (α : Oracle) {lvl k : Nat}
    (bound : RelOraclePV1Func_i (lvl + 1) k) (pred : RelOraclePV1Func_i lvl (k + 1))
    (xs : Fin k → Nat) :
    evalRelOPV1_i α (.sigmaOracle bound pred) xs ≠ 0 ↔
      ∃ w ≤ evalRelOPV1_i α bound xs, evalRelOPV1_i α pred (consEnv w xs) ≠ 0 := by
  have h1 := evalRelOPV1_i_sigmaOracle_iff α bound pred xs
  have hle := evalRelOPV1_i_sigmaOracle_le_one α bound pred xs
  constructor
  · intro hne; exact h1.mp (by omega)
  · intro hex; rw [h1.mpr hex]; exact Nat.one_ne_zero

@[simp] private theorem consEnv_one {k : Nat} (a b : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b ρ) 1 = b := rfl

private theorem seqGetNat_padAppend_len (wm arr val h1 h2 y : Nat)
    (hbl : bitLen h2 = bitLen h1 + 1) (hfit : bitLen val ≤ bitLen wm) (hy : y ≤ bitLen h2) :
    seqGetNat (pairNat (pairNat wm h2) (padAppendNat wm arr val)) y =
      if y = bitLen h2 then val else seqGetNat (pairNat (pairNat wm h1) arr) y := by
  simp only [seqGetNat, fstNat_pairNat, sndNat_pairNat]
  by_cases hlast : y = bitLen h2
  · subst hlast
    simp only [↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
    exact (seqGetNat_padAppend_step wm arr val hfit).1
  · simp only [hlast, ↓reduceIte]
    have hsub : bitLen h2 - y = (bitLen h1 - y) + 1 := by omega
    rw [hsub, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm _ (2 ^ bitLen wm),
      ← Nat.div_div_eq_div_mul, (seqGetNat_padAppend_step wm arr val hfit).2]

private theorem bitLen_pow2_sub_one : ∀ m : Nat, bitLen (2 ^ m - 1) = m
  | 0 => by simp [bitLen_zero]
  | m + 1 => by
      have hpos : 2 ^ (m + 1) - 1 ≠ 0 := by
        have h := Nat.two_pow_pos m; rw [Nat.pow_succ]; omega
      rw [bitLen_pos hpos]
      have hdiv : (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 := by
        have h := Nat.two_pow_pos m; rw [Nat.pow_succ]; omega
      rw [hdiv, bitLen_pow2_sub_one m]

/-- Embed any `RelPV1Func k` (`FP^α`) function into `RelOraclePV1Func_i lvl k`. -/
def RelOraclePV1Func_i.ofRelPV1 (lvl : Nat) : ∀ {k : Nat}, RelPV1Func k → RelOraclePV1Func_i lvl k
  | _, .zero k => .zero k
  | _, .proj i => .proj i
  | _, .s0 => .s0
  | _, .s1 => .s1
  | _, .half => .half
  | _, .smash => .smash
  | _, .cond => .cond
  | _, .eqB => .eqB
  | _, .leB => .leB
  | _, .comp g hs => .comp (.ofRelPV1 lvl g) (fun j => .ofRelPV1 lvl (hs j))
  | _, .lrn b h0 h1 bd =>
      .lrn (.ofRelPV1 lvl b) (.ofRelPV1 lvl h0) (.ofRelPV1 lvl h1) (.ofRelPV1 lvl bd)
  | _, .oracle => .oracle

/-- Embed any pure Cobham `PV1Func false k` function into `RelOraclePV1Func_i lvl k`. -/
def RelOraclePV1Func_i.ofPV1 (lvl : Nat) {k : Nat} (f : PV1Func false k) :
    RelOraclePV1Func_i lvl k :=
  .ofRelPV1 lvl (liftPureToRel f)

/-- `ofRelPV1` preserves standard-model evaluation identically over every oracle `α`. -/
@[simp] theorem evalRelOPV1_i_ofRelPV1 (α : Oracle) (lvl : Nat) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat),
      evalRelOPV1_i α (.ofRelPV1 lvl f) xs = evalRelPV1 α f xs
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ | _, .oracle, _ => rfl
  | _, .comp g hs, xs => by
      simp only [RelOraclePV1Func_i.ofRelPV1, evalRelOPV1_i, evalRelPV1_comp]
      rw [evalRelOPV1_i_ofRelPV1 α lvl g]
      congr 1; funext j; exact evalRelOPV1_i_ofRelPV1 α lvl (hs j) xs
  | _, .lrn b h0 h1 bd, xs => by
      simp only [RelOraclePV1Func_i.ofRelPV1, evalRelOPV1_i, evalRelPV1_lrn]
      rw [evalRelOPV1_i_ofRelPV1 α lvl b]
      congr 1
      · funext c p; exact evalRelOPV1_i_ofRelPV1 α lvl h0 _
      · funext c p; exact evalRelOPV1_i_ofRelPV1 α lvl h1 _
      · funext c; exact evalRelOPV1_i_ofRelPV1 α lvl bd _

/-- `ofPV1` agrees with `evalPV1Pure` over every oracle `α`. -/
@[simp] theorem evalRelOPV1_i_ofPV1 (α : Oracle) (lvl : Nat) {k : Nat} (f : PV1Func false k)
    (xs : Fin k → Nat) :
    evalRelOPV1_i α (.ofPV1 lvl f) xs = evalPV1Pure f xs := by
  simp only [RelOraclePV1Func_i.ofPV1, evalRelOPV1_i_ofRelPV1, evalRelPV1_liftPure]

private def RelOraclePV1Func_i.toRelPV1OfZero :
    ∀ {lvl k : Nat}, RelOraclePV1Func_i lvl k → lvl = 0 → RelPV1Func k
  | _, _, .zero k, _ => .zero k
  | _, _, .proj i, _ => .proj i
  | _, _, .s0, _ => .s0
  | _, _, .s1, _ => .s1
  | _, _, .half, _ => .half
  | _, _, .smash, _ => .smash
  | _, _, .cond, _ => .cond
  | _, _, .eqB, _ => .eqB
  | _, _, .leB, _ => .leB
  | _, _, .comp g hs, h0 => .comp (g.toRelPV1OfZero h0) (fun j => (hs j).toRelPV1OfZero h0)
  | _, _, .lrn b st0 st1 bd, h0 =>
      .lrn (b.toRelPV1OfZero h0) (st0.toRelPV1OfZero h0) (st1.toRelPV1OfZero h0)
        (bd.toRelPV1OfZero h0)
  | _, _, .oracle, _ => .oracle
  | _ + 1, _, .sigmaOracle _ _, h0 => by cases h0

/-- Exact level-`0` extraction `RelOraclePV1Func_i 0 k → RelPV1Func k` (`FP^{Σ^p_0(α)} = FP^α`). -/
def RelOraclePV1Func_i.toRelPV1Zero {k : Nat} (f : RelOraclePV1Func_i 0 k) : RelPV1Func k :=
  f.toRelPV1OfZero rfl

private theorem evalRelPV1_toRelPV1OfZero (α : Oracle) :
    ∀ {lvl k : Nat} (f : RelOraclePV1Func_i lvl k) (h0 : lvl = 0) (xs : Fin k → Nat),
      evalRelPV1 α (f.toRelPV1OfZero h0) xs = evalRelOPV1_i α f xs
  | _, _, .zero _, _, _ | _, _, .proj _, _, _ | _, _, .s0, _, _ | _, _, .s1, _, _
  | _, _, .half, _, _ | _, _, .smash, _, _ | _, _, .cond, _, _ | _, _, .eqB, _, _
  | _, _, .leB, _, _ => rfl
  | _, _, .oracle, _, xs => by simp only [RelOraclePV1Func_i.toRelPV1OfZero, evalRelPV1_oracle]; rfl
  | _, _, .comp g hs, h0, xs => by
      simp only [RelOraclePV1Func_i.toRelPV1OfZero, evalRelPV1_comp, evalRelOPV1_i,
        evalRelPV1_toRelPV1OfZero α g h0]
      congr 1; funext j; exact evalRelPV1_toRelPV1OfZero α (hs j) h0 xs
  | _, _, .lrn b st0 st1 bd, h0, xs => by
      simp only [RelOraclePV1Func_i.toRelPV1OfZero, evalRelPV1_lrn, evalRelOPV1_i,
        evalRelPV1_toRelPV1OfZero α b h0, evalRelPV1_toRelPV1OfZero α st0 h0,
        evalRelPV1_toRelPV1OfZero α st1 h0, evalRelPV1_toRelPV1OfZero α bd h0]
  | _ + 1, _, .sigmaOracle _ _, h0, _ => by cases h0

/-- Exact evaluation preservation for level-`0` extraction `toRelPV1Zero`. -/
@[simp] theorem evalRelPV1_toRelPV1Zero (α : Oracle) {k : Nat} (f : RelOraclePV1Func_i 0 k)
    (xs : Fin k → Nat) :
    evalRelPV1 α f.toRelPV1Zero xs = evalRelOPV1_i α f xs :=
  evalRelPV1_toRelPV1OfZero α f rfl xs

/-- One-step hierarchy lifting `RelOraclePV1Func_i lvl k → RelOraclePV1Func_i (lvl + 1) k`. -/
def RelOraclePV1Func_i.lift : ∀ {lvl k : Nat}, RelOraclePV1Func_i lvl k → RelOraclePV1Func_i (lvl + 1) k
  | _, _, .zero k => .zero k
  | _, _, .proj i => .proj i
  | _, _, .s0 => .s0
  | _, _, .s1 => .s1
  | _, _, .half => .half
  | _, _, .smash => .smash
  | _, _, .cond => .cond
  | _, _, .eqB => .eqB
  | _, _, .leB => .leB
  | _, _, .comp g hs => .comp g.lift (fun j => (hs j).lift)
  | _, _, .lrn b st0 st1 bd => .lrn b.lift st0.lift st1.lift bd.lift
  | _, _, .oracle => .oracle
  | _, _, .sigmaOracle bound pred => .sigmaOracle bound.lift pred.lift

/-- Lifting `RelOraclePV1Func_i` preserves semantics identically over every oracle `α`. -/
@[simp] theorem evalRelOPV1_i_lift (α : Oracle) :
    ∀ {lvl k : Nat} (f : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat),
      evalRelOPV1_i α f.lift xs = evalRelOPV1_i α f xs
  | _, _, .zero _, _ | _, _, .proj _, _ | _, _, .s0, _ | _, _, .s1, _ | _, _, .half, _
  | _, _, .smash, _ | _, _, .cond, _ | _, _, .eqB, _ | _, _, .leB, _ => rfl
  | _, _, .oracle, _ => rfl
  | _, _, .comp g hs, xs => by
      simp only [RelOraclePV1Func_i.lift, evalRelOPV1_i, evalRelOPV1_i_lift α g]
      congr 1; funext j; exact evalRelOPV1_i_lift α (hs j) xs
  | _, _, .lrn b st0 st1 bd, xs => by
      simp only [RelOraclePV1Func_i.lift, evalRelOPV1_i, evalRelOPV1_i_lift α b,
        evalRelOPV1_i_lift α st0, evalRelOPV1_i_lift α st1, evalRelOPV1_i_lift α bd]
  | _, _, .sigmaOracle bound pred, xs => by
      simp only [RelOraclePV1Func_i.lift, evalRelOPV1_i, evalRelOPV1_i_lift α bound,
        evalRelOPV1_i_lift α pred]

/-- Constant `1` in `RelOraclePV1Func_i lvl k`. -/
def relOneOPV1_i {lvl : Nat} (k : Nat) : RelOraclePV1Func_i lvl k :=
  .comp .s1 (fun _ => .zero k)

/-- Conditional `if c = 0 then e else t` in `RelOraclePV1Func_i lvl k`. -/
def relIteOPV1_i {lvl k : Nat} (c t e : RelOraclePV1Func_i lvl k) : RelOraclePV1Func_i lvl k :=
  .comp .cond (vec3 c t e)

/-- Boolean negation `if a = 0 then 1 else 0` in `RelOraclePV1Func_i lvl k`. -/
def relNotBoolOPV1_i {lvl k : Nat} (a : RelOraclePV1Func_i lvl k) : RelOraclePV1Func_i lvl k :=
  relIteOPV1_i a (.zero k) (relOneOPV1_i k)

/-- Boolean conjunction in `RelOraclePV1Func_i lvl k`. -/
def relAndBoolOPV1_i {lvl k : Nat} (a b : RelOraclePV1Func_i lvl k) : RelOraclePV1Func_i lvl k :=
  relIteOPV1_i a (relIteOPV1_i b (relOneOPV1_i k) (.zero k)) (.zero k)

/-- Boolean disjunction in `RelOraclePV1Func_i lvl k`. -/
def relOrBoolOPV1_i {lvl k : Nat} (a b : RelOraclePV1Func_i lvl k) : RelOraclePV1Func_i lvl k :=
  relIteOPV1_i a (relOneOPV1_i k) (relIteOPV1_i b (relOneOPV1_i k) (.zero k))

/-- Self-delimiting pairing in `RelOraclePV1Func_i lvl k`. -/
def relPairOPV1_i {lvl k : Nat} (a b : RelOraclePV1Func_i lvl k) : RelOraclePV1Func_i lvl k :=
  .comp (.ofPV1 lvl pairPV1Func) (vec2 a b)

/-- First projection `fstNat` in `RelOraclePV1Func_i lvl k`. -/
def relFstOPV1_i {lvl k : Nat} (p : RelOraclePV1Func_i lvl k) : RelOraclePV1Func_i lvl k :=
  .comp (.ofPV1 lvl fstPV1Func) (fun _ => p)

/-- Second projection `sndNat` in `RelOraclePV1Func_i lvl k`. -/
def relSndOPV1_i {lvl k : Nat} (p : RelOraclePV1Func_i lvl k) : RelOraclePV1Func_i lvl k :=
  .comp (.ofPV1 lvl sndPV1Func) (fun _ => p)

/-- Minimum `Nat.min a b` in `RelOraclePV1Func_i lvl k`. -/
def relMinOPV1_i {lvl k : Nat} (a b : RelOraclePV1Func_i lvl k) : RelOraclePV1Func_i lvl k :=
  relIteOPV1_i (.comp .leB (vec2 a b)) a b

/-- Fixed-width sequence lookup `seqGetNat s y` in `RelOraclePV1Func_i lvl k`. -/
def relSeqGetOPV1_i {lvl k : Nat} (s y : RelOraclePV1Func_i lvl k) : RelOraclePV1Func_i lvl k :=
  .comp (.ofPV1 lvl seqGetPV1Func) (vec2 s y)

/-- Evaluation of `relOneOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_one (α : Oracle) {lvl k : Nat} (xs : Fin k → Nat) :
    evalRelOPV1_i α (relOneOPV1_i (lvl := lvl) k) xs = 1 := rfl

/-- Evaluation of `relIteOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_ite (α : Oracle) {lvl k : Nat}
    (c t e : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalRelOPV1_i α (relIteOPV1_i c t e) xs =
      if evalRelOPV1_i α c xs = 0 then evalRelOPV1_i α e xs else evalRelOPV1_i α t xs := rfl

/-- Evaluation of `relNotBoolOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_notBool (α : Oracle) {lvl k : Nat}
    (a : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalRelOPV1_i α (relNotBoolOPV1_i a) xs = if evalRelOPV1_i α a xs = 0 then 1 else 0 := rfl

/-- Evaluation of `relAndBoolOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_andBool (α : Oracle) {lvl k : Nat}
    (a b : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalRelOPV1_i α (relAndBoolOPV1_i a b) xs =
      if evalRelOPV1_i α a xs = 0 then 0
      else if evalRelOPV1_i α b xs = 0 then 0 else 1 := rfl

/-- Evaluation of `relOrBoolOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_orBool (α : Oracle) {lvl k : Nat}
    (a b : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalRelOPV1_i α (relOrBoolOPV1_i a b) xs =
      if evalRelOPV1_i α a xs = 0 then (if evalRelOPV1_i α b xs = 0 then 0 else 1) else 1 := rfl

/-- Evaluation of `relPairOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_pair (α : Oracle) {lvl k : Nat}
    (a b : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalRelOPV1_i α (relPairOPV1_i a b) xs =
      pairNat (evalRelOPV1_i α a xs) (evalRelOPV1_i α b xs) := by
  simp only [relPairOPV1_i, evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_pairPV1Func, vec2_zero,
    vec2_one]

/-- Evaluation of `relFstOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_fst (α : Oracle) {lvl k : Nat}
    (p : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalRelOPV1_i α (relFstOPV1_i p) xs = fstNat (evalRelOPV1_i α p xs) := by
  simp only [relFstOPV1_i, evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_fstPV1Func]

/-- Evaluation of `relSndOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_snd (α : Oracle) {lvl k : Nat}
    (p : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalRelOPV1_i α (relSndOPV1_i p) xs = sndNat (evalRelOPV1_i α p xs) := by
  simp only [relSndOPV1_i, evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_sndPV1Func]

/-- Evaluation of `relMinOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_min (α : Oracle) {lvl k : Nat}
    (a b : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalRelOPV1_i α (relMinOPV1_i a b) xs =
      min (evalRelOPV1_i α a xs) (evalRelOPV1_i α b xs) := by
  simp only [relMinOPV1_i, evalRelOPV1_i_ite, evalRelOPV1_i, vec2_zero, vec2_one]
  by_cases h : evalRelOPV1_i α a xs ≤ evalRelOPV1_i α b xs
  · simp [h, Nat.min_eq_left h]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_ge h)]

/-- Evaluation of `relSeqGetOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_seqGet (α : Oracle) {lvl k : Nat}
    (s y : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalRelOPV1_i α (relSeqGetOPV1_i s y) xs =
      seqGetNat (evalRelOPV1_i α s xs) (evalRelOPV1_i α y xs) := by
  simp only [relSeqGetOPV1_i, evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_seqGetPV1Func,
    vec2_zero, vec2_one]

/-- Shifted first-projection composition lemma for `evalRelOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_comp_fst_shift (α : Oracle) {lvl ctx : Nat}
    (f : RelOraclePV1Func_i lvl (ctx + 1)) (w : Nat) (ρ : Fin ctx → Nat) :
    evalRelOPV1_i α (.comp f (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)))
        (consEnv w ρ) =
      evalRelOPV1_i α f (consEnv (fstNat w) ρ) := by
  rw [evalRelOPV1_i]; congr 1; funext j; cases j using Fin.cases <;>
    simp [evalRelOPV1_i_fst, evalRelOPV1_i]

/-- Shifted second-projection composition lemma for `evalRelOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_comp_snd_shift (α : Oracle) {lvl ctx : Nat}
    (f : RelOraclePV1Func_i lvl (ctx + 1)) (w : Nat) (ρ : Fin ctx → Nat) :
    evalRelOPV1_i α (.comp f (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
        (consEnv w ρ) =
      evalRelOPV1_i α f (consEnv (sndNat w) ρ) := by
  rw [evalRelOPV1_i]; congr 1; funext j; cases j using Fin.cases <;>
    simp [evalRelOPV1_i_snd, evalRelOPV1_i]

/-- Shifted zero-argument composition lemma for `evalRelOPV1_i`. -/
@[simp] theorem evalRelOPV1_i_comp_zero_shift (α : Oracle) {lvl ctx : Nat}
    (f : RelOraclePV1Func_i lvl (ctx + 1)) (ρ : Fin ctx → Nat) :
    evalRelOPV1_i α (.comp f (Fin.cases (.zero ctx) (fun i => .proj i))) ρ =
      evalRelOPV1_i α f (consEnv 0 ρ) := by
  rw [evalRelOPV1_i]; congr 1; funext j; cases j using Fin.cases <;> rfl

/-- One-step `LRN` evaluation with identical step branches for `m + 1`. -/
@[simp] theorem evalRelOPV1_i_lrn_same_succ (α : Oracle) {lvl k : Nat}
    (base : RelOraclePV1Func_i lvl k) (step : RelOraclePV1Func_i lvl (k + 2))
    (bd : RelOraclePV1Func_i lvl (k + 1)) (m : Nat) (rest : Fin k → Nat) :
    evalRelOPV1_i α (.lrn base step step bd) (consEnv (m + 1) rest) =
      min (evalRelOPV1_i α step (consEnv (m + 1)
          (consEnv (evalRelOPV1_i α (.lrn base step step bd)
            (consEnv ((m + 1) / 2) rest)) rest)))
        (evalRelOPV1_i α bd (consEnv (m + 1) rest)) := by
  simp only [evalRelOPV1_i, tailEnv_consEnv, consEnv_zero, evalLRN, ite_self]

/-- Polynomial bit-length bound `relOPV1LenPoly f` for `RelOraclePV1Func_i lvl k`. -/
def relOPV1LenPoly : ∀ {lvl k : Nat}, RelOraclePV1Func_i lvl k → PolyBound
  | _, _, .zero _ => PolyBound.const 0
  | _, _, .proj _ => PolyBound.id
  | _, _, .s0 => PolyBound.id.add (PolyBound.const 1)
  | _, _, .s1 => PolyBound.id.add (PolyBound.const 1)
  | _, _, .half => PolyBound.id
  | _, _, .smash => (PolyBound.id.mul PolyBound.id).add (PolyBound.const 1)
  | _, _, .cond => PolyBound.id
  | _, _, .eqB => PolyBound.const 1
  | _, _, .leB => PolyBound.const 1
  | _, _, .comp f args => (relOPV1LenPoly f).comp (maxPolyFin (fun j => relOPV1LenPoly (args j)))
  | _, _, .lrn base _ _ bd => (relOPV1LenPoly base).max (relOPV1LenPoly bd)
  | _, _, .oracle => PolyBound.id
  | _, _, .sigmaOracle _ _ => PolyBound.const 1

private theorem maxBitLen_map_le' {m : Nat} (g : Fin m → Nat) (B : Nat)
    (h : ∀ j, bitLen (g j) ≤ B) : maxBitLen g ≤ B := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m' ih =>
      simp only [maxBitLen]
      exact Nat.max_le.mpr ⟨h 0, ih (fun j => g j.succ) (fun j => h j.succ)⟩

/-- Every `RelOraclePV1Func_i lvl k` has polynomially bounded output bit-length
`bitLen (evalRelOPV1_i α f xs) ≤ (relOPV1LenPoly f).eval (maxBitLen xs)` across all oracles `α`. -/
theorem relOPV1_i_poly_bitLen (α : Oracle) :
    ∀ {lvl k : Nat} (f : RelOraclePV1Func_i lvl k) (xs : Fin k → Nat),
      bitLen (evalRelOPV1_i α f xs) ≤ (relOPV1LenPoly f).eval (maxBitLen xs)
  | _, _, .zero _, _ => by simp [evalRelOPV1_i, bitLen_zero]
  | _, _, .proj i, xs => by
      simp only [evalRelOPV1_i, relOPV1LenPoly, PolyBound.eval_id]
      exact Nat.le_trans (bitLen_le_maxBitLen xs i) (Nat.le_succ _)
  | _, _, .s0, xs => by
      simp only [evalRelOPV1_i, relOPV1LenPoly]
      have h1 : bitLen (2 * xs 0) ≤ bitLen (xs 0) + 1 := by
        cases hx0 : xs 0 with
        | zero => simp [bitLen_zero]
        | succ m =>
            rw [bitLen_pos (by omega)]
            have hdiv : (2 * (m + 1)) / 2 = m + 1 := by omega
            rw [hdiv]
      have h2 := bitLen_le_maxBitLen xs 0
      have h3 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) (maxBitLen xs)
      rw [PolyBound.eval_id, PolyBound.eval_const] at h3; omega
  | _, _, .s1, xs => by
      simp only [evalRelOPV1_i, relOPV1LenPoly]
      have h1 : bitLen (2 * xs 0 + 1) ≤ bitLen (xs 0) + 1 := by
        rw [bitLen_pos (by omega)]
        have hdiv : (2 * xs 0 + 1) / 2 = xs 0 := by omega
        rw [hdiv]
      have h2 := bitLen_le_maxBitLen xs 0
      have h3 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) (maxBitLen xs)
      rw [PolyBound.eval_id, PolyBound.eval_const] at h3; omega
  | _, _, .half, xs => by
      simp only [evalRelOPV1_i, relOPV1LenPoly, PolyBound.eval_id]
      exact Nat.le_trans (bitLen_mono (Nat.div_le_self _ _))
        (Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _))
  | _, _, .smash, xs => by
      simp only [evalRelOPV1_i, relOPV1LenPoly, bitLen_smash]
      have h0 := bitLen_le_maxBitLen xs 0
      have h1 := bitLen_le_maxBitLen xs 1
      have hadd := PolyBound.le_eval_add (PolyBound.id.mul PolyBound.id) (PolyBound.const 1)
        (maxBitLen xs)
      have hmul : bitLen (xs 0) * bitLen (xs 1) ≤
          (PolyBound.id.mul PolyBound.id).eval (maxBitLen xs) := by
        simp only [PolyBound.eval, PolyBound.id, PolyBound.mul, Nat.one_mul,
          Nat.pow_add, Nat.pow_one]
        have hsq := Nat.mul_le_mul h0 h1
        have hle : maxBitLen xs * maxBitLen xs ≤ (maxBitLen xs + 1) * (maxBitLen xs + 1) := by
          nlinarith
        omega
      rw [PolyBound.eval_const] at hadd; omega
  | _, _, .cond, xs => by
      simp only [evalRelOPV1_i, relOPV1LenPoly, PolyBound.eval_id]
      split
      · exact Nat.le_trans (bitLen_le_maxBitLen xs 2) (Nat.le_succ _)
      · exact Nat.le_trans (bitLen_le_maxBitLen xs 1) (Nat.le_succ _)
  | _, _, .eqB, xs => by
      simp only [evalRelOPV1_i, relOPV1LenPoly, PolyBound.eval_const]
      split <;> simp [bitLen_one, bitLen_zero]
  | _, _, .leB, xs => by
      simp only [evalRelOPV1_i, relOPV1LenPoly, PolyBound.eval_const]
      split <;> simp [bitLen_one, bitLen_zero]
  | _, _, .comp f args, xs => by
      simp only [evalRelOPV1_i, relOPV1LenPoly]
      have hf := relOPV1_i_poly_bitLen α f (fun j => evalRelOPV1_i α (args j) xs)
      have hmb : maxBitLen (fun j => evalRelOPV1_i α (args j) xs) ≤
          (maxPolyFin (fun j => relOPV1LenPoly (args j))).eval (maxBitLen xs) :=
        maxBitLen_map_le' _ _ fun j =>
          Nat.le_trans (relOPV1_i_poly_bitLen α (args j) xs)
            (le_eval_maxPolyFin (fun j => relOPV1LenPoly (args j)) j (maxBitLen xs))
      exact Nat.le_trans hf
        (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
  | _, _, .lrn base h0 h1 bd, xs => by
      simp only [evalRelOPV1_i, relOPV1LenPoly]
      have hm : maxBitLen (tailEnv xs) ≤ maxBitLen xs := maxBitLen_tailEnv_le xs
      cases hx0 : xs 0 with
      | zero =>
          simp only [evalLRN]
          exact Nat.le_trans (relOPV1_i_poly_bitLen α base (tailEnv xs))
            (Nat.le_trans (PolyBound.eval_mono _ hm) (PolyBound.le_eval_max_left _ _ _))
      | succ m =>
          rw [evalLRN]
          have hcons : consEnv (m + 1) (tailEnv xs) = xs := by
            funext j; cases j using Fin.cases with
            | zero => exact hx0.symm
            | succ q => rfl
          rw [hcons]
          exact Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
            (Nat.le_trans (relOPV1_i_poly_bitLen α bd xs) (PolyBound.le_eval_max_right _ _ _))
  | _, _, .oracle, xs => by
      simp only [evalRelOPV1_i, relOPV1LenPoly, PolyBound.eval_id]
      exact Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
        (Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _))
  | _, _, .sigmaOracle _ _, xs => by
      simp only [evalRelOPV1_i, relOPV1LenPoly, PolyBound.eval_const]
      split <;> simp [bitLen_one, bitLen_zero]

/-- Binary-search maximization helper `relBinSearchMaxVar_i pred` over `(B, xs)` at level
`lvl + 1`. -/
def relBinSearchMaxVar_i {lvl k : Nat} (pred : RelOraclePV1Func_i lvl (k + 1)) :
    RelOraclePV1Func_i (lvl + 1) (k + 1) :=
  let s4 : RelOraclePV1Func_i lvl (k + 4) :=
    .comp (.ofPV1 lvl halvePowFunc) (vec2 (.proj 3) (.proj 1))
  let cand4 : RelOraclePV1Func_i lvl (k + 4) := .comp (.ofPV1 lvl addFunc) (vec2 (.proj 2) s4)
  let inRange : RelOraclePV1Func_i lvl (k + 4) := .comp .leB (vec2 cand4 (.proj 0))
  let pred4 : RelOraclePV1Func_i lvl (k + 4) :=
    .comp pred (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ.succ))
  let qOracle : RelOraclePV1Func_i (lvl + 1) (k + 3) :=
    .sigmaOracle (.proj 2) (relAndBoolOPV1_i inRange pred4)
  let s3 : RelOraclePV1Func_i (lvl + 1) (k + 3) :=
    .comp (.ofPV1 (lvl + 1) halvePowFunc) (vec2 (.proj 2) (.proj 0))
  let cand3 : RelOraclePV1Func_i (lvl + 1) (k + 3) :=
    .comp (.ofPV1 (lvl + 1) addFunc) (vec2 (.proj 1) s3)
  let step : RelOraclePV1Func_i (lvl + 1) (k + 3) := relIteOPV1_i qOracle cand3 (.proj 1)
  let loop : RelOraclePV1Func_i (lvl + 1) (k + 2) := .lrn (.zero (k + 1)) step step (.proj 1)
  let topPow : RelOraclePV1Func_i (lvl + 1) (k + 1) :=
    .comp (.ofPV1 (lvl + 1) halvePowFunc) (vec2 (.proj 0) (relOneOPV1_i (k + 1)))
  relIteOPV1_i (.proj 0) (.comp loop (Fin.cases topPow (fun i => .proj i))) (.zero (k + 1))

/-- Bounded binary-search maximization `relBinSearchMax_i bd pred` in `RelOraclePV1Func_i (lvl + 1)`. -/
def relBinSearchMax_i {lvl k : Nat} (bd : RelOraclePV1Func_i (lvl + 1) k)
    (pred : RelOraclePV1Func_i lvl (k + 1)) : RelOraclePV1Func_i (lvl + 1) k :=
  .comp (relBinSearchMaxVar_i pred) (Fin.cases bd (fun i => .proj i))

/-- `O(|t|)` sharp-index binary search `relBinSearchLog_i t pred` over `0..|t|`. -/
def relBinSearchLog_i {lvl k : Nat} (t : RelOraclePV1Func_i (lvl + 1) k)
    (pred : RelOraclePV1Func_i lvl (k + 1)) : RelOraclePV1Func_i (lvl + 1) k :=
  relBinSearchMax_i (.comp (.ofPV1 (lvl + 1) bitLenFunc) (fun _ => t)) pred

private def maxWitNat' (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (n + 1) then n + 1 else maxWitNat' p n

private theorem maxWitNat'_le (p : Nat → Bool) : ∀ n, maxWitNat' p n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
      dsimp only [maxWitNat']; split
      · exact Nat.le_refl _
      · exact Nat.le_trans (maxWitNat'_le p n) (Nat.le_succ n)

private theorem maxWitNat'_spec (p : Nat → Bool) : ∀ {n w0 : Nat}, w0 ≤ n → p w0 = true →
    p (maxWitNat' p n) = true ∧ ∀ w, w ≤ n → p w = true → w ≤ maxWitNat' p n
  | 0, w0, hw0, hp0 => by
      have h0 : w0 = 0 := by omega
      subst h0; exact ⟨hp0, fun w hw _ => by omega⟩
  | n + 1, w0, hw0, hp0 => by
      dsimp only [maxWitNat']
      cases hc : p (n + 1) with
      | true => exact ⟨hc, fun w hw _ => hw⟩
      | false =>
          have hlt : w0 ≤ n := by
            by_contra hge; have heq : w0 = n + 1 := by omega
            rw [heq] at hp0; rw [hc] at hp0; cases hp0
          obtain ⟨hok, hmax⟩ := maxWitNat'_spec p hlt hp0
          refine ⟨hok, fun w hw hpw => ?_⟩
          have hwlt : w ≤ n := by
            by_contra hge; have heq : w = n + 1 := by omega
            rw [heq] at hpw; rw [hc] at hpw; cases hpw
          exact hmax w hwlt hpw

private theorem bitLen_two_pow_h' : ∀ m : Nat, bitLen (2 ^ m) = m + 1
  | 0 => by simp [bitLen_one]
  | m + 1 => by
      rw [bitLen_pos (Nat.ne_of_gt (Nat.two_pow_pos (m + 1))), Nat.pow_succ,
        Nat.mul_div_left _ (by omega : 0 < 2), bitLen_two_pow_h' m]

/-- Exact maximization specification of `relBinSearchMaxVar_i` over every oracle `α`. -/
theorem evalRelOPV1_i_binSearchMaxVar_i (α : Oracle) {lvl k : Nat}
    (pred : RelOraclePV1Func_i lvl (k + 1)) (B : Nat) (xs : Fin k → Nat)
    (hex : ∃ w : Nat, w ≤ B ∧ evalRelOPV1_i α pred (consEnv w xs) ≠ 0) :
    let wMax := evalRelOPV1_i α (relBinSearchMaxVar_i pred) (consEnv B xs)
    wMax ≤ B ∧ evalRelOPV1_i α pred (consEnv wMax xs) ≠ 0 ∧
      (∀ w : Nat, w ≤ B → evalRelOPV1_i α pred (consEnv w xs) ≠ 0 → w ≤ wMax) := by
  let p : Nat → Bool := fun w => decide (evalRelOPV1_i α pred (consEnv w xs) ≠ 0)
  let wStar := maxWitNat' p B
  have hwStar_le : wStar ≤ B := maxWitNat'_le p B
  obtain ⟨w0, hw0_le, hw0_ok⟩ := hex
  obtain ⟨hwStar_ok, hwStar_max⟩ := maxWitNat'_spec p hw0_le (decide_eq_true hw0_ok)
  have hwStar_ne : evalRelOPV1_i α pred (consEnv wStar xs) ≠ 0 := of_decide_eq_true hwStar_ok
  cases B with
  | zero =>
      have hw0 : wStar = 0 := by omega
      have hz0 : evalRelOPV1_i α (relBinSearchMaxVar_i pred) (consEnv 0 xs) = 0 := by
        simp only [relBinSearchMaxVar_i, evalRelOPV1_i_ite, evalRelOPV1_i, consEnv_zero, ↓reduceIte]
      rw [hz0]
      exact ⟨Nat.zero_le 0, by rw [← hw0]; exact hwStar_ne, fun w hw _ => by omega⟩
  | succ b =>
      let Bv := b + 1
      let m := bitLen Bv
      have hm_pos : 1 ≤ m := by dsimp only [m]; rw [bitLen_pos (Nat.succ_ne_zero b)]; omega
      have hBv_lt : Bv < 2 ^ m := bitLen_le_iff_lt_two_pow.mp (Nat.le_refl m)
      let s4 : RelOraclePV1Func_i lvl (k + 4) :=
        .comp (.ofPV1 lvl halvePowFunc) (vec2 (.proj 3) (.proj 1))
      let cand4 : RelOraclePV1Func_i lvl (k + 4) :=
        .comp (.ofPV1 lvl addFunc) (vec2 (.proj 2) s4)
      let inRange : RelOraclePV1Func_i lvl (k + 4) := .comp .leB (vec2 cand4 (.proj 0))
      let pred4 : RelOraclePV1Func_i lvl (k + 4) :=
        .comp pred (Fin.cases (.proj 0) (fun j => .proj j.succ.succ.succ.succ))
      let qOracle : RelOraclePV1Func_i (lvl + 1) (k + 3) :=
        .sigmaOracle (.proj 2) (relAndBoolOPV1_i inRange pred4)
      let s3 : RelOraclePV1Func_i (lvl + 1) (k + 3) :=
        .comp (.ofPV1 (lvl + 1) halvePowFunc) (vec2 (.proj 2) (.proj 0))
      let cand3 : RelOraclePV1Func_i (lvl + 1) (k + 3) :=
        .comp (.ofPV1 (lvl + 1) addFunc) (vec2 (.proj 1) s3)
      let step : RelOraclePV1Func_i (lvl + 1) (k + 3) := relIteOPV1_i qOracle cand3 (.proj 1)
      let loop : RelOraclePV1Func_i (lvl + 1) (k + 2) := .lrn (.zero (k + 1)) step step (.proj 1)
      have hloop : ∀ (j : Nat), j ≤ m →
          let c := if j = 0 then 0 else 2 ^ (j - 1)
          let lo := evalRelOPV1_i α loop (consEnv c (consEnv Bv xs))
          lo ≤ wStar ∧ wStar < lo + 2 ^ (m - j) := by
        intro j
        induction j with
        | zero =>
            intro _
            dsimp only; simp only [↓reduceIte, loop, evalRelOPV1_i, tailEnv_consEnv, consEnv_zero,
              evalLRN, Nat.sub_zero]
            exact ⟨Nat.zero_le _, by omega⟩
        | succ r ih =>
            intro hr
            have ih' := ih (by omega)
            have hc_div : 2 ^ r / 2 = if r = 0 then 0 else 2 ^ (r - 1) := by
              cases r with
              | zero => rfl
              | succ r' =>
                  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.pow_succ,
                    Nat.mul_div_left _ (by omega : 0 < 2)]
            dsimp only; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
            have hsucc : ∃ q : Nat, 2 ^ r = q + 1 := ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩
            rcases hsucc with ⟨q, hq⟩
            have hprev_eq : evalRelOPV1_i α loop (consEnv (2 ^ r) (consEnv Bv xs)) =
                min (evalRelOPV1_i α step (consEnv (2 ^ r)
                  (consEnv (evalRelOPV1_i α loop
                    (consEnv (if r = 0 then 0 else 2 ^ (r - 1)) (consEnv Bv xs)))
                    (consEnv Bv xs)))) Bv := by
              simp only [loop, evalRelOPV1_i, tailEnv_consEnv, consEnv_zero, consEnv_one]
              rw [hq, evalLRN, ← hq, hc_div]; simp only [ite_self]
            rw [hprev_eq]
            set prev := evalRelOPV1_i α loop
              (consEnv (if r = 0 then 0 else 2 ^ (r - 1)) (consEnv Bv xs))
            have hbl_c : bitLen (2 ^ r) = r + 1 := bitLen_two_pow_h' r
            have hstepVal : evalPV1Pure halvePowFunc (vec2 Bv (2 ^ r)) = 2 ^ (m - (r + 1)) := by
              rw [evalPV1Pure_halvePowFunc]; simp only [vec2_zero, vec2_one, hbl_c]; rfl
            have hstep_ev : evalRelOPV1_i α s3 (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) =
                2 ^ (m - (r + 1)) := by
              simp only [s3, evalRelOPV1_i, evalRelOPV1_i_ofPV1]
              convert hstepVal using 2; funext q'; cases q' using Fin.cases with
              | zero => rfl
              | succ t' => rw [Subsingleton.elim t' 0]; rfl
            have hcand_ev : evalRelOPV1_i α cand3 (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) =
                prev + 2 ^ (m - (r + 1)) := by
              simp only [cand3, evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_addFunc, vec2_zero,
                vec2_one, consEnv_zero, consEnv_one, consEnv_succ, hstep_ev]
            have hq_iff : evalRelOPV1_i α qOracle (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) ≠ 0 ↔
                ∃ w : Nat, w ≤ Bv ∧ prev + 2 ^ (m - (r + 1)) ≤ w ∧ evalRelOPV1_i α pred (consEnv w xs) ≠ 0 := by
              dsimp only [qOracle]
              rw [evalRelOPV1_i_sigmaOracle_ne_zero_iff]
              simp only [evalRelOPV1_i, consEnv_zero, consEnv_one, consEnv_succ, evalRelOPV1_i_andBool]
              constructor
              · rintro ⟨w, hw, hboth⟩
                have hb1 : evalRelOPV1_i α inRange (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs)))) ≠ 0 ∧
                    evalRelOPV1_i α pred4 (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs)))) ≠ 0 := by
                  by_contra hn; simp [hn] at hboth
                have hle : prev + 2 ^ (m - (r + 1)) ≤ w := by
                  have h1 := hb1.1
                  simp only [inRange, cand4, s4, evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_addFunc,
                    vec2_zero, vec2_one, consEnv_zero, consEnv_one, consEnv_succ] at h1
                  have hs4_eq : evalPV1Pure halvePowFunc
                      (fun j => evalRelOPV1_i α (lvl := lvl) (vec2 (.proj 3) (.proj 1) j)
                        (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))))) =
                      2 ^ (m - (r + 1)) := by
                    convert hstepVal using 2; funext q'; cases q' using Fin.cases with
                    | zero => rfl
                    | succ t' => rw [Subsingleton.elim t' 0]; rfl
                  rw [hs4_eq] at h1
                  by_contra hlt; simp [hlt] at h1
                have hpred4_arg : (fun j => evalRelOPV1_i α (lvl := lvl) (Fin.cases (.proj 0)
                    (fun j => .proj j.succ.succ.succ.succ) j)
                    (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))))) =
                    consEnv w xs := by
                  funext j; cases j using Fin.cases with
                  | zero => rfl
                  | succ q => simp only [Fin.cases_succ, evalRelOPV1_i, consEnv_succ]
                have hpv : evalRelOPV1_i α pred (consEnv w xs) ≠ 0 := by
                  simpa only [pred4, evalRelOPV1_i, hpred4_arg] using hb1.2
                exact ⟨w, hw, hle, hpv⟩
              · rintro ⟨w, hw, hle, hpv⟩
                refine ⟨w, hw, ?_⟩
                have hin : evalRelOPV1_i α inRange
                    (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs)))) ≠ 0 := by
                  simp only [inRange, cand4, s4, evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_addFunc,
                    vec2_zero, vec2_one, consEnv_zero, consEnv_one, consEnv_succ]
                  have hs4_eq : evalPV1Pure halvePowFunc
                      (fun j => evalRelOPV1_i α (lvl := lvl) (vec2 (.proj 3) (.proj 1) j)
                        (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))))) =
                      2 ^ (m - (r + 1)) := by
                    convert hstepVal using 2; funext q'; cases q' using Fin.cases with
                    | zero => rfl
                    | succ t' => rw [Subsingleton.elim t' 0]; rfl
                  rw [hs4_eq]; simp [hle]
                have hpred4_arg : (fun j => evalRelOPV1_i α (lvl := lvl) (Fin.cases (.proj 0)
                    (fun j => .proj j.succ.succ.succ.succ) j)
                    (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))))) =
                    consEnv w xs := by
                  funext j; cases j using Fin.cases with
                  | zero => rfl
                  | succ q => simp only [Fin.cases_succ, evalRelOPV1_i, consEnv_succ]
                have hp4 : evalRelOPV1_i α pred4
                    (consEnv w (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs)))) ≠ 0 := by
                  simpa only [pred4, evalRelOPV1_i, hpred4_arg] using hpv
                simp [hin, hp4]
            have hpow_split : 2 ^ (m - r) = 2 ^ (m - (r + 1)) + 2 ^ (m - (r + 1)) := by
              have heq : m - r = (m - (r + 1)) + 1 := by omega
              rw [heq, Nat.pow_succ]; omega
            simp only [step, evalRelOPV1_i_ite, hcand_ev, evalRelOPV1_i, consEnv_zero, consEnv_one,
              consEnv_succ]
            by_cases hq0 : evalRelOPV1_i α qOracle (consEnv (2 ^ r) (consEnv prev (consEnv Bv xs))) = 0
            · simp only [hq0, ↓reduceIte]
              have hmin : min prev Bv = prev := Nat.min_eq_left (Nat.le_trans ih'.1 hwStar_le)
              rw [hmin]
              refine ⟨ih'.1, ?_⟩
              by_contra hge
              have hqne := hq_iff.mpr ⟨wStar, hwStar_le, by omega, hwStar_ne⟩
              exact hqne hq0
            · simp only [hq0, ↓reduceIte]
              obtain ⟨w1, hw1_le, hw1_ge, hw1_ok⟩ := hq_iff.mp hq0
              have hw1_le_star : w1 ≤ wStar := hwStar_max w1 hw1_le (decide_eq_true hw1_ok)
              have hcand_le_star : prev + 2 ^ (m - (r + 1)) ≤ wStar := Nat.le_trans hw1_ge hw1_le_star
              have hmin : min (prev + 2 ^ (m - (r + 1))) Bv = prev + 2 ^ (m - (r + 1)) :=
                Nat.min_eq_left (Nat.le_trans hcand_le_star hwStar_le)
              rw [hmin]; omega
      have hfinal := hloop m (Nat.le_refl m)
      have htop : evalRelOPV1_i α (.comp (.ofPV1 (lvl + 1) halvePowFunc)
          (vec2 (.proj 0) (relOneOPV1_i (k + 1)))) (consEnv Bv xs) = 2 ^ (m - 1) := by
        simp only [evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_halvePowFunc, evalRelOPV1_i_one,
          vec2_zero, vec2_one, consEnv_zero, bitLen_one]; rfl
      have hres_eq : evalRelOPV1_i α (relBinSearchMaxVar_i pred) (consEnv Bv xs) =
          evalRelOPV1_i α loop (consEnv (2 ^ (m - 1)) (consEnv Bv xs)) := by
        dsimp only [relBinSearchMaxVar_i]
        rw [evalRelOPV1_i_ite]
        have hnz : evalRelOPV1_i α (.proj (lvl := lvl + 1) 0) (consEnv Bv xs) ≠ 0 := Nat.succ_ne_zero b
        simp only [hnz, ↓reduceIte]
        rw [evalRelOPV1_i]
        congr 1; funext i; cases i using Fin.cases with
        | zero => exact htop
        | succ _ => rfl
      rw [hres_eq]
      have hmin_star : evalRelOPV1_i α loop (consEnv (2 ^ (m - 1)) (consEnv Bv xs)) = wStar := by
        have hmeq : (if m = 0 then 0 else 2 ^ (m - 1)) = 2 ^ (m - 1) :=
          ite_eq_right_iff.mpr (fun hm => absurd hm (Nat.ne_of_gt hm_pos))
        simp only [hmeq, Nat.sub_self, Nat.pow_zero] at hfinal; omega
      rw [hmin_star]
      exact ⟨hwStar_le, hwStar_ne, fun w hw hok => hwStar_max w hw (decide_eq_true hok)⟩

/-- Exact maximization specification of `relBinSearchMax_i` over every oracle `α`. -/
theorem evalRelOPV1_i_binSearchMax_i (α : Oracle) {lvl k : Nat}
    (bd : RelOraclePV1Func_i (lvl + 1) k) (pred : RelOraclePV1Func_i lvl (k + 1)) (xs : Fin k → Nat)
    (hex : ∃ w : Nat, w ≤ evalRelOPV1_i α bd xs ∧ evalRelOPV1_i α pred (consEnv w xs) ≠ 0) :
    let wMax := evalRelOPV1_i α (relBinSearchMax_i bd pred) xs
    wMax ≤ evalRelOPV1_i α bd xs ∧ evalRelOPV1_i α pred (consEnv wMax xs) ≠ 0 ∧
      (∀ w : Nat, w ≤ evalRelOPV1_i α bd xs → evalRelOPV1_i α pred (consEnv w xs) ≠ 0 → w ≤ wMax) := by
  have hvar := evalRelOPV1_i_binSearchMaxVar_i α pred (evalRelOPV1_i α bd xs) xs hex
  have heq : evalRelOPV1_i α (relBinSearchMax_i bd pred) xs =
      evalRelOPV1_i α (relBinSearchMaxVar_i pred) (consEnv (evalRelOPV1_i α bd xs) xs) := by
    simp only [relBinSearchMax_i, evalRelOPV1_i]; congr 1; funext i; cases i using Fin.cases <;> rfl
  simpa only [heq] using hvar

/-- Exact specification of sharp-index binary search `relBinSearchLog_i t pred`. -/
theorem evalRelOPV1_i_binSearchLog_i (α : Oracle) {lvl k : Nat}
    (t : RelOraclePV1Func_i (lvl + 1) k) (pred : RelOraclePV1Func_i lvl (k + 1)) (xs : Fin k → Nat)
    (hex : ∃ j ≤ bitLen (evalRelOPV1_i α t xs), evalRelOPV1_i α pred (consEnv j xs) ≠ 0) :
    let jMax := evalRelOPV1_i α (relBinSearchLog_i t pred) xs
    jMax ≤ bitLen (evalRelOPV1_i α t xs) ∧ evalRelOPV1_i α pred (consEnv jMax xs) ≠ 0 ∧
      (∀ j ≤ bitLen (evalRelOPV1_i α t xs), evalRelOPV1_i α pred (consEnv j xs) ≠ 0 → j ≤ jMax) := by
  have hbd : evalRelOPV1_i α (.comp (.ofPV1 (lvl + 1) bitLenFunc) (fun _ => t)) xs =
      bitLen (evalRelOPV1_i α t xs) := by
    simp only [evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_bitLenFunc]
  simpa only [relBinSearchLog_i, hbd] using
    evalRelOPV1_i_binSearchMax_i α (.comp (.ofPV1 (lvl + 1) bitLenFunc) (fun _ => t)) pred xs
      (by simpa only [hbd] using hex)

/-- Level-`lvl` sequence builder `relBuildSeqOPV1_i lenTerm widthMask entryFn` packing
`entryFn(0, xs), ..., entryFn(|lenTerm(xs)|, xs)` into a single `seqGetNat`-indexed code. -/
def relBuildSeqOPV1_i {lvl k : Nat} (lenTerm widthMask : RelOraclePV1Func_i lvl k)
    (entryFn : RelOraclePV1Func_i lvl (k + 1)) : RelOraclePV1Func_i lvl k :=
  let base : RelOraclePV1Func_i lvl k :=
    .comp entryFn (Fin.cases (.zero k) (fun i => .proj i))
  let yCur : RelOraclePV1Func_i lvl (k + 2) :=
    .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let wm2 : RelOraclePV1Func_i lvl (k + 2) :=
    .comp widthMask (fun i => .proj i.succ.succ)
  let valCur : RelOraclePV1Func_i lvl (k + 2) :=
    .comp entryFn (Fin.cases yCur (fun i => .proj i.succ.succ))
  let step : RelOraclePV1Func_i lvl (k + 2) :=
    .comp (.ofPV1 lvl padAppendPV1Func) (vec3 wm2 (.proj 1) valCur)
  let bd : RelOraclePV1Func_i lvl (k + 1) :=
    .comp (.ofPV1 lvl (polyBoundFunc 2 ⟨1, 2, by omega⟩))
      (vec2 (.proj 0) (.comp widthMask (fun i => .proj i.succ)))
  let arrLoop : RelOraclePV1Func_i lvl (k + 1) := .lrn base step step bd
  let arr : RelOraclePV1Func_i lvl k :=
    .comp arrLoop (Fin.cases lenTerm (fun i => .proj i))
  let hdr : RelOraclePV1Func_i lvl k := relPairOPV1_i widthMask lenTerm
  relPairOPV1_i hdr arr

private theorem bitLen_le_maxBitLen_vec2' (a b : Nat) :
    bitLen a ≤ maxBitLen (vec2 a b) ∧ bitLen b ≤ maxBitLen (vec2 a b) :=
  ⟨bitLen_le_maxBitLen (vec2 a b) 0, bitLen_le_maxBitLen (vec2 a b) 1⟩

/-- Exact entry-retrieval specification of `relBuildSeqOPV1_i` across every oracle `α`. -/
theorem evalRelOPV1_i_buildSeqOPV1_i (α : Oracle) {lvl k : Nat}
    (lenTerm widthMask : RelOraclePV1Func_i lvl k) (entryFn : RelOraclePV1Func_i lvl (k + 1))
    (xs : Fin k → Nat)
    (hfit : ∀ y ≤ bitLen (evalRelOPV1_i α lenTerm xs),
      bitLen (evalRelOPV1_i α entryFn (consEnv y xs)) ≤ bitLen (evalRelOPV1_i α widthMask xs)) :
    ∀ y ≤ bitLen (evalRelOPV1_i α lenTerm xs),
      seqGetNat (evalRelOPV1_i α (relBuildSeqOPV1_i lenTerm widthMask entryFn) xs) y =
        evalRelOPV1_i α entryFn (consEnv y xs) := by
  let wm := evalRelOPV1_i α widthMask xs
  let L := evalRelOPV1_i α lenTerm xs
  let base : RelOraclePV1Func_i lvl k := .comp entryFn (Fin.cases (.zero k) (fun i => .proj i))
  let yCur : RelOraclePV1Func_i lvl (k + 2) := .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let wm2 : RelOraclePV1Func_i lvl (k + 2) := .comp widthMask (fun i => .proj i.succ.succ)
  let valCur : RelOraclePV1Func_i lvl (k + 2) :=
    .comp entryFn (Fin.cases yCur (fun i => .proj i.succ.succ))
  let step : RelOraclePV1Func_i lvl (k + 2) :=
    .comp (.ofPV1 lvl padAppendPV1Func) (vec3 wm2 (.proj 1) valCur)
  let bd : RelOraclePV1Func_i lvl (k + 1) :=
    .comp (.ofPV1 lvl (polyBoundFunc 2 ⟨1, 2, by omega⟩))
      (vec2 (.proj 0) (.comp widthMask (fun i => .proj i.succ)))
  let arrLoop : RelOraclePV1Func_i lvl (k + 1) := .lrn base step step bd
  have hloop : ∀ c : Nat, bitLen c ≤ bitLen L →
      let arr := evalRelOPV1_i α arrLoop (consEnv c xs)
      bitLen arr ≤ (bitLen c + 1) * bitLen wm ∧
      ∀ y ≤ bitLen c, seqGetNat (pairNat (pairNat wm c) arr) y =
        evalRelOPV1_i α entryFn (consEnv y xs) := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
        intro hc
        cases c with
        | zero =>
            have h0 : evalRelOPV1_i α arrLoop (consEnv 0 xs) = evalRelOPV1_i α entryFn (consEnv 0 xs) := by
              simp only [arrLoop, evalRelOPV1_i, tailEnv_consEnv, consEnv_zero, evalLRN, base]
              congr 1; funext i; cases i using Fin.cases <;> rfl
            rw [h0, bitLen_zero]
            have hf0 := hfit 0 (Nat.zero_le _)
            refine ⟨by simpa only [Nat.zero_add, Nat.one_mul] using hf0, fun y hy => ?_⟩
            have hy0 : y = 0 := by omega
            subst hy0
            simp only [seqGetNat, fstNat_pairNat, sndNat_pairNat, bitLen_zero, Nat.sub_self,
              Nat.zero_mul, Nat.pow_zero, Nat.div_one]
            exact Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp hf0)
        | succ m =>
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            have ih' := ih ((m + 1) / 2) (by omega) (by omega)
            set prev := evalRelOPV1_i α arrLoop (consEnv ((m + 1) / 2) xs)
            set curVal := evalRelOPV1_i α entryFn (consEnv (bitLen (m + 1)) xs)
            have hval_fit : bitLen curVal ≤ bitLen wm := hfit (bitLen (m + 1)) hc
            have hpa_bl : bitLen (padAppendNat wm prev curVal) ≤ (bitLen (m + 1) + 1) * bitLen wm := by
              have h1 := bitLen_padAppendNat_le wm prev curVal
              have h2 := ih'.1
              have hmul : (bitLen (m + 1) + 1) * bitLen wm =
                  (bitLen ((m + 1) / 2) + 1) * bitLen wm + bitLen wm := by
                rw [hbit, Nat.add_mul, Nat.one_mul]
              omega
            have hbd_ge : padAppendNat wm prev curVal ≤ evalRelOPV1_i α bd (consEnv (m + 1) xs) := by
              have hbd_ev : evalRelOPV1_i α bd (consEnv (m + 1) xs) =
                  evalPV1Pure (polyBoundFunc 2 ⟨1, 2, by omega⟩) (vec2 (m + 1) wm) := by
                simp only [bd, evalRelOPV1_i, evalRelOPV1_i_ofPV1]
                congr 1; funext j; cases j using Fin.cases with
                | zero => rfl
                | succ q => rw [Subsingleton.elim q 0]; rfl
              rw [hbd_ev]
              apply le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily
              have hmb := bitLen_le_maxBitLen_vec2' (m + 1) wm
              set M := maxBitLen (vec2 (m + 1) wm)
              have h1 : (bitLen (m + 1) + 1) * bitLen wm ≤ (M + 1) * (M + 1) :=
                Nat.mul_le_mul (by omega) (by omega)
              have hev : (⟨1, 2, by omega⟩ : PolyBound).eval M = (M + 1) * (M + 1) := by
                simp [PolyBound.eval, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
              rw [hev]; omega
            have hstep_ev : evalRelOPV1_i α step (consEnv (m + 1) (consEnv prev xs)) =
                padAppendNat wm prev curVal := by
              simp only [step, evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_padAppendPV1Func,
                vec3_zero, vec3_one, vec3_two]
              have hwm2 : evalRelOPV1_i α wm2 (consEnv (m + 1) (consEnv prev xs)) = wm := by
                dsimp only [wm2, wm]; rw [evalRelOPV1_i]; congr 1
              have hvc : evalRelOPV1_i α valCur (consEnv (m + 1) (consEnv prev xs)) = curVal := by
                dsimp only [valCur, yCur, curVal]; rw [evalRelOPV1_i]
                congr 1; funext j; cases j using Fin.cases with
                | zero => simp [evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_bitLenFunc]
                | succ _ => rfl
              rw [hwm2, hvc]; rfl
            have harr_eq : evalRelOPV1_i α arrLoop (consEnv (m + 1) xs) = padAppendNat wm prev curVal := by
              dsimp only [arrLoop]
              rw [evalRelOPV1_i, tailEnv_consEnv, consEnv_zero, evalLRN]
              simp only [ite_self]
              change min (evalRelOPV1_i α step (consEnv (m + 1) (consEnv prev xs)))
                (evalRelOPV1_i α bd (consEnv (m + 1) xs)) = _
              rw [hstep_ev]; exact Nat.min_eq_left hbd_ge
            rw [harr_eq]
            refine ⟨hpa_bl, fun y hy => ?_⟩
            rw [seqGetNat_padAppend_len wm prev curVal ((m + 1) / 2) (m + 1) y hbit hval_fit hy]
            by_cases hlast : y = bitLen (m + 1)
            · simp only [hlast, ↓reduceIte, curVal]
            · simp only [hlast, ↓reduceIte]; exact ih'.2 y (by omega)
  have hfin := hloop L (Nat.le_refl _)
  have hbuild_eq : evalRelOPV1_i α (relBuildSeqOPV1_i lenTerm widthMask entryFn) xs =
      pairNat (pairNat wm L) (evalRelOPV1_i α arrLoop (consEnv L xs)) := by
    dsimp only [relBuildSeqOPV1_i]
    rw [evalRelOPV1_i_pair, evalRelOPV1_i_pair]
    refine congrArg (pairNat (pairNat wm L)) ?_
    rw [evalRelOPV1_i]; congr 1; funext i; cases i using Fin.cases <;> rfl
  rw [hbuild_eq]
  exact hfin.2

/-- Level-`lvl` bounded universal sharp check `relAllSharpCheckOPV1_i t checkBody` testing
`∀ y ≤ |t|, checkBody(seqGet(w, y), y, ρ) ≠ 0`. -/
def relAllSharpCheckOPV1_i {lvl ctx : Nat} (t : RelPV1Term ctx)
    (checkBody : RelOraclePV1Func_i lvl (ctx + 2)) : RelOraclePV1Func_i lvl (ctx + 1) :=
  let base : RelOraclePV1Func_i lvl (ctx + 1) :=
    .comp checkBody
      (Fin.cases (relSeqGetOPV1_i (.proj 0) (.zero (ctx + 1)))
        (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
  let yCur : RelOraclePV1Func_i lvl (ctx + 3) :=
    .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let entCur : RelOraclePV1Func_i lvl (ctx + 3) := relSeqGetOPV1_i (.proj 2) yCur
  let callBody : RelOraclePV1Func_i lvl (ctx + 3) :=
    .comp checkBody (Fin.cases entCur (Fin.cases yCur (fun i => .proj i.succ.succ.succ)))
  let step : RelOraclePV1Func_i lvl (ctx + 3) := relAndBoolOPV1_i (.proj 1) callBody
  .comp (.lrn base step step (relOneOPV1_i (ctx + 2)))
    (Fin.cases (.comp (.ofRelPV1 lvl t.toFunc) (fun i => .proj i.succ)) (fun i => .proj i))

/-- Exact specification of `relAllSharpCheckOPV1_i` across every oracle `α`. -/
theorem evalRelOPV1_i_allSharpCheckOPV1_i (α : Oracle) {lvl ctx : Nat} (t : RelPV1Term ctx)
    (checkBody : RelOraclePV1Func_i lvl (ctx + 2))
    (prop : (Fin ctx → Nat) → Nat → Nat → Bool)
    (hcb : ∀ y v (ρ : Fin ctx → Nat),
      evalRelOPV1_i α checkBody (consEnv v (consEnv y ρ)) = if prop ρ y v then 1 else 0)
    (w : Nat) (ρ : Fin ctx → Nat) :
    evalRelOPV1_i α (relAllSharpCheckOPV1_i t checkBody) (consEnv w ρ) =
      if (List.range (bitLen (evalRelTerm α ρ t) + 1)).all (fun y => prop ρ y (seqGetNat w y))
      then 1 else 0 := by
  let base : RelOraclePV1Func_i lvl (ctx + 1) :=
    .comp checkBody
      (Fin.cases (relSeqGetOPV1_i (.proj 0) (.zero (ctx + 1)))
        (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
  let yCur : RelOraclePV1Func_i lvl (ctx + 3) := .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let entCur : RelOraclePV1Func_i lvl (ctx + 3) := relSeqGetOPV1_i (.proj 2) yCur
  let callBody : RelOraclePV1Func_i lvl (ctx + 3) :=
    .comp checkBody (Fin.cases entCur (Fin.cases yCur (fun i => .proj i.succ.succ.succ)))
  let step : RelOraclePV1Func_i lvl (ctx + 3) := relAndBoolOPV1_i (.proj 1) callBody
  let loop : RelOraclePV1Func_i lvl (ctx + 2) := .lrn base step step (relOneOPV1_i (ctx + 2))
  have hloop : ∀ c : Nat,
      evalRelOPV1_i α loop (consEnv c (consEnv w ρ)) =
        if (List.range (bitLen c + 1)).all (fun y => prop ρ y (seqGetNat w y)) then 1 else 0 := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
        cases c with
        | zero =>
            have h0 : evalRelOPV1_i α loop (consEnv 0 (consEnv w ρ)) =
                evalRelOPV1_i α base (consEnv w ρ) := by
              simp [loop, evalRelOPV1_i, evalLRN]
            have hb : evalRelOPV1_i α base (consEnv w ρ) =
                evalRelOPV1_i α checkBody (consEnv (seqGetNat w 0) (consEnv 0 ρ)) := by
              simp only [base, evalRelOPV1_i]; congr 1; funext j; cases j using Fin.cases with
              | zero => simp [evalRelOPV1_i_seqGet, evalRelOPV1_i]
              | succ q => cases q using Fin.cases <;> rfl
            rw [h0, hb, hcb 0 (seqGetNat w 0) ρ, bitLen_zero]
            simp [List.range_one]
        | succ m =>
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            have ih' := ih ((m + 1) / 2) (by omega)
            have hcb_cur : ∀ p, evalRelOPV1_i α callBody (consEnv (m + 1) (consEnv p (consEnv w ρ))) =
                if prop ρ (bitLen (m + 1)) (seqGetNat w (bitLen (m + 1))) then 1 else 0 := by
              intro p
              have harg : (fun j => evalRelOPV1_i α (Fin.cases entCur (Fin.cases yCur
                  (fun i => .proj i.succ.succ.succ)) j) (consEnv (m + 1) (consEnv p (consEnv w ρ)))) =
                  consEnv (seqGetNat w (bitLen (m + 1))) (consEnv (bitLen (m + 1)) ρ) := by
                funext j; cases j using Fin.cases with
                | zero =>
                    simp [entCur, yCur, evalRelOPV1_i_seqGet, evalRelOPV1_i, evalRelOPV1_i_ofPV1,
                      evalPV1Pure_bitLenFunc]
                | succ q => cases q using Fin.cases with
                  | zero =>
                      simp [yCur, evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_bitLenFunc]
                  | succ _ => rfl
              simp only [callBody, evalRelOPV1_i, harg, hcb]
            have hstep : evalRelOPV1_i α loop (consEnv (m + 1) (consEnv w ρ)) =
                if ((List.range (bitLen ((m + 1) / 2) + 1)).all (fun y => prop ρ y (seqGetNat w y)) &&
                    prop ρ (bitLen (m + 1)) (seqGetNat w (bitLen (m + 1)))) then 1 else 0 := by
              dsimp only [loop]
              rw [evalRelOPV1_i_lrn_same_succ]
              have hbd1 : evalRelOPV1_i α (relOneOPV1_i (lvl := lvl) (ctx + 2))
                  (consEnv (m + 1) (consEnv w ρ)) = 1 := evalRelOPV1_i_one α _
              have hstep_ev : evalRelOPV1_i α step
                  (consEnv (m + 1) (consEnv (evalRelOPV1_i α loop
                    (consEnv ((m + 1) / 2) (consEnv w ρ))) (consEnv w ρ))) =
                  if evalRelOPV1_i α loop (consEnv ((m + 1) / 2) (consEnv w ρ)) = 0 then 0
                  else if evalRelOPV1_i α callBody (consEnv (m + 1) (consEnv
                    (evalRelOPV1_i α loop (consEnv ((m + 1) / 2) (consEnv w ρ))) (consEnv w ρ))) = 0
                    then 0 else 1 := rfl
              rw [hbd1, hstep_ev, ih', hcb_cur]
              cases (List.range (bitLen ((m + 1) / 2) + 1)).all (fun y => prop ρ y (seqGetNat w y)) <;>
                cases prop ρ (bitLen (m + 1)) (seqGetNat w (bitLen (m + 1))) <;> rfl
            rw [hbit]; rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
            simpa only [← hbit] using hstep
  have htop : evalRelOPV1_i α (relAllSharpCheckOPV1_i t checkBody) (consEnv w ρ) =
      evalRelOPV1_i α loop (consEnv (evalRelTerm α ρ t) (consEnv w ρ)) := by
    dsimp only [relAllSharpCheckOPV1_i]
    rw [evalRelOPV1_i]; congr 1; funext j; cases j using Fin.cases with
    | zero =>
        have hsub : (fun i => consEnv w ρ i.succ) = ρ := funext fun _ => rfl
        simp only [Fin.cases_zero, consEnv_zero, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1,
          evalRelPV1_termToFunc, hsub]
    | succ _ => rfl
  rw [htop, hloop]

/-- Level-`lvl` linear `O(|t|)` sharp existential finder `relExSharpFindOPV1_i t checkBody`. -/
def relExSharpFindOPV1_i {lvl ctx : Nat} (t : RelPV1Term ctx)
    (checkBody : RelOraclePV1Func_i lvl (ctx + 1)) : RelOraclePV1Func_i lvl ctx :=
  let yCur : RelOraclePV1Func_i lvl (ctx + 2) := .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let testCur : RelOraclePV1Func_i lvl (ctx + 2) :=
    .comp checkBody (Fin.cases yCur (fun i => .proj i.succ.succ))
  let step : RelOraclePV1Func_i lvl (ctx + 2) := relIteOPV1_i testCur yCur (.proj 1)
  let bd : RelOraclePV1Func_i lvl (ctx + 1) := .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  .comp (.lrn (.zero ctx) step step bd) (Fin.cases (.ofRelPV1 lvl t.toFunc) (fun i => .proj i))

/-- Exact specification of `relExSharpFindOPV1_i` across every oracle `α`. -/
theorem evalRelOPV1_i_exSharpFindOPV1_i (α : Oracle) {lvl ctx : Nat} (t : RelPV1Term ctx)
    (checkBody : RelOraclePV1Func_i lvl (ctx + 1)) (ρ : Fin ctx → Nat)
    (hex : ∃ y ≤ bitLen (evalRelTerm α ρ t), evalRelOPV1_i α checkBody (consEnv y ρ) ≠ 0) :
    let y0 := evalRelOPV1_i α (relExSharpFindOPV1_i t checkBody) ρ
    y0 ≤ bitLen (evalRelTerm α ρ t) ∧ evalRelOPV1_i α checkBody (consEnv y0 ρ) ≠ 0 := by
  let yCur : RelOraclePV1Func_i lvl (ctx + 2) := .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let testCur : RelOraclePV1Func_i lvl (ctx + 2) :=
    .comp checkBody (Fin.cases yCur (fun i => .proj i.succ.succ))
  let step : RelOraclePV1Func_i lvl (ctx + 2) := relIteOPV1_i testCur yCur (.proj 1)
  let bd : RelOraclePV1Func_i lvl (ctx + 1) := .comp (.ofPV1 lvl bitLenFunc) (fun _ => .proj 0)
  let loop : RelOraclePV1Func_i lvl (ctx + 1) := .lrn (.zero ctx) step step bd
  have hloop : ∀ c : Nat,
      evalRelOPV1_i α loop (consEnv c ρ) ≤ bitLen c ∧
      ((∃ y ≤ bitLen c, evalRelOPV1_i α checkBody (consEnv y ρ) ≠ 0) →
        evalRelOPV1_i α checkBody (consEnv (evalRelOPV1_i α loop (consEnv c ρ)) ρ) ≠ 0) := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
        cases c with
        | zero =>
            have h0 : evalRelOPV1_i α loop (consEnv 0 ρ) = 0 := by
              simp [loop, evalRelOPV1_i, evalLRN]
            rw [h0, bitLen_zero]
            exact ⟨Nat.le_refl 0, fun ⟨y, hy, hok⟩ => by
              have hy0 : y = 0 := by omega
              subst hy0; exact hok⟩
        | succ m =>
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            have ih' := ih ((m + 1) / 2) (by omega)
            have htc : ∀ p, evalRelOPV1_i α testCur (consEnv (m + 1) (consEnv p ρ)) =
                evalRelOPV1_i α checkBody (consEnv (bitLen (m + 1)) ρ) := by
              intro p; simp only [testCur, evalRelOPV1_i]; congr 1; funext i; cases i using Fin.cases with
              | zero => simp [yCur, evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_bitLenFunc]
              | succ _ => rfl
            have hstep : evalRelOPV1_i α loop (consEnv (m + 1) ρ) =
                min (if evalRelOPV1_i α checkBody (consEnv (bitLen (m + 1)) ρ) = 0
                  then evalRelOPV1_i α loop (consEnv ((m + 1) / 2) ρ) else bitLen (m + 1)) (bitLen (m + 1)) := by
              dsimp only [loop]
              rw [evalRelOPV1_i, tailEnv_consEnv, consEnv_zero, evalLRN]
              simp only [ite_self, step, evalRelOPV1_i_ite, htc, yCur, bd, evalRelOPV1_i,
                evalRelOPV1_i_ofPV1, evalPV1Pure_bitLenFunc, consEnv_zero]
              rfl
            rw [hstep]
            refine ⟨Nat.min_le_right _ _, ?_⟩
            rintro ⟨y, hy, hok⟩
            by_cases hc : evalRelOPV1_i α checkBody (consEnv (bitLen (m + 1)) ρ) = 0
            · simp only [hc, ↓reduceIte]
              rw [Nat.min_eq_left (by omega : evalRelOPV1_i α loop (consEnv ((m + 1) / 2) ρ) ≤ bitLen (m + 1))]
              have hylt : y ≤ bitLen ((m + 1) / 2) := by
                by_contra hge
                have hyeq : y = bitLen (m + 1) := by omega
                rw [hyeq] at hok; exact hok hc
              exact ih'.2 ⟨y, hylt, hok⟩
            · simp only [hc, ↓reduceIte, Nat.min_self]; exact hc
  have htop : evalRelOPV1_i α (relExSharpFindOPV1_i t checkBody) ρ =
      evalRelOPV1_i α loop (consEnv (evalRelTerm α ρ t) ρ) := by
    dsimp only [relExSharpFindOPV1_i]
    rw [evalRelOPV1_i]; congr 1; funext i; cases i using Fin.cases with
    | zero =>
        simp only [Fin.cases_zero, consEnv_zero, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1,
          evalRelPV1_termToFunc]
    | succ _ => rfl
  dsimp only; rw [htop]
  exact ⟨(hloop _).1, (hloop _).2 hex⟩

/-! ## Section 2: Multi-Level Witnessing, Canonical Trimming, and Oracle Checkers -/

/-- Renaming invariance of `relEvalFormBool`. -/
theorem relEvalFormBool_rename (α : Oracle) {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (ρ : Fin c₂ → Nat) (φ : RelBussForm c₁) :
    relEvalFormBool α ρ (φ.rename r) = relEvalFormBool α (fun i => ρ (r i)) φ := by
  rw [Bool.eq_iff_iff, relEvalFormBool_iff_relSat, relEvalFormBool_iff_relSat, relSat_rename]

/-- Substitution invariance of `relEvalFormBool`. -/
theorem relEvalFormBool_subst (α : Oracle) {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (ρ : Fin c₂ → Nat) (φ : RelBussForm c₁) :
    relEvalFormBool α ρ (φ.subst σ) = relEvalFormBool α (fun i => evalRelTerm α ρ (σ i)) φ := by
  rw [Bool.eq_iff_iff, relEvalFormBool_iff_relSat, relEvalFormBool_iff_relSat, relSat_subst]

/-- Boolean falsity of `relEvalFormBool` is equivalent to standard-model refutation. -/
theorem relEvalFormBool_eq_false_iff_not_sat (α : Oracle) {ctx : Nat}
    (ρ : Fin ctx → Nat) (φ : RelBussForm ctx) :
    relEvalFormBool α ρ φ = false ↔ ¬ RelSat α ρ φ := by
  have h := relEvalFormBool_iff_relSat α ρ φ
  cases hb : relEvalFormBool α ρ φ <;> simp [hb] at h ⊢ <;> exact h

/-- Constructive multi-level witness verifier `relWitnessBoolK α ρ w φ`: verifies existential
witnesses for `conj`, `disj`, `exB`, `exSharp`, `allSharp` and decides lower-level negations,
implication antecedents, and bounded universal formulas via `relEvalFormBool`. -/
def relWitnessBoolK (α : Oracle) : ∀ {ctx : Nat}, (Fin ctx → Nat) → Nat → RelBussForm ctx → Bool
  | _, _, _, .bot => false
  | _, _, _, .top => true
  | _, ρ, _, .eq t₁ t₂ => decide (evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂)
  | _, ρ, _, .le t₁ t₂ => decide (evalRelTerm α ρ t₁ ≤ evalRelTerm α ρ t₂)
  | _, ρ, _, .neg φ => !(relEvalFormBool α ρ φ)
  | _, ρ, w, .conj φ ψ =>
      relWitnessBoolK α ρ (fstNat w) φ && relWitnessBoolK α ρ (sndNat w) ψ
  | _, ρ, w, .disj φ ψ =>
      relWitnessBoolK α ρ (fstNat w) φ || relWitnessBoolK α ρ (sndNat w) ψ
  | _, ρ, w, .impl φ ψ => !(relEvalFormBool α ρ φ) || relWitnessBoolK α ρ w ψ
  | _, ρ, w, .exB t φ =>
      decide (fstNat w ≤ evalRelTerm α ρ t) &&
        relWitnessBoolK α (consEnv (fstNat w) ρ) (sndNat w) φ
  | _, ρ, _, .allB t φ => relEvalFormBool α ρ (.allB t φ)
  | _, ρ, w, .exSharp t φ =>
      decide (fstNat w ≤ bitLen (evalRelTerm α ρ t)) &&
        relWitnessBoolK α (consEnv (fstNat w) ρ) (sndNat w) φ
  | _, ρ, w, .allSharp t φ =>
      (List.range (bitLen (evalRelTerm α ρ t) + 1)).all (fun y =>
        relWitnessBoolK α (consEnv y ρ) (seqGetNat w y) φ)

/-- Antecedent conjunction witnessing over a sequent list `Γ`. -/
def relWitnessAllK (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    Nat → List (RelBussForm ctx) → Bool
  | _, [] => true
  | w, φ :: Γ => relWitnessBoolK α ρ (fstNat w) φ && relWitnessAllK α ρ (sndNat w) Γ

/-- Succedent disjunction witnessing over a sequent list `Δ`. -/
def relWitnessAnyK (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    Nat → List (RelBussForm ctx) → Bool
  | _, [] => false
  | w, φ :: Δ => relWitnessBoolK α ρ (fstNat w) φ || relWitnessAnyK α ρ (sndNat w) Δ

/-- Every valid witness for `relWitnessBoolK` implies standard-model satisfaction `RelSat α ρ φ`. -/
theorem relWitnessBoolK_implies_relSat (α : Oracle) :
    ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (w : Nat) (φ : RelBussForm ctx),
      relWitnessBoolK α ρ w φ = true → RelSat α ρ φ
  | _, _, _, .bot, h => by cases h
  | _, _, _, .top, _ => trivial
  | _, ρ, _, .eq _ _, h => by simp only [relWitnessBoolK, decide_eq_true_eq] at h; exact h
  | _, ρ, _, .le _ _, h => by simp only [relWitnessBoolK, decide_eq_true_eq] at h; exact h
  | _, ρ, _, .neg φ, h => by
      simp only [relWitnessBoolK, Bool.not_eq_true'] at h
      exact (relEvalFormBool_eq_false_iff_not_sat α ρ φ).mp h
  | _, ρ, w, .conj φ ψ, h => by
      simp only [relWitnessBoolK, Bool.and_eq_true] at h
      exact ⟨relWitnessBoolK_implies_relSat α ρ (fstNat w) φ h.1,
        relWitnessBoolK_implies_relSat α ρ (sndNat w) ψ h.2⟩
  | _, ρ, w, .disj φ ψ, h => by
      simp only [relWitnessBoolK, Bool.or_eq_true] at h
      exact h.elim (fun h1 => Or.inl (relWitnessBoolK_implies_relSat α ρ (fstNat w) φ h1))
        (fun h2 => Or.inr (relWitnessBoolK_implies_relSat α ρ (sndNat w) ψ h2))
  | _, ρ, w, .impl φ ψ, h => by
      simp only [relWitnessBoolK, Bool.or_eq_true, Bool.not_eq_true'] at h
      intro hφ
      rcases h with hf | hψ
      · exact False.elim ((relEvalFormBool_eq_false_iff_not_sat α ρ φ).mp hf hφ)
      · exact relWitnessBoolK_implies_relSat α ρ w ψ hψ
  | _, ρ, w, .exB _ φ, h => by
      simp only [relWitnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨fstNat w, h.1, relWitnessBoolK_implies_relSat α (consEnv (fstNat w) ρ) (sndNat w) φ h.2⟩
  | _, ρ, _, .allB t φ, h => (relEvalFormBool_iff_relSat α ρ (.allB t φ)).mp h
  | _, ρ, w, .exSharp _ φ, h => by
      simp only [relWitnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨fstNat w, h.1, relWitnessBoolK_implies_relSat α (consEnv (fstNat w) ρ) (sndNat w) φ h.2⟩
  | _, ρ, w, .allSharp _ φ, h => by
      simp only [relWitnessBoolK, List.all_eq_true, List.mem_range] at h
      intro y hy
      exact relWitnessBoolK_implies_relSat α (consEnv y ρ) (seqGetNat w y) φ (h y (by omega))

/-- `relWitnessBoolK` commutes with variable renaming. -/
theorem relWitnessBoolK_rename (α : Oracle) :
    ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (ρ : Fin c₂ → Nat) (w : Nat) (φ : RelBussForm c₁),
      relWitnessBoolK α ρ w (φ.rename r) = relWitnessBoolK α (fun i => ρ (r i)) w φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => rfl
  | _, _, r, ρ, _, .eq _ _ => by simp only [RelBussForm.rename, relWitnessBoolK, evalRelTerm_rename]
  | _, _, r, ρ, _, .le _ _ => by simp only [RelBussForm.rename, relWitnessBoolK, evalRelTerm_rename]
  | _, _, r, ρ, _, .neg φ => by
      simp only [RelBussForm.rename, relWitnessBoolK, relEvalFormBool_rename]
  | _, _, r, ρ, w, .conj φ ψ => by
      simp only [RelBussForm.rename, relWitnessBoolK, relWitnessBoolK_rename α r ρ _ φ,
        relWitnessBoolK_rename α r ρ _ ψ]
  | _, _, r, ρ, w, .disj φ ψ => by
      simp only [RelBussForm.rename, relWitnessBoolK, relWitnessBoolK_rename α r ρ _ φ,
        relWitnessBoolK_rename α r ρ _ ψ]
  | _, _, r, ρ, w, .impl φ ψ => by
      simp only [RelBussForm.rename, relWitnessBoolK, relEvalFormBool_rename,
        relWitnessBoolK_rename α r ρ w ψ]
  | _, _, r, ρ, w, .exB t φ => by
      simp only [RelBussForm.rename, relWitnessBoolK, evalRelTerm_rename,
        relWitnessBoolK_rename α (liftRen r) (consEnv (fstNat w) ρ) (sndNat w) φ]
      congr 2; funext i; cases i using Fin.cases <;> rfl
  | _, _, r, ρ, _, .allB t φ => by
      simp only [RelBussForm.rename, relWitnessBoolK]; exact relEvalFormBool_rename α r ρ (.allB t φ)
  | _, _, r, ρ, w, .exSharp t φ => by
      simp only [RelBussForm.rename, relWitnessBoolK, evalRelTerm_rename,
        relWitnessBoolK_rename α (liftRen r) (consEnv (fstNat w) ρ) (sndNat w) φ]
      congr 2; funext i; cases i using Fin.cases <;> rfl
  | _, _, r, ρ, w, .allSharp t φ => by
      simp only [RelBussForm.rename, relWitnessBoolK, evalRelTerm_rename]
      congr 1; funext y
      rw [relWitnessBoolK_rename α (liftRen r) (consEnv y ρ) (seqGetNat w y) φ]
      congr 1; funext i; cases i using Fin.cases <;> rfl

/-- `relWitnessBoolK` commutes with simultaneous term substitution. -/
theorem relWitnessBoolK_subst (α : Oracle) :
    ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) (ρ : Fin c₂ → Nat) (w : Nat) (φ : RelBussForm c₁),
      relWitnessBoolK α ρ w (φ.subst σ) =
        relWitnessBoolK α (fun i => evalRelTerm α ρ (σ i)) w φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => rfl
  | _, _, σ, ρ, _, .eq _ _ => by simp only [RelBussForm.subst, relWitnessBoolK, evalRelTerm_subst]
  | _, _, σ, ρ, _, .le _ _ => by simp only [RelBussForm.subst, relWitnessBoolK, evalRelTerm_subst]
  | _, _, σ, ρ, _, .neg φ => by
      simp only [RelBussForm.subst, relWitnessBoolK, relEvalFormBool_subst]
  | _, _, σ, ρ, w, .conj φ ψ => by
      simp only [RelBussForm.subst, relWitnessBoolK, relWitnessBoolK_subst α σ ρ _ φ,
        relWitnessBoolK_subst α σ ρ _ ψ]
  | _, _, σ, ρ, w, .disj φ ψ => by
      simp only [RelBussForm.subst, relWitnessBoolK, relWitnessBoolK_subst α σ ρ _ φ,
        relWitnessBoolK_subst α σ ρ _ ψ]
  | _, _, σ, ρ, w, .impl φ ψ => by
      simp only [RelBussForm.subst, relWitnessBoolK, relEvalFormBool_subst,
        relWitnessBoolK_subst α σ ρ w ψ]
  | _, _, σ, ρ, w, .exB t φ => by
      simp only [RelBussForm.subst, relWitnessBoolK, evalRelTerm_subst,
        relWitnessBoolK_subst α (liftRelSubst σ) (consEnv (fstNat w) ρ) (sndNat w) φ]
      congr 2; funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, liftRelSubst, evalRelTerm_weaken]; rfl
  | _, _, σ, ρ, _, .allB t φ => by
      simp only [RelBussForm.subst, relWitnessBoolK]; exact relEvalFormBool_subst α σ ρ (.allB t φ)
  | _, _, σ, ρ, w, .exSharp t φ => by
      simp only [RelBussForm.subst, relWitnessBoolK, evalRelTerm_subst,
        relWitnessBoolK_subst α (liftRelSubst σ) (consEnv (fstNat w) ρ) (sndNat w) φ]
      congr 2; funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, liftRelSubst, evalRelTerm_weaken]; rfl
  | _, _, σ, ρ, w, .allSharp t φ => by
      simp only [RelBussForm.subst, relWitnessBoolK, evalRelTerm_subst]
      congr 1; funext y
      rw [relWitnessBoolK_subst α (liftRelSubst σ) (consEnv y ρ) (seqGetNat w y) φ]
      congr 1; funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Fin.cases_succ, liftRelSubst, evalRelTerm_weaken]; rfl

/-- Renaming invariance of `relWitnessAllK` under `Γ.map (·.rename Fin.succ)`. -/
theorem relWitnessAllK_map_rename_succ (α : Oracle) {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat)
    (w : Nat) :
    ∀ Γ : List (RelBussForm ctx),
      relWitnessAllK α (consEnv y ρ) w (Γ.map (·.rename Fin.succ)) = relWitnessAllK α ρ w Γ
  | [] => rfl
  | φ :: Γ => by
      simp only [List.map_cons, relWitnessAllK, relWitnessBoolK_rename α Fin.succ (consEnv y ρ) _ φ,
        relWitnessAllK_map_rename_succ α y ρ _ Γ]
      rfl

/-- Renaming invariance of `relWitnessAnyK` under `Δ.map (·.rename Fin.succ)`. -/
theorem relWitnessAnyK_map_rename_succ (α : Oracle) {ctx : Nat} (y : Nat) (ρ : Fin ctx → Nat)
    (w : Nat) :
    ∀ Δ : List (RelBussForm ctx),
      relWitnessAnyK α (consEnv y ρ) w (Δ.map (·.rename Fin.succ)) = relWitnessAnyK α ρ w Δ
  | [] => rfl
  | φ :: Δ => by
      simp only [List.map_cons, relWitnessAnyK, relWitnessBoolK_rename α Fin.succ (consEnv y ρ) _ φ,
        relWitnessAnyK_map_rename_succ α y ρ _ Δ]
      rfl

/-- Unconditional polynomial bit-length envelope `relWitBoundPoly2 φ` for trimmed witnesses of any
`φ : RelBussForm ctx`. -/
def relWitBoundPoly2 : ∀ {ctx : Nat}, RelBussForm ctx → PolyBound
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ | _, .neg _ | _, .allB _ _ => PolyBound.const 0
  | _, .conj φ ψ =>
      let m := (relWitBoundPoly2 φ).max (relWitBoundPoly2 ψ)
      (m.add m).add (PolyBound.const 1)
  | _, .disj φ ψ =>
      let m := (relWitBoundPoly2 φ).max (relWitBoundPoly2 ψ)
      (m.add m).add (PolyBound.const 1)
  | _, .impl _ ψ => relWitBoundPoly2 ψ
  | _, .exB t φ =>
      let lt := relLenPoly t.toFunc
      let p1 := (relWitBoundPoly2 φ).comp (lt.max PolyBound.id)
      let m := lt.max p1
      (m.add m).add (PolyBound.const 1)
  | _, .exSharp t φ =>
      let lt := relLenPoly t.toFunc
      let p1 := (relWitBoundPoly2 φ).comp (lt.max PolyBound.id)
      let m := lt.max p1
      (m.add m).add (PolyBound.const 1)
  | ctx, .allSharp t φ =>
      let L := relLenPoly t.toFunc
      let p1 := (relWitBoundPoly2 φ).comp (L.max PolyBound.id)
      let Bp := relLenPoly (relPolyBoundFn ctx p1)
      let s1 := ((Bp.max L).add (Bp.max L)).add (PolyBound.const 1)
      let s2 := (L.add (PolyBound.const 1)).mul Bp
      let mx := s1.max s2
      (mx.add mx).add (PolyBound.const 1)

/-- `RelPV1Func (ctx + 1)` multi-level witness trimmer `relTrimWitnessFunc2 φ` taking `(w :: ρ)` and
outputting an equivalent witness bounded by `relWitBoundPoly2 φ`. -/
def relTrimWitnessFunc2 : ∀ {ctx : Nat}, RelBussForm ctx → RelPV1Func (ctx + 1)
  | ctx, .bot | ctx, .top | ctx, .eq _ _ | ctx, .le _ _
  | ctx, .neg _ | ctx, .allB _ _ => .zero (ctx + 1)
  | _, .conj φ ψ =>
      relPairFn
        (.comp (relTrimWitnessFunc2 φ) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (relTrimWitnessFunc2 ψ) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .disj φ ψ =>
      relPairFn
        (.comp (relTrimWitnessFunc2 φ) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (relTrimWitnessFunc2 ψ) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .impl _ ψ => relTrimWitnessFunc2 ψ
  | _, .exB t φ =>
      let yFn := relMinFn (relFstFn (.proj 0)) (.comp t.toFunc (fun i => .proj i.succ))
      relPairFn yFn
        (.comp (relTrimWitnessFunc2 φ)
          (Fin.cases (relSndFn (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ))))
  | ctx, .exSharp t φ =>
      let tLen : RelPV1Func (ctx + 1) :=
        .comp (liftPureToRel bitLenFunc)
          (fun _ => .comp t.toFunc (fun i => .proj i.succ))
      let yFn := relMinFn (relFstFn (.proj 0)) tLen
      relPairFn yFn
        (.comp (relTrimWitnessFunc2 φ)
          (Fin.cases (relSndFn (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ))))
  | ctx, .allSharp t φ =>
      let L := relLenPoly t.toFunc
      let p1 := (relWitBoundPoly2 φ).comp (L.max PolyBound.id)
      let entryFn : RelPV1Func (ctx + 2) :=
        .comp (relTrimWitnessFunc2 φ)
          (Fin.cases (relSeqGetFn (.proj 1) (.proj 0))
            (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      relBuildSeqFunc (relLift0Fn t.toFunc) (relLift0Fn (relPolyBoundFn ctx p1)) entryFn

/-- Bit-length bound of `pairNat a b` against `PolyBound` envelopes of `a` and `b`. -/
theorem pair_bitLen_poly_bound' {a b : Nat} {p₁ p₂ : PolyBound} {M : Nat}
    (ha : bitLen a ≤ p₁.eval M) (hb : bitLen b ≤ p₂.eval M) :
    bitLen (pairNat a b) ≤
      (((p₁.max p₂).add (p₁.max p₂)).add (PolyBound.const 1)).eval M := by
  have hpa := bitLen_pairNat_eq_max a b
  have hm : max (bitLen a) (bitLen b) ≤ (p₁.max p₂).eval M :=
    Nat.max_le.mpr ⟨Nat.le_trans ha (PolyBound.le_eval_max_left p₁ p₂ M),
      Nat.le_trans hb (PolyBound.le_eval_max_right p₁ p₂ M)⟩
  have h1 : 2 * max (bitLen a) (bitLen b) + 1 ≤
      ((p₁.max p₂).add (p₁.max p₂)).eval M + 1 := by
    have ha2 := PolyBound.le_eval_add (p₁.max p₂) (p₁.max p₂) M
    omega
  have h2 := PolyBound.le_eval_add ((p₁.max p₂).add (p₁.max p₂)) (PolyBound.const 1) M
  rw [PolyBound.eval_const] at h2; omega

private theorem polyBound_le_eval_mul' (p q : PolyBound) (M : Nat) :
    p.eval M * q.eval M ≤ (p.mul q).eval M := by
  unfold PolyBound.eval PolyBound.mul; rw [Nat.pow_add]; nlinarith

private theorem eval_le_bitLen_relPolyBoundFn' (α : Oracle) (k : Nat) (p : PolyBound)
    (xs : Fin k → Nat) :
    p.eval (maxBitLen xs) ≤ bitLen (evalRelPV1 α (relPolyBoundFn k p) xs) := by
  have h1 := two_pow_le_evalRelPV1_polyBoundFn α k p xs
  have h2 : evalRelPV1 α (relPolyBoundFn k p) xs <
      2 ^ bitLen (evalRelPV1 α (relPolyBoundFn k p) xs) :=
    bitLen_le_iff_lt_two_pow.mp (Nat.le_refl _)
  rcases Nat.lt_or_ge (bitLen (evalRelPV1 α (relPolyBoundFn k p) xs)) (p.eval (maxBitLen xs)) with
    hlt | hge
  · have hpow : 2 ^ bitLen (evalRelPV1 α (relPolyBoundFn k p) xs) < 2 ^ p.eval (maxBitLen xs) :=
      Nat.pow_lt_pow_right (by omega) hlt
    omega
  · exact hge

/-- Exact specification of `relTrimWitnessFunc2` for every `φ : RelBussForm ctx` and oracle `α`:
output bit-length is bounded by `relWitBoundPoly2 φ`, and valid witnesses are preserved. -/
theorem relTrimWitnessFunc2_spec_K (α : Oracle) :
    ∀ {ctx : Nat} (φ : RelBussForm ctx) (ρ : Fin ctx → Nat) (w : Nat),
      bitLen (evalRelPV1 α (relTrimWitnessFunc2 φ) (consEnv w ρ)) ≤
          (relWitBoundPoly2 φ).eval (maxBitLen ρ) ∧
      (relWitnessBoolK α ρ w φ = true →
        relWitnessBoolK α ρ (evalRelPV1 α (relTrimWitnessFunc2 φ) (consEnv w ρ)) φ = true)
  | _, .bot, _, _ | _, .top, _, _ | _, .eq _ _, _, _ | _, .le _ _, _, _
  | _, .neg _, _, _ | _, .allB _ _, _, _ =>
      ⟨by simp only [relTrimWitnessFunc2, evalRelPV1_zero, bitLen_zero]; exact Nat.zero_le _, id⟩
  | _, .conj φ ψ, ρ, w => by
      have h1 := relTrimWitnessFunc2_spec_K α φ ρ (fstNat w)
      have h2 := relTrimWitnessFunc2_spec_K α ψ ρ (sndNat w)
      simp only [relTrimWitnessFunc2, relWitBoundPoly2, evalRelPV1_relPairFn]
      have hc1 : evalRelPV1 α (.comp (relTrimWitnessFunc2 φ)
          (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
          evalRelPV1 α (relTrimWitnessFunc2 φ) (consEnv (fstNat w) ρ) := by
        simp only [evalRelPV1_comp]; congr 1; funext i; cases i using Fin.cases <;>
          simp [evalRelPV1_relFstFn, evalRelPV1_proj]
      have hc2 : evalRelPV1 α (.comp (relTrimWitnessFunc2 ψ)
          (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
          evalRelPV1 α (relTrimWitnessFunc2 ψ) (consEnv (sndNat w) ρ) := by
        simp only [evalRelPV1_comp]; congr 1; funext i; cases i using Fin.cases <;>
          simp [evalRelPV1_relSndFn, evalRelPV1_proj]
      rw [hc1, hc2]
      refine ⟨pair_bitLen_poly_bound' h1.1 h2.1, fun hw => ?_⟩
      simp only [relWitnessBoolK, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true] at hw ⊢
      exact ⟨h1.2 hw.1, h2.2 hw.2⟩
  | _, .disj φ ψ, ρ, w => by
      have h1 := relTrimWitnessFunc2_spec_K α φ ρ (fstNat w)
      have h2 := relTrimWitnessFunc2_spec_K α ψ ρ (sndNat w)
      simp only [relTrimWitnessFunc2, relWitBoundPoly2, evalRelPV1_relPairFn]
      have hc1 : evalRelPV1 α (.comp (relTrimWitnessFunc2 φ)
          (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
          evalRelPV1 α (relTrimWitnessFunc2 φ) (consEnv (fstNat w) ρ) := by
        simp only [evalRelPV1_comp]; congr 1; funext i; cases i using Fin.cases <;>
          simp [evalRelPV1_relFstFn, evalRelPV1_proj]
      have hc2 : evalRelPV1 α (.comp (relTrimWitnessFunc2 ψ)
          (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
          evalRelPV1 α (relTrimWitnessFunc2 ψ) (consEnv (sndNat w) ρ) := by
        simp only [evalRelPV1_comp]; congr 1; funext i; cases i using Fin.cases <;>
          simp [evalRelPV1_relSndFn, evalRelPV1_proj]
      rw [hc1, hc2]
      refine ⟨pair_bitLen_poly_bound' h1.1 h2.1, fun hw => ?_⟩
      simp only [relWitnessBoolK, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hw ⊢
      exact hw.elim (fun h => Or.inl (h1.2 h)) (fun h => Or.inr (h2.2 h))
  | _, .impl φ ψ, ρ, w => by
      have h2 := relTrimWitnessFunc2_spec_K α ψ ρ w
      refine ⟨h2.1, fun hw => ?_⟩
      simp only [relWitnessBoolK, Bool.or_eq_true] at hw ⊢
      exact hw.elim Or.inl (fun h => Or.inr (h2.2 h))
  | _, .exB t φ, ρ, w => by
      let bnd := evalRelTerm α ρ t
      let y := min (fstNat w) bnd
      have hy_bl : bitLen y ≤ (relLenPoly t.toFunc).eval (maxBitLen ρ) :=
        Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
          (by dsimp only [bnd]; rw [← evalRelPV1_termToFunc]; exact relPV1_poly_bitLen α t.toFunc ρ)
      have hmb : maxBitLen (consEnv y ρ) ≤
          ((relLenPoly t.toFunc).max PolyBound.id).eval (maxBitLen ρ) := by
        rw [maxBitLen_consEnv]
        exact Nat.max_le.mpr ⟨Nat.le_trans hy_bl (PolyBound.le_eval_max_left _ _ _),
          Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
            (PolyBound.le_eval_max_right _ _ _)⟩
      have hvSpec := relTrimWitnessFunc2_spec_K α φ (consEnv y ρ) (sndNat w)
      have hv_bl : bitLen (evalRelPV1 α (relTrimWitnessFunc2 φ) (consEnv (sndNat w) (consEnv y ρ))) ≤
          ((relWitBoundPoly2 φ).comp ((relLenPoly t.toFunc).max PolyBound.id)).eval (maxBitLen ρ) :=
        Nat.le_trans hvSpec.1 (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      have hout : evalRelPV1 α (relTrimWitnessFunc2 (.exB t φ)) (consEnv w ρ) =
          pairNat y (evalRelPV1 α (relTrimWitnessFunc2 φ) (consEnv (sndNat w) (consEnv y ρ))) := by
        simp only [relTrimWitnessFunc2, evalRelPV1_relPairFn]
        have hy_ev : evalRelPV1 α (relMinFn (relFstFn (.proj 0))
            (.comp t.toFunc (fun i => .proj i.succ))) (consEnv w ρ) = y := by
          simp only [evalRelPV1_relMinFn, evalRelPV1_relFstFn, evalRelPV1_comp, evalRelPV1_proj,
            consEnv_zero, consEnv_succ, evalRelPV1_termToFunc, bnd, y]
        rw [hy_ev]; congr 1
        simp only [evalRelPV1_comp]; congr 1; funext i; cases i using Fin.cases with
        | zero => simp [evalRelPV1_relSndFn, evalRelPV1_proj]
        | succ j => cases j using Fin.cases with
          | zero => exact hy_ev
          | succ _ => rfl
      rw [hout]; refine ⟨pair_bitLen_poly_bound' hy_bl hv_bl, fun hw => ?_⟩
      simp only [relWitnessBoolK, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true,
        decide_eq_true_eq] at hw ⊢
      have hyeq : y = fstNat w := Nat.min_eq_left hw.1
      rw [hyeq]; exact ⟨hw.1, by rw [← hyeq]; exact hvSpec.2 (by rw [hyeq]; exact hw.2)⟩
  | _, .exSharp t φ, ρ, w => by
      let bnd := bitLen (evalRelTerm α ρ t)
      let y := min (fstNat w) bnd
      have hy_bl : bitLen y ≤ (relLenPoly t.toFunc).eval (maxBitLen ρ) :=
        Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
          (Nat.le_trans (bitLen_le_self _)
            (by dsimp only [bnd]; rw [← evalRelPV1_termToFunc]; exact relPV1_poly_bitLen α t.toFunc ρ))
      have hmb : maxBitLen (consEnv y ρ) ≤
          ((relLenPoly t.toFunc).max PolyBound.id).eval (maxBitLen ρ) := by
        rw [maxBitLen_consEnv]
        exact Nat.max_le.mpr ⟨Nat.le_trans hy_bl (PolyBound.le_eval_max_left _ _ _),
          Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
            (PolyBound.le_eval_max_right _ _ _)⟩
      have hvSpec := relTrimWitnessFunc2_spec_K α φ (consEnv y ρ) (sndNat w)
      have hv_bl : bitLen (evalRelPV1 α (relTrimWitnessFunc2 φ) (consEnv (sndNat w) (consEnv y ρ))) ≤
          ((relWitBoundPoly2 φ).comp ((relLenPoly t.toFunc).max PolyBound.id)).eval (maxBitLen ρ) :=
        Nat.le_trans hvSpec.1 (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      have hout : evalRelPV1 α (relTrimWitnessFunc2 (.exSharp t φ)) (consEnv w ρ) =
          pairNat y (evalRelPV1 α (relTrimWitnessFunc2 φ) (consEnv (sndNat w) (consEnv y ρ))) := by
        simp only [relTrimWitnessFunc2, evalRelPV1_relPairFn]
        have hy_ev : evalRelPV1 α (relMinFn (relFstFn (.proj 0))
            (.comp (liftPureToRel bitLenFunc)
              (fun _ => .comp t.toFunc (fun i => .proj i.succ)))) (consEnv w ρ) = y := by
          simp only [evalRelPV1_relMinFn, evalRelPV1_relFstFn, evalRelPV1_comp, evalRelPV1_liftPure,
            evalPV1Pure_bitLenFunc, evalRelPV1_proj, consEnv_zero, consEnv_succ,
            evalRelPV1_termToFunc, bnd, y]
        rw [hy_ev]; congr 1
        simp only [evalRelPV1_comp]; congr 1; funext i; cases i using Fin.cases with
        | zero => simp [evalRelPV1_relSndFn, evalRelPV1_proj]
        | succ j => cases j using Fin.cases with
          | zero => exact hy_ev
          | succ _ => rfl
      rw [hout]; refine ⟨pair_bitLen_poly_bound' hy_bl hv_bl, fun hw => ?_⟩
      simp only [relWitnessBoolK, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true,
        decide_eq_true_eq] at hw ⊢
      have hyeq : y = fstNat w := Nat.min_eq_left hw.1
      rw [hyeq]; exact ⟨hw.1, by rw [← hyeq]; exact hvSpec.2 (by rw [hyeq]; exact hw.2)⟩
  | ctx, .allSharp t φ, ρ, w => by
      let L := relLenPoly t.toFunc
      let p1 := (relWitBoundPoly2 φ).comp (L.max PolyBound.id)
      let entryFn : RelPV1Func (ctx + 2) :=
        .comp (relTrimWitnessFunc2 φ)
          (Fin.cases (relSeqGetFn (.proj 1) (.proj 0))
            (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      have hent_eq : ∀ y : Nat,
          evalRelPV1 α entryFn (consEnv y (consEnv w ρ)) =
          evalRelPV1 α (relTrimWitnessFunc2 φ) (consEnv (seqGetNat w y) (consEnv y ρ)) := by
        intro y; simp only [entryFn, evalRelPV1_comp]; congr 1; funext i; cases i using Fin.cases with
        | zero => simp [evalRelPV1_relSeqGetFn, evalRelPV1_proj]
        | succ j => cases j using Fin.cases <;> rfl
      have hseq_bd := bitLen_relBuildSeqFunc_le α (relLift0Fn t.toFunc)
        (relLift0Fn (relPolyBoundFn ctx p1)) entryFn (consEnv w ρ)
      simp only [evalRelPV1_relLift0Fn, evalRelPV1_termToFunc] at hseq_bd
      have hB : bitLen (evalRelPV1 α (relPolyBoundFn ctx p1) ρ) ≤
          (relLenPoly (relPolyBoundFn ctx p1)).eval (maxBitLen ρ) :=
        relPV1_poly_bitLen α (relPolyBoundFn ctx p1) ρ
      have hL : bitLen (evalRelTerm α ρ t) ≤ L.eval (maxBitLen ρ) := by
        rw [← evalRelPV1_termToFunc]; exact relPV1_poly_bitLen α t.toFunc ρ
      refine ⟨?_, fun hw => ?_⟩
      · simp only [relTrimWitnessFunc2, relWitBoundPoly2]
        set Bp := relLenPoly (relPolyBoundFn ctx p1)
        set B := bitLen (evalRelPV1 α (relPolyBoundFn ctx p1) ρ)
        set L' := bitLen (evalRelTerm α ρ t)
        set s1 := ((Bp.max L).add (Bp.max L)).add (PolyBound.const 1)
        set s2 := (L.add (PolyBound.const 1)).mul Bp
        have hs1 : 2 * max B L' + 1 ≤ s1.eval (maxBitLen ρ) := by
          have hm : max B L' ≤ (Bp.max L).eval (maxBitLen ρ) :=
            Nat.max_le.mpr ⟨Nat.le_trans hB (PolyBound.le_eval_max_left Bp L (maxBitLen ρ)),
              Nat.le_trans hL (PolyBound.le_eval_max_right Bp L (maxBitLen ρ))⟩
          have ha := PolyBound.le_eval_add (Bp.max L) (Bp.max L) (maxBitLen ρ)
          have ha1 := PolyBound.le_eval_add ((Bp.max L).add (Bp.max L)) (PolyBound.const 1)
            (maxBitLen ρ)
          rw [PolyBound.eval_const] at ha1; dsimp only [s1]; omega
        have hs2 : (L' + 1) * B ≤ s2.eval (maxBitLen ρ) := by
          have hL1 : L' + 1 ≤ (L.add (PolyBound.const 1)).eval (maxBitLen ρ) := by
            have := PolyBound.le_eval_add L (PolyBound.const 1) (maxBitLen ρ)
            rw [PolyBound.eval_const] at this; omega
          exact Nat.le_trans (Nat.mul_le_mul hL1 hB) (polyBound_le_eval_mul' _ _ _)
        have hfin : 2 * max (2 * max B L' + 1) ((L' + 1) * B) + 1 ≤
            (((s1.max s2).add (s1.max s2)).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
          have hm1 : max (2 * max B L' + 1) ((L' + 1) * B) ≤ (s1.max s2).eval (maxBitLen ρ) :=
            Nat.max_le.mpr ⟨Nat.le_trans hs1 (PolyBound.le_eval_max_left _ _ _),
              Nat.le_trans hs2 (PolyBound.le_eval_max_right _ _ _)⟩
          have ha2 := PolyBound.le_eval_add (s1.max s2) (s1.max s2) (maxBitLen ρ)
          have ha3 := PolyBound.le_eval_add ((s1.max s2).add (s1.max s2)) (PolyBound.const 1)
            (maxBitLen ρ)
          rw [PolyBound.eval_const] at ha3; omega
        exact Nat.le_trans hseq_bd hfin
      · have hfit : ∀ y ≤ bitLen (evalRelPV1 α (relLift0Fn t.toFunc) (consEnv w ρ)),
            bitLen (evalRelPV1 α entryFn (consEnv y (consEnv w ρ))) ≤
              bitLen (evalRelPV1 α (relLift0Fn (relPolyBoundFn ctx p1)) (consEnv w ρ)) := by
          intro y hy
          simp only [evalRelPV1_relLift0Fn, evalRelPV1_termToFunc] at hy ⊢
          rw [hent_eq y]
          have hy_bl : bitLen y ≤ L.eval (maxBitLen ρ) :=
            Nat.le_trans (bitLen_mono hy) (Nat.le_trans (bitLen_le_self _) hL)
          have hmb : maxBitLen (consEnv y ρ) ≤ (L.max PolyBound.id).eval (maxBitLen ρ) := by
            rw [maxBitLen_consEnv]
            exact Nat.max_le.mpr ⟨Nat.le_trans hy_bl (PolyBound.le_eval_max_left _ _ _),
              Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                (PolyBound.le_eval_max_right _ _ _)⟩
          have hp1' : bitLen (evalRelPV1 α (relTrimWitnessFunc2 φ)
              (consEnv (seqGetNat w y) (consEnv y ρ))) ≤ p1.eval (maxBitLen ρ) :=
            Nat.le_trans (relTrimWitnessFunc2_spec_K α φ (consEnv y ρ) (seqGetNat w y)).1
              (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
          exact Nat.le_trans hp1' (eval_le_bitLen_relPolyBoundFn' α ctx p1 ρ)
        simp only [relWitnessBoolK, List.all_eq_true, List.mem_range] at hw ⊢
        intro y hy
        have hy' : y ≤ bitLen (evalRelPV1 α (relLift0Fn t.toFunc) (consEnv w ρ)) := by
          simp only [evalRelPV1_relLift0Fn, evalRelPV1_termToFunc]; omega
        simp only [relTrimWitnessFunc2]
        rw [seqGetNat_relBuildSeqFunc α (relLift0Fn t.toFunc)
          (relLift0Fn (relPolyBoundFn ctx p1)) entryFn (consEnv w ρ) y hy' (hfit y hy'), hent_eq y]
        exact (relTrimWitnessFunc2_spec_K α φ (consEnv y ρ) (seqGetNat w y)).2 (hw y hy)

/-- Every satisfied `RelBussForm` admits a `relWitnessBoolK` witness with bit-length bounded by
`2 ^ (relWitBoundPoly2 φ).eval (maxBitLen ρ)`. -/
theorem relSat_implies_bounded_witnessBoolK (α : Oracle) {ctx : Nat} (φ : RelBussForm ctx)
    (ρ : Fin ctx → Nat) (hsat : RelSat α ρ φ) :
    ∃ w < 2 ^ ((relWitBoundPoly2 φ).eval (maxBitLen ρ)), relWitnessBoolK α ρ w φ = true := by
  have hraw : ∀ {c : Nat} (ψ : RelBussForm c) (ρ' : Fin c → Nat),
      RelSat α ρ' ψ → ∃ w, relWitnessBoolK α ρ' w ψ = true := by
    intro c ψ
    induction ψ with
    | bot => intro _ h; exact False.elim h
    | top => intro _ _; exact ⟨0, rfl⟩
    | eq t₁ t₂ =>
        intro ρ' h
        exact ⟨0, by simp only [relWitnessBoolK, decide_eq_true_eq]; exact h⟩
    | le t₁ t₂ =>
        intro ρ' h
        exact ⟨0, by simp only [relWitnessBoolK, decide_eq_true_eq]; exact h⟩
    | neg ψ _ =>
        intro ρ' h
        have h' : ¬ RelSat α ρ' ψ := h
        exact ⟨0, by
          simp only [relWitnessBoolK, (relEvalFormBool_eq_false_iff_not_sat α ρ' ψ).mpr h',
            Bool.not_false]⟩
    | conj ψ₁ ψ₂ ih1 ih2 =>
        intro ρ' ⟨h1, h2⟩
        rcases ih1 ρ' h1 with ⟨w1, hw1⟩
        rcases ih2 ρ' h2 with ⟨w2, hw2⟩
        exact ⟨pairNat w1 w2, by simp [relWitnessBoolK, hw1, hw2]⟩
    | disj ψ₁ ψ₂ ih1 ih2 =>
        intro ρ' h
        rcases h with h1 | h2
        · rcases ih1 ρ' h1 with ⟨w1, hw1⟩; exact ⟨pairNat w1 0, by simp [relWitnessBoolK, hw1]⟩
        · rcases ih2 ρ' h2 with ⟨w2, hw2⟩; exact ⟨pairNat 0 w2, by simp [relWitnessBoolK, hw2]⟩
    | impl ψ₁ ψ₂ _ ih2 =>
        intro ρ' himp
        cases hb : relEvalFormBool α ρ' ψ₁ with
        | true =>
            rcases ih2 ρ' (himp ((relEvalFormBool_iff_relSat α ρ' ψ₁).mp hb)) with ⟨w2, hw2⟩
            exact ⟨w2, by simp [relWitnessBoolK, hw2]⟩
        | false => exact ⟨0, by simp [relWitnessBoolK, hb]⟩
    | exB t ψ ih =>
        intro ρ' ⟨y, hy, hψ⟩
        rcases ih (consEnv y ρ') hψ with ⟨v, hv⟩
        exact ⟨pairNat y v, by simp [relWitnessBoolK, hy, hv]⟩
    | allB t ψ _ =>
        intro ρ' h
        exact ⟨0, (relEvalFormBool_iff_relSat α ρ' (.allB t ψ)).mpr h⟩
    | exSharp t ψ ih =>
        intro ρ' ⟨y, hy, hψ⟩
        rcases ih (consEnv y ρ') hψ with ⟨v, hv⟩
        exact ⟨pairNat y v, by simp [relWitnessBoolK, hy, hv]⟩
    | @allSharp c' t ψ ih =>
        intro ρ' hall
        let L := bitLen (evalRelTerm α ρ' t)
        let envP := (relLenPoly t.toFunc).max PolyBound.id
        let inner := (relWitBoundPoly2 ψ).comp envP
        let wm := evalRelPV1 α (relPolyBoundFn c' inner) ρ'
        have hbuild : ∀ m : Nat, m ≤ L →
            ∃ arr : Nat, ∀ y ≤ m,
              relWitnessBoolK α (consEnv y ρ') (seqGetNat (pairNat (pairNat wm (2 ^ m - 1)) arr) y) ψ = true := by
          intro m
          induction m with
          | zero =>
              intro _
              rcases ih (consEnv 0 ρ') (hall 0 (Nat.zero_le _)) with ⟨v0, hv0⟩
              let v0' := evalRelPV1 α (relTrimWitnessFunc2 ψ) (consEnv v0 (consEnv 0 ρ'))
              have hv0'_ok := (relTrimWitnessFunc2_spec_K α ψ (consEnv 0 ρ') v0).2 hv0
              have hv0'_bl : bitLen v0' ≤ bitLen wm := by
                apply bitLen_mono; apply le_evalRelPV1_polyBoundFn_of_bitLen
                have hmb : maxBitLen (consEnv 0 ρ') ≤ envP.eval (maxBitLen ρ') := by
                  rw [maxBitLen_consEnv, bitLen_zero]
                  exact Nat.max_le.mpr ⟨Nat.zero_le _,
                    Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                      (PolyBound.le_eval_max_right _ _ _)⟩
                exact Nat.le_trans (relTrimWitnessFunc2_spec_K α ψ (consEnv 0 ρ') v0).1
                  (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
              refine ⟨v0', fun y hy => ?_⟩
              have hy0 : y = 0 := by omega
              subst hy0
              have hget : seqGetNat (pairNat (pairNat wm (2 ^ 0 - 1)) v0') 0 = v0' := by
                simp only [seqGetNat, fstNat_pairNat, sndNat_pairNat, bitLen_pow2_sub_one,
                  bitLen_zero, Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
                exact Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp hv0'_bl)
              rw [hget]; exact hv0'_ok
          | succ m ihm =>
              intro hm
              rcases ihm (by omega) with ⟨arr, harr⟩
              rcases ih (consEnv (m + 1) ρ') (hall (m + 1) hm) with ⟨vm, hvm⟩
              let vm' := evalRelPV1 α (relTrimWitnessFunc2 ψ) (consEnv vm (consEnv (m + 1) ρ'))
              have hvm'_ok := (relTrimWitnessFunc2_spec_K α ψ (consEnv (m + 1) ρ') vm).2 hvm
              have hvm'_bl : bitLen vm' ≤ bitLen wm := by
                apply bitLen_mono; apply le_evalRelPV1_polyBoundFn_of_bitLen
                have hmb : maxBitLen (consEnv (m + 1) ρ') ≤ envP.eval (maxBitLen ρ') := by
                  rw [maxBitLen_consEnv]
                  exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (bitLen_le_self _) hm)
                      (Nat.le_trans (by dsimp only [L]; rw [← evalRelPV1_termToFunc]; exact relPV1_poly_bitLen α _ ρ')
                        (PolyBound.le_eval_max_left _ _ _)),
                    Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                      (PolyBound.le_eval_max_right _ _ _)⟩
                exact Nat.le_trans (relTrimWitnessFunc2_spec_K α ψ (consEnv (m + 1) ρ') vm).1
                  (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
              refine ⟨padAppendNat wm arr vm', fun y hy => ?_⟩
              have hbl : bitLen (2 ^ (m + 1) - 1) = bitLen (2 ^ m - 1) + 1 := by
                simp only [bitLen_pow2_sub_one]
              rw [seqGetNat_padAppend_len wm arr vm' (2 ^ m - 1) (2 ^ (m + 1) - 1) y hbl hvm'_bl
                (by rw [bitLen_pow2_sub_one]; exact hy), bitLen_pow2_sub_one]
              by_cases hlast : y = m + 1
              · subst hlast; simp only [↓reduceIte]; exact hvm'_ok
              · simp only [hlast, ↓reduceIte]; exact harr y (by omega)
        rcases hbuild L (Nat.le_refl L) with ⟨arr, harr⟩
        refine ⟨pairNat (pairNat wm (2 ^ L - 1)) arr, ?_⟩
        simp only [relWitnessBoolK, List.all_eq_true, List.mem_range]
        intro y hy; exact harr y (by omega)
  rcases hraw φ ρ hsat with ⟨w, hw⟩
  have hspec := relTrimWitnessFunc2_spec_K α φ ρ w
  exact ⟨evalRelPV1 α (relTrimWitnessFunc2 φ) (consEnv w ρ),
    bitLen_le_iff_lt_two_pow.mp hspec.1, hspec.2 hw⟩


end PNP.BussHierarchyOracleAlgebra
